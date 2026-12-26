module

public import BalisterGyoriSchelpMatching.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto

@[expose] public section

open scoped BigOperators

namespace BGS

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {G : Type} [AddCommGroup G]

def Pack : List G → Set G → Prop
  | [], _ => True
  | a :: l, U =>
    ∃ x y, x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ x + y = a ∧
      Pack l {z | z ∈ U ∧ z ≠ x ∧ z ≠ y}

lemma transport {l r : List G} (h : l.Perm r) :
    ∀ U, Pack l U → Pack r U := by
  induction h with
  | nil => exact fun _ hp => hp
  | cons a _ ih =>
    intro U hp
    rw [Pack] at hp ⊢
    obtain ⟨x,y,hx,hy,hxy,he,ht⟩ := hp
    exact ⟨x,y,hx,hy,hxy,he,ih _ ht⟩
  | swap a b l =>
    intro U hp
    simp only [Pack, Set.mem_setOf_eq] at hp ⊢
    obtain ⟨x,y,hx,hy,hxy,he,u,v,hu,hv,huv,he',ht⟩ := hp
    refine ⟨u,v,hu.1,hv.1,huv,he',x,y,
      ⟨hx,Ne.symm hu.2.1,Ne.symm hv.2.1⟩,
      ⟨hy,Ne.symm hu.2.2,Ne.symm hv.2.2⟩,hxy,he,?_⟩
    refine Eq.mp (congrArg (Pack l) ?_) ht
    apply Set.ext
    intro z
    simp only [Set.mem_setOf_eq]
    tauto
  | trans _ _ ih ik => exact fun U hp => ik U (ih U hp)

lemma extract {n : ℕ} (v : Fin n → G) (U : Set G)
    (hp : Pack (List.ofFn v) U) :
    ∃ f : Fin n × Fin 2 → G, Function.Injective f ∧
      (∀ p, f p ∈ U) ∧ ∀ i, f (i,0) + f (i,1) = v i := by
  induction n generalizing U with
  | zero =>
    refine ⟨fun p => Fin.elim0 p.1, ?_, ?_, ?_⟩
    · intro p
      exact Fin.elim0 p.1
    · intro p
      exact Fin.elim0 p.1
    · intro i
      exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, Pack] at hp
    obtain ⟨x,y,hx,hy,hxy,he,ht⟩ := hp
    obtain ⟨f,hf,hm,hs⟩ := ih (fun i => v i.succ)
      {z | z ∈ U ∧ z ≠ x ∧ z ≠ y} ht
    let g : Fin 2 → G := fun i => if i = 0 then x else y
    have hg : Function.Injective g := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [g,hxy,Ne.symm hxy]
    have sep (p : Fin n × Fin 2) (i : Fin 2) : f p ≠ g i := by
      by_cases hi : i = 0
      · simpa [g,hi] using (hm p).2.1
      · simpa [g,hi] using (hm p).2.2
    let F : Fin (n+1) × Fin 2 → G := fun p =>
      Fin.cases (motive := fun _ => G) (g p.2)
        (fun i => f (i,p.2)) p.1
    refine ⟨F, ?_, ?_, ?_⟩
    · rintro ⟨i,a⟩ ⟨j,b⟩
      cases i using Fin.cases <;> cases j using Fin.cases
      · intro h
        have hab := hg (show g a = g b from h)
        rw [hab]
      · rename_i j
        intro h
        exact False.elim (sep (j,b) a h.symm)
      · rename_i i
        intro h
        exact False.elim (sep (i,a) b h)
      · rename_i i j
        intro h
        have hab := hf (show f (i,a) = f (j,b) from h)
        exact congrArg (fun p : Fin n × Fin 2 =>
          (p.1.succ,p.2)) hab
    · rintro ⟨i,a⟩
      cases i using Fin.cases with
      | zero =>
        change g a ∈ U
        unfold g
        split <;> assumption
      | succ i => exact (hm (i,a)).1
    · intro i
      cases i using Fin.cases with
      | zero => exact he
      | succ i => exact hs i

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && every n f

def someN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n+1, f => f n || someN n f

lemma every_get {n : ℕ} {f : ℕ → Bool}
    (h : every n f = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases e : i = n
    · subst i
      exact h.1
    · exact ih h.2 (by omega)

lemma some_get {n : ℕ} {f : ℕ → Bool}
    (h : someN n f = true) :
    ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => simp [someN] at h
  | succ n ih =>
    rw [someN, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨n,by omega,h⟩
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩

structure Chart (G : Type) [AddCommGroup G] (N : ℕ) where
  f : ℕ → G
  zero : f 0 = 0
  inj : ∀ i j, i < N → j < N → f i = f j → i = j
  add : ∀ i j, i < N → j < N →
    (i ^^^ j) < N ∧ f (i ^^^ j) = f i + f j

def hunt (N : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: p, m => someN N fun i =>
    let j := i ^^^ a
    decide (i < j) && ((m.testBit i == false) &&
      ((m.testBit j == false) &&
        hunt N p (m ||| (2^i ||| 2^j))))

lemma hunt_sound {N : ℕ} (C : Chart G N)
    (p : List ℕ) (m : ℕ) (U : Set G)
    (hp : ∀ a ∈ p, a < N)
    (hu : ∀ i, i < N → m.testBit i = false → C.f i ∈ U)
    (h : hunt N p m = true) : Pack (p.map C.f) U := by
  induction p generalizing m U with
  | nil => exact True.intro
  | cons a p ih =>
    rw [hunt] at h
    obtain ⟨i,hi,h⟩ := some_get h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have ha := hp a (by simp)
    have hj := (C.add i a hi ha).1
    rw [List.map_cons, Pack]
    refine ⟨C.f i,C.f (i ^^^ a),hu i hi h.2.1,
      hu _ hj h.2.2.1,?_,?_,?_⟩
    · intro e
      exact (Nat.ne_of_lt h.1) (C.inj _ _ hi hj e)
    · have e := (C.add i (i ^^^ a) hi hj).2
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at e
      exact e.symm
    · refine ih (m ||| (2^i ||| 2^(i ^^^ a))) _
        (fun z hz => hp z (by simp [hz])) ?_ h.2.2.2
      intro k hk hb
      rw [Nat.testBit_or, Nat.testBit_or] at hb
      have splitB : ∀ a b c : Bool, (a || (b || c)) = false →
          a = false ∧ b = false ∧ c = false := by decide
      have bits := splitB _ _ _ hb
      refine ⟨hu k hk bits.1,?_,?_⟩
      · intro e
        have ek := C.inj _ _ hk hi e
        subst k
        simpa [Nat.testBit_two_pow] using bits.2.1
      · intro e
        have ek := C.inj _ _ hk hj e
        subst k
        simpa [Nat.testBit_two_pow] using bits.2.2

def total : List ℕ → ℕ
  | [] => 0
  | a :: p => a ^^^ total p

lemma total_spec {N : ℕ} (C : Chart G N) (hn : 0 < N)
    (p : List ℕ) (hp : ∀ a ∈ p, a < N) :
    total p < N ∧ C.f (total p) = (p.map C.f).sum := by
  induction p with
  | nil => simpa [total] using And.intro hn C.zero
  | cons a p ih =>
    obtain ⟨ht,he⟩ := ih (fun z hz => hp z (by simp [hz]))
    have h := C.add a (total p) (hp a (by simp)) ht
    rw [total,List.map_cons,List.sum_cons,← he]
    exact h

def turn (b x a : ℕ) : ℕ :=
  let d : ℕ := if (x &&& b) = 0 then
    (if x < 4 then 2 else if x < 8 then 4 else 8) else 0
  if ((a &&& b) == 0) == ((a &&& d) == 0)
  then a else a ^^^ (x ^^^ b)

def pivotOK (N b x : ℕ) : Bool :=
  let t := turn b x
  (t x == b) && every N (fun i =>
    decide (t i < N) && ((t (t i) == i) &&
      (decide (i < b → t i = i) &&
        every N (fun j => t (i ^^^ j) == (t i ^^^ t j)))))

lemma pivot_sound {N b x : ℕ} (C : Chart G N)
    (hb : 0 < b) (hx : x < N) (h : pivotOK N b x = true) :
    ∃ D : Chart G N, D.f b = C.f x ∧
      (∀ i, i < N → i < b → D.f i = C.f i) ∧
      ∀ i, 0 < i → i < N → 0 < turn b x i ∧
        turn b x i < N ∧ D.f (turn b x i) = C.f i := by
  let t := turn b x
  unfold pivotOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have tx : t x = b := h.1
  have ht (i : ℕ) (hi : i < N) :
      t i < N ∧ t (t i) = i ∧ (i < b → t i = i) ∧
      ∀ j, j < N → t (i ^^^ j) = (t i ^^^ t j) := by
    have w := every_get h.2 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at w
    refine ⟨w.1,w.2.1,w.2.2.1,?_⟩
    intro j hj
    have v := every_get w.2.2.2 j hj
    exact beq_iff_eq.mp v
  have tz : t 0 = 0 := (ht 0 (by omega)).2.2.1 hb
  let D : Chart G N := {
    f := fun i => C.f (t i)
    zero := (congrArg C.f tz).trans C.zero
    inj := by
      intro i j hi hj e
      have a := C.inj _ _ (ht i hi).1 (ht j hj).1 e
      exact (ht i hi).2.1.symm.trans
        ((congrArg t a).trans (ht j hj).2.1)
    add := by
      intro i j hi hj
      exact ⟨(C.add i j hi hj).1,
        (congrArg C.f ((ht i hi).2.2.2 j hj)).trans
          (C.add _ _ (ht i hi).1 (ht j hj).1).2⟩
  }
  have inv (i : ℕ) (hi : i < N) : D.f (t i) = C.f i :=
    congrArg C.f (ht i hi).2.1
  refine ⟨D,(congrArg D.f tx.symm).trans (inv x hx),?_,?_⟩
  · exact fun i hi hlt => congrArg C.f ((ht i hi).2.2.1 hlt)
  · intro i hi hi'
    refine ⟨?_,(ht i hi').1,inv i hi'⟩
    change 0 < t i
    by_contra hn
    have he : t i = 0 := by omega
    have w := (ht i hi').2.1
    rw [he,tz] at w
    omega

def audit (N : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, p =>
    if total p = 0 then hunt N p 0 else true
  | m+1, b, lo, p =>
    (if lo = 0 ∧ b < N then
      (every N (fun x => if b ≤ x then pivotOK N b x else true)) &&
        audit N m (2*b) 0 (p ++ [b])
     else true) &&
    every (min b N - max lo 1) (fun j =>
      let x := max lo 1 + j
      audit N m b x (p ++ [x]))

lemma pull {x : ℕ} {l : List ℕ} (h : x ∈ l) :
    ∃ r, (x :: r).Perm l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with h|h
    · subst a
      exact ⟨l,.refl _⟩
    · obtain ⟨r,hr⟩ := ih h
      refine ⟨a :: r,List.Perm.trans ?_ (hr.cons a)⟩
      exact .swap _ _ _

lemma audit_sound {N : ℕ} (hn : 0 < N)
    (m b lo : ℕ) (p l : List ℕ) (C : Chart G N)
    (hb : 0 < b) (hp : ∀ a ∈ p, a < N ∧ a < b)
    (hl : ∀ a ∈ l, 0 < a ∧ a < N ∧ lo ≤ a ∧ (lo = 0 ∨ a < b))
    (len : l.length = m)
    (hs : ((p ++ l).map C.f).sum = 0)
    (h : audit N m b lo p = true) :
    Pack ((p ++ l).map C.f) Set.univ := by
  induction m generalizing b lo p l C with
  | zero =>
    have el : l = [] := by cases l <;> simp_all
    subst l
    rw [List.append_nil] at hs ⊢
    have ha := fun a ha => (hp a ha).1
    obtain ⟨ht,he⟩ := total_spec C hn p ha
    have hz := C.inj _ _ ht hn (he.trans (hs.trans C.zero.symm))
    rw [audit,if_pos hz] at h
    exact hunt_sound C p 0 Set.univ ha (fun _ _ _ => Set.mem_univ _) h
  | succ m ih =>
    rw [audit,Bool.and_eq_true] at h
    obtain ⟨x,hxl,hcase⟩ :
        ∃ x ∈ l, b ≤ x ∨ (x < b ∧ ∀ y ∈ l, x ≤ y ∧ y < b) := by
      by_cases e : ∃ x ∈ l, b ≤ x
      · obtain ⟨x,hx,he⟩ := e
        exact ⟨x,hx,Or.inl he⟩
      · have ne : l.toFinset.Nonempty := by
          cases l with
          | nil => simp at len
          | cons a r => exact ⟨a,by simp⟩
        let x := l.toFinset.min' ne
        have hx : x ∈ l := List.mem_toFinset.mp (Finset.min'_mem _ ne)
        have small (y : ℕ) (hy : y ∈ l) : y < b :=
          Nat.lt_of_not_ge (fun he => e ⟨y,hy,he⟩)
        exact ⟨x,hx,Or.inr ⟨small x hx,fun y hy =>
          ⟨Finset.min'_le _ _ (List.mem_toFinset.mpr hy),small y hy⟩⟩⟩
    obtain ⟨r,hr⟩ := pull hxl
    have hrlen : r.length = m := Nat.succ.inj (hr.length_eq.trans len)
    have hrmem (y : ℕ) (hy : y ∈ r) : y ∈ l :=
      hr.mem_iff.mp (List.mem_cons_of_mem _ hy)
    have perm := (hr.append_left p).map C.f
    apply transport perm
    have hz := perm.sum_eq.trans hs
    obtain ⟨hx0,hxN,hlo,hgate⟩ := hl x hxl
    rcases hcase with high|low
    · have gate : lo = 0 ∧ b < N := by omega
      have w := h.1
      rw [if_pos gate,Bool.and_eq_true] at w
      have cv := every_get w.1 x hxN
      rw [if_pos high] at cv
      obtain ⟨D,eb,fix,inv⟩ := pivot_sound C hb hxN cv
      have ep : p.map D.f = p.map C.f :=
        List.map_congr_left (fun a ha => fix a (hp a ha).1 (hp a ha).2)
      have er : (r.map (turn b x)).map D.f = r.map C.f := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        have v := hl a (hrmem a ha)
        exact (inv a v.1 v.2.1).2.2
      have eq : ((p ++ [b]) ++ r.map (turn b x)).map D.f =
          (p ++ x :: r).map C.f := by
        simp only [List.map_append,ep,er,List.map_cons,List.map_nil,eb,
          List.append_assoc,List.cons_append,List.nil_append]
      rw [← eq]
      refine ih (b := 2*b) (lo := 0) (p := p ++ [b])
        (l := r.map (turn b x)) (C := D) (by omega) ?_ ?_
        (by simpa using hrlen) (by rw [eq]; exact hz) w.2
      · intro a ha
        simp only [List.mem_append,List.mem_singleton] at ha
        rcases ha with ha|rfl
        · have v := hp a ha
          omega
        · omega
      · intro a ha
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
        have v := hl y (hrmem y hy)
        have u := inv y v.1 v.2.1
        exact ⟨u.1,u.2.1,Nat.zero_le _,Or.inl rfl⟩
    · obtain ⟨hxb,hmin⟩ := low
      have w := every_get h.2 (x - max lo 1) (by omega)
      dsimp only at w
      rw [show max lo 1 + (x - max lo 1) = x by omega] at w
      have eq : (p ++ [x]) ++ r = p ++ x :: r := by simp
      rw [← eq]
      refine ih (b := b) (lo := x) (p := p ++ [x]) (l := r)
        (C := C) hb ?_ ?_ hrlen (by rw [eq]; exact hz) w
      · intro a ha
        simp only [List.mem_append,List.mem_singleton] at ha
        rcases ha with ha|rfl
        · exact hp a ha
        · exact ⟨hxN,hxb⟩
      · intro a ha
        have v := hl a (hrmem a ha)
        have u := hmin a (hrmem a ha)
        exact ⟨v.1,v.2.1,u.1,Or.inr u.2⟩

def digit (s a : ℕ) : F2Vec s := fun k =>
  if ((a >>> k.val) &&& 1) = 0 then 0 else 1

def baseOK (s N : ℕ) : Prop :=
  (∀ k : Fin s, digit s 0 k = 0) ∧
  ∀ i j : Fin N,
    ((∀ k : Fin s, digit s i.val k = digit s j.val k) → i = j) ∧
    (i.val ^^^ j.val) < N ∧
    ∀ k : Fin s, digit s (i.val ^^^ j.val) k =
      digit s i.val k + digit s j.val k

end BGS

open BGS

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem balister_gyori_schelp_le_four (s : ℕ) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (v : Fin (2 ^ (s - 1)) → F2Vec s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2Vec s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  have hb : baseOK s (2^s) := by
    interval_cases s <;> unfold baseOK <;> decide +kernel
  have hc : audit (2^s) (2^(s-1)) 1 0 [] = true := by
    interval_cases s <;> decide +kernel
  let C : Chart (F2Vec s) (2^s) := {
    f := digit s
    zero := funext hb.1
    inj := by
      intro i j hi hj e
      exact congrArg Fin.val
        ((hb.2 ⟨i,hi⟩ ⟨j,hj⟩).1 (congrFun e))
    add := by
      intro i j hi hj
      have w := (hb.2 ⟨i,hi⟩ ⟨j,hj⟩).2
      exact ⟨w.1,funext w.2⟩
  }
  have card : Fintype.card (F2Vec s) = 2^s := by
    simp [F2Vec,Fintype.card_fun]
  have bij : Function.Bijective (fun i : Fin (2^s) => C.f i.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun i j h => Fin.ext (C.inj _ _ i.isLt j.isLt h),
      by rw [Fintype.card_fin,card]⟩
  let E := Equiv.ofBijective _ bij
  let l := List.ofFn (fun i => (E.symm (v i)).val)
  have he (i) : C.f (E.symm (v i)).val = v i := E.apply_symm_apply _
  have el : l.map C.f = List.ofFn v := by
    unfold l
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext he)
  have hl : ∀ a ∈ l, 0 < a ∧ a < 2^s ∧ 0 ≤ a ∧ (0 = 0 ∨ a < 1) := by
    intro a ha
    unfold l at ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have nz : (E.symm (v i)).val ≠ 0 := by
      intro h
      apply hv_nonzero i
      exact (he i).symm.trans ((congrArg C.f h).trans C.zero)
    exact ⟨Nat.pos_of_ne_zero nz,(E.symm (v i)).isLt,
      Nat.zero_le _,Or.inl rfl⟩
  have summ : ∀ n (w : Fin n → F2Vec s),
      (List.ofFn w).sum = ∑ i, w i := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]
  have hz : (([] ++ l).map C.f).sum = 0 := by
    rw [List.nil_append,el,summ,hv_sum]
  have hp := audit_sound (N := 2^s) (by positivity)
    (2^(s-1)) 1 0 [] l C (by decide) (by simp) hl
    (by simp [l]) hz hc
  rw [List.nil_append,el] at hp
  obtain ⟨f,hf,_,hs⟩ := extract v Set.univ hp
  have fb : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨hf,?_⟩
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,card,
      ← pow_succ]
    congr 1
    omega
  exact ⟨Equiv.ofBijective f fb,hs⟩
