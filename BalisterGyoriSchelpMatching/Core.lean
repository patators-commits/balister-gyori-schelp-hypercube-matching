module

public import BalisterGyoriSchelpMatching.Defs
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace BGSPartial

lemma zmod2_ne_zero : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by
  first | decide | (intro t; fin_cases t <;> simp)

lemma zmod2_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → b = a := by
  decide

lemma zmod2_cancel : ∀ a b : ZMod 2, a + (a + b) = b := by
  decide

/-- `(a, b) ↦ a + b • x` from the half-space `{a_k = 0}` times `𝔽₂`. -/
def pairEquiv {s : ℕ} (x : F2Vec s) (k : Fin s) (hx : x k = 1) :
    {a : F2Vec s // a k = 0} × ZMod 2 ≃ F2Vec s where
  toFun p := p.1.1 + p.2 • x
  invFun z := (⟨z - z k • x, by simp [hx]⟩, z k)
  left_inv := by
    rintro ⟨⟨a, ha⟩, b⟩
    have hb : (a + b • x) k = b := by simp [ha, hx]
    apply Prod.ext
    · apply Subtype.ext
      show a + b • x - (a + b • x) k • x = a
      rw [hb]
      first | exact add_sub_cancel_right a (b • x) | simp
    · exact hb
  right_inv := by
    intro z
    show z - z k • x + z k • x = z
    exact sub_add_cancel z (z k • x)

lemma card_half {s : ℕ} (k : Fin s) :
    Fintype.card {a : F2Vec s // a k = 0} = 2 ^ (s - 1) := by
  have hx : (Pi.single k 1 : F2Vec s) k = 1 := by simp
  have h := Fintype.card_congr (pairEquiv (Pi.single k 1) k hx)
  rw [Fintype.card_prod, ZMod.card] at h
  have hc : Fintype.card (F2Vec s) = 2 ^ s := by
    first | simp [F2Vec] | simp [F2Vec, Fintype.card_fun]
  rw [hc] at h
  have hs : 2 ^ s = 2 ^ (s - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    have := k.pos
    omega
  rw [hs] at h
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h

def finTwoZMod : Fin 2 ≃ ZMod 2 := Equiv.refl _

lemma finTwoZMod_zero : finTwoZMod 0 = 0 := by first | rfl | decide

lemma finTwoZMod_one : finTwoZMod 1 = 1 := by first | rfl | decide

/-- Constant prescribed difference: every `x ≠ 0` tiles `𝔽₂^s` by pairs. -/
theorem constant_matching {s : ℕ} (x : F2Vec s) (hx0 : x ≠ 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2Vec s,
      ∀ i, e (i, 0) + e (i, 1) = x := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext h)
  have hk1 : x k = 1 := zmod2_ne_zero _ hk
  obtain ⟨φ⟩ : Nonempty (Fin (2 ^ (s - 1)) ≃ {a : F2Vec s // a k = 0}) :=
    ⟨(Fintype.equivFinOfCardEq (card_half k)).symm⟩
  refine ⟨(Equiv.prodCongr φ finTwoZMod).trans (pairEquiv x k hk1),
    fun i => ?_⟩
  show (φ i).1 + finTwoZMod 0 • x + ((φ i).1 + finTwoZMod 1 • x) = x
  funext j
  change (φ i).1 j + finTwoZMod 0 * x j + ((φ i).1 j + finTwoZMod 1 * x j) = x j
  generalize (φ i).1 j = a
  generalize x j = c
  revert a c
  decide

set_option maxHeartbeats 0
set_option maxRecDepth 65536

lemma twice {s : ℕ} (x : F2Vec s) : x + x = 0 := by
  funext i
  exact (show ∀ a : ZMod 2, a + a = 0 by decide) (x i)

lemma xorBound {r x y : ℕ} (hr : r ≤ 4)
    (hx : x < 2 ^ r) (hy : y < 2 ^ r) :
    (x ^^^ y) < 2 ^ r := by
  have h : ∀ (j : Fin 5) (a b : Fin 16),
      a.val < 2 ^ j.val → b.val < 2 ^ j.val →
      (a.val ^^^ b.val) < 2 ^ j.val := by decide +kernel
  have hp : 2 ^ r ≤ 16 := by interval_cases r <;> decide
  exact h ⟨r, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ hx hy

structure Frame {s : ℕ} (r : ℕ) (f : ℕ → F2Vec s) : Prop where
  zero : f 0 = 0
  add : ∀ x y, f (x ^^^ y) = f x + f y
  inj : ∀ x < 2 ^ r, ∀ y < 2 ^ r, f x = f y → x = y

lemma Frame.extend {s r : ℕ} {f : ℕ → F2Vec s}
    (hf : Frame r f) (hr : r < 4) (a : F2Vec s)
    (ha : ∀ x < 2 ^ r, f x ≠ a) :
    ∃ g : ℕ → F2Vec s, Frame (r + 1) g ∧
      (∀ x < 2 ^ r, g x = f x) ∧ g (2 ^ r) = a := by
  have facts : ∀ (j : Fin 4) (b : Fin 16),
      (b.val < 2 ^ j.val → b.val.testBit j.val = false) ∧
      (2 ^ j.val ≤ b.val → b.val < 2 ^ j.val * 2 →
        (2 ^ j.val ^^^ (b.val - 2 ^ j.val)) = b.val) ∧
      (2 ^ j.val : ℕ).testBit j.val = true := by decide +kernel
  have hp : 2 ^ r * 2 ≤ 16 := by interval_cases r <;> decide
  have hp0 : 0 < 2 ^ r := by interval_cases r <;> decide
  let g := fun x : ℕ => f x + if x.testBit r then a - f (2 ^ r) else 0
  have low (x : ℕ) (hx : x < 2 ^ r) : g x = f x := by
    have h := (facts ⟨r, hr⟩ ⟨x, by omega⟩).1 hx
    change x.testBit r = false at h
    simp [g, h]
  have top : g (2 ^ r) = a := by
    have h := (facts ⟨r, hr⟩ 0).2.2
    change (2 ^ r : ℕ).testBit r = true at h
    simp only [g, h, if_true]
    rw [add_comm, sub_add_cancel]
  have ga (x y : ℕ) : g (x ^^^ y) = g x + g y := by
    simp only [g, Nat.testBit_xor, hf.add]
    rw [add_add_add_comm (f x) _ (f y) _]
    cases x.testBit r <;> cases y.testBit r <;> simp [twice]
  have high (x : ℕ) (hx : 2 ^ r ≤ x) (hu : x < 2 ^ r * 2) :
      g x = a + f (x - 2 ^ r) := by
    have h := (facts ⟨r, hr⟩ ⟨x, by omega⟩).2.1 hx hu
    change (2 ^ r ^^^ (x - 2 ^ r)) = x at h
    have e := ga (2 ^ r) (x - 2 ^ r)
    have hlow : x - 2 ^ r < 2 ^ r := by omega
    rw [h, top, low (x - 2 ^ r) hlow] at e
    exact e
  have sep (x y : ℕ) (hx : x < 2 ^ r) (hy : y < 2 ^ r)
      (e : f x = a + f y) : False := by
    apply ha (x ^^^ y) (xorBound (by omega) hx hy)
    rw [hf.add, e, add_assoc, twice, add_zero]
  refine ⟨g, ⟨(low 0 hp0).trans hf.zero, ga, ?_⟩, low, top⟩
  intro x hx y hy e
  rw [pow_succ] at hx hy
  rcases lt_or_ge x (2 ^ r) with xl | xl <;>
    rcases lt_or_ge y (2 ^ r) with yl | yl
  · rw [low x xl, low y yl] at e
    exact hf.inj x xl y yl e
  · rw [low x xl, high y yl hy] at e
    exact (sep x (y - 2 ^ r) xl (by omega) e).elim
  · rw [high x xl hx, low y yl] at e
    exact (sep y (x - 2 ^ r) yl (by omega) e.symm).elim
  · rw [high x xl hx, high y yl hy] at e
    have h := hf.inj (x - 2 ^ r) (by omega)
      (y - 2 ^ r) (by omega) (add_left_cancel e)
    omega

def axes : ℕ → List ℕ
  | 0 => []
  | r + 1 => 2 ^ r :: axes r

def total : List ℕ → ℕ
  | [] => 0
  | d :: ds => d ^^^ total ds

lemma axesBound (r : ℕ) : ∀ x ∈ axes r, x < 2 ^ r := by
  induction r with
  | zero => simp [axes]
  | succ r ih =>
    intro x hx
    rw [pow_succ]
    have hp : 0 < 2 ^ r := Nat.pow_pos (by decide)
    rcases List.mem_cons.mp hx with e | h
    · omega
    · have := ih x h
      omega

lemma Frame.sum {s r : ℕ} {f : ℕ → F2Vec s} (hf : Frame r f)
    (ds : List ℕ) : f (total ds) = (ds.map f).sum := by
  induction ds with
  | nil => exact hf.zero
  | cons d ds ih =>
    simp only [total, hf.add, ih, List.map_cons, List.sum_cons]

structure Stock {I : Type} [Fintype I] {s : ℕ}
    (v : I → F2Vec s) (k : ℕ) (t : Finset I) (l : List I) : Prop where
  nodup : l.Nodup
  cover : ∀ i, i ∈ t ↔ i ∉ l
  size : t.card + k = Fintype.card I
  balance : (∑ i ∈ t, v i) + (l.map v).sum = 0

lemma Stock.take {I : Type} [Fintype I] [DecidableEq I] {s k : ℕ}
    {v : I → F2Vec s} {t : Finset I} {l : List I}
    (st : Stock v k t l) {i : I} (hi : i ∈ t) :
    Stock v (k + 1) (t.erase i) (i :: l) := by
  constructor
  · exact List.nodup_cons.mpr ⟨(st.cover i).mp hi, st.nodup⟩
  · intro j
    simp only [Finset.mem_erase, st.cover, List.mem_cons, not_or, ne_eq]
  · rw [Finset.card_erase_of_mem hi]
    have h := st.size
    have hp : 0 < t.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  · rw [List.map_cons, List.sum_cons, ← add_assoc,
      Finset.sum_erase_add _ _ hi]
    exact st.balance

lemma normalForm {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}
    (v : I → F2Vec s) (hv : ∑ i, v i = 0) (hs : s ≤ 4)
    (r : ℕ) (hr : r ≤ s) :
    ∃ k ≤ r, ∃ (f : ℕ → F2Vec s) (t : Finset I) (l : List I),
      Frame r f ∧ Stock v k t l ∧ l.map v = (axes k).map f ∧
      (k = r ∨ ∀ i ∈ t, ∃ x < 2 ^ k, f x = v i) := by
  induction r with
  | zero =>
    refine ⟨0, le_rfl, fun _ => 0, Finset.univ, [],
      ?_, ?_, rfl, Or.inl rfl⟩
    · refine ⟨rfl, ?_, ?_⟩
      · intro x y
        simp
      · intro x hx y hy _
        simp at hx hy
        omega
    · exact ⟨List.nodup_nil, by simp, by simp, by simpa using hv⟩
  | succ r ih =>
    obtain ⟨k, hk, f, t, l, hf, st, hl, hc⟩ := ih (by omega)
    have keep (g : ℕ → F2Vec s) (hg : ∀ x < 2 ^ r, g x = f x) :
        l.map v = (axes k).map g := by
      rw [hl]
      apply List.map_congr_left
      intro x hx
      exact (hg x (lt_of_lt_of_le (axesBound k x hx)
        (Nat.pow_le_pow_right (by decide) hk))).symm
    by_cases h : ∀ i ∈ t, ∃ x < 2 ^ k, f x = v i
    · have outside : ∃ a : F2Vec s, ∀ x < 2 ^ r, f x ≠ a := by
        by_contra hn
        push_neg at hn
        have sur : Function.Surjective (fun x : Fin (2 ^ r) => f x.val) := by
          intro a
          obtain ⟨x, hx, he⟩ := hn a
          exact ⟨⟨x, hx⟩, he⟩
        have hcard := Fintype.card_le_of_surjective _ sur
        have cv : Fintype.card (F2Vec s) = 2 ^ s := by
          simp [F2Vec, Fintype.card_fun]
        rw [Fintype.card_fin, cv] at hcard
        exact (Nat.not_lt_of_ge hcard)
          (Nat.pow_lt_pow_right (by decide : 1 < 2) hr)
      obtain ⟨a, ha⟩ := outside
      obtain ⟨g, hg, he, _⟩ := hf.extend (by omega) a ha
      refine ⟨k, by omega, g, t, l, hg, st, keep g he, Or.inr ?_⟩
      intro i hi
      obtain ⟨x, hx, ex⟩ := h i hi
      exact ⟨x, hx, (he x (lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) hk))).trans ex⟩
    · have ek := hc.resolve_right h
      subst k
      push_neg at h
      obtain ⟨i, hi, hout⟩ := h
      obtain ⟨g, hg, he, ha⟩ := hf.extend (by omega) (v i) hout
      refine ⟨r + 1, le_rfl, g, t.erase i, i :: l, hg,
        st.take hi, ?_, Or.inl rfl⟩
      simp only [axes, List.map_cons, ha, keep g he]

def search (m : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, mask =>
    (List.range m).any fun x =>
      let y := x ^^^ d
      decide (mask.testBit x = false) &&
        (decide (x < y) &&
        (decide (y < m) &&
        (decide (mask.testBit y = false) &&
          search m ds ((mask ||| 2 ^ x) ||| 2 ^ y))))

def check (m b : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, ds => if total ds = 0 then search m ds 0 else true
  | n + 1, lo, ds =>
    (List.range b).all fun d =>
      if lo ≤ d then check m b n d (d :: ds) else true

lemma certificate (s k : ℕ) (hs : 3 ≤ s) (hu : s ≤ 4) (hk : k ≤ s) :
    total (axes k) < 2 ^ s ∧
      check (2 ^ s) (2 ^ k) (2 ^ (s - 1) - k) 1 (axes k) = true := by
  interval_cases s <;> interval_cases k <;> decide +kernel

lemma extract {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}
    {v : I → F2Vec s} {f : ℕ → F2Vec s} (hf : Frame s f)
    (hs : s ≤ 4) (k : ℕ) (hk : k ≤ s)
    (c : I → ℕ) (hc : ∀ i, f (c i) = v i)
    (n j lo : ℕ) (t : Finset I) (l : List I) (ds : List ℕ)
    (hn : t.card = n) (st : Stock v j t l)
    (he : l.map v = ds.map f) (hb : total ds < 2 ^ s)
    (hr : ∀ i ∈ t, lo ≤ c i ∧ c i < 2 ^ k)
    (ht : check (2 ^ s) (2 ^ k) n lo ds = true) :
    ∃ (L : List I) (D : List ℕ), L.Nodup ∧
      (∀ i, i ∈ L) ∧ L.map v = D.map f ∧ search (2 ^ s) D 0 = true := by
  induction n generalizing j lo t l ds with
  | zero =>
    have et := Finset.card_eq_zero.mp hn
    subst t
    have hsum := st.balance
    rw [Finset.sum_empty, zero_add, he, ← hf.sum] at hsum
    have hz : total ds = 0 :=
      hf.inj _ hb 0 (Nat.pow_pos (by decide)) (hsum.trans hf.zero.symm)
    rw [check, if_pos hz] at ht
    refine ⟨l, ds, st.nodup, ?_, he, ht⟩
    intro i
    by_contra hi
    exact Finset.notMem_empty i ((st.cover i).mpr hi)
  | succ n ih =>
    have hp : t.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image t c hp
    obtain ⟨hlow, hu⟩ := hr i hi
    rw [check, List.all_eq_true] at ht
    have hnext := ht (c i) (List.mem_range.mpr hu)
    rw [if_pos hlow] at hnext
    refine ih (j := j + 1) (lo := c i) (t := t.erase i)
      (l := i :: l) (ds := c i :: ds) ?_ (st.take hi) ?_ ?_ ?_ hnext
    · rw [Finset.card_erase_of_mem hi, hn]
      omega
    · simp only [List.map_cons, hc, he]
    · exact xorBound hs (lt_of_lt_of_le hu
        (Nat.pow_le_pow_right (by decide) hk)) hb
    · intro a ha
      have hat := Finset.mem_of_mem_erase ha
      exact ⟨hmin a hat, (hr a hat).2⟩

lemma searchSound {I : Type} [DecidableEq I] {s : ℕ}
    {v : I → F2Vec s} {f : ℕ → F2Vec s}
    (hf : Frame s f) (hs : s ≤ 4)
    (ds : List ℕ) (l : List I) (mask : ℕ)
    (hn : l.Nodup) (he : l.map v = ds.map f)
    (ht : search (2 ^ s) ds mask = true) :
    ∃ p : I × Fin 2 → ℕ,
      (∀ i ∈ l, f (p (i, 0)) + f (p (i, 1)) = v i) ∧
      (∀ a, a.1 ∈ l → p a < 2 ^ s ∧ mask.testBit (p a) = false) ∧
      ∀ a b, a.1 ∈ l → b.1 ∈ l → p a = p b → a = b := by
  induction ds generalizing l mask with
  | nil =>
    cases l with
    | nil => exact ⟨fun _ => 0, by simp⟩
    | cons i l => simp at he
  | cons d ds ih =>
    cases l with
    | nil => simp at he
    | cons i l =>
      obtain ⟨hni, hnl⟩ := List.nodup_cons.mp hn
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨hd, hel⟩ := he
      simp only [search, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨x, hx, hfx, hxy, hy, hfy, hnext⟩ := ht
      let y := x ^^^ d
      change x < y at hxy
      change y < 2 ^ s at hy
      change mask.testBit y = false at hfy
      obtain ⟨p, ps, pb, pi⟩ :=
        ih l ((mask ||| 2 ^ x) ||| 2 ^ y) hnl hel hnext
      have bit (j : ℕ) (hj : j < 2 ^ s) :
          (2 ^ j : ℕ).testBit j = true := by
        have h : ∀ a : Fin 16, (2 ^ a.val : ℕ).testBit a.val = true := by
          decide +kernel
        have hu : 2 ^ s ≤ 16 := by interval_cases s <;> decide
        exact h ⟨j, by omega⟩
      have old (a : I × Fin 2) (ha : a.1 ∈ l) :
          p a < 2 ^ s ∧ mask.testBit (p a) = false ∧
            p a ≠ x ∧ p a ≠ y := by
        obtain ⟨hp, hu⟩ := pb a ha
        rw [Nat.testBit_or, Nat.testBit_or] at hu
        have split : ∀ a b c : Bool, ((a || b) || c) = false →
            a = false ∧ b = false ∧ c = false := by decide
        obtain ⟨ha0, hb0, hc0⟩ := split _ _ _ hu
        refine ⟨hp, ha0, ?_, ?_⟩
        · intro e
          rw [e, bit x hx] at hb0
          contradiction
        · intro e
          rw [e, bit y hy] at hc0
          contradiction
      let edge := fun b : Fin 2 => if b = 0 then x else y
      have edgeBound (b : Fin 2) :
          edge b < 2 ^ s ∧ mask.testBit (edge b) = false := by
        unfold edge
        split
        · exact ⟨hx, hfx⟩
        · exact ⟨hy, hfy⟩
      have edgeInj : Function.Injective edge := by
        intro b c e
        have hne := Nat.ne_of_lt hxy
        fin_cases b <;> fin_cases c <;>
          first | rfl | exact (hne e).elim | exact (hne e.symm).elim
      have cross (a : I × Fin 2) (ha : a.1 ∈ l) (b : Fin 2) :
          edge b ≠ p a := by
        obtain ⟨_, _, h1, h2⟩ := old a ha
        unfold edge
        split
        · exact Ne.symm h1
        · exact Ne.symm h2
      let q := fun a : I × Fin 2 => if a.1 = i then edge a.2 else p a
      refine ⟨q, ?_, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with hj | hj
        · subst j
          simp only [q, if_pos (rfl : i = i)]
          change f x + f (x ^^^ d) = v i
          rw [hf.add, ← add_assoc, twice, zero_add, hd]
        · have hji : j ≠ i := fun e => hni (e ▸ hj)
          simpa only [q, if_neg hji] using ps j hj
      · rintro ⟨j, b⟩ hj
        by_cases hji : j = i
        · simpa only [q, if_pos hji] using edgeBound b
        · have hjl : j ∈ l := (List.mem_cons.mp hj).resolve_left hji
          obtain ⟨hp, hm, _, _⟩ := old (j, b) hjl
          simpa only [q, if_neg hji] using And.intro hp hm
      · rintro ⟨j, b⟩ ⟨k, c⟩ hj hk e
        change (if j = i then edge b else p (j, b)) =
          (if k = i then edge c else p (k, c)) at e
        have hj' : j = i ∨ j ∈ l := List.mem_cons.mp hj
        have hk' : k = i ∨ k ∈ l := List.mem_cons.mp hk
        by_cases hji : j = i <;> by_cases hki : k = i
        · rw [if_pos hji, if_pos hki] at e
          exact Prod.ext (hji.trans hki.symm) (edgeInj e)
        · rw [if_pos hji, if_neg hki] at e
          exact (cross (k, c) (hk'.resolve_left hki) b e).elim
        · rw [if_neg hji, if_pos hki] at e
          exact (cross (j, b) (hj'.resolve_left hji) c e.symm).elim
        · rw [if_neg hji, if_neg hki] at e
          exact pi (j, b) (k, c) (hj'.resolve_left hji)
            (hk'.resolve_left hki) e

theorem small_matching (s : ℕ) (hs : 3 ≤ s) (hu : s ≤ 4)
    (v : Fin (2 ^ (s - 1)) → F2Vec s)
    (hn : ∀ i, v i ≠ 0) (hz : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2Vec s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  obtain ⟨k, hk, f, t, l, hf, st, hl, hcover⟩ :=
    normalForm v hz hu s le_rfl
  have cv : Fintype.card (F2Vec s) = 2 ^ s := by
    simp [F2Vec, Fintype.card_fun]
  let F := fun x : Fin (2 ^ s) => f x.val
  have hF : Function.Bijective F := by
    apply (Fintype.bijective_iff_injective_and_card F).mpr
    refine ⟨?_, by rw [Fintype.card_fin, cv]⟩
    intro x y he
    exact Fin.ext (hf.inj _ x.isLt _ y.isLt he)
  let E := Equiv.ofBijective F hF
  let c := fun i => (E.symm (v i)).val
  have hc (i) : f (c i) = v i := E.apply_symm_apply (v i)
  have cb (i) : c i < 2 ^ s := (E.symm (v i)).isLt
  have hr : ∀ i ∈ t, 1 ≤ c i ∧ c i < 2 ^ k := by
    intro i hi
    constructor
    · have h0 : c i ≠ 0 := by
        intro e
        apply hn i
        rw [← hc i, e, hf.zero]
      omega
    · rcases hcover with e | h
      · rw [e]
        exact cb i
      · obtain ⟨x, hx, he⟩ := h i hi
        have ex := hf.inj (c i) (cb i) x
          (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk))
          ((hc i).trans he.symm)
        rw [ex]
        exact hx
  have ht : t.card = 2 ^ (s - 1) - k := by
    have h := st.size
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨hb, hcheck⟩ := certificate s k hs hu hk
  obtain ⟨L, D, hL, hall, he, hsearch⟩ :=
    extract hf hu k hk c hc _ k 1 t l (axes k)
      ht st hl hb hr hcheck
  obtain ⟨p, hp, hbound, hinj⟩ :=
    searchSound (v := v) hf hu D L 0 hL he hsearch
  let w := fun a : Fin (2 ^ (s - 1)) × Fin 2 => f (p a)
  have hw : Function.Injective w := by
    intro a b hab
    apply hinj a b (hall _) (hall _)
    exact hf.inj _ (hbound a (hall _)).1 _ (hbound b (hall _)).1 hab
  have hcard : Fintype.card (Fin (2 ^ (s - 1)) × Fin 2) =
      Fintype.card (F2Vec s) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, cv,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  exact ⟨Equiv.ofBijective w
    ((Fintype.bijective_iff_injective_and_card w).mpr ⟨hw, hcard⟩),
    fun i => hp i (hall i)⟩

end BGSPartial

theorem balister_gyori_schelp_le_four (s : ℕ) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (v : Fin (2 ^ (s - 1)) → F2Vec s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2Vec s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  interval_cases s
  · -- s = 2 : closed unconditionally.
    have hv' : ∑ i : Fin 2, v i = 0 := hv_sum
    rw [Fin.sum_univ_two] at hv'
    have h10 : v 1 = v 0 := by
      funext j
      have h := congrFun hv' j
      simp only [Pi.add_apply, Pi.zero_apply] at h
      exact BGSPartial.zmod2_add_eq_zero _ _ h
    have hconst : ∀ i : Fin 2, v i = v 0 := by
      intro i
      fin_cases i
      · rfl
      · exact h10
    obtain ⟨e, he⟩ := BGSPartial.constant_matching (v 0) (hv_nonzero 0)
    refine ⟨e, fun i => ?_⟩
    rw [he i]
    exact (hconst i).symm
  · exact BGSPartial.small_matching 3 (by decide) (by decide)
      v hv_nonzero hv_sum
  · exact BGSPartial.small_matching 4 (by decide) (by decide)
      v hv_nonzero hv_sum

namespace BGSPartial

def feedback {n : ℕ} (hn : 2 ≤ n) (x : F2Vec n) : F2Vec n :=
  fun i =>
    if h : i.val + 1 < n then x ⟨i.val + 1, h⟩
    else x ⟨0, by omega⟩ + x ⟨1, hn⟩

lemma feedback_add {n : ℕ} (hn : 2 ≤ n) (x y : F2Vec n) :
    feedback hn (x + y) = feedback hn x + feedback hn y := by
  funext i
  simp only [feedback, Pi.add_apply]
  split
  · rfl
  · exact add_add_add_comm _ _ _ _

lemma feedback_kernel {n : ℕ} (hn : 2 ≤ n) (x : F2Vec n)
    (h : feedback hn x = 0) : x = 0 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, hn⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  have hp (j : ℕ) (hj : j + 1 < n) :
      x ⟨j + 1, hj⟩ = 0 := by
    have he := congrFun h ⟨j, by omega⟩
    simpa [feedback, hj] using he
  have hb : x b = 0 := hp 0 hn
  have hz : ¬z.val + 1 < n := by
    dsimp [z]
    omega
  have he := congrFun h z
  simp only [feedback, dif_neg hz, Pi.zero_apply] at he
  change x a + x b = 0 at he
  rw [hb, add_zero] at he
  funext i
  obtain ⟨j, hj⟩ := i
  cases j with
  | zero => exact he
  | succ j => exact hp j hj

lemma feedback_fixed {n : ℕ} (hn : 2 ≤ n) (x : F2Vec n)
    (h : feedback hn x = x) : x = 0 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, hn⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  have hc (j : ℕ) (hj : j < n) : x ⟨j, hj⟩ = x a := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < n := by omega
      have he := congrFun h ⟨j, hj'⟩
      have hs : j + 1 < n := hj
      simp only [feedback, dif_pos hs] at he
      exact he.trans (ih hj')
  have hz : ¬z.val + 1 < n := by
    dsimp [z]
    omega
  have he := congrFun h z
  simp only [feedback, dif_neg hz] at he
  change x a + x b = x z at he
  have hb : x b = x a := hc 1 hn
  have hza : x z = x a := hc z.val z.isLt
  rw [hb, hza] at he
  have ha : x a = 0 := by
    exact he.symm.trans
      ((show ∀ t : ZMod 2, t + t = 0 by decide) (x a))
  funext i
  exact (hc i.val i.isLt).trans ha

lemma feedback_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (feedback hn) := by
  intro x y h
  have he : x + y = 0 := by
    apply feedback_kernel hn
    rw [feedback_add, h, twice]
  funext i
  exact (zmod2_add_eq_zero _ _ (congrFun he i)).symm

lemma feedback_plus_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun x : F2Vec n => feedback hn x + x) := by
  intro x y h
  change feedback hn x + x = feedback hn y + y at h
  have he : x + y = 0 := by
    apply feedback_fixed hn
    have ht : feedback hn (x + y) + (x + y) = 0 := by
      rw [feedback_add, add_add_add_comm, h, twice]
    funext i
    exact (zmod2_add_eq_zero _ _ (congrFun ht i)).symm
  funext i
  exact (zmod2_add_eq_zero _ _ (congrFun he i)).symm

/-- Distinct prescribed differences in a coordinate affine hyperplane. -/
theorem distinct_coordinate_matching {n : ℕ} (hn : 2 ≤ n)
    (v : Fin (2 ^ n) → F2Vec (n + 1))
    (hi : Function.Injective v)
    (hc : ∀ i, v i 0 = 1) :
    ∃ e : Fin (2 ^ n) × Fin 2 ≃ F2Vec (n + 1),
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  let u : Fin (2 ^ n) → F2Vec n := fun i j => v i j.succ
  have hu : Function.Injective u := by
    intro i j h
    apply hi
    funext k
    refine Fin.cases ?_ (fun t => ?_) k
    · exact (hc i).trans (hc j).symm
    · exact congrFun h t
  let a : Fin (2 ^ n) → F2Vec (n + 1) :=
    fun i => Fin.cons 0 (feedback hn (u i))
  have ha (i) : a i 0 = 0 := by simp [a]
  have hat (i) (j : Fin n) :
      a i j.succ = feedback hn (u i) j := by simp [a]
  let b := fun i => a i + v i
  have hb (i) : b i 0 = 1 := by simp [b, ha, hc]
  have hai : Function.Injective a := by
    intro i j h
    apply hu
    apply feedback_injective hn
    funext k
    rw [← hat i k, ← hat j k, h]
  have hbi : Function.Injective b := by
    intro i j h
    apply hu
    apply feedback_plus_injective hn
    funext k
    have he := congrFun h k.succ
    simp only [b, Pi.add_apply, hat] at he
    exact he
  have hab (i j) : a i ≠ b j := by
    intro h
    have he := congrFun h 0
    rw [ha, hb] at he
    exact zero_ne_one he
  let w : Fin (2 ^ n) × Fin 2 → F2Vec (n + 1) :=
    fun p => if p.2 = 0 then a p.1 else b p.1
  have hw : Function.Injective w := by
    rintro ⟨i, r⟩ ⟨j, t⟩ he
    fin_cases r <;> fin_cases t
    · change a i = a j at he
      exact Prod.ext (hai he) rfl
    · change a i = b j at he
      exact (hab i j he).elim
    · change b i = a j at he
      exact (hab j i he.symm).elim
    · change b i = b j at he
      exact Prod.ext (hbi he) rfl
  have hcard :
      Fintype.card (Fin (2 ^ n) × Fin 2) =
        Fintype.card (F2Vec (n + 1)) := by
    simp [F2Vec, Fintype.card_fun, pow_succ]
  refine ⟨Equiv.ofBijective w
    ((Fintype.bijective_iff_injective_and_card w).mpr ⟨hw, hcard⟩),
    fun i => ?_⟩
  change a i + (a i + v i) = v i
  rw [← add_assoc, twice, zero_add]

/-- Transport of a matching through an additive equivalence. -/
theorem matching_transport {s : ℕ}
    (v : Fin (2 ^ (s - 1)) → F2Vec s)
    (T : F2Vec s ≃+ F2Vec s)
    (h : ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2Vec s,
      ∀ i, e (i, 0) + e (i, 1) = T (v i)) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2Vec s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans T.symm.toEquiv, fun i => ?_⟩
  change T.symm (e (i, 0)) + T.symm (e (i, 1)) = v i
  rw [← map_add, he, T.symm_apply_apply]

end BGSPartial

/-- Distinct prescribed differences carried into an affine hyperplane. -/
theorem balister_gyori_schelp_distinct_hyperplane
    (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → F2Vec s)
    (hn : ∀ i, v i ≠ 0)
    (hz : ∑ i, v i = 0)
    (hi : Function.Injective v)
    (H : ∃ T : F2Vec s ≃+ F2Vec s, ∀ i, T (v i) 0 = 1) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2Vec s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  by_cases hu : s ≤ 4
  · exact balister_gyori_schelp_le_four s hs hu v hn hz
  obtain ⟨T, hT⟩ := H
  apply BGSPartial.matching_transport v T
  cases s with
  | zero => omega
  | succ n =>
    exact BGSPartial.distinct_coordinate_matching (by omega : 2 ≤ n)
      (fun i => T (v i)) (T.injective.comp hi) hT
