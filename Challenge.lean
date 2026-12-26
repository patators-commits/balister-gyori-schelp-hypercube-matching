module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

open scoped BigOperators

/-- Elements of the Boolean hypercube vector space `𝔽₂^s`. -/
abbrev F2Vec (s : ℕ) := Fin s → ZMod 2

/-- **Balister–Győri–Schelp Conjecture (`2 ≤ s ≤ 4`, unconditional):** every zero-sum tuple of
`2^(s - 1)` nonzero vectors in `𝔽₂^s` (with repetitions allowed) partitions `𝔽₂^s` into `2^(s - 1)`
disjoint pairs realizing the prescribed differences. -/
theorem balister_gyori_schelp_le_four (s : ℕ) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (v : Fin (2 ^ (s - 1)) → F2Vec s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2Vec s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  sorry

/-- **Balister–Győri–Schelp Distinct Affine-Hyperplane Theorem (`∀ s ≥ 2`):** for every `s ≥ 2`,
every zero-sum sequence of `2^(s - 1)` pairwise distinct nonzero vectors in `𝔽₂^s` lying in an
affine hyperplane `T(v_i)_0 = 1` partitions `𝔽₂^s` into disjoint pairs with differences `v_i`. -/
theorem balister_gyori_schelp_distinct_hyperplane
    (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → F2Vec s)
    (hn : ∀ i, v i ≠ 0)
    (hz : ∑ i, v i = 0)
    (hi : Function.Injective v)
    (H : ∃ T : F2Vec s ≃+ F2Vec s, ∀ i, T (v i) 0 = 1) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ F2Vec s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  sorry
