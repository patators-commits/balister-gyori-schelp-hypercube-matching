module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

open scoped BigOperators

/-- Elements of the Boolean hypercube vector space `𝔽₂^s`. -/
abbrev F2Vec (s : ℕ) := Fin s → ZMod 2
