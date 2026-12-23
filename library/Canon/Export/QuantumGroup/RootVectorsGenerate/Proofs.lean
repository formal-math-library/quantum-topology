/-
Proof that the root vectors of a longest word generate the positive half.
-/
import Canon.Export.QuantumGroup.RootVectorsGenerate.Statements
import Canon.Lemmas.Export.QuantumGroup.LongestWordGeneration

/-!
# Proof that root vectors generate the positive half
-/

namespace Export

open QuantumGroup

/-- The root vectors of a longest word generate the positive half.

Route: `Export.adjoin_range_posRootVector`, from the PBW theorem
`Uq.linearIndependent_pbwMonomial` of the library (the ordered monomials in the root vectors span
the positive half). -/
theorem adjoin_posRootVector_eq_posPart_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) {k : Type*} [Field k] (q : kˣ)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (hw : C.IsLongestWord w) :
    Algebra.adjoin k (Set.range (Uq.posRootVector k q C w)) =
      Uq.posPart k q (RootDatum.rootLattice C) :=
  adjoin_range_posRootVector hC hq hw

end Export
