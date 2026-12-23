/-
The dimensions of the quotients of the Vassiliev invariants of knots by those of smaller order.
-/
import Canon.Lemmas.ChordDiagram.CrossWeight
import Canon.Lemmas.FiniteTypeBound.RegularSpanning
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dimension of `V_n / V_{n-1}`

The unframed weight systems of order `n` are the dual space of the part of degree `n` of the
space of unframed chord diagrams (`ChordDiagram.dualEquivUnframedWeightSystem`), so, by the
fundamental theorem on Vassiliev invariants, the rational Vassiliev invariants of knots of order
at most `n` modulo those of order at most `n - 1` have the dimension of that part, which is at
most the number of regular linearised chord diagrams with `n` chords
(`Vassiliev.finrank_quotient_eq_finrank_reducedDegree`,
`Vassiliev.finrank_quotient_le_regularCount`).
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The values of a linear functional at the classes of the diagrams with `n` chords. -/
def functionalValues :
    (ReducedSpace.degree R 1 n →ₗ[R] R) →ₗ[R] unframedWeightSystem R n where
  toFun φ := ⟨fun D => φ ⟨Submodule.Quotient.mk (single D.1 1),
    Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩, apply_class_mem_unframedWeightSystem R n φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every unframed weight system gives exactly one functional on the part of degree `n`. -/
theorem functionalValues_bijective : Function.Bijective (functionalValues R n) := by
  refine ⟨fun φ ψ h => ReducedSpace.degree_hom_ext R n fun D => ?_, fun w => ?_⟩
  · exact congrFun (congrArg Subtype.val h) D
  · refine ⟨((fourTerm R 1 ⊔ oneTerm R 1).liftQ
      (Finsupp.linearCombination R (extendByZero R n w.1))
      (fourTerm_sup_oneTerm_le_ker R n w)).comp (ReducedSpace.degree R 1 n).subtype,
      Subtype.ext (funext fun D => ?_)⟩
    show Finsupp.linearCombination R (extendByZero R n w.1) (single D.1 1) = w.1 D
    rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos D.2]

/-- The unframed weight systems of order `n` are the linear functionals on the part of degree `n`
of the space of unframed chord diagrams. -/
def dualEquivUnframedWeightSystem :
    (ReducedSpace.degree R 1 n →ₗ[R] R) ≃ₗ[R] unframedWeightSystem R n :=
  LinearEquiv.ofBijective (functionalValues R n) (functionalValues_bijective R n)

/-- Over a field the unframed weight systems of order `n` form a space of finite dimension, that
of the part of degree `n` of the space of unframed chord diagrams. -/
theorem finrank_unframedWeightSystem (K : Type*) [Field K] (n : ℕ) :
    Module.Finite K (unframedWeightSystem K n) ∧
      Module.finrank K (unframedWeightSystem K n) =
        Module.finrank K (ReducedSpace.degree K 1 n) := by
  have := (finrank_reducedDegree_le_regularCount K n).1
  refine ⟨Module.Finite.equiv (dualEquivUnframedWeightSystem K n), ?_⟩
  rw [← (dualEquivUnframedWeightSystem K n).finrank_eq]
  exact Subspace.dual_finrank_eq

end ChordDiagram

namespace Vassiliev

/-- For every `n ≥ 1` the rational invariants of knots of order at most `n` modulo those of
order at most `n - 1` form a space of finite dimension, the dimension of the part of degree `n`
of the space of unframed chord diagrams. -/
theorem finrank_quotient_eq_finrank_reducedDegree (n : ℕ) (hn : 1 ≤ n) :
    Module.Finite ℚ (↥(invariantsOfOrderLE ℚ 1 n) ⧸
        (invariantsOfOrderLE ℚ 1 (n - 1)).submoduleOf (invariantsOfOrderLE ℚ 1 n)) ∧
      Module.finrank ℚ (↥(invariantsOfOrderLE ℚ 1 n) ⧸
          (invariantsOfOrderLE ℚ 1 (n - 1)).submoduleOf (invariantsOfOrderLE ℚ 1 n)) =
        Module.finrank ℚ (ChordDiagram.ReducedSpace.degree ℚ 1 n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨e, -⟩ := (exists_linearEquiv_isSymbol (R := ℚ)).2 m
  have := (ChordDiagram.finrank_unframedWeightSystem ℚ (m + 1)).1
  exact ⟨Module.Finite.equiv e.symm,
    e.finrank_eq.trans (ChordDiagram.finrank_unframedWeightSystem ℚ (m + 1)).2⟩

/-- For every `n ≥ 1` the dimension of the quotient is at most the number of regular linearised
chord diagrams with `n` chords. -/
theorem finrank_quotient_le_regularCount (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℚ (↥(invariantsOfOrderLE ℚ 1 n) ⧸
        (invariantsOfOrderLE ℚ 1 (n - 1)).submoduleOf (invariantsOfOrderLE ℚ 1 n)) ≤
      LinearChordDiagram.regularCount n :=
  (finrank_quotient_eq_finrank_reducedDegree n hn).2.trans_le
    (ChordDiagram.finrank_reducedDegree_le_regularCount ℚ n).2

end Vassiliev

end
