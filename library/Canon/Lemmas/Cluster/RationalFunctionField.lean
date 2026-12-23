import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral

/-!
# The indeterminates of a field of rational functions

The images of the indeterminates in the field of fractions of a polynomial ring in several
indeterminates over a field form a transcendence basis of it and generate it as a field.
-/

namespace MvPolynomial

variable (σ : Type*) (K : Type*) [Field K]

/-- The indeterminates form a transcendence basis of the field of rational functions. -/
theorem isTranscendenceBasis_algebraMap_X :
    IsTranscendenceBasis K fun i : σ =>
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X i) :=
  haveI : Algebra.IsAlgebraic (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial σ K))
  (IsTranscendenceBasis.mvPolynomial σ K).algebraMap_comp

/-- The indeterminates generate the field of rational functions as a field. -/
theorem adjoin_range_algebraMap_X :
    IntermediateField.adjoin K (Set.range fun i : σ =>
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X i)) = ⊤ := by
  set L := IntermediateField.adjoin K (Set.range fun i : σ =>
    algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X i)) with hL
  have hp : ∀ p : MvPolynomial σ K,
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p ∈ L := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (C a) =
          algebraMap K (FractionRing (MvPolynomial σ K)) a := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial σ K)]; rfl
      rw [this]
      exact L.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact L.mul_mem hp (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) z
  exact L.div_mem (hp p) (hp q)

end MvPolynomial
