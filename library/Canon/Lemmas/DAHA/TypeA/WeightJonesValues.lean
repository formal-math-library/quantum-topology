/-
DAHA-Jones polynomials of type A_n in rank zero.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Canon.Lemmas.DAHA.TypeA.Stable.Representation
import Canon.Lemmas.DAHA.TypeA.WeightWord

/-!
# DAHA-Jones polynomials in rank zero

In rank `0` the weight lattice is zero and the algebra consists of the scalars. So every word acts
trivially and the DAHA-Jones polynomials are `1`, whatever the knot and the colour:
`Supplements.eq_one_of_isWeightJonesPolynomial_zero`.
-/

noncomputable section

open DAHA.TypeA

namespace Supplements

variable {K : Type*} [Field K] {n : ℕ} {u v : Kˣ} {r s : ℤ} {b : YoungDiagram} {F : K}

/-- In rank `0` the algebra on the weight lattice has one map to every algebra. -/
theorem weightAlgebra_zero_hom_ext {B : Type*} [Ring B] [_root_.Algebra K B]
    (f g : WeightAlgebra 0 u v →ₐ[K] B) : f = g := by
  obtain ⟨hx, hp⟩ := toWeight_one 0 u v
  have key : ∀ (h : WeightAlgebra 0 u v →ₐ[K] B)
      {w : (ScaledAlgebra 0 (u ^ (2 * (0 + 1))) (u ^ 2) v)ˣ},
      toWeight 0 u v w = 1 → h (toWeight 0 u v w) = 1 := fun h w hw => by rw [hw, map_one]
  have hx' : toWeight 0 u v (xUnit : (ScaledAlgebra 0 (u ^ (2 * (0 + 1))) (u ^ 2) v)ˣ) = 1 := by
    simpa [Words.liftProd, Words.lift, Words.down, Words.up] using congrArg Units.val hx
  have hp' : toWeight 0 u v (piUnit : (ScaledAlgebra 0 (u ^ (2 * (0 + 1))) (u ^ 2) v)ˣ) = 1 := by
    simpa using congrArg Units.val hp
  refine RingQuot.ringQuot_ext' K _ _ (hom_ext ?_ ?_ fun i hi => absurd hi i.not_lt_zero)
  · exact (key f hx').trans (key g hx').symm
  · exact (key f hp').trans (key g hp').symm

/-- **In rank `0` every DAHA-Jones polynomial is `1`.** -/
theorem eq_one_of_isWeightJonesPolynomial_zero (h : IsWeightJonesPolynomial 0 u v r s b F) :
    F = 1 := by
  obtain ⟨P, g, -, hP, -, rfl⟩ := h
  have hg : ((weightTauWord 0 u v g : WeightAlgebra 0 u v ≃ₐ[K] WeightAlgebra 0 u v) :
      WeightAlgebra 0 u v →ₐ[K] WeightAlgebra 0 u v) = AlgHom.id K _ :=
    weightAlgebra_zero_hom_ext _ _
  have h1 : weightTauWord 0 u v g (toWeight 0 u v (scaledOfLaurent P)) =
      toWeight 0 u v (scaledOfLaurent P) := AlgHom.congr_fun hg _
  rw [h1, weightEvaluation_toWeight, ← one_mul (scaledOfLaurent P), evaluation_mul_ofLaurent,
    map_one, Module.End.one_apply, div_self hP]

end Supplements

end
