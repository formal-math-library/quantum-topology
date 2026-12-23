import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Canon.Lemmas.ComplementaryLemmas.SemistableReduction.NodalCurve
import Canon.Lemmas.FurtherNotions.EllipticCurve.Singular

/-!
# An elliptic curve with bad reduction

## Main results

* `ComplementaryLemmas.SemistableReduction.weierstrassModel`: a Weierstrass curve with coefficients in a
  ring is a model of its generic fibre.
* `ComplementaryLemmas.SemistableReduction.isElliptic_nodalCurve`,
  `ComplementaryLemmas.SemistableReduction.not_smooth_nodalCurve`: for a nonzero element `a` of the maximal
  ideal the curve `y² + x y = x³ + a` is generically an elliptic curve, and it is not smooth.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective
open FurtherNotions.WeierstrassScheme

universe u

noncomputable section

namespace ComplementaryLemmas.SemistableReduction

/-- A Weierstrass curve with coefficients in a ring is a model of its generic fibre. -/
def weierstrassModel {R : Type u} [CommRing R] (W : Projective R) (K : Type u) [Field K]
    [Algebra R K] : IntegralModel R (structureMap (W⁄K)) where
  model := scheme W
  hom := structureMap W
  isProper := inferInstance
  genericFiberIso := (isPullback_baseChangeMap W K).isoPullback.symm
  genericFiberIso_hom_comp := (isPullback_baseChangeMap W K).isoPullback_inv_snd

theorem discriminant_nodalCurve {R : Type*} [CommRing R] (a : R) :
    (nodalCurve a).Δ = -a * (1 + 432 * a) := by
  simp only [nodalCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

variable {R : Type u} [CommRing R] [IsLocalRing R] {a : R}

/-- The generic fibre of the curve `y² + x y = x³ + a` is an elliptic curve. -/
theorem isElliptic_nodalCurve (K : Type*) [Field K] [Algebra R K] [FaithfulSMul R K] (ha0 : a ≠ 0)
    (ha : a ∈ IsLocalRing.maximalIdeal R) : ((nodalCurve a)⁄K).IsElliptic := by
  refine ⟨?_⟩
  rw [nodalCurve_baseChange, discriminant_nodalCurve, isUnit_iff_ne_zero]
  have h := ((isUnit_one_add ha).map (algebraMap R K)).ne_zero
  rw [map_add, map_mul, map_one, map_ofNat] at h
  exact mul_ne_zero (neg_ne_zero.2 ((map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective R K)).2 ha0)) h

/-- The curve `y² + x y = x³ + a` has bad reduction. -/
theorem not_smooth_nodalCurve (ha : a ∈ IsLocalRing.maximalIdeal R) :
    ¬ Smooth (structureMap (nodalCurve a)) := by
  intro _
  let k := IsLocalRing.ResidueField R
  have h0 : algebraMap R k a = 0 := (IsLocalRing.residue_eq_zero_iff a).2 ha
  refine not_smooth_structureMap ((nodalCurve a)⁄k) (x := 0) (y := 0) ?_ ?_
    (MorphismProperty.of_isPullback (P := @Smooth) (isPullback_baseChangeMap (nodalCurve a) k)
      inferInstance) <;> rw [nodalCurve_baseChange, h0]
  · simp [WeierstrassCurve.Affine.equation_iff, nodalCurve]
  · simp [WeierstrassCurve.Affine.nonsingular_iff, nodalCurve]

end ComplementaryLemmas.SemistableReduction
