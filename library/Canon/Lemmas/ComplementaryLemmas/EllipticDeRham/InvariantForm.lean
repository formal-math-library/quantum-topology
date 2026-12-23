import Canon.Lemmas.ComplementaryLemmas.DeRham.FormsMap
import Canon.Lemmas.ComplementaryLemmas.EllipticDeRham.InvariantField

/-!
# The invariant one-form of an elliptic curve

## Main definitions

* `ComplementaryLemmas.EllipticDeRham.invariantForm`: the invariant one-form on a chart.

## Main results

* `ComplementaryLemmas.EllipticDeRham.formsMap_restrict`: the invariant one-forms on the charts agree on
  the overlap.
* `ComplementaryLemmas.EllipticDeRham.exists_D_mixed_eq`: the differential of `x ^ 2 / y` is a difference
  of one-forms on the charts.
-/

open WeierstrassCurve (Projective)
open FurtherNotions.WeierstrassScheme ComplementaryLemmas.DeRham KaehlerDifferential MvPolynomial
open scoped Matrix

universe u

noncomputable section

namespace ComplementaryLemmas.EllipticDeRham

variable {R : Type u} [CommRing R]

section Derivation

variable {B M : Type*} [CommRing B] [Algebra R B] [AddCommGroup M] [Module B M]
  [Module R M] (d : Derivation R B M) {a₁ a₂ a₃ a₄ a₆ x y u w : B} {ω : M} (hw : y * w = 1)
  (hu : y * u = x)
  (h : y ^ 2 + a₁ * x * y + a₃ * y - (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) = 0)
  (hx : d x = (2 * y + a₁ * x + a₃) • ω) (hy : d y = -(a₁ * y - (3 * x ^ 2 + 2 * a₂ * x + a₄)) • ω)

include hw hu hy

private theorem d_two : d w = (a₁ * w - (3 * u ^ 2 + 2 * a₂ * u * w + a₄ * w ^ 2)) • ω := by
  have hd := congrArg d hw
  rw [d.leibniz, d.map_one_eq_zero, hy] at hd
  have h1 : d w = (w * w * (a₁ * y - (3 * x ^ 2 + 2 * a₂ * x + a₄))) • ω := by
    linear_combination (norm := module) w • hd - hw • d w
  rw [h1]
  congr 1
  subst hu
  linear_combination (a₁ * w - 3 * u ^ 2 * (y * w + 1) - 2 * a₂ * u * w) * hw

include h hx

private theorem d_zero : d u = -(1 + a₁ * u + 2 * a₃ * w -
    (a₂ * u ^ 2 + 2 * a₄ * u * w + 3 * a₆ * w ^ 2)) • ω := by
  have hd := congrArg d hu
  rw [d.leibniz, hy, hx] at hd
  have h1 : d u = (w * (2 * y + a₁ * x + a₃) +
      w * u * (a₁ * y - (3 * x ^ 2 + 2 * a₂ * x + a₄))) • ω := by
    linear_combination (norm := module) w • hd - hw • d u
  rw [h1]
  congr 1
  subst hu
  linear_combination 3 * w ^ 2 * h - ((3 * y * w + 1) * (1 + a₁ * u - a₂ * u ^ 2) + 3 * a₃ * w -
    3 * y * w * y * u ^ 3 - 3 * a₄ * u * w) * hw

private theorem d_mixed : d (x * u) = (x + a₂) • ω + ((a₁ * a₂ - a₃) * u + a₂ * a₃ * w +
    (2 * a₄ - a₂ ^ 2) * u ^ 2 + (3 * a₆ - a₂ * a₄) * u * w - a₂ * a₆ * w ^ 2) • ω := by
  rw [d.leibniz, d_zero d hw hu h hx hy, hx, smul_smul, smul_smul, ← add_smul, ← add_smul]
  congr 1
  subst hu
  linear_combination -a₂ * w ^ 2 * h + (a₂ * ((y * w + 1) *
    (1 + a₁ * u - a₂ * u ^ 2 - y * u ^ 3) + a₃ * w - a₄ * u * w) - 2 * a₃ * u + 2 * a₄ * u ^ 2 +
      3 * a₆ * u * w) * hw

end Derivation

variable (W : Projective R) [W.IsElliptic] (j : Fin 3)

/-- The invariant one-form on a chart of an elliptic curve. -/
def invariantForm : Ω[ChartRing W j⁄R] :=
  (Equiv.ofBijective _ (bijective_liftKaehlerDifferential W j)).symm 1

/-- The invariant one-form has the value one on the invariant vector field. -/
theorem liftKaehlerDifferential_invariantForm :
    (field W j).liftKaehlerDifferential (invariantForm W j) = 1 :=
  (Equiv.ofBijective _ (bijective_liftKaehlerDifferential W j)).apply_symm_apply 1

/-- The differential of a function is its derivative along the invariant vector field times the
invariant one-form. -/
theorem D_eq_smul (a : ChartRing W j) : D R _ a = field W j a • invariantForm W j := by
  apply (bijective_liftKaehlerDifferential W j).1
  rw [Derivation.liftKaehlerDifferential_comp_D, map_smul, liftKaehlerDifferential_invariantForm,
    smul_eq_mul, mul_one]

/-- The one-forms on a chart are the multiples of the invariant one-form. -/
theorem bijective_smul_invariantForm :
    Function.Bijective fun a : ChartRing W j => a • invariantForm W j := by
  refine (bijective_liftKaehlerDifferential W j).of_comp_iff' _ |>.1 ?_
  convert Function.bijective_id using 1
  funext a
  rw [Function.comp_apply, map_smul, liftKaehlerDifferential_invariantForm, smul_eq_mul, mul_one,
    id]

section Overlap

omit [W.IsElliptic] in
private theorem aeval_pderiv {B : Type*} [CommRing B] [Algebra R B] (P : Fin 3 → B) (k : Fin 3) :
    aeval P (pderiv k W.polynomial) =
      ![algebraMap R B W.a₁ * P 1 * P 2 - (3 * P 0 ^ 2 + 2 * algebraMap R B W.a₂ * P 0 * P 2 +
          algebraMap R B W.a₄ * P 2 ^ 2),
        2 * P 1 * P 2 + algebraMap R B W.a₁ * P 0 * P 2 + algebraMap R B W.a₃ * P 2 ^ 2,
        P 1 ^ 2 + algebraMap R B W.a₁ * P 0 * P 1 + 2 * algebraMap R B W.a₃ * P 1 * P 2 -
          (algebraMap R B W.a₂ * P 0 ^ 2 + 2 * algebraMap R B W.a₄ * P 0 * P 2 +
            3 * algebraMap R B W.a₆ * P 2 ^ 2)] k := by
  fin_cases k <;> simp [WeierstrassCurve.Projective.polynomial] <;> ring

omit [W.IsElliptic] in
private theorem restrict_one_gradient (k : Fin 3) :
    restrict W 1 (gradient W 2 k) = aeval (overlapCoord W 2 1) (pderiv k W.polynomial) :=
  comp_aeval_apply (chartCoord W 2) (restrict W 1) _

omit [W.IsElliptic] in
private theorem restrict_zero_gradient (k : Fin 3) :
    restrict W 0 (gradient W 1 k) = aeval (overlapCoord' W 2 1) (pderiv k W.polynomial) := by
  rw [gradient, comp_aeval_apply (chartCoord W 1) (restrict W 0)]
  exact congrArg (fun P => aeval P _) (funext (restrict_zero W))

private theorem D_restrict_one (a : ChartRing W 2) : D R _ (restrict W 1 a) =
    restrict W 1 (field W 2 a) • formsMap (restrict W 1) (invariantForm W 2) := by
  rw [← formsMap_D]
  exact (congrArg _ (D_eq_smul W 2 a)).trans (formsMap_smul (restrict W 1) _ _)

private theorem D_restrict_zero (a : ChartRing W 1) : D R _ (restrict W 0 a) =
    restrict W 0 (field W 1 a) • formsMap (restrict W 0) (invariantForm W 1) := by
  rw [← formsMap_D]
  exact (congrArg _ (D_eq_smul W 1 a)).trans (formsMap_smul (restrict W 0) _ _)

private theorem D_coord_zero : D R _ (overlapCoord W 2 1 0) =
    (2 * overlapCoord W 2 1 1 + algebraMap R _ W.a₁ * overlapCoord W 2 1 0 + algebraMap R _ W.a₃) •
      formsMap (restrict W 1) (invariantForm W 2) := by
  have h : field W 2 (chartCoord W 2 0) = gradient W 2 1 := by
    rw [field_chartCoord]
    simp [cross_apply]
  refine (D_restrict_one W _).trans ?_
  rw [h, restrict_one_gradient, aeval_pderiv]
  simp [overlapCoord_self]

private theorem D_coord_one : D R _ (overlapCoord W 2 1 1) =
    -(algebraMap R _ W.a₁ * overlapCoord W 2 1 1 - (3 * overlapCoord W 2 1 0 ^ 2 +
      2 * algebraMap R _ W.a₂ * overlapCoord W 2 1 0 + algebraMap R _ W.a₄)) •
        formsMap (restrict W 1) (invariantForm W 2) := by
  have h : field W 2 (chartCoord W 2 1) = -gradient W 2 0 := by
    rw [field_chartCoord]
    simp [cross_apply]
  refine (D_restrict_one W _).trans ?_
  rw [h, map_neg, restrict_one_gradient, aeval_pderiv]
  simp [overlapCoord_self]

omit [W.IsElliptic] in
private theorem mul_coord' : overlapCoord W 2 1 1 * overlapCoord' W 2 1 2 = 1 := by
  rw [overlapCoord'_mul, overlapCoord_self]

omit [W.IsElliptic] in
private theorem coord'_one : overlapCoord' W 2 1 1 = 1 :=
  (isUnit_overlapCoord W 2 1).mul_left_cancel (by rw [overlapCoord'_mul, mul_one])

omit [W.IsElliptic] in
private theorem equation : overlapCoord W 2 1 1 ^ 2 + algebraMap R _ W.a₁ * overlapCoord W 2 1 0 *
    overlapCoord W 2 1 1 + algebraMap R _ W.a₃ * overlapCoord W 2 1 1 - (overlapCoord W 2 1 0 ^ 3 +
      algebraMap R _ W.a₂ * overlapCoord W 2 1 0 ^ 2 + algebraMap R _ W.a₄ * overlapCoord W 2 1 0 +
        algebraMap R _ W.a₆) = 0 := by
  have h := (equation_algebra_iff W _).1 (equation_overlapCoord W 2 1)
  rw [overlapCoord_self] at h
  linear_combination h

/-- **The invariant one-forms on the charts agree on the overlap.** -/
theorem formsMap_restrict : formsMap (restrict W 0) (invariantForm W 1) =
    formsMap (restrict W 1) (invariantForm W 2) := by
  have hw : field W 1 (chartCoord W 1 2) = gradient W 1 0 := by
    rw [field_chartCoord]
    simp [cross_apply]
  have hu : field W 1 (chartCoord W 1 0) = -gradient W 1 2 := by
    rw [field_chartCoord]
    simp [cross_apply]
  -- the differentials of `1 / y` and of `x / y` in terms of both forms
  have h0 : restrict W 0 (gradient W 1 0) • formsMap (restrict W 0) (invariantForm W 1) =
      restrict W 0 (gradient W 1 0) • formsMap (restrict W 1) (invariantForm W 2) := by
    rw [← hw, ← D_restrict_zero, hw, restrict_zero_gradient, aeval_pderiv]
    refine (congrArg _ (restrict_zero W 2)).trans ?_
    rw [d_two (D R _) (mul_coord' W) (overlapCoord'_mul W 2 1 0) (D_coord_one W)]
    simp [coord'_one]
  have h2 : restrict W 0 (gradient W 1 2) • formsMap (restrict W 0) (invariantForm W 1) =
      restrict W 0 (gradient W 1 2) • formsMap (restrict W 1) (invariantForm W 2) := by
    rw [← neg_inj, ← neg_smul, ← map_neg, ← hu, ← D_restrict_zero, restrict_zero_gradient,
      aeval_pderiv]
    refine (congrArg _ (restrict_zero W 0)).trans ?_
    rw [d_zero (D R _) (mul_coord' W) (overlapCoord'_mul W 2 1 0) (equation W) (D_coord_zero W)
      (D_coord_one W), ← neg_smul]
    congr 2
    simp [coord'_one]
  obtain ⟨α, hα, h⟩ := exists_combination W 1
  have h := congrArg (restrict W 0) h
  rw [Fin.sum_univ_three, hα, zero_mul, add_zero] at h
  simp only [map_add, map_mul, map_one] at h
  rw [← one_smul (OverlapRing W 2 1) (formsMap (restrict W 0) _),
    ← one_smul (OverlapRing W 2 1) (formsMap (restrict W 1) _), ← h, add_smul, add_smul, mul_smul,
    mul_smul, mul_smul, mul_smul, h0, h2]

/-- **The differential of `x ^ 2 / y`** is a difference of one-forms on the charts. -/
theorem exists_D_mixed_eq : ∃ (w₀ : Ω[ChartRing W 1⁄R]) (w₁ : Ω[ChartRing W 2⁄R]),
    D R _ (mixed W) = formsMap (restrict W 1) w₁ - formsMap (restrict W 0) w₀ := by
  let a (r : R) : ChartRing W 1 := algebraMap R _ r
  let u := chartCoord W 1 0
  let w := chartCoord W 1 2
  refine ⟨-(((a W.a₁ * a W.a₂ - a W.a₃) * u + a W.a₂ * a W.a₃ * w +
    (2 * a W.a₄ - a W.a₂ ^ 2) * u ^ 2 + (3 * a W.a₆ - a W.a₂ * a W.a₄) * u * w -
      a W.a₂ * a W.a₆ * w ^ 2) • invariantForm W 1),
    (chartCoord W 2 0 + algebraMap R _ W.a₂) • invariantForm W 2, ?_⟩
  refine (d_mixed (D R _) (mul_coord' W) (overlapCoord'_mul W 2 1 0) (equation W)
    (D_coord_zero W) (D_coord_one W)).trans ?_
  rw [map_neg, sub_neg_eq_add]
  refine congrArg₂ _ (.trans ?_ (formsMap_smul (restrict W 1) _ _).symm)
    (.trans ?_ (formsMap_smul (restrict W 0) _ _).symm)
  · exact congrArg (· • _) ((map_add (restrict W 1) _ _).trans
      (congrArg₂ _ (restrict_one W 0) ((restrict W 1).commutes W.a₂))).symm
  · refine congrArg₂ _ ?_ (formsMap_restrict W).symm
    have hu : restrict W 0 u = overlapCoord' W 2 1 0 := restrict_zero W 0
    have hw : restrict W 0 w = overlapCoord' W 2 1 2 := restrict_zero W 2
    have ha (r) : restrict W 0 (a r) = algebraMap R _ r := AlgHom.commutes _ r
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ha]
    rw [hu, hw]

end Overlap

end ComplementaryLemmas.EllipticDeRham
