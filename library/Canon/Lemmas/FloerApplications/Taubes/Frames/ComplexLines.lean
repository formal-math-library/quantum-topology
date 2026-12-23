/-
The invariant metric of a symplectisation, and complex lines in its tangent spaces.
-/
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord
import Canon.Lemmas.EmbeddedContact.Stable.CurveEquation
import Canon.Lemmas.FloerApplications.Taubes.LineField

/-!
# Complex lines in the tangent spaces of a symplectisation

The tangent spaces of the symplectisation of a contact form have a complex structure and a metric
that it preserves.  So a tangent vector other than zero spans a complex line, and the quotients of
the vectors of this line by it are complex numbers.

## Main definitions

* `FarFloer.Taubes.quotientMap α J x e`: the quotients by the vector `e`, as a linear map.

## Main results

* `FarFloer.Taubes.metricForm_comm`, `metricForm_self_pos`, `metricForm_complexStructure`: the
  metric is symmetric, positive and invariant.
* `FarFloer.Taubes.quotientMap_complexLine`, `IsLineField.complexLine_quotientMap`: the vectors of
  a complex line are the multiples of one of them.
-/

universe u

open Complex EmbeddedContact Manifold3
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The contact plane at a point. -/
theorem isComplexPlane (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M) :
    IsComplexPlane (E := Space) (contactCovector α x) (Manifold.extDeriv (𝓡 3) α x) (J x)
      (reebVector α x) :=
  have hS := isStableStructure_of_isContactForm hα hJ
  ⟨finrank_euclideanSpace_fin, (contactCovector_apply x _).trans (hS.form_field x),
    hS.extDeriv_field x, fun v => (contactCovector_apply x _).trans (hS.form_complex x v),
    fun v hv => hS.complex_complex x v ((contactCovector_apply x v).symm.trans hv),
    fun v hv => hS.area_pos x v ((contactCovector_apply x v).symm.trans hv)⟩

theorem metricForm_apply (x : M) (e w : ℝ × Space) : metricForm α J x e w =
    e.1 * w.1 + (contactCovector α x e.2 * contactCovector α x w.2 +
      (show Space [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv (𝓡 3) α x)
        ![e.2, (show Space →L[ℝ] Space from J x) w.2]) :=
  congrArg (fun r => e.1 * w.1 + (contactCovector α x e.2 * contactCovector α x w.2 + r))
    (congrArg (show Space [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv (𝓡 3) α x)
      (funext fun i => by fin_cases i <;> rfl))

theorem complexLine_apply (x : M) (w : ℝ × Space) (c : ℂ) :
    complexLine α J x w c = c.re • w + c.im • complexStructure α J x w :=
  rfl

variable (α J) in
/-- The quotients by the vector `e`, as a linear map. -/
def quotientMap (x : M) (e : ℝ × Space) : ℝ × Space →L[ℝ] ℂ :=
  ((metricForm α J x e e)⁻¹ • metricForm α J x e).smulRight (1 : ℂ) +
    ((metricForm α J x e e)⁻¹ • metricForm α J x (complexStructure α J x e)).smulRight I

theorem quotientMap_apply (x : M) (e w : ℝ × Space) :
    quotientMap α J x e w = complexQuotient α J x e w := by
  have h : quotientMap α J x e w = ((metricForm α J x e e)⁻¹ * metricForm α J x e w) • (1 : ℂ) +
    ((metricForm α J x e e)⁻¹ * metricForm α J x (complexStructure α J x e) w) • I := rfl
  rw [h, complexQuotient, div_eq_inv_mul, div_eq_inv_mul, real_smul, real_smul, mul_one,
    mk_eq_add_mul_I]

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

/-- The metric is symmetric. -/
theorem metricForm_comm (x : M) (e w : ℝ × Space) :
    metricForm α J x e w = metricForm α J x w e := by
  rw [metricForm_apply, metricForm_apply, mul_comm e.1, mul_comm (contactCovector α x e.2)]
  exact congrArg (fun r => w.1 * e.1 + (contactCovector α x w.2 * contactCovector α x e.2 + r))
    ((isComplexPlane hα hJ x).form_structure_comm
      ((isStableStructure_of_isContactForm hα hJ).complex_field x) _ _)

/-- The metric is positive. -/
theorem metricForm_self_pos (x : M) {e : ℝ × Space} (he : e ≠ 0) : 0 < metricForm α J x e e := by
  have h := isComplexPlane hα hJ x
  have hR := (isStableStructure_of_isContactForm hα hJ).complex_field x
  obtain ⟨a, v⟩ := e
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let L : Space →L[ℝ] Space := J x
  have h1 : 0 ≤ η ![v, L v] := h.form_structure_nonneg hR v
  rw [metricForm_apply]
  change 0 < a * a + (contactCovector α x v * contactCovector α x v + η ![v, L v])
  by_cases hv : v = contactCovector α x v • reebVector α x
  · by_contra h2
    have h3 : a = 0 := by nlinarith
    have h4 : contactCovector α x v = 0 := by nlinarith
    rw [h4, zero_smul] at hv
    exact he (Prod.ext h3 hv)
  · have h2 : 0 < η ![v, L v] := h.form_structure_pos hR hv
    nlinarith [mul_self_nonneg a, mul_self_nonneg (contactCovector α x v)]

/-- The metric is invariant. -/
theorem metricForm_complexStructure (x : M) (e w : ℝ × Space) :
    metricForm α J x (complexStructure α J x e) (complexStructure α J x w) =
      metricForm α J x e w := by
  have h := isComplexPlane hα hJ x
  obtain ⟨a, v⟩ := e
  obtain ⟨b, w⟩ := w
  set A := contactCovector α x
  set R := reebVector α x
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let L : Space →L[ℝ] Space := J x
  have hR : L R = 0 := (isStableStructure_of_isContactForm hα hJ).complex_field x
  have hA (c : ℝ) (v : Space) : A (c • R + L v) = c := by
    rw [map_add, map_smul, h.apply_reeb, smul_eq_mul, mul_one]
    exact (congrArg (c + ·) (h.apply_structure v)).trans (add_zero c)
  have h2 : η ![a • R + L v, L (b • R + L w)] = η ![v, L w] := by
    rw [map_add, map_smul, hR, smul_zero, zero_add, add_comm]
    exact (h.form_add_smul _ _ _).trans (h.form_structure_structure hR _ _)
  refine (metricForm_apply x _ _).trans (Eq.trans ?_ (metricForm_apply x _ _).symm)
  change -A v * -A w + (A (a • R + L v) * A (b • R + L w) + η ![a • R + L v, L (b • R + L w)]) =
    a * b + (A v * A w + η ![v, L w])
  rw [hA, hA, h2]
  ring

theorem metricForm_complexStructure_right (x : M) (e w : ℝ × Space) :
    metricForm α J x e (complexStructure α J x w) =
      -metricForm α J x (complexStructure α J x e) w := by
  rw [← metricForm_complexStructure hα hJ, complexStructure_apply_apply
    (isStableStructure_of_isContactForm hα hJ), map_neg]

theorem metricForm_complexStructure_self (x : M) (e : ℝ × Space) :
    metricForm α J x e (complexStructure α J x e) = 0 := by
  linarith [metricForm_complexStructure_right hα hJ x e e,
    metricForm_comm hα hJ x (complexStructure α J x e) e]

theorem quotientMap_self (x : M) {e : ℝ × Space} (he : e ≠ 0) : quotientMap α J x e e = 1 := by
  rw [quotientMap_apply, complexQuotient, metricForm_comm hα hJ x (complexStructure α J x e),
    metricForm_complexStructure_self hα hJ, zero_div, div_self (metricForm_self_pos hα hJ x he).ne']
  rfl

/-- Quotients are complex linear. -/
theorem quotientMap_complexStructure (x : M) (e w : ℝ × Space) :
    quotientMap α J x e (complexStructure α J x w) = I * quotientMap α J x e w := by
  rw [quotientMap_apply, quotientMap_apply, complexQuotient,
    metricForm_complexStructure_right hα hJ, metricForm_complexStructure hα hJ]
  apply Complex.ext <;> simp [complexQuotient, neg_div]

theorem quotientMap_complexLine (x : M) (e w : ℝ × Space) (c : ℂ) :
    quotientMap α J x e (complexLine α J x w c) = c * quotientMap α J x e w := by
  refine (congrArg (quotientMap α J x e) (complexLine_apply x w c)).trans ?_
  rw [map_add, map_smul, map_smul, quotientMap_complexStructure hα hJ, real_smul, real_smul,
    ← mul_assoc, ← add_mul, re_add_im]

theorem quotientMap_complexLine_left (x : M) (e w : ℝ × Space) (c : ℂ) :
    quotientMap α J x (complexLine α J x e c) w = c⁻¹ * quotientMap α J x e w := by
  have hK := complexStructure_apply_apply (isStableStructure_of_isContactForm hα hJ) x e
  have h1 (w : ℝ × Space) : metricForm α J x (complexLine α J x e c) w =
      c.re * metricForm α J x e w + c.im * metricForm α J x (complexStructure α J x e) w := by
    rw [metricForm_comm hα hJ, complexLine_apply, map_add, map_smul, map_smul,
      metricForm_comm hα hJ x w, metricForm_comm hα hJ x w, smul_eq_mul, smul_eq_mul]
  have h2 (w : ℝ × Space) : metricForm α J x (complexStructure α J x (complexLine α J x e c)) w =
      c.re * metricForm α J x (complexStructure α J x e) w - c.im * metricForm α J x e w := by
    rw [metricForm_comm hα hJ, complexLine_apply, map_add, map_smul, map_smul, hK, map_add,
      map_smul, map_smul, map_neg, metricForm_comm hα hJ x w, metricForm_comm hα hJ x w,
      smul_eq_mul, smul_eq_mul, mul_neg, sub_eq_add_neg]
  have h3 : metricForm α J x (complexLine α J x e c) (complexLine α J x e c) =
      normSq c * metricForm α J x e e := by
    rw [h1, complexLine_apply, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      metricForm_complexStructure_self hα hJ, metricForm_complexStructure hα hJ,
      metricForm_comm hα hJ x (complexStructure α J x e), metricForm_complexStructure_self hα hJ,
      normSq_apply]
    simp only [smul_eq_mul]
    ring
  rw [quotientMap_apply, quotientMap_apply, complexQuotient, complexQuotient, h1, h2, h3]
  apply Complex.ext
  · rw [mul_re, inv_re, inv_im]
    ring
  · rw [mul_im, inv_re, inv_im]
    ring

theorem complexStructure_complexLine (x : M) (w : ℝ × Space) (c : ℂ) :
    complexStructure α J x (complexLine α J x w c) = complexLine α J x w (I * c) := by
  rw [complexLine_apply, complexLine_apply, map_add, map_smul, map_smul,
    complexStructure_apply_apply (isStableStructure_of_isContactForm hα hJ)]
  simp [add_comm]

theorem complexLine_complexLine (x : M) (w : ℝ × Space) (c d : ℂ) :
    complexLine α J x (complexLine α J x w c) d = complexLine α J x w (d * c) := by
  rw [complexLine_apply, complexStructure_complexLine hα hJ, ← map_smul, ← map_smul, ← map_add,
    real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]

namespace IsLineField

variable {v : Parametrisation M} {Q : v.Domain → ℝ × Space →L[ℝ] ℝ × Space}
  (hQ : IsLineField α J v Q) {z : v.Domain} (hz : z ∈ v.interior) {e w : ℝ × Space}
include hQ hz

omit hα hJ in
theorem apply_complexLine (w : ℝ × Space) (c : ℂ) :
    Q z (complexLine α J (v.map z).2 w c) = complexLine α J (v.map z).2 (Q z w) c := by
  rw [complexLine_apply, complexLine_apply, map_add, map_smul, map_smul,
    hQ.apply_complexStructure hz]

/-- The vectors of a complex line are the multiples of one of them. -/
theorem complexLine_quotientMap (he : Q z e = e) (he0 : e ≠ 0) (hw : Q z w = w) :
    complexLine α J (v.map z).2 e (quotientMap α J (v.map z).2 e w) = w := by
  have h1 (c : ℂ) : quotientMap α J (v.map z).2 e (complexLine α J (v.map z).2 e c) = c := by
    rw [quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ he0, mul_one]
  have h2 : (complexLine α J (v.map z).2 e).range = (Q z).range := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact ⟨complexLine α J (v.map z).2 e c, by
        exact (hQ.apply_complexLine hz e c).trans (by rw [he]; rfl)⟩
    · rw [hQ.finrank_range hz]
      exact (LinearMap.finrank_range_of_inj (Function.LeftInverse.injective h1)).trans
        finrank_real_complex
  obtain ⟨c, rfl⟩ : w ∈ (complexLine α J (v.map z).2 e).range := h2 ▸ ⟨w, hw⟩
  exact congrArg (complexLine α J (v.map z).2 e) (h1 c)

end IsLineField

end FarFloer.Taubes
