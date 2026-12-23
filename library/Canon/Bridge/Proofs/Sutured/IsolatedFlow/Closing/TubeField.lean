/-
The field with a source and a sink on the knot which fills its tube.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeHeight
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Basic

/-!
# The model field in the tube

In coordinates of a tube, `θ` along the knot and `u` in the disc, the field is
`(sin θ, cos θ • u)`: it has a source at `θ = 0` and a sink at `θ = π`, is tangent to the knot,
increases `-cos θ` off these, and crosses the tori about the knot outwards exactly where
`-cos θ` is negative.  Both rest points are linear zeros, in the coordinates
`(tan (θ / 2), u / cos (θ / 2) ^ 2)` and the same half a period on.

## Main definitions and results

* `Canon.Sutured.tubeField T`: the field on the image of the tube, zero elsewhere.
* `Canon.Sutured.isLinearZero_of_eq_tubeField`: its two rest points.
-/

noncomputable section

open Set Filter Function Real Bridge
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The field in coordinates of a tube. -/
def meridianField (y : E3) : E3 :=
  WithLp.toLp 2 ![sin (y 0), cos (y 0) * y 1, cos (y 0) * y 2]

/-- The field in coordinates. -/
theorem meridianField_apply (y : E3) : meridianField y 0 = sin (y 0) ∧
    meridianField y 1 = cos (y 0) * y 1 ∧ meridianField y 2 = cos (y 0) * y 2 := by
  simp [meridianField]

/-- The field is smooth. -/
theorem contDiff_meridianField : ContDiff ℝ ∞ meridianField := by
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l <;> simp [meridianField] <;> fun_prop

/-- The field has the period of the tube. -/
theorem meridianField_periodShift (k : ℤ) (y : E3) :
    meridianField (periodShift k y) = meridianField y := by
  ext l
  fin_cases l <;>
    simp [meridianField_apply, periodShift_apply, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1}

/-- A translation by periods does not change the differential of a tube. -/
theorem differential_tubeParam_periodShift_apply (T : Knot.Tube K) (k : ℤ) (y v : E3) :
    differential (𝓡 3) (𝓡 3) (tubeParam T) (periodShift k y) v =
      differential (𝓡 3) (𝓡 3) (tubeParam T) y v := by
  have hs : HasMFDerivAt (𝓡 3) (𝓡 3) (periodShift k) y (ContinuousLinearMap.id ℝ E3) :=
    ((hasFDerivAt_id y).add_const _).hasMFDerivAt
  have h := (((contMDiff_tubeParam T).mdifferentiableAt (by simp)
    (x := periodShift k y)).hasMFDerivAt.comp y hs).mfderiv
  rw [show tubeParam T ∘ periodShift k = tubeParam T from
    funext (tubeParam_periodShift T k)] at h
  exact (DFunLike.congr_fun h v).symm

open Classical in
/-- The model field carried to the image of a tube, and zero outside it. -/
def tubeField (T : Knot.Tube K) (x : M.carrier) : E3 :=
  if h : ∃ y, tubeParam T y = x then
    differential (𝓡 3) (𝓡 3) (tubeParam T) h.choose (meridianField h.choose) else 0

/-- The carried field at a point of the tube. -/
theorem tubeField_apply (T : Knot.Tube K) (y : E3) :
    tubeField T (tubeParam T y) =
      differential (𝓡 3) (𝓡 3) (tubeParam T) y (meridianField y) := by
  have h : ∃ z, tubeParam T z = tubeParam T y := ⟨y, rfl⟩
  rw [tubeField, dif_pos h]
  obtain ⟨k, hk⟩ := (tubeParam_eq_iff T).1 h.choose_spec
  generalize h.choose = z at hk
  subst hk
  rw [meridianField_periodShift, differential_tubeParam_periodShift_apply]

/-- The carried field is smooth on the image of the tube. -/
theorem contMDiffAt_tubeField (T : Knot.Tube K) (y : E3) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, tubeField T x⟩ : TangentBundle (𝓡 3) M.carrier)) (tubeParam T y) := by
  set W : Set E3 := {z | |z 0 - y 0| < π}
  have hW : IsOpen W := isOpen_lt (f := fun z : E3 => |z 0 - y 0|) (by fun_prop) continuous_const
  have hy : y ∈ W := by simp [W, pi_pos]
  have hinj : InjOn (tubeParam T) W := injOn_tubeParam T fun z hz => hz
  have hsec : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun z : E3 => (⟨z, meridianField z⟩ : TangentBundle (𝓡 3) E3) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_meridianField
  have hmap := ((contMDiff_tubeParam T).contMDiff_tangentMap (m := ∞) le_rfl).comp hsec
  have hg := contMDiffAt_invFunOn_of_injOn hW hinj hy (isLocalDiffeomorph_tubeParam T y)
  refine ((hmap _).comp _ hg.1).congr_of_eventuallyEq ?_
  filter_upwards [hg.2] with x ⟨z, hz, hzx⟩
  subst hzx
  simp only [comp_apply, tangentMap, hinj.leftInvOn_invFunOn hz, tubeField_apply]
  rfl

/-- The rate of a function along the carried field, read in coordinates. -/
theorem rateAlong_tubeField {T : Knot.Tube K} {u : M.carrier → ℝ} {F : E3 → ℝ} {y : E3}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (tubeParam T y))
    (h : ∀ᶠ z in 𝓝 y, u (tubeParam T z) = F z) :
    rateAlong (tubeField T) u (tubeParam T y) = fderiv ℝ F y (meridianField y) := by
  rw [rateAlong, tubeField_apply]
  exact differential_apply_image hu h _

namespace IsExteriorSide

variable {T : Knot.Tube K} {r : ℝ} {h s : M.carrier → ℝ} (he : IsExteriorSide T r h s)
include he

/-- The norm in the disc within twice the radius. -/
theorem norm_le_two_mul {y : E3} (hy : radialSq y ≤ (2 * r) ^ 2) :
    ‖(tubeCoords y).2‖ ≤ 2 * r := by
  rw [← norm_sq_tubeCoords] at hy
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith [he.radius_pos]) two_ne_zero).1 hy

/-- The height of the side in coordinates. -/
theorem height_tube {y : E3} (hy : radialSq y ≤ (2 * r) ^ 2) :
    h (tubeParam T y) = radialSq y - r ^ 2 := by
  rw [← norm_sq_tubeCoords]
  exact he.height_eq _ _ (he.norm_le_two_mul hy)

/-- The function on the edge in coordinates. -/
theorem sign_tube {y : E3} (hy : radialSq y ≤ (2 * r) ^ 2) :
    s (tubeParam T y) = -cos (y 0) :=
  he.sign_eq _ _ (he.norm_le_two_mul hy)

/-- The complement of the open side is the closed tube. -/
theorem exists_of_height_nonpos {x : M.carrier} (hx : h x ≤ 0) :
    ∃ y, radialSq y ≤ r ^ 2 ∧ tubeParam T y = x := by
  by_contra! hno
  refine (he.height_pos x fun t w hw e => hno (tubeCoords.symm (t, w)) ?_ ?_).not_ge hx
  · rw [← norm_sq_tubeCoords, ContinuousLinearEquiv.apply_symm_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  · rw [tubeParam, ContinuousLinearEquiv.apply_symm_apply]
    exact e

/-- The coordinates of a point outside the open side are those of the closed tube. -/
theorem exists_coords {x : M.carrier} (hx : h x ≤ 0) :
    ∃ y, tubeParam T y = x ∧ radialSq y < (2 * r) ^ 2 ∧ h x = radialSq y - r ^ 2 ∧
      s x = -cos (y 0) := by
  obtain ⟨y, hy, rfl⟩ := he.exists_of_height_nonpos hx
  have h4 : radialSq y < (2 * r) ^ 2 := by nlinarith [he.radius_pos]
  exact ⟨y, rfl, h4, he.height_tube h4.le, he.sign_tube h4.le⟩

/-- Near a point well within the tube the two functions are those of the model. -/
theorem eventually_tube {y : E3} (hy : radialSq y < (2 * r) ^ 2) :
    ∀ᶠ z in 𝓝 y, h (tubeParam T z) = radialSq z - r ^ 2 ∧ s (tubeParam T z) = -cos (z 0) := by
  have hc : Continuous fun z : E3 => radialSq z := by unfold radialSq; fun_prop
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hy] with z hz
  exact ⟨he.height_tube (le_of_lt hz), he.sign_tube (le_of_lt hz)⟩

/-- The rate of the height along the carried field. -/
theorem rateAlong_tubeField_height {y : E3} (hy : radialSq y < (2 * r) ^ 2) :
    rateAlong (tubeField T) h (tubeParam T y) = 2 * cos (y 0) * radialSq y := by
  rw [rateAlong_tubeField (he.contMDiff_height.mdifferentiableAt (by simp))
    ((he.eventually_tube hy).mono fun z hz => hz.1)]
  have hp : ∀ l : Fin 3, HasFDerivAt (fun y : E3 => y l)
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y := fun l =>
    (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (fun y : E3 => radialSq y - r ^ 2) _ y :=
    (((hp 1).pow 2).add ((hp 2).pow 2)).sub_const (r ^ 2)
  rw [hd.fderiv]
  simp [meridianField_apply, radialSq]
  ring

/-- The rate of the function on the edge along the carried field. -/
theorem rateAlong_tubeField_sign {y : E3} (hy : radialSq y < (2 * r) ^ 2) :
    rateAlong (tubeField T) s (tubeParam T y) = sin (y 0) ^ 2 := by
  rw [rateAlong_tubeField (he.contMDiff_sign.mdifferentiableAt (by simp))
    ((he.eventually_tube hy).mono fun z hz => hz.2)]
  have hp : HasFDerivAt (fun y : E3 => y 0) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (fun y : E3 => -cos (y 0)) _ y := hp.cos.neg
  rw [hd.fderiv]
  simp [meridianField_apply]
  ring

end IsExteriorSide

/-- The coordinates about the point `a` of the axis in which the field is linear. -/
def restChart (a : ℝ) (y : E3) : E3 :=
  WithLp.toLp 2 ![tan ((y 0 - a) / 2), y 1 * (cos ((y 0 - a) / 2) ^ 2)⁻¹,
    y 2 * (cos ((y 0 - a) / 2) ^ 2)⁻¹]

/-- The coordinates one by one. -/
theorem restChart_apply (a : ℝ) (y : E3) : restChart a y 0 = tan ((y 0 - a) / 2) ∧
    restChart a y 1 = y 1 * (cos ((y 0 - a) / 2) ^ 2)⁻¹ ∧
      restChart a y 2 = y 2 * (cos ((y 0 - a) / 2) ^ 2)⁻¹ := by
  simp [restChart]

/-- Within half a period the cosine of the half angle is positive. -/
private theorem cos_half_pos {a : ℝ} {y : E3} (hy : |y 0 - a| < π) :
    0 < cos ((y 0 - a) / 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- The coordinates are smooth within half a period. -/
theorem contDiffAt_restChart {a : ℝ} {y : E3} (hy : |y 0 - a| < π) :
    ContDiffAt ℝ ∞ (restChart a) y := by
  have hc := (cos_half_pos hy).ne'
  have hu : ContDiffAt ℝ ∞ (fun z : E3 => (z 0 - a) / 2) y := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun z : E3 => (cos ((z 0 - a) / 2) ^ 2)⁻¹) y :=
    ((contDiff_cos.contDiffAt.comp y hu).pow 2).inv (pow_ne_zero 2 hc)
  refine (contDiffAt_piLp 2).2 fun l => ?_
  fin_cases l
  · simpa [restChart, Function.comp_def] using ((contDiffAt_tan.2 hc).comp y hu : ContDiffAt ℝ ∞ _ y)
  · simpa [restChart] using (show ContDiffAt ℝ ∞ (fun z : E3 => z 1) y by fun_prop).mul hw
  · simpa [restChart] using (show ContDiffAt ℝ ∞ (fun z : E3 => z 2) y by fun_prop).mul hw

/-- The derivative of the coordinates. -/
theorem fderiv_restChart_apply {a : ℝ} {y : E3} (hy : |y 0 - a| < π) (v : E3) :
    fderiv ℝ (restChart a) y v 0 = (cos ((y 0 - a) / 2) ^ 2)⁻¹ * (v 0 / 2) ∧
    ∀ l : Fin 3, l ≠ 0 → fderiv ℝ (restChart a) y v l = v l * (cos ((y 0 - a) / 2) ^ 2)⁻¹ +
      y l * (2 * sin ((y 0 - a) / 2) / cos ((y 0 - a) / 2) ^ 3 * (v 0 / 2)) := by
  have hc := (cos_half_pos hy).ne'
  have hcoord : ∀ l, fderiv ℝ (restChart a) y v l =
      fderiv ℝ (fun z => restChart a z l) y v := fun l => by
    have h := ((EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt.comp y
      ((contDiffAt_restChart hy).differentiableAt (by simp)).hasFDerivAt).fderiv
    exact (DFunLike.congr_fun h v).symm
  have hp : ∀ l : Fin 3, HasFDerivAt (fun y : E3 => y l)
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y := fun l =>
    (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
  have hu : HasFDerivAt (fun z : E3 => (z 0 - a) / 2)
      ((2⁻¹ : ℝ) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) y :=
    ((hp 0).sub_const a).mul_const (2⁻¹ : ℝ)
  refine ⟨?_, fun l hl => ?_⟩
  · have hd : HasFDerivAt (fun z : E3 => tan ((z 0 - a) / 2)) _ y :=
      HasDerivAt.comp_hasFDerivAt (h₂ := tan) y (hasDerivAt_tan hc) hu
    rw [hcoord, funext fun z => (restChart_apply a z).1, hd.fderiv]
    simp [hc]
    ring
  · have hinv : HasDerivAt (fun t => (cos t ^ 2)⁻¹)
        (2 * sin ((y 0 - a) / 2) / cos ((y 0 - a) / 2) ^ 3) ((y 0 - a) / 2) := by
      refine (((hasDerivAt_cos _).pow 2).fun_inv (pow_ne_zero 2 hc)).congr_deriv ?_
      simp
      field_simp
    have hd : HasFDerivAt (fun z : E3 => z l * (cos ((z 0 - a) / 2) ^ 2)⁻¹) _ y :=
      (hp l).mul (HasDerivAt.comp_hasFDerivAt (h₂ := fun t => (cos t ^ 2)⁻¹) y hinv hu)
    have e : (fun z => restChart a z l) = fun z : E3 => z l * (cos ((z 0 - a) / 2) ^ 2)⁻¹ := by
      funext z
      fin_cases l
      · exact absurd rfl hl
      · exact (restChart_apply a z).2.1
      · exact (restChart_apply a z).2.2
    rw [hcoord, e, hd.fderiv]
    simp
    ring

/-- The coordinates are injective within half a period. -/
theorem injOn_restChart (a : ℝ) : InjOn (restChart a) {y : E3 | |y 0 - a| < π} := by
  intro y hy z hz e
  obtain ⟨y1, y2⟩ := abs_lt.1 (show |y 0 - a| < π from hy)
  obtain ⟨z1, z2⟩ := abs_lt.1 (show |z 0 - a| < π from hz)
  have e0 := congrArg (fun w : E3 => w 0) e
  simp only [restChart_apply] at e0
  have h0 : y 0 = z 0 := by
    have := injOn_tan (show (y 0 - a) / 2 ∈ Ioo (-(π / 2)) (π / 2) from
      ⟨by linarith, by linarith⟩) (show (z 0 - a) / 2 ∈ Ioo (-(π / 2)) (π / 2) from
      ⟨by linarith, by linarith⟩) e0
    linarith
  have hc : (cos ((z 0 - a) / 2) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (cos_half_pos hz).ne')
  have e1 := congrArg (fun w : E3 => w 1) e
  have e2 := congrArg (fun w : E3 => w 2) e
  simp only [restChart_apply, h0] at e1 e2
  ext l
  fin_cases l
  exacts [h0, mul_right_cancel₀ hc e1, mul_right_cancel₀ hc e2]

/-- The derivative of the coordinates is bijective within half a period. -/
theorem bijective_fderiv_restChart {a : ℝ} {y : E3} (hy : |y 0 - a| < π) :
    Bijective (fderiv ℝ (restChart a) y) := by
  have hc := (cos_half_pos hy).ne'
  have hinj : Injective (fderiv ℝ (restChart a) y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h0, hl⟩ := fderiv_restChart_apply hy v
    have e : ∀ l, fderiv ℝ (restChart a) y v l = 0 := fun l => by rw [hv]; rfl
    have hv0 : v 0 = 0 := by
      have := e 0
      rw [h0] at this
      simpa [hc] using this
    have hvl : ∀ l : Fin 3, l ≠ 0 → v l = 0 := fun l hne => by
      have := e l
      rw [hl l hne, hv0] at this
      simpa [hc] using this
    ext l
    fin_cases l
    exacts [hv0, hvl 1 (by decide), hvl 2 (by decide)]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
    (f := (fderiv ℝ (restChart a) y).toLinearMap)).1 hinj⟩

/-- The field in the coordinates about a rest point is linear, with the sign of the cosine
there. -/
theorem fderiv_restChart_meridianField {a σ : ℝ} (hcos : cos a = σ) (hsin : sin a = 0) {y : E3}
    (hy : |y 0 - a| < π) (l : Fin 3) :
    fderiv ℝ (restChart a) y (meridianField y) l = σ * restChart a y l := by
  set u := (y 0 - a) / 2 with hu
  have hc : cos u ≠ 0 := (cos_half_pos hy).ne'
  have e : y 0 = a + 2 * u := by rw [hu]; ring
  have hS : sin (y 0) = σ * (2 * sin u * cos u) := by
    rw [e, sin_add, hsin, hcos, sin_two_mul]; ring
  have hC : cos (y 0) = σ * (2 * cos u ^ 2 - 1) := by
    rw [e, cos_add, hsin, hcos, cos_two_mul]; ring
  obtain ⟨h0, hl⟩ := fderiv_restChart_apply hy (meridianField y)
  obtain ⟨r0, r1, r2⟩ := restChart_apply a y
  obtain ⟨m0, m1, m2⟩ := meridianField_apply y
  have hsq : sin u ^ 2 = 1 - cos u ^ 2 := sin_sq u
  fin_cases l
  · show fderiv ℝ (restChart a) y (meridianField y) 0 = _ * restChart a y 0
    rw [h0, r0, m0, hS, ← hu, tan_eq_sin_div_cos]
    field_simp
  · show fderiv ℝ (restChart a) y (meridianField y) 1 = _ * restChart a y 1
    rw [hl 1 (by decide), r1, m1, m0, hS, hC, ← hu]
    field_simp
    linear_combination (2 * σ * y 1) * hsq
  · show fderiv ℝ (restChart a) y (meridianField y) 2 = _ * restChart a y 2
    rw [hl 2 (by decide), r2, m2, m0, hS, hC, ← hu]
    field_simp
    linear_combination (2 * σ * y 2) * hsq

/-- A field which is the carried field next to the knot has a linear zero at the point `0` of the
knot with no negative rate and one at the point `π` with three. -/
theorem isLinearZero_of_eq_tubeField {T : Knot.Tube K} {Z : M.carrier → E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hZ : ∀ y, radialSq y < ρ → Z (tubeParam T y) = tubeField T (tubeParam T y)) :
    IsLinearZero Z (tubeParam T (axisPoint 0)) 0 ∧
      IsLinearZero Z (tubeParam T (axisPoint π)) 3 := by
  have key : ∀ (a σ : ℝ) (i : ℕ), cos a = σ → sin a = 0 → i ≤ 3 →
      (∀ l : Fin 3, morseSign i l = σ) → IsLinearZero Z (tubeParam T (axisPoint a)) i := by
    intro a σ i hcos hsin hi hσ
    set W : Set E3 := {y | |y 0 - a| < π ∧ radialSq y < ρ}
    have hW : IsOpen W :=
      (isOpen_lt (f := fun y : E3 => |y 0 - a|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun y : E3 => radialSq y) (by unfold radialSq; fun_prop) continuous_const)
    have ha : axisPoint a ∈ W :=
      ⟨by simp [axisPoint_apply, pi_pos], by simp [radialSq, axisPoint_apply, hρ]⟩
    obtain ⟨ψ, hψ, hsrc, hval⟩ := exists_chart_of_isLocalDiffeomorph
      (isLocalDiffeomorph_tubeParam T) hW (injOn_tubeParam T fun y hy => hy.1)
      (fun y hy => (contDiffAt_restChart hy.1).contDiffWithinAt)
      ((injOn_restChart a).mono fun y hy => hy.1) fun y hy => bijective_fderiv_restChart hy.1
    refine ⟨hi, ψ, hψ, hsrc ▸ mem_image_of_mem _ ha, ?_, fun x hx l => ?_⟩
    · rw [(hval _ ha).1]
      ext l
      fin_cases l <;> simp [restChart_apply, axisPoint_apply]
    · rw [hsrc] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hZ y hy.2, tubeField_apply, (hval y hy).2, (hval y hy).1, hσ l]
      exact fderiv_restChart_meridianField hcos hsin hy.1 l
  refine ⟨key 0 1 0 cos_zero sin_zero (by norm_num) fun l => by simp [morseSign],
    key π (-1) 3 cos_pi sin_pi le_rfl fun l => by simp [morseSign, l.isLt]⟩

end Canon.Sutured

end
