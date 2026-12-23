/-
The standard tube as a part of the model.
-/
import Canon.Lemmas.BareCurves.PhaseSpinTest
import Canon.Lemmas.BareCurves.Tube.Forms
import Canon.Lemmas.BareCurves.Tube.ModelArea
import Canon.Lemmas.BareCurves.Tube.ModelBrane
import Canon.Lemmas.BareCurves.Value.OpenPart
import Canon.Lemmas.Manifold.FrameFamily

/-!
# The standard tube in the model

The standard tube is an open part of the model at all times.  Its solid tori are squeezed in
themselves, so loops of frames go to homotopic loops, and one test of loops of frames serves for all
times.

## Main results

* `BareCurves.modelSlope_eq`: in the tube the slopes are constant.
* `BareCurves.exists_isOpenPart_model`: the tube is an open part of the model.
-/

open Manifold OpenPartialHomeomorph Set SkeinCount TopologicalSpace
open Homfly hiding thickening
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The coordinates -/

/-- The coordinates of the tube in the model. -/
private def flatten (ρ : ℝ) : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
  .pi fun j => if j = 0 then .proj 0 else
    (Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight (ρ * Complex.I)).comp (.proj j)

private theorem flatten_apply (ρ : ℝ) (v : Fin 3 → ℂ) :
    flatten ρ v = ![v 0, ⟨(v 1).re, ρ * (v 1).im⟩, ⟨(v 2).re, ρ * (v 2).im⟩] := by
  ext j
  fin_cases j
  · rfl
  · refine Complex.ext ?_ ?_ <;> simp [flatten, mul_comm]
  · refine Complex.ext ?_ ?_ <;> simp [flatten, mul_comm]

private theorem modelTube_apply (ρ : ℝ) (z : tube) : (modelTube ρ z).1 = flatten ρ z.1 := by
  rw [flatten_apply]
  ext j
  fin_cases j
  · rfl
  · refine Complex.ext ?_ ?_ <;> simp [modelTube]
  · refine Complex.ext ?_ ?_ <;> simp [modelTube]

private theorem flatten_injective {ρ : ℝ} (hρ : ρ ≠ 0) : Function.Injective (flatten ρ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [flatten_apply] at hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [Complex.ext_iff, hρ] at h0 h1 h2
  ext j
  fin_cases j
  exacts [Complex.ext h0.1 h0.2, Complex.ext h1.1 h1.2, Complex.ext h2.1 h2.2]

private theorem modelTube_eq (ρ : ℝ) : (fun z => (modelTube ρ z).1) = flatten ρ ∘ Subtype.val :=
  funext (modelTube_apply ρ)

private theorem hasMFDerivAt_modelTube (ρ : ℝ) (z : tube) :
    HasMFDerivAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) (modelTube ρ) z (flatten ρ) := by
  refine hasMFDerivAt_opens_iff.2 ?_
  rw [modelTube_eq]
  exact hasMFDerivAt_restrict_opens (flatten ρ).hasMFDerivAt

private theorem isLocalDiffeomorph_modelTube {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ (modelTube ρ) := fun z => by
  have h : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ (modelTube ρ) := by
    refine contMDiff_opens_iff.2 ?_
    rw [modelTube_eq]
    exact (flatten ρ).contMDiff.comp contMDiff_subtype_val
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun _ => h _) ?_
  rw [(hasMFDerivAt_modelTube ρ z).mfderiv]
  exact ⟨flatten_injective hρ, LinearMap.surjective_of_injective (f := (flatten ρ).toLinearMap)
    (flatten_injective hρ)⟩

private theorem form_modelTube {c c' ρ : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace}
    {σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} (hσ : IsProductForm c c' σ)
    (hσ' : IsProductForm c (ρ * c') σ') (z : tube) (v w : Fin 3 → ℂ) :
    σ'.toFun z ![v, w] = σ.toFun (modelTube ρ z) ![flatten ρ v, flatten ρ w] := by
  rw [hσ.2.2, hσ'.2.2, modelTube_apply]
  simp only [flatten_apply]
  simp [Complex.mul_im]
  ring

/-- The slopes do not change in the standard tube. -/
theorem modelSlope_eq (t : ℝ) {v : ℝ} (hv : v ∈ Icc (1 / 2) 4) :
    modelSlope t v = modelSlope t 2 := by
  have h (v : ℝ) (hv : v ∈ Icc (1 / 2 : ℝ) 4) : Real.smoothTransition (4 * v - 1) = 1 ∧
      Real.smoothTransition (2 - v / 4) = 1 :=
    ⟨Real.smoothTransition.one_of_one_le (by linarith [hv.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hv.2])⟩
  rw [modelSlope, modelSlope, (h v hv).1, (h v hv).2, (h 2 (by norm_num)).1, (h 2 (by norm_num)).2]

private theorem structure_modelTube (t : ℝ) (z : tube) (v : Fin 3 → ℂ) :
    flatten (modelSlope t 2) (productStructure 1 1 z v) =
      modelStructure t (modelTube (modelSlope t 2) z) (flatten (modelSlope t 2) v) := by
  have h : modelSlope t ‖(modelTube (modelSlope t 2) z).1 0‖ = modelSlope t 2 :=
    modelSlope_eq t (Ioo_subset_Icc_self z.2.1)
  have h0 := (modelSlope_pos t 2).ne'
  refine (flatten_apply _ _).trans ?_
  refine Eq.trans ?_ (productStructure_apply _ _ _ _).symm
  rw [h, productStructure_apply]
  ext j
  fin_cases j
  · simp [modelTube, flatten_apply]
  · refine Complex.ext ?_ ?_ <;> simp [stretch_apply, flatten_apply, h0]
  · refine Complex.ext ?_ ?_ <;> simp [stretch_apply, flatten_apply, h0]

/-! ### The solid tori -/

/-- The map to the open interval is increasing. -/
private theorem exists_hasDerivAt_univUnitBall (x : ℝ) :
    ∃ d > 0, HasDerivAt (univUnitBall : ℝ → ℝ) d x := by
  have h0 : 0 < 1 + x ^ 2 := by positivity
  have h := Real.sqrt_pos.2 h0
  have h1 := (hasDerivAt_id' x).div (((hasDerivAt_pow 2 x).const_add 1).sqrt h0.ne') h.ne'
  refine ⟨_, div_pos ?_ (by positivity),
    h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (div_sqrt_eq y).symm)⟩
  have h2 := Real.sq_sqrt h0.le
  refine (one_div_pos.2 h).trans_eq ?_
  field_simp
  rw [h2]
  push_cast
  ring

private theorem univUnitBall_mem (x : ℝ) : univUnitBall x ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.1 (mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ x)))

/-- A solid torus, squeezed in itself. -/
private def bend (a l : ℝ) (p : R3) : R3 :=
  let r := (3 + univUnitBall (l * (a * ‖shadow p‖ - 3))) / (a * ‖shadow p‖)
  !₂[r * p 0, r * p 1, l * univUnitBall (p 2)]

private theorem norm_shadow (p : R3) : ‖shadow p‖ = √(p 0 ^ 2 + p 1 ^ 2) :=
  Complex.norm_eq_sqrt_sq_add_sq _

/-- The derivatives of the squeezing have positive quadratic forms. -/
private theorem bend_spec {a l : ℝ} (ha : 0 < a) (hl : 0 < l) {p : R3} (hp : shadow p ≠ 0) :
    ContDiffAt ℝ ∞ (bend a l) p ∧ ∀ v ≠ 0, 0 < ⟪fderiv ℝ (bend a l) p v, v⟫ := by
  have h1 : ContDiffAt ℝ ∞ (bend a l) p := by
    have hs : ContDiff ℝ ∞ shadow := Complex.equivRealProdCLM.symm.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun p : R3 => (p 0, p 1))
    have hn := hs.contDiffAt.norm ℝ hp
    have hu {f : R3 → ℝ} (hf : ContDiffAt ℝ ∞ f p) :
        ContDiffAt ℝ ∞ (fun p => univUnitBall (f p)) p :=
      contDiff_univUnitBall.contDiffAt.comp p hf
    have hr := (contDiffAt_const (c := (3 : ℝ)).add (hu (contDiffAt_const (c := l).mul
      ((contDiffAt_const (c := a).mul hn).sub (contDiffAt_const (c := (3 : ℝ))))))).div
        (contDiffAt_const (c := a).mul hn) (mul_ne_zero ha.ne' (norm_ne_zero_iff.2 hp))
    refine contDiffAt_euclidean.2 fun j => ?_
    fin_cases j
    · exact hr.mul (by fun_prop)
    · exact hr.mul (by fun_prop)
    · exact contDiffAt_const.mul (hu (by fun_prop))
  refine ⟨h1, fun v hv => ?_⟩
  have h0 : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    have h := norm_pos_iff.2 hp
    rw [norm_shadow] at h
    exact Real.sqrt_pos.1 h
  set R := √(p 0 ^ 2 + p 1 ^ 2) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 h0
  obtain ⟨d, hd, h2⟩ := exists_hasDerivAt_univUnitBall (l * (a * R - 3))
  obtain ⟨d', hd', h3⟩ := exists_hasDerivAt_univUnitBall (p 2)
  -- the function along the line through `p`
  let q (t : ℝ) : ℝ := √((p 0 + t * v 0) ^ 2 + (p 1 + t * v 1) ^ 2)
  have hq : q 0 = R := by simp [q, hR]
  have h4 (j : Fin 3) : HasDerivAt (fun t : ℝ => p j + t * v j) (v j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (p j)
  have h5 : HasDerivAt q ((p 0 * v 0 + p 1 * v 1) / R) 0 := by
    refine ((((h4 0).pow 2).add ((h4 1).pow 2)).sqrt (by simpa using h0.ne')).congr_deriv ?_
    simp
    rw [← hR]
    field_simp
  have h6 := ((h5.const_mul a).sub_const 3).const_mul l
  have h7 := ((h2.comp_of_eq 0 h6 (by rw [hq])).const_add 3).div (h5.const_mul a)
    (by rw [hq]; positivity)
  have h8 := (h7.mul (((h4 0).mul_const (v 0)).add ((h4 1).mul_const (v 1)))).add
    (((h3.comp_of_eq 0 (h4 2) (by simp)).const_mul l).mul_const (v 2))
  have h9 := ((h1.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v).inner ℝ
    (hasDerivAt_const 0 v)
  have h10 := h9.unique (h8.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  · have h11 : R ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt h0.le
    have h12 : 0 < 3 + univUnitBall (l * (a * R - 3)) := by
      linarith [(univUnitBall_mem (l * (a * R - 3))).1]
    have h13 : ⟪fderiv ℝ (bend a l) p v, v⟫ = d * l * ((p 0 * v 0 + p 1 * v 1) / R) ^ 2 +
        (3 + univUnitBall (l * (a * R - 3))) / (a * R ^ 3) * (p 0 * v 1 - p 1 * v 0) ^ 2 +
          l * d' * v 2 ^ 2 := by
      have h14 : (p 0 * v 1 - p 1 * v 0) ^ 2 =
          R ^ 2 * (v 0 ^ 2 + v 1 ^ 2) - (p 0 * v 0 + p 1 * v 1) ^ 2 := by
        rw [h11]
        ring
      simp [hq] at h10
      rw [h10, h14]
      field_simp
      ring
    have h14 : 0 ≤ d * l * ((p 0 * v 0 + p 1 * v 1) / R) ^ 2 := by positivity
    have h15 : 0 ≤ (3 + univUnitBall (l * (a * R - 3))) / (a * R ^ 3) *
      (p 0 * v 1 - p 1 * v 0) ^ 2 := by positivity
    have h16 : 0 ≤ l * d' * v 2 ^ 2 := by positivity
    rw [h13]
    refine lt_of_le_of_ne (by positivity) fun h => hv ?_
    have h17 : d * l * ((p 0 * v 0 + p 1 * v 1) / R) ^ 2 = 0 := by linarith
    have h18 : (3 + univUnitBall (l * (a * R - 3))) / (a * R ^ 3) *
      (p 0 * v 1 - p 1 * v 0) ^ 2 = 0 := by linarith
    have h19 : l * d' * v 2 ^ 2 = 0 := by linarith
    simp [hd.ne', hl.ne', hR0.ne', h12.ne', ha.ne', hd'.ne'] at h17 h18 h19
    have h20 : R ^ 2 * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      rw [h11]
      linear_combination (p 0 * v 0 + p 1 * v 1) * h17 + (p 0 * v 1 - p 1 * v 0) * h18
    simp [hR0.ne', add_eq_zero_iff_of_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))] at h20
    ext j
    fin_cases j
    exacts [h20.1, h20.2, h19]
  · simp [bend, PiLp.inner_apply, Fin.sum_univ_succ, norm_shadow, q]
    ring

/-- The two solid tori, squeezed in themselves. -/
private def squeezeTube (ρ : ℝ) (p : R3) : R3 :=
  if ‖shadow p‖ < 3 / 4 then bend 8 1 p else bend 2 ρ p

private theorem squeezeTube_spec {ρ : ℝ} (hρ : 0 < ρ) (m : thickening tubeRegion) :
    ∃ a l, 0 < a ∧ 0 < l ∧ squeezeTube ρ =ᶠ[𝓝 m.1] bend a l ∧ a * ‖shadow m.1‖ ∈ Ioo 2 4 ∧
      ∀ p, a * ‖shadow p‖ ∈ Ioo 2 4 → p ∈ thickening tubeRegion := by
  have hc : Continuous fun p : R3 => ‖shadow p‖ := by
    simp only [norm_shadow]
    fun_prop
  have h (p : R3) (hp : shadow p ∈ tubeRegion) : p ∈ thickening tubeRegion :=
    isOpen_tubeRegion.interior_eq.symm.subset hp
  rcases (interior_subset m.2 : shadow m.1 ∈ tubeRegion) with h1 | h1
  · refine ⟨8, 1, by norm_num, one_pos, ?_, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      fun p hp => h p (.inl ⟨by linarith [hp.1], by linarith [hp.2]⟩)⟩
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
      (h1.2.trans (by norm_num) : ‖shadow m.1‖ < 3 / 4)] with p hp
    exact if_pos hp
  · refine ⟨2, ρ, two_pos, hρ, ?_, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      fun p hp => h p (.inr ⟨by linarith [hp.1], by linarith [hp.2]⟩)⟩
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
      ((by norm_num : (3 / 4 : ℝ) < 1).trans h1.1)] with p hp
    exact if_neg (not_lt.2 (le_of_lt hp))

private theorem segment_squeezeTube {ρ : ℝ} (hρ : 0 < ρ) (m : thickening tubeRegion) :
    segment ℝ m.1 (squeezeTube ρ m.1) ⊆ thickening tubeRegion := by
  obtain ⟨a, l, ha, hl, h1, h2, h3⟩ := squeezeTube_spec hρ m
  rw [h1.eq_of_nhds]
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  set u := univUnitBall (l * (a * ‖shadow m.1‖ - 3)) with hu
  have h4 := univUnitBall_mem (l * (a * ‖shadow m.1‖ - 3))
  have h5 : 0 < ‖shadow m.1‖ := pos_of_mul_pos_right (two_pos.trans h2.1) ha.le
  have h6 : shadow (s • m.1 + t • bend a l m.1) =
      (s + t * ((3 + u) / (a * ‖shadow m.1‖)) : ℝ) * shadow m.1 := by
    refine Complex.ext (Eq.trans ?_ (Complex.re_ofReal_mul _ _).symm)
      (Eq.trans ?_ (Complex.im_ofReal_mul _ _).symm) <;> simp [shadow, bend, hu] <;> ring
  have h7 : a * ‖shadow (s • m.1 + t • bend a l m.1)‖ = s • (a * ‖shadow m.1‖) + t • (3 + u) := by
    rw [h6, norm_mul, Complex.norm_real, Real.norm_of_nonneg]
    · simp only [smul_eq_mul]
      field_simp
    · have : 0 < 3 + u := by linarith [h4.1]
      positivity
  refine h3 _ ?_
  rw [h7]
  exact convex_Ioo 2 4 h2 ⟨by linarith [h4.1], by linarith [h4.2]⟩ hs ht hst

/-- The squeezing as a map of the two solid tori. -/
private def squeezeMap {ρ : ℝ} (hρ : 0 < ρ) (m : thickening tubeRegion) : thickening tubeRegion :=
  ⟨squeezeTube ρ m.1, segment_squeezeTube hρ m (right_mem_segment ℝ _ _)⟩

private theorem squeezeMap_spec {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (squeezeMap hρ))
      (ho : (thickeningOrientation tubeRegion).Preserves (thickeningOrientation tubeRegion)
        (squeezeMap hρ)),
      (ContinuousMap.id _).Homotopic (OrientedFrameBundle.pushMap ho (hs.of_le (by simp)) rfl) := by
  have h (m : thickening tubeRegion) : ContDiffAt ℝ ∞ (squeezeTube ρ) m.1 ∧
      ∀ v ≠ 0, 0 < ⟪fderiv ℝ (squeezeTube ρ) m.1 v, v⟫ := by
    obtain ⟨a, l, ha, hl, h1, h2, h3⟩ := squeezeTube_spec hρ m
    obtain ⟨h4, h5⟩ := bend_spec ha hl (p := m.1) fun h => by
      rw [h, norm_zero, mul_zero] at h2
      exact two_pos.not_gt h2.1
    exact ⟨h4.congr_of_eventuallyEq h1, by rwa [h1.fderiv_eq]⟩
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (squeezeMap hρ) := contMDiff_opens_iff.2 fun m =>
    (h m).1.contMDiffAt.comp m (contMDiff_subtype_val m)
  refine ⟨hs, OrientedFrameBundle.homotopic_pushMap_id (hs.of_le (by simp)) (segment_squeezeTube hρ)
    fun m => ⟨_, hasMFDerivAt_opens_iff.2 (hasMFDerivAt_restrict_opens
      ((h m).1.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt), (h m).2⟩⟩

private theorem shadow_bend (a l : ℝ) (p : R3) : shadow (bend a l p) =
    ((3 + univUnitBall (l * (a * ‖shadow p‖ - 3))) / (a * ‖shadow p‖) : ℝ) * shadow p := by
  refine Complex.ext (Eq.trans ?_ (Complex.re_ofReal_mul _ _).symm)
    (Eq.trans ?_ (Complex.im_ofReal_mul _ _).symm) <;> simp [shadow, bend]

private theorem norm_shadow_bend {a l : ℝ} (ha : 0 < a) {p : R3} (hp : 0 < ‖shadow p‖) :
    ‖shadow (bend a l p)‖ = (3 + univUnitBall (l * (a * ‖shadow p‖ - 3))) / a ∧
      shadow (bend a l p) / ‖shadow (bend a l p)‖ = shadow p / ‖shadow p‖ := by
  have h0 : 0 < 3 + univUnitBall (l * (a * ‖shadow p‖ - 3)) := by
    linarith [(univUnitBall_mem (l * (a * ‖shadow p‖ - 3))).1]
  have h1 : ‖shadow (bend a l p)‖ = (3 + univUnitBall (l * (a * ‖shadow p‖ - 3))) / a := by
    rw [shadow_bend, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1, shadow_bend]
  push_cast
  have h2 : (3 + univUnitBall (l * (a * ‖shadow p‖ - 3)) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h3 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

private theorem modelTube_tubeBrane (h : thickening tubeRegion ≤ thickening modelRegion) {ρ : ℝ}
    (hρ : 0 < ρ) (m : thickening tubeRegion) :
    modelTube ρ (tubeBrane m) = modelBrane (includeSurface h (squeezeMap hρ m)) := by
  have hb (x : ℝ) : univUnitBall.symm (univUnitBall x) = x := univUnitBall.left_inv (mem_univ _)
  refine Subtype.ext ((modelTube_apply _ _).trans ((flatten_apply _ _).trans ?_))
  have h0 := modelBrane_eq (includeSurface h (squeezeMap hρ m))
  rcases tubeBrane_apply m with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : (includeSurface h (squeezeMap hρ m)).1 = bend 8 1 m.1 :=
      if_pos (h1.2.trans (by norm_num))
    obtain ⟨h4, h5⟩ := norm_shadow_bend (a := 8) (l := 1) (by norm_num) (p := m.1)
      (by linarith [h1.1])
    obtain ⟨h6, h6'⟩ := univUnitBall_mem (1 * (8 * ‖shadow m.1‖ - 3))
    obtain ⟨-, h7⟩ := h0.resolve_right (by
      rw [h3, h4]
      rintro (h | h) <;> linarith [h.1.1])
    have h8 := congrArg conj h5
    rw [map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal] at h8
    rw [h2, h7, h3, h8, h4, mul_div_cancel₀ _ (by norm_num), add_sub_cancel_left]
    ext j
    fin_cases j
    · rfl
    · refine Complex.ext ?_ ?_ <;> simp [bend]
    · refine Complex.ext ?_ ?_ <;> simp [hb]
  · have h3 : (includeSurface h (squeezeMap hρ m)).1 = bend 2 ρ m.1 := if_neg (by linarith [h1.1])
    obtain ⟨h4, h5⟩ := norm_shadow_bend (a := 2) (l := ρ) two_pos (p := m.1) (by linarith [h1.1])
    obtain ⟨h6, h6'⟩ := univUnitBall_mem (ρ * (2 * ‖shadow m.1‖ - 3))
    obtain ⟨-, h7⟩ := (h0.resolve_left (by
      rw [h3, h4]
      intro h
      linarith [h.1.2])).resolve_right (by
        rw [h3, h4]
        intro h
        linarith [h.1.1])
    rw [h2, h7, h3, mul_div_assoc, mul_div_assoc, h5, h4, mul_div_cancel₀ _ two_ne_zero,
      add_sub_cancel_left]
    ext j
    fin_cases j
    · rfl
    · refine Complex.ext ?_ ?_ <;> simp [bend]
    · refine Complex.ext ?_ ?_ <;> simp [hb]
      ring

private theorem exists_tubeBrane_eq (h : thickening tubeRegion ≤ thickening modelRegion) {ρ : ℝ}
    (hρ : 0 < ρ) {x : tube} {m : thickening modelRegion} (hx : modelTube ρ x = modelBrane m) :
    ∃ m', tubeBrane m' = x ∧ includeSurface h (squeezeMap hρ m') = m := by
  have h0 : (modelBrane m).1 = flatten ρ x.1 := (congrArg Subtype.val hx.symm).trans
    (modelTube_apply ρ x)
  have h1 := mem_range_modelBrane.1 (mem_range_self m)
  rw [h0, flatten_apply] at h1
  simp [hρ.ne', IsOnMeridian] at h1
  obtain ⟨m', rfl⟩ : x ∈ range tubeBrane := mem_range_tubeBrane.2 <| by
    rcases h1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · have h3 := (sq_lt_one_iff_abs_lt_one _).2 ((Complex.abs_re_le_norm _).trans_lt x.2.2.1)
      have h4 := (sq_lt_one_iff_abs_lt_one _).2 ((Complex.abs_re_le_norm _).trans_lt x.2.2.2)
      linarith [h1.2.2.1]
  refine ⟨m', rfl, Subtype.ext ?_⟩
  rw [← modelInverse_modelBrane m, ← hx, modelTube_tubeBrane h hρ, modelInverse_modelBrane]

/-- The third ring is moved into the second one, and the first two rings stay. -/
private theorem exists_retraction (h : thickening tubeRegion ≤ thickening modelRegion) :
    ∃ κ : thickening modelRegion → thickening tubeRegion, ContMDiff (𝓡 3) (𝓡 3) ∞ κ ∧
      (thickeningOrientation modelRegion).Preserves (thickeningOrientation tubeRegion) κ ∧
      ∀ m, κ (includeSurface h m) = m := by
  let L : R3 →L[ℝ] R3 := LinearMap.toContinuousLinearMap
    { toFun p := !₂[p 0 / 4, p 1 / 4, p 2]
      map_add' p q := by
        ext j
        fin_cases j <;> simp [add_div]
      map_smul' c p := by
        ext j
        fin_cases j <;> simp [mul_div_assoc] }
  let κ (p : R3) : R3 := if ‖shadow p‖ < 3 then p else L p
  have hc : Continuous fun p : R3 => ‖shadow p‖ := by
    simp only [norm_shadow]
    fun_prop
  have h1 (m : thickening modelRegion) : ∃ D : R3 →L[ℝ] R3, κ =ᶠ[𝓝 m.1] D ∧
      (∀ v ≠ 0, 0 < ⟪D v, v⟫) ∧ D m ∈ thickening tubeRegion := by
    have h0 (p : R3) (hp : shadow p ∈ tubeRegion) : p ∈ thickening tubeRegion :=
      isOpen_tubeRegion.interior_eq.symm.subset hp
    rcases (interior_subset m.2 : shadow m.1 ∈ modelRegion) with h1 | h1
    · have h2 : ‖shadow m.1‖ < 3 := by rcases h1 with h1 | h1 <;> linarith [h1.2]
      refine ⟨.id ℝ R3, ?_, fun v hv => real_inner_self_pos.2 hv, h0 _ h1⟩
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h2] with p hp
      exact if_pos hp
    · refine ⟨L, ?_, fun v hv => ?_, h0 _ (.inr ?_)⟩
      · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
          ((by norm_num : (3 : ℝ) < 4).trans h1.1)] with p hp
        exact if_neg (not_lt.2 (le_of_lt hp))
      · have h2 : ⟪v, v⟫ ≤ 4 * ⟪L v, v⟫ := by
          rw [PiLp.inner_apply, PiLp.inner_apply]
          simp [L, Fin.sum_univ_succ]
          nlinarith [mul_self_nonneg (v 2)]
        linarith [real_inner_self_pos.2 hv]
      · have h2 : shadow (L m) = shadow m.1 / 4 := by
          refine Complex.ext ?_ ?_ <;> simp [shadow, L]
        rw [h2, norm_div, Complex.norm_ofNat]
        constructor <;> linarith [h1.1, h1.2]
  have h2 (m : thickening modelRegion) : κ m ∈ thickening tubeRegion := by
    obtain ⟨D, h3, -, h4⟩ := h1 m
    rwa [h3.eq_of_nhds]
  refine ⟨fun m => ⟨κ m, h2 m⟩, contMDiff_opens_iff.2 fun m => ?_, fun m => ?_, fun m => ?_⟩
  · obtain ⟨D, h3, -⟩ := h1 m
    exact (D.contDiff.contDiffAt.congr_of_eventuallyEq h3).contMDiffAt.comp m
      (contMDiff_subtype_val m)
  · obtain ⟨D, h3, h4, -⟩ := h1 m
    exact Orientation.preservesAt_restrictOpens_of_det_pos (hasMFDerivAt_opens_iff.2
      (hasMFDerivAt_restrict_opens (D.hasFDerivAt.congr_of_eventuallyEq h3).hasMFDerivAt))
        (ContinuousLinearMap.det_pos_of_inner_pos h4)
  · have h3 : ‖shadow m.1‖ < 3 := by
      rcases (interior_subset m.2 : shadow m.1 ∈ tubeRegion) with h1 | h1 <;> linarith [h1.2]
    exact Subtype.ext (if_pos h3)

/-- **The standard tube is an open part of the model** at all times. -/
theorem exists_isOpenPart_model
    {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
    (hcl : IsSpinTest closes') :
    ∃ closes : C(Circle, OrientedFrameBundle (thickeningOrientation modelRegion)) → Prop,
      IsSpinTest closes ∧ ∀ (t c c' : ℝ) (σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace),
        IsProductForm c c' σ → ∃ (σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube)
          (ψ : thickening tubeRegion → thickening modelRegion),
          IsProductForm c (modelSlope t 2 * c') σ' ∧
            IsOpenPart closes' σ' (productStructure 1 1) tubeBrane closes σ (modelStructure t)
              modelBrane (modelTube (modelSlope t 2)) ψ := by
  have h : thickening tubeRegion ≤ thickening modelRegion := fun p hp =>
    isOpen_modelRegion.interior_eq.symm.subset (.inl (interior_subset hp : shadow p ∈ tubeRegion))
  obtain ⟨κ, hκ, hκo, hκi⟩ := exists_retraction h
  refine ⟨_, hcl.comp_pushMap hκ hκo, fun t c c' σ hσ => ?_⟩
  have hρ := modelSlope_pos t 2
  obtain ⟨σ', hσ'⟩ := exists_isProductForm (U := tube) (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩)
    hσ.1 (mul_pos hρ hσ.2.1)
  obtain ⟨hs, ho, hh⟩ := squeezeMap_spec hρ
  obtain ⟨hi, hio⟩ := preserves_includeSurface h
  have hinj : Function.Injective (modelTube (modelSlope t 2)) := fun x y hxy =>
    Subtype.ext (flatten_injective hρ.ne' (by rw [← modelTube_apply, ← modelTube_apply, hxy]))
  have hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ (includeSurface h ∘ squeezeMap hρ) := hi.comp hs
  have hψo : (thickeningOrientation tubeRegion).Preserves (thickeningOrientation modelRegion)
      (includeSurface h ∘ squeezeMap hρ) := fun m =>
    (hio _).comp (ho m) (hi.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _)
  have hκψ : (OrientedFrameBundle.pushMap hκo (hκ.of_le (by simp)) rfl).comp
      (OrientedFrameBundle.pushMap hψo (hψ.of_le (by simp)) rfl) =
        OrientedFrameBundle.pushMap ho (hs.of_le (by simp)) rfl :=
    OrientedFrameBundle.pushMap_comp_pushMap (funext fun m => hκi _)
  refine ⟨σ', includeSurface h ∘ squeezeMap hρ, hσ', ?_⟩
  exact
    { isLocalDiffeomorph := isLocalDiffeomorph_modelTube hρ.ne'
      injective := hinj
      contMDiff := hψ
      isEmbedding := by
        refine .of_comp hψ.continuous contMDiff_modelBrane.continuous ?_
        rw [← show modelTube _ ∘ tubeBrane = modelBrane ∘ includeSurface h ∘ squeezeMap hρ from
          funext (modelTube_tubeBrane h hρ)]
        exact ((isLocalDiffeomorph_modelTube hρ.ne').isLocalHomeomorph.isOpenEmbedding_of_injective
          hinj).isEmbedding.comp (isLagrangianEmbedding_tubeBrane hσ').2.1.1
      preserves := hψo
      closes_iff := fun c => by
        have h1 := hh.comp (.refl c)
        exact Iff.trans ⟨hcl.of_homotopic _ _ h1, hcl.of_homotopic _ _ h1.symm⟩
          (iff_of_eq (congrArg (fun P : C(_, _) => closes' (P.comp c)) hκψ.symm))
      form_eq := fun z v w => by
        rw [(hasMFDerivAt_modelTube _ z).mfderiv]
        exact form_modelTube hσ hσ' z v w
      structure_eq := fun z v => by
        rw [(hasMFDerivAt_modelTube _ z).mfderiv]
        exact structure_modelTube t z v
      comm := modelTube_tubeBrane h hρ
      exists_eq := fun x m hx => exists_tubeBrane_eq h hρ hx }

end BareCurves
