/-
The turned legs of a crossing, seen from the viewer of the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightCoupon
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightTwist

/-!
# The turned legs seen from the viewer

The screen of a tetrahedron of a layer is read in the ray frame along lines through the pole, so
the viewer looks along the directions `(1, a, 0)` of the screen with a small tilt `a`.  For a
large rate a turned leg stays immersed and framed to the viewer for every small tilt where the
turning is not over, and for every tilt where it is over, the map being radial there.

## Main results

* `FurtherProofs.Orbifold.eventually_isCrossingTwist`: the turning, for a large rate.
* `FurtherProofs.Orbifold.eventually_clear`: a bent leg beside the coupon.
* `FurtherProofs.Orbifold.eventually_exists_viewedTwist`: the turned legs in the ray frame.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB RibbonGraphB.Diagram FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (openTetrahedron leg legFraming isUpper)
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir mid peak one_lt_peak)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos)
open TangleB (spaceEquiv)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold

/-! ### Seen immersed and framed to the viewer -/

/-- A velocity is seen from the front and a framing of it is on the side of the viewer. -/
def IsSeen (τ ν : ℝ × ℝ × ℝ) : Prop :=
  τ.2 ≠ 0 ∧ IsToViewer τ ν

/-- Seen: where the framing is seen along the velocity, the rest of it points to the viewer. -/
theorem isSeen_iff {τ ν : ℝ × ℝ × ℝ} :
    IsSeen τ ν ↔ τ.2 ≠ 0 ∧ ∀ c : ℝ, ν.2 = c • τ.2 → 0 < ν.1 - c * τ.1 := by
  refine and_congr_right fun hτ => ?_
  have hsq : 0 < τ.2.1 ^ 2 + τ.2.2 ^ 2 := by
    rcases eq_or_ne τ.2.1 0 with h | h
    · have : τ.2.2 ≠ 0 := fun h' => hτ (Prod.ext h h')
      positivity
    · positivity
  constructor
  · intro h c hc
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    have hv := h (by rw [hc.1, hc.2]; ring)
    rw [viewerPart, hc.1, hc.2] at hv
    by_contra hle
    nlinarith
  · intro h hdet
    set c := (ν.2.1 * τ.2.1 + ν.2.2 * τ.2.2) / (τ.2.1 ^ 2 + τ.2.2 ^ 2) with hc
    have e : c * (τ.2.1 ^ 2 + τ.2.2 ^ 2) = ν.2.1 * τ.2.1 + ν.2.2 * τ.2.2 := by
      rw [hc]
      field_simp
    have hν : ν.2 = c • τ.2 := Prod.ext
      (mul_right_cancel₀ hsq.ne' (by
        simp only [Prod.smul_fst, smul_eq_mul]
        linear_combination -τ.2.1 * e + τ.2.2 * hdet))
      (mul_right_cancel₀ hsq.ne' (by
        simp only [Prod.smul_snd, smul_eq_mul]
        linear_combination -τ.2.2 * e - τ.2.1 * hdet))
    have hp := mul_pos hsq (h c hν)
    rw [viewerPart]
    linear_combination hp - τ.1 * e

/-- Being seen does not depend on the size of the velocity, nor on the size of the framing and a
multiple of the velocity in it. -/
theorem IsSeen.smul_add {τ ν : ℝ × ℝ × ℝ} (h : IsSeen τ ν) {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b)
    (c : ℝ) : IsSeen (a • τ) (b • ν + c • τ) := by
  rw [isSeen_iff] at h ⊢
  refine ⟨smul_ne_zero ha h.1, fun k hk => ?_⟩
  have h' := h.2 ((k * a - c) / b) (smul_right_injective (ℝ × ℝ) hb.ne' (by
    simp only [Prod.snd_add, Prod.smul_snd] at hk
    simp only [smul_smul, mul_div_cancel₀ _ hb.ne', sub_smul]
    linear_combination (norm := module) hk))
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have := mul_pos hb h'
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hb.ne'] at this
  linear_combination this

/-- A map that keeps the planes across the view and carries the view to itself keeps seen
framings. -/
theorem IsSeen.map {τ ν : ℝ × ℝ × ℝ} (h : IsSeen τ ν) (M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    {κ : ℝ} (hκ : 0 < κ) (hM₁ : M (1, 0, 0) = (κ, 0, 0))
    (hM₂ : ∀ v, (M v).2 = 0 → v.2 = 0) : IsSeen (M τ) (M ν) := by
  rw [isSeen_iff] at h ⊢
  refine ⟨fun hτ => h.1 (hM₂ _ hτ), fun c hc => ?_⟩
  have h₂ : (ν - c • τ).2 = 0 := hM₂ _ (by simp [hc])
  have e : M (ν - c • τ) = (ν.1 - c * τ.1) • (κ, 0, 0) := by
    rw [← hM₁, ← map_smul]
    congr 1
    refine Prod.ext ?_ ?_
    · simp
    · simp [h₂]
      rfl
  have e₁ := congrArg Prod.fst e
  simp only [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at e₁
  rw [e₁]
  exact mul_pos (h.2 c (sub_eq_zero.1 (by simpa using h₂))) hκ

/-- Being seen is an open condition. -/
theorem isOpen_setOf_isSeen :
    IsOpen {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | IsSeen p.1 p.2} := by
  have e : {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | IsSeen p.1 p.2} = {p | p.1.2 ≠ 0} ∩
      ({p | p.2.2.1 * p.1.2.2 ≠ p.2.2.2 * p.1.2.1} ∪ {p | 0 < viewerPart p.1 p.2}) := by
    ext p
    simp only [IsSeen, IsToViewer, mem_ofPred_eq, mem_inter_iff, mem_union, imp_iff_not_or,
      ne_eq]
  rw [e]
  refine (isOpen_ne_fun (by fun_prop) continuous_const).inter
    ((isOpen_ne_fun (by fun_prop) (by fun_prop)).union (isOpen_lt continuous_const ?_))
  unfold viewerPart
  fun_prop

/-! ### The tilt -/

/-- **The screen seen along the direction `(1, a, 0)`.** -/
def shear (a : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
        a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem shear_apply (a : ℝ) (v : ℝ × ℝ × ℝ) : shear a v = (v.1, v.2.1 - a * v.1, v.2.2) := by
  simp [shear]

theorem shear_zero : shear 0 = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v => by simp [shear_apply]

/-- Seen framings stay seen for small changes of a compact family and of the tilt. -/
theorem eventually_isSeen_shear {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {s : Set β}
    (hs : IsCompact s) (b : Bool) {a : α → ℝ} (ha : Continuous a) {v w : α × β → ℝ × ℝ × ℝ}
    (hv : Continuous v) (hw : Continuous w) {x₀ : α}
    (h : ∀ y ∈ s, IsSeen (shear (a x₀) (layerScreen b (v (x₀, y))))
      (shear (a x₀) (layerScreen b (w (x₀, y))))) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ s, IsSeen (shear (a x) (layerScreen b (v (x, y))))
      (shear (a x) (layerScreen b (w (x, y)))) := by
  have hc : ∀ {u : α × β → ℝ × ℝ × ℝ}, Continuous u → Continuous fun p : α × β =>
      shear (a p.1) (layerScreen b (u p)) := fun {u} hu => by
    have h₁ := (layerScreen b).continuous.comp hu
    have h₂ : Continuous fun p : α × β => a p.1 := ha.comp continuous_fst
    simp only [shear_apply]
    exact h₁.fst.prodMk ((h₁.snd.fst.sub (h₂.mul h₁.fst)).prodMk h₁.snd.snd)
  have hcont := (hc hv).prodMk (hc hw)
  refine hs.eventually_forall_of_forall_eventually fun y hy => ?_
  exact (hcont.tendsto (x₀, y)).eventually
    (p := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => IsSeen p.1 p.2)
    (isOpen_setOf_isSeen.eventually_mem (h y hy))

/-- The screen and the pole chart have one view. -/
theorem IsSeen.of_poleChart {above i : Bool} {K : ℝ} {v w : ℝ × ℝ × ℝ}
    (h : IsSeen (poleChart above i K v) (poleChart above i K w)) :
    IsSeen (layerScreen above v) (layerScreen above w) := by
  set M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (layerScreen above :
    (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp ((poleChart above i K).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
  have hval : ∀ p, M p = (p.1, p.2.1, p.2.2 + outward i * K * p.2.1) := fun p => by
    obtain ⟨q, rfl⟩ := (poleChart above i K).surjective p
    rw [show M (poleChart above i K q) = layerScreen above q by simp [M]]
    simp [layerScreen_apply, poleChart_apply, poleScreen]
  have := h.map M one_pos (by simp [hval]) fun u hu => by
    simp only [hval, Prod.mk_eq_zero] at hu
    exact Prod.ext hu.1 (by simpa [hu.1] using hu.2)
  simpa [M] using this

/-! ### The point of the screen in the ray frame -/

variable {g : ℕ}

/-- **The ray frame is seen along the rays through the pole.** -/
theorem isSeen_fderiv_screenPoint {x : RegionIndex g} {τ : ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (h₀ : 0 < 1 + outward (regionAbove x) * q.1)
    (hP : |q.2.1| ≤ 1 + outward (regionAbove x) * q.1)
    (hτ : DifferentiableAt ℝ τ q.2.2) (hτ' : deriv τ q.2.2 ≠ 0) {v w : ℝ × ℝ × ℝ}
    (h : IsSeen
      (shear (outward (regionAbove x) * (q.2.1 / (1 + outward (regionAbove x) * q.1))) v)
      (shear (outward (regionAbove x) * (q.2.1 / (1 + outward (regionAbove x) * q.1))) w)) :
    DifferentiableAt ℝ (screenPoint x τ) q ∧
      IsSeen (fderiv ℝ (screenPoint x τ) q v) (fderiv ℝ (screenPoint x τ) q w) := by
  set σ := outward (regionAbove x) with hσ
  set den := 1 + σ * q.1 with hden
  set u := q.2.1 / den with hu
  have hu1 : |u| ≤ 1 := by
    rw [hu, abs_div, abs_of_pos h₀, div_le_one h₀]
    exact hP
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_layerTilted x hu1
  set S := straightScale (g + 2) * (slitDir.im / 20) with hS
  set h₁ := 4 / 3 * straightScale (g + 2) * d / den with hh₁
  have hh₁0 : h₁ ≠ 0 := by
    have hd0 : d ≠ 0 := fun e => by simp [e] at hd'
    have := straightScale_pos (g + 2)
    positivity
  have hκ : 0 < 1 / 16 - S * (σ * u) := by
    have hS0 : |S| ≤ 1 / 1000 := by
      have hp := one_lt_peak (g + 2)
      rw [hS, straightScale, abs_mul, show |slitDir.im / 20| = 10 / 10001 by norm_num [slitDir],
        abs_of_pos (show 0 < 1 / (8 * peak (g + 2)) by positivity), div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (by positivity)]
      linarith
    have : |S * (σ * u)| ≤ 1 / 1000 * (1 * 1) := by
      have : |σ| = 1 := by
        rw [hσ]
        cases regionAbove x <;> simp [outward]
      rw [abs_mul S, abs_mul σ, this]
      gcongr
    linarith [(abs_le.1 this).2]
  set M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((1 / 16 - S * (σ * u)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        S • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((h₁ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (deriv τ q.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) with hM
  have hΨ : HasFDerivAt (screenPoint x τ) (M.comp (shear (σ * u))) q := by
    have f₁ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
      hasFDerivAt_fst
    have f₂ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
      hasFDerivAt_fst.comp q hasFDerivAt_snd
    have f₃ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
      hasFDerivAt_snd.comp q hasFDerivAt_snd
    have g₁ := ((f₁.mul_const (1 / 16)).const_add (1 / 2 - σ / 16)).sub (f₂.const_mul S)
    have g₂ := f₂.mul (hasDerivAt_inv h₀.ne' |>.comp_hasFDerivAt q ((f₁.const_mul σ).const_add 1))
    have g₂' := ((((((hd.comp_hasFDerivAt q g₂).sub_const (mid (g + 2))).const_mul
      (straightScale (g + 2))).const_mul (4 / 3)).add_const (1 / 2)))
    have g₃ := hτ.hasDerivAt.comp_hasFDerivAt q f₃
    refine (g₁.prodMk (g₂'.prodMk g₃)).congr_of_eventuallyEq ?_ |>.congr_fderiv ?_
    · exact Eventually.of_forall fun p => by
        simp [screenPoint, fanHeight, hS, Function.comp_def, div_eq_mul_inv, hσ]
    · ext <;> simp [hM, shear_apply, hh₁, hu, hden] <;> field_simp
  refine ⟨hΨ.differentiableAt, ?_⟩
  rw [hΨ.fderiv]
  refine h.map M hκ ?_ fun z hz => ?_
  · simp [hM]
  · simp only [hM, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_eq_zero, hh₁0, hτ', false_or] at hz
    exact Prod.ext hz.1 hz.2

/-! ### Along the turning -/

variable {above i : Bool} {K L : ℝ}

/-- The framing of a leg less its part along the leg. -/
def crossFraming (j : Fin 4) : ℝ × ℝ × ℝ :=
  faceFraming j - frameRatio j • rayDir j

/-- **Along the maps a straight leg is seen at no tilt and framed to the viewer.** -/
theorem isSeen_twistTurn (hK : 1 ≤ K) (j : Fin 4) (σ : ℝ) :
    IsSeen (layerScreen above (twistTurn above i K σ (rayDir j)))
      (layerScreen above (twistTurn above i K σ (crossFraming j))) := by
  refine IsSeen.of_poleChart (i := i) (K := K) ?_
  set υ := DualModel.side j * outward (isUpper j) with hυ
  have hυ2 : υ * υ = 1 := by
    rw [hυ]
    fin_cases j <;> simp [isUpper, DualModel.side, outward]
  have hne := fun ρ => framePath_ne_zero above i hK j (ρ := ρ) (twistStage_mem σ)
  have h : IsSeen (poleChart above i K (twistTurn above i K σ (rayDir j)))
      (poleChart above i K (twistTurn above i K σ (faceFraming j))) := by
    rw [isSeen_iff]
    refine ⟨fun e => hne 0 (left_mem_Icc.2 zero_le_one) ?_, fun c hc => ?_⟩
    · rw [zero_smul, zero_sub, map_neg, map_neg, map_smul, map_smul, Prod.snd_neg, Prod.smul_snd]
      exact neg_eq_zero.2 (by rw [show (poleChart above i K (twistMap above i K (twistStage σ)
        (rayDir j))).2 = 0 from e, smul_zero])
    have hD : ∀ p, (poleChart above i K (twistTurn above i K σ p)).1 = p.1 - p.2.1 := fun p => by
      rw [poleChart_twistTurn]
      simp [couponChart_apply, poleChart_apply]
      ring
    have hDf : (faceFraming j).1 - (faceFraming j).2.1 = 1 := by
      fin_cases j <;> simp [faceFraming, DualModel.vertex, DualModel.firstVertex,
        DualModel.lastVertex] <;> norm_num
    have hDv : (rayDir j).1 - (rayDir j).2.1 = υ := by
      rw [hυ]
      fin_cases j <;> simp [rayDir, isUpper, DualModel.side, outward]
    rw [hD, hD, hDf, hDv]
    by_contra hle
    have hcυ : 1 ≤ c * υ := by linarith [not_lt.1 hle]
    refine hne (c * υ)⁻¹ ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ hcυ⟩ ?_
    have e : υ = (c * υ)⁻¹ * c := by
      rw [inv_mul_eq_div, eq_div_iff (by linarith)]
      linear_combination c * hυ2
    rw [← hυ]
    nth_rw 2 [e]
    rw [show twistMap above i K (twistStage σ) = twistTurn above i K σ from rfl, ← smul_smul,
      ← smul_sub, map_smul, map_smul, Prod.smul_snd, map_sub, map_sub, map_smul, map_smul,
      Prod.snd_sub, Prod.smul_snd, hc, sub_self, smul_zero]
  have := h.smul_add one_ne_zero one_pos (-frameRatio j)
  simpa [crossFraming, sub_eq_add_neg] using this

/-- Where the turning is over its stage is at rest. -/
theorem deriv_twistTurn_of_ge {σ : ℝ} (h : 1 / 2 ≤ σ) (p : ℝ × ℝ × ℝ) :
    deriv (twistTurn above i K) σ p = 0 := by
  refine (poleChart above i K).injective ?_
  have hmax : IsLocalMax twistStage σ := Eventually.of_forall fun u =>
    (twistStage_mem u).2.trans (twistStage_of_ge h).ge
  rw [deriv_twistTurn_apply, hmax.deriv_eq_zero, zero_smul, map_zero]

/-- In the ball of the turning the map is linear. -/
theorem fderiv_twistFun_of_lt {p : ℝ × ℝ × ℝ} (h : ‖spaceEquiv p‖ < 17 / 40) :
    fderiv ℝ (twistFun above i K L) p = Real.exp (-L) • twistMap above i K 0 := by
  refine HasFDerivAt.fderiv (((Real.exp (-L) • twistMap above i K 0).hasFDerivAt)
    |>.congr_of_eventuallyEq ?_)
  filter_upwards [(spaceEquiv.continuous.norm.tendsto p).eventually (Iio_mem_nhds h)] with y hy
  rw [twistFun_apply, twistProfile_of_le (le_of_lt hy), twistTurn_zero]
  simp

/-- On a straight part a leg runs in its direction. -/
theorem deriv_leg_eq_rayDir (j : Fin 4) {t : ℝ} (h : 3 / 10 < legDistance t) :
    deriv (leg j) t = (17 / 60 : ℝ) • rayDir j := by
  have ht₀ : 0 < t := by
    simp only [legDistance] at h
    linarith
  have hev : leg j =ᶠ[𝓝 t] fun u => legDistance u • rayDir j := by
    filter_upwards [eventually_gt_nhds ht₀,
      (hasDerivAt_legDistance t).continuousAt.eventually (eventually_gt_nhds h)] with u hu hu'
    exact leg_eq_ray j hu.le (by linarith)
  rw [hev.deriv_eq]
  exact ((hasDerivAt_legDistance t).smul_const _).deriv

/-- **The differential of the turning at a straight part of a leg**: along the leg a positive
multiple of the turned direction moved a little, and the framing is its turned cross part and a
multiple of that. -/
theorem exists_fderiv_twistFun_ray (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : 3 / 10 < legDistance t) (hL : 0 < L) :
    ∃ A E C ε : ℝ, 0 < A ∧ 0 < E ∧ ε ∈ Icc 0 (1 / L) ∧
      let σ := twistProfile ‖spaceEquiv (leg j t)‖
      let X := twistTurn above i K σ (rayDir j) +
        ε • deriv (twistTurn above i K) σ (rayDir j)
      fderiv ℝ (twistFun above i K L) (leg j t) (deriv (leg j) t) = A • X ∧
        fderiv ℝ (twistFun above i K L) (leg j t) (legFraming j t) =
          E • twistTurn above i K σ (crossFraming j) + C • X := by
  set ζ := legDistance t with hζ
  set e : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (spaceEquiv : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) with he
  have hray : leg j t = ζ • rayDir j := leg_eq_ray j ht.1 (by linarith)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hζ0 : 0 < ζ := by linarith
  have hnorm : ‖e (leg j t)‖ = ζ * Real.sqrt 2 := by
    rw [hray, map_smul, norm_smul, Real.norm_of_nonneg hζ0.le]
    exact congrArg _ (norm_rayDir j)
  have hne0 : e (leg j t) ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; positivity)
  have hn' : ‖e (rayDir j)‖ = Real.sqrt 2 := norm_rayDir j
  set σ := twistProfile ‖e (leg j t)‖ with hσ
  set γ := deriv twistProfile ‖e (leg j t)‖ * ‖e (leg j t)‖ with hγdef
  have hγ : 0 ≤ γ := mul_nonneg monotone_twistProfile.deriv_nonneg (norm_nonneg _)
  set E := Real.exp (L * (σ - 1)) with hEdef
  set T := twistTurn above i K σ with hT
  set T' := deriv (twistTurn above i K) σ with hT'
  have hw : ∀ w, fderiv ℝ (twistFun above i K L) (leg j t) w = E •
      (T w + (γ * (⟪e (rayDir j), e w⟫ / ‖e (rayDir j)‖ ^ 2)) •
        (L • T (rayDir j) + T' (rayDir j))) := fun w => by
    have hd : fderiv ℝ (twistFun above i K L) (leg j t) w = E •
        (T w + (deriv twistProfile ‖e (leg j t)‖ / ‖e (leg j t)‖ * ⟪e (leg j t), e w⟫) •
          (L • T (leg j t) + T' (leg j t))) := by
      rw [twistFun, (hasFDerivAt_slowLinear
        (contDiff_twistTurn.differentiable (by simp)) (hasFDerivAt_profile_norm
          (contDiff_twistProfile.differentiable (by simp)) hne0)).fderiv]
      rfl
    have hin : ⟪e (leg j t), e w⟫ = ζ * ⟪e (rayDir j), e w⟫ := by
      rw [hray, map_smul, real_inner_smul_left]
    have hx : ∀ F : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, F (leg j t) = ζ • F (rayDir j) := fun F => by
      rw [hray, map_smul]
    rw [hd, hin, hx T, hx T', hγdef, hnorm, hn']
    match_scalars <;> field_simp
  have h1γ : 0 < 1 + γ * L := by positivity
  have hone : ⟪e (rayDir j), e (rayDir j)⟫ / ‖e (rayDir j)‖ ^ 2 = 1 := by
    rw [real_inner_self_eq_norm_sq, div_self (by rw [hn']; positivity)]
  have hfr : legFraming j t = faceFraming j := by
    rw [DualModel.legFraming,
      DualModel.blend_eq_one (by rw [DualModel.abs_height ht.1]; exact h.le)]
    simp [faceFraming]
  refine ⟨E * (17 / 60) * (1 + γ * L), E, E * frameRatio j * (1 + γ * L), γ / (1 + γ * L),
    by positivity, Real.exp_pos _, ⟨by positivity, ?_⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ h1γ hL]
    linarith
  · rw [deriv_leg_eq_rayDir j h, map_smul, hw, hone]
    change _ = _ • (T (rayDir j) + _ • T' (rayDir j))
    match_scalars <;> field_simp
  · rw [hfr, hw, show ⟪e (rayDir j), e (faceFraming j)⟫ / ‖e (rayDir j)‖ ^ 2 = frameRatio j from
      rfl, crossFraming, map_sub, map_smul]
    change _ = E • (T (faceFraming j) - frameRatio j • T (rayDir j)) +
      _ • (T (rayDir j) + _ • T' (rayDir j))
    match_scalars <;> field_simp
    all_goals ring

/-- **The turned legs are seen at every small tilt** for a large rate. -/
theorem exists_eventually_isSeen (above i : Bool) {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ, 0 < δ ∧ ∀ᶠ L in atTop, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, |a| ≤ δ →
      IsSeen (shear a (layerScreen above
          (fderiv ℝ (twistFun above i K L) (leg j t) (deriv (leg j) t))))
        (shear a (layerScreen above
          (fderiv ℝ (twistFun above i K L) (leg j t) (legFraming j t)))) := by
  have hcN : Continuous (twistTurn above i K) := contDiff_twistTurn.continuous
  have hcN' : Continuous (deriv (twistTurn above i K)) :=
    (contDiff_infty_iff_deriv.1 contDiff_twistTurn).2.continuous
  -- in the ball
  have hmid : ∀ j, ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (15 / 17),
      IsSeen (shear a (layerScreen above (twistTurn above i K 0 (deriv (leg j) t))))
        (shear a (layerScreen above
          (twistTurn above i K 0 (legFraming j t)))) := fun j => by
    refine eventually_isSeen_shear isCompact_Icc above continuous_id
      (v := fun p : ℝ × ℝ => twistTurn above i K 0 (deriv (leg j) p.2))
      (w := fun p : ℝ × ℝ => twistTurn above i K 0 (legFraming j p.2)) ?_ ?_ fun t ht => ?_
    · exact (twistTurn above i K 0).continuous.comp
        ((contDiff_infty_iff_deriv.1 (DualModel.contDiff_leg j)).2.continuous.comp continuous_snd)
    · exact (twistTurn above i K 0).continuous.comp
        ((DualModel.contDiff_legFraming j).continuous.comp continuous_snd)
    simp only [id_eq]
    rw [shear_zero]
    refine IsSeen.of_poleChart (i := i) (K := K) (isSeen_iff.2 ?_)
    simp only [poleChart_twistTurn, twistStage_of_le le_rfl, sub_zero, one_smul, zero_smul,
      add_zero, couponChart_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, ne_eq,
      Prod.mk_eq_zero]
    have hi : outward i ≠ 0 := by cases i <;> simp [outward]
    refine ⟨fun e => ?_, fun c hc => ?_⟩
    · have := (mul_eq_zero.1 e.2).resolve_left hi
      rw [DualModel.deriv_leg_snd_snd] at this
      cases h : isUpper j <;> simp [h, outward] at this
    · exact leg_framed j ht.1 (mul_left_cancel₀ hi (by linear_combination hc.1))
        (mul_left_cancel₀ hi (by linear_combination hc.2))
  -- on the rays
  have hray : ∀ j, ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ σ ∈ Icc (0 : ℝ) 1,
      IsSeen (shear q.2 (layerScreen above (twistTurn above i K σ (rayDir j) +
          q.1 • deriv (twistTurn above i K) σ (rayDir j))))
        (shear q.2 (layerScreen above
          (twistTurn above i K σ (crossFraming j)))) := fun j => by
    refine eventually_isSeen_shear isCompact_Icc above continuous_snd
      (v := fun p : (ℝ × ℝ) × ℝ => twistTurn above i K p.2 (rayDir j) +
        p.1.1 • deriv (twistTurn above i K) p.2 (rayDir j))
      (w := fun p : (ℝ × ℝ) × ℝ => twistTurn above i K p.2 (crossFraming j)) ?_ ?_ fun σ _ => ?_
    · exact ((hcN.comp continuous_snd).clm_apply continuous_const).add
        (continuous_fst.fst.smul ((hcN'.comp continuous_snd).clm_apply continuous_const))
    · exact (hcN.comp continuous_snd).clm_apply continuous_const
    simp only [shear_zero, zero_smul, add_zero, ContinuousLinearMap.id_apply]
    exact isSeen_twistTurn hK j σ
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hmid)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hray)
  set δ := min δ₁ δ₂ / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hlt₁ : δ < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have hlt₂ : δ < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  refine ⟨δ, hδ0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 / δ), eventually_gt_atTop (0 : ℝ)]
    with L hLδ hL j t ht a ha
  rcases le_or_gt (legDistance t) (3 / 10) with h | h
  · rw [fderiv_twistFun_of_lt (norm_leg_lt j ht.1 h), ← twistTurn_zero]
    have ht' : t ∈ Icc (0 : ℝ) (15 / 17) := ⟨ht.1, by simp only [legDistance] at h; linarith⟩
    have := (h₁ (y := a) (by rw [Real.dist_eq, sub_zero]; linarith) j t ht').smul_add
      (Real.exp_pos (-L)).ne' (Real.exp_pos (-L)) 0
    simpa using this
  · obtain ⟨A, E, C, ε, hA, hE, hε, e₁, e₂⟩ :=
      exists_fderiv_twistFun_ray (above := above) (i := i) (K := K) j ht h hL
    have hε' : ε ≤ δ := hε.2.trans (by rwa [div_le_iff₀ hL, ← div_le_iff₀' hδ0])
    have := (h₂ (y := (ε, a)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hε.1]
      exact max_lt (by linarith) (by linarith)) j (twistProfile ‖spaceEquiv (leg j t)‖)
      (twistProfile_mem _)).smul_add hA.ne' hE C
    rw [e₁, e₂]
    simpa only [map_add, map_smul] using this

/-- **Where the turning is over a leg is seen at every tilt.** -/
theorem isSeen_twistFun_of_ge (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hL : 0 < L)
    (h : 1 / 2 ≤ twistProfile ‖spaceEquiv (leg j t)‖) (a : ℝ) :
    IsSeen (shear a (layerScreen above
        (fderiv ℝ (twistFun above i K L) (leg j t) (deriv (leg j) t))))
      (shear a (layerScreen above
        (fderiv ℝ (twistFun above i K L) (leg j t) (legFraming j t)))) := by
  have hζ : 3 / 10 < legDistance t := not_le.1 fun hle => by
    rw [twistProfile_of_le (norm_leg_lt j ht.1 hle).le] at h
    norm_num at h
  obtain ⟨A, E, C, ε, hA, hE, -, e₁, e₂⟩ :=
    exists_fderiv_twistFun_ray (above := above) (i := i) (K := K) j ht hζ hL
  simp only [deriv_twistTurn_of_ge h, smul_zero, add_zero,
    show twistTurn above i K (twistProfile ‖spaceEquiv (leg j t)‖) = ContinuousLinearMap.id ℝ _ by
      rw [twistTurn, twistStage_of_ge h, twistMap_one], ContinuousLinearMap.id_apply] at e₁ e₂
  have key : IsSeen (shear a (layerScreen above (rayDir j)))
      (shear a (layerScreen above (faceFraming j))) := by
    rw [isSeen_iff]
    cases above <;> fin_cases j <;>
      simp [shear_apply, layerScreen_apply, rayDir, faceFraming, DualModel.vertex,
        DualModel.firstVertex, DualModel.lastVertex, isUpper, DualModel.side, outward,
        Prod.ext_iff] <;>
      norm_num <;> intros <;> linarith
  have := key.smul_add hA.ne' hE (C - E * frameRatio j)
  rw [e₁, e₂]
  convert this using 1
  · simp
  · simp only [crossFraming, map_add, map_sub, map_smul]
    module

/-! ### The turning for a large rate -/

/-- **A large rate gives the turning**, radial outside the small ball as its profile has passed
one half there. -/
theorem eventually_isCrossingTwist (above i : Bool) {K : ℝ} (hK : 1 ≤ K) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ L in atTop, (∃ R : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ ℝ × ℝ × ℝ,
        ⇑R = twistFun above i K L ∧ IsCrossingTwist above i K r (Real.exp (-L)) R) ∧
      ∀ x, r ≤ ‖twistFun above i K L x‖ → 1 / 2 ≤ twistProfile ‖spaceEquiv x‖ := by
  obtain ⟨C, hC⟩ := exists_slowLinear
    (e := (spaceEquiv : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    contDiff_twistTurn (fun σ _ => twistMap_det_pos above i hK (twistStage_mem σ))
    spaceEquiv.injective contDiff_twistProfile monotone_twistProfile (r₁ := 17 / 40)
    (r₂ := 89 / 200) (by norm_num) (fun _ => twistProfile_of_le) (fun _ => twistProfile_of_ge)
  -- the turned part is small
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (89 / 200)).image
      spaceEquiv.symm.continuous)).exists_bound_of_continuousOn
    (f := fun q : ℝ × (ℝ × ℝ × ℝ) => twistTurn above i K q.1 q.2)
    (((contDiff_twistTurn.continuous.comp continuous_fst).clm_apply
      continuous_snd).continuousOn)
  have hsmall : ∀ᶠ L in atTop, Real.exp (-(L / 2)) * max M 1 < r := by
    have h : Tendsto (fun L : ℝ => Real.exp (-(L / 2)) * max M 1) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))).mul_const (max M 1)
    exact h.eventually_lt_const hr
  have h₁ : ∀ j, ∀ᶠ L in atTop, isBent above i j = false → ∀ ζ ∈ Icc (1 / 20 : ℝ) (1 / 3),
      0 < deriv (legHeight above i K j) ζ + L * (deriv legProfile ζ * legHeight above i K j ζ) :=
    fun j => eventually_imp_distrib_left.2 (eventually_straight hK)
  have h₂ : ∀ j, ∀ᶠ L in atTop, isBent above i j = true → _ :=
    fun j => eventually_imp_distrib_left.2 (eventually_bent (above := above) (i := i) hK (j := j))
  have h₃ : ∀ q : Fin 4 × Fin 4, ∀ᶠ L in atTop, isBent above i q.1 = true ∧ q.2 ≠ q.1 → _ :=
    fun q => eventually_imp_distrib_left.2
      fun h => eventually_outside (above := above) (i := i) hK h.1 h.2
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (0 : ℝ), hsmall, eventually_all.2 h₁,
    eventually_all.2 h₂, eventually_all.2 h₃, eventually_all.2
      fun j => eventually_framed (above := above) (i := i) hK j]
    with L hLC hL0 hLr hs hb ho hf
  obtain ⟨R, hR, hdet⟩ := hC L hLC
  have hR' : (⇑R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = twistFun above i K L := hR
  have hcd : ContDiff ℝ ∞ (twistFun above i K L) := hR' ▸ R.contMDiff.contDiff
  have hball : ∀ x, twistProfile ‖spaceEquiv x‖ < 1 →
      x ∈ spaceEquiv.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (89 / 200) :=
    fun x hx => ⟨spaceEquiv x, by
      rw [mem_closedBall_zero_iff]
      exact le_of_not_gt fun h => hx.ne (twistProfile_of_ge h.le), by simp⟩
  have hnorm : ∀ x, twistProfile ‖spaceEquiv x‖ < 1 / 2 → ‖twistFun above i K L x‖ < r := by
    intro x hx
    rw [twistFun_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine lt_of_le_of_lt (mul_le_mul (Real.exp_le_exp.2 ?_)
      ((hM (_, x) ⟨twistProfile_mem _, hball x (by linarith)⟩).trans (le_max_left M 1))
      (norm_nonneg _) (Real.exp_pos _).le) hLr
    nlinarith
  have hdist : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → legDistance t ∈ Icc (1 / 20 : ℝ) (1 / 3) :=
    fun {t} ht => by simp only [legDistance, mem_Icc]; constructor <;> linarith [ht.1, ht.2]
  have hE : ∀ ζ, 0 < Real.exp (L * (legProfile ζ - 1)) := fun ζ => Real.exp_pos _
  have hsq : ∀ x : Bool, ∀ y : ℝ, outward x * (outward x * y) = y := fun x y => by
    cases x <;> simp [outward]
  have hsplit : ∀ ζ, Real.exp (L * (legProfile ζ - 1)) =
      Real.exp (-L) * Real.exp (L * legProfile ζ) := fun ζ => by
    rw [← Real.exp_add]
    ring_nf
  refine ⟨⟨R, hR', ?_⟩, fun x hx => not_lt.1 fun h => (hnorm x h).not_ge hx⟩
  rw [hR']
  refine ⟨hcd, hdet, ⟨_, (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (89 / 200)).image
    spaceEquiv.symm.continuous, ?_, fun x hx => ?_⟩, fun x hx => ?_,
    fun x hx => poleChart_twistFun_of_le hx, fun j hj t ht => ?_, fun j hj => ?_, ?_, ?_,
    fun j => hf j⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_openTetrahedron_of_norm (by simpa using hy)
  · refine twistFun_of_le (le_of_not_gt fun h => hx ⟨spaceEquiv x, ?_, by simp⟩)
    rw [mem_closedBall_zero_iff]
    exact h.le
  · exact ⟨_, Real.exp_pos _, twistFun_radial (not_lt.1 fun h => (hnorm x h).not_ge hx)⟩
  · have hζ := hdist ht
    constructor
    · rw [(poleScreen_twistFun_leg j ht.1).2, hsq]
      exact mul_pos (hE _) (legHeight_pos hK hj (by linarith [hζ.1]))
    · rw [deriv_screen_leg hcd j ht.1, hsq]
      exact mul_pos (by norm_num) (mul_pos (hE _) (hs j hj _ hζ))
  · obtain ⟨T, hT, hTp, hup, hdown, hT0, hT2, hfar⟩ := hb j hj
    set t₀ := (T - 1 / 20) * (60 / 17) with ht₀def
    have hTt : legDistance t₀ = T := by
      simp only [legDistance, ht₀def]
      ring
    have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by
      rw [ht₀def]
      constructor <;> linarith [hT.1, hT.2]
    have hlt : ∀ {t}, legDistance t < T ↔ t < t₀ := fun {t} => by
      rw [← hTt]
      simp only [legDistance]
      constructor <;> intro h <;> linarith
    have hgt : ∀ {t}, T < legDistance t ↔ t₀ < t := fun {t} => by
      rw [← hTt]
      simp only [legDistance]
      constructor <;> intro h <;> linarith
    refine ⟨t₀, ht₀, hnorm _ ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_,
      fun t ht t' ht' e => ?_⟩
    · rw [twistProfile_leg j ht₀.1.le, hTt]
      exact hTp
    · rw [(poleScreen_twistFun_leg j ht₀.1.le).2, hsq, hTt]
      have hd := fun ζ => hasDerivAt_shrunk contDiff_legProfile
        (contDiff_legHeight above i K j) L ζ
      have hm : StrictMonoOn (fun ζ => Real.exp (L * (legProfile ζ - 1)) *
          legHeight above i K j ζ) (Icc (1 / 4) T) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun ζ _ => (hd ζ).continuousAt.continuousWithinAt) fun ζ hζ => by
            rw [interior_Icc] at hζ
            rw [(hd ζ).deriv]
            exact mul_pos (hE _) (hup ζ ⟨by linarith [hζ.1], hζ.2⟩)
      refine le_of_eq_of_le ?_ (hm.monotoneOn (left_mem_Icc.2 (by linarith [hT.1]))
        (right_mem_Icc.2 (by linarith [hT.1])) (by linarith [hT.1]))
      simp only [legHeight_of_le j (show (1 / 4 : ℝ) ≤ 3 / 10 by norm_num),
        legProfile_of_le (show (1 / 4 : ℝ) ≤ 3 / 10 by norm_num)]
      ring_nf
    · rw [deriv_screen_leg hcd j ht.1, hsq]
      exact mul_pos (by norm_num) (mul_pos (hE _)
        (hup _ ⟨le_legDistance ht.1, hlt.2 ht.2⟩))
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le.trans ht.1.le, ht.2⟩
      rw [deriv_screen_leg hcd j ht'.1, hsq]
      exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (hE _)
        (hdown _ ⟨hgt.2 ht.1, (hdist ht').2⟩))
    · rw [deriv_screen_leg hcd j ht₀.1.le, hTt, hT0]
      simp
    · have hev : deriv (fun t => (poleScreen above i K (twistFun above i K L (leg j t))).2)
          =ᶠ[𝓝 t₀] fun t => outward (twistCorner i j).1 * (17 / 60 *
            (Real.exp (L * (legProfile (legDistance t) - 1)) *
            (deriv (legHeight above i K j) (legDistance t) + L * (deriv legProfile (legDistance t) *
              legHeight above i K j (legDistance t))))) := by
        filter_upwards [eventually_gt_nhds ht₀.1] with t ht using deriv_screen_leg hcd j ht.le
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
      have hG : HasDerivAt (fun ζ => deriv (legHeight above i K j) ζ +
          L * (deriv legProfile ζ * legHeight above i K j ζ)) _ T :=
        (((contDiff_infty_iff_deriv.1 (contDiff_legHeight above i K j)).2.add
          (contDiff_const.mul ((contDiff_infty_iff_deriv.1 contDiff_legProfile).2.mul
            (contDiff_legHeight above i K j)))).differentiable (by simp) T).hasDerivAt
      have hX : HasDerivAt (fun ζ => Real.exp (L * (legProfile ζ - 1)) *
          (deriv (legHeight above i K j) ζ +
            L * (deriv legProfile ζ * legHeight above i K j ζ))) _ T :=
        (((((contDiff_legProfile.differentiable (by simp) T).hasDerivAt).sub_const 1).const_mul
          L).exp).mul hG
      rw [← hTt] at hX
      have hY := ((hX.comp t₀ (hasDerivAt_legDistance t₀)).const_mul (17 / 60 : ℝ)).const_mul
        (outward (twistCorner i j).1)
      simp only [Function.comp_def] at hY
      rw [hY.deriv]
      rw [hTt, hT0, mul_zero, zero_add]
      refine mul_ne_zero (by cases (twistCorner i j).1 <;> simp [outward])
        (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (hE T).ne' hT2.ne) (by norm_num)))
    · have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀.2.le⟩
      have ht2 : t' ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le.trans ht'.1.le, ht'.2⟩
      rw [(poleScreen_twistFun_leg j ht1.1).2, (poleScreen_twistFun_leg j ht2.1).2] at e
      rw [(poleScreen_twistFun_leg j ht1.1).1, (poleScreen_twistFun_leg j ht2.1).1, hsq, hsq,
        hsplit, hsplit, mul_assoc, mul_assoc]
      refine mul_lt_mul_of_pos_left (hfar _ ⟨le_legDistance ht1.1, hlt.2 ht.2⟩ _
        ⟨hgt.2 ht'.1, (hdist ht2).2⟩ ?_) (Real.exp_pos _)
      have e' := mul_left_cancel₀ (by cases (twistCorner i j).1 <;> simp [outward]) e
      rw [hsplit, hsplit, mul_assoc, mul_assoc] at e'
      exact mul_left_cancel₀ (Real.exp_pos _).ne' e'
  · intro hai j j' hT hj hj' t ht t' ht'
    rw [(poleScreen_twistFun_leg j ht.1).1, (poleScreen_twistFun_leg j' ht'.1).1, hj, hj']
    have hnn : ∀ k, 0 ≤ (legEnd above i K k).1 := fun k => by
      cases hk : isStrand above i k
      · rw [((legEnd_cases above i hK k).1 hk).1, hai]
        simp [outward]
      · rw [((legEnd_cases above i hK k).2 hk).1]
    have hacross : ∀ k, ∀ {ζ : ℝ}, 1 / 20 ≤ ζ → 0 ≤ legAcross above i K k ζ ∧
        (0 < (legEnd above i K k).1 → 0 < legAcross above i K k ζ) := fun k {ζ} hζ => by
      obtain ⟨h₀, h₁⟩ := twistStage_mem (legProfile ζ)
      have hs := (legSpread_spec (isUpper k) hζ).1
      simp only [legAcross, show legStage ζ = twistStage (legProfile ζ) from rfl]
      refine ⟨add_nonneg (mul_nonneg (by linarith) hs.le)
        (mul_nonneg h₀ (mul_nonneg (by linarith) (hnn k))), fun hp => ?_⟩
      rcases h₀.eq_or_lt with h | h
      · rw [← h]
        linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hs.le)
          (mul_pos h (mul_pos (by linarith) hp))
    have hone : isStrand above i j = false ∨ isStrand above i j' = false := by
      simp only [isStrand, hT, hj, hj']
      cases above <;> cases (twistCorner i j').1 <;> simp
    have hpos : 0 < legAcross above i K j (legDistance t) ∨
        0 < legAcross above i K j' (legDistance t') := by
      rcases hone with h | h
      · refine Or.inl ((hacross j (hdist ht).1).2 ?_)
        rw [((legEnd_cases above i hK j).1 h).1, hai]
        simp [outward]
      · refine Or.inr ((hacross j' (hdist ht').1).2 ?_)
        rw [((legEnd_cases above i hK j').1 h).1, hai]
        simp [outward]
    have a₁ := mul_nonneg (hE (legDistance t)).le (hacross j (hdist ht).1).1
    have a₂ := mul_nonneg (hE (legDistance t')).le (hacross j' (hdist ht').1).1
    simp only [outward, Bool.false_eq_true, if_false, if_true]
    rcases hpos with h | h
    · linarith [mul_pos (hE (legDistance t)) h]
    · linarith [mul_pos (hE (legDistance t')) h]
  · intro j j' hj hne t ht t' ht' e
    rw [(poleScreen_twistFun_leg j ht.1).2, (poleScreen_twistFun_leg j' ht'.1).2] at e
    rw [(poleScreen_twistFun_leg j ht.1).1, (poleScreen_twistFun_leg j' ht'.1).1, hsq, hsplit,
      hsplit]
    have h := ho (j, j') ⟨hj, hne⟩ _ (hdist ht) _ (hdist ht') (by
      rw [hsplit, hsplit] at e
      refine mul_left_cancel₀ (Real.exp_pos (-L)).ne' ?_
      linear_combination e)
    nlinarith [mul_lt_mul_of_pos_left h (Real.exp_pos (-L))]

/-- **A bent leg comes back beside the coupon** for a large rate: at the heights of the coupon
past its turn it is farther across than the coupon. -/
theorem eventually_clear (above i : Bool) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ L in atTop, ∀ j, isBent above i j = true → ∀ t ∈ Ioc (0 : ℝ) 1,
      |(poleScreen above i K (twistFun above i K L (leg j t))).2| ≤ Real.exp (-L) / 20 →
        9 / 20 * Real.exp (-L) < outward (twistCorner i j).2 *
          (poleScreen above i K (twistFun above i K L (leg j t))).1 := by
  obtain ⟨p₀, hp₀, hlow⟩ := Metric.eventually_nhds_iff.1
    (((contDiff_twistStage.continuous.tendsto 0).eventually
      (Iio_mem_nhds (show twistStage 0 < (10 / 21 : ℝ) by
        rw [twistStage_of_le le_rfl]
        norm_num))))
  filter_upwards [eventually_ge_atTop (24 / p₀), eventually_ge_atTop (0 : ℝ)]
    with L hL hL0 j hj t ht hS
  obtain ⟨hX, hE₀, hE₁⟩ := legEnd_bent hK hj
  have ho : ∀ b, |outward b| = 1 := fun b => by cases b <;> simp [outward]
  set ζ := legDistance t with hζdef
  set G := Real.exp (L * legProfile ζ) with hG
  have hsplit : Real.exp (L * (legProfile ζ - 1)) = Real.exp (-L) * G := by
    rw [hG, ← Real.exp_add]
    ring_nf
  have hY : |legHeight above i K j ζ| * G ≤ 1 / 20 := by
    rw [(poleScreen_twistFun_leg j ht.1.le).2, abs_mul, ho, one_mul, ← hζdef, hsplit, abs_mul,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))] at hS
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-L))
    linear_combination hS
  suffices h : 9 / 20 < G * legAcross above i K j ζ by
    have h' := mul_lt_mul_of_pos_left h (Real.exp_pos (-L))
    rw [(poleScreen_twistFun_leg j ht.1.le).1, ← hζdef, hsplit]
    have hsq : outward (twistCorner i j).2 * outward (twistCorner i j).2 = 1 := by
      cases (twistCorner i j).2 <;> simp [outward]
    rw [← mul_assoc, hsq, one_mul]
    linear_combination h'
  have hG1 : 1 ≤ G := Real.one_le_exp (mul_nonneg hL0 (twistProfile_mem _).1)
  rcases le_or_gt ζ (3 / 10) with h | h
  · have hζ : 1 / 20 < ζ := by simp only [hζdef, legDistance]; linarith [ht.1]
    rw [legHeight_of_le j h, hG, legProfile_of_le h, mul_zero, Real.exp_zero, mul_one,
      abs_of_pos (by linarith)] at hY
    linarith
  simp only [legHeight, legAcross, hX, mul_zero, add_zero,
    (legSpread_spec (isUpper j) (show (1 / 20 : ℝ) ≤ ζ by linarith)).2.2 (by linarith)] at hY ⊢
  set s := legStage ζ with hs
  set e := (legEnd above i K j).2
  have hq : |(1 - s) + s * e| ≤ 1 / 6 := by
    rw [abs_mul, abs_of_pos (show 0 < ζ by linarith)] at hY
    nlinarith [abs_nonneg ((1 - s) + s * e),
      mul_nonneg (abs_nonneg ((1 - s) + s * e)) (sub_nonneg.2 hG1)]
  obtain ⟨hq₀, hq₁⟩ := abs_le.1 hq
  have hs1 : 1 / 15 ≤ 1 - s := by nlinarith [(twistStage_mem (legProfile ζ)).1]
  have hs0 : 10 / 21 ≤ s := by nlinarith [(twistStage_mem (legProfile ζ)).1]
  have hp : p₀ ≤ legProfile ζ := not_lt.1 fun hlt => hs0.not_gt (hlow (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (a := legProfile ζ) (twistProfile_mem _).1]
    exact hlt))
  have hLp : 24 ≤ L * legProfile ζ :=
    ((div_le_iff₀ hp₀).1 hL).trans (mul_le_mul_of_nonneg_left hp hL0)
  have hbig : 25 ≤ G := le_trans (by linarith) (Real.add_one_le_exp (L * legProfile ζ))
  nlinarith [mul_le_mul hbig (mul_le_mul hs1 h.le (by norm_num) (by linarith))
    (by norm_num) (by positivity)]

/-! ### The turned legs in the ray frame -/

/-- A point of a small ball in the screen. -/
theorem abs_layerScreen_le (b : Bool) (p : ℝ × ℝ × ℝ) :
    |(layerScreen b p).1| ≤ 2 * ‖p‖ ∧
      |(layerScreen b p).2.1| ≤ 2 * ‖p‖ ∧
      |(layerScreen b p).2.2| ≤ 2 * ‖p‖ := by
  have h₁ : |p.1| ≤ ‖p‖ := by simpa using norm_fst_le p
  have h₂ : |p.2.1| ≤ ‖p‖ := by simpa using (norm_fst_le p.2).trans (norm_snd_le p)
  have h₃ : |p.2.2| ≤ ‖p‖ := by simpa using (norm_snd_le p.2).trans (norm_snd_le p)
  rw [abs_le] at h₁ h₂ h₃
  rw [layerScreen_apply]
  simp only [abs_le]
  cases b <;> simp [outward] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- A point of a straight part of a leg on the screen. -/
theorem layerScreen_smul_rayDir (b : Bool) (j : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 3)) :
    2 / 3 ≤ 1 + outward b * (layerScreen b (s • rayDir j)).1 ∧
      |(layerScreen b (s • rayDir j)).2.1| ≤ 1 / 3 ∧
      (layerScreen b (s • rayDir j)).2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) := by
  obtain ⟨h₀, h₁⟩ := hs
  simp only [abs_le, mem_Icc]
  cases b <;> fin_cases j <;>
    norm_num [layerScreen_apply, rayDir, isUpper, DualModel.side, outward] <;>
    (repeat' apply And.intro) <;> linarith

/-- **A viewed turning.**  For every small radius there is an upright turning under which, in the
ray frame of each triangle of its layer, each leg is seen immersed and framed to the viewer. -/
theorem eventually_exists_viewedTwist (above i : Bool) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ lam, 0 < lam ∧
      ∃ R : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ ℝ × ℝ × ℝ,
        IsUprightTwist above i K r lam R ∧
        (∀ p ∈ openTetrahedron, R p ∈ openTetrahedron) ∧
        (∀ q ∈ unitSquare, ∃ P W : ℝ,
          P = lam * (outward i * (3 * Real.sqrt 2 / 5)) * (q.1 - 1 / 2) ∧
          W = lam * (outward i / 10) * (q.2 - 1 / 2) + outward i * K * P ∧
          |P| ≤ 1 / 20 ∧ |W| ≤ 1 / 20 ∧
          layerScreen above (R (DualModel.square q)) = (0, P, W)) ∧
        ∀ {g : ℕ} (x : RegionIndex g), regionAbove x = above → ∀ τ : ℝ → ℝ,
          (∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), DifferentiableAt ℝ τ W ∧ deriv τ W ≠ 0) →
          ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
            let Φ := fun q => screenPoint x τ (layerScreen above (R q))
            (deriv (Φ ∘ leg j) t).2 ≠ 0 ∧ ∀ b : ℝ, 0 < b → ∀ c : ℝ,
              IsToViewer (deriv (Φ ∘ leg j) t)
                (b • fderiv ℝ Φ (leg j t) (legFraming j t) + c • deriv (Φ ∘ leg j) t) := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_eventually_isSeen above i hK
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / (100 * K)) (min (δ / 4) (1 / 100)) from
    lt_min (by positivity) (lt_min (by positivity) (by norm_num)))] with r ⟨hr0, hr⟩
  obtain ⟨hr₂, hr₃, hr₄⟩ :=
    (lt_min_iff.1 hr).imp le_of_lt fun h => (lt_min_iff.1 h).imp le_of_lt le_of_lt
  obtain ⟨L, ⟨⟨R, hR, htw⟩, hprof⟩, hseen, hclear, hL⟩ :=
    ((eventually_isCrossingTwist above i hK hr0).and
      (hsmall.and ((eventually_clear above i hK).and (eventually_gt_atTop (0 : ℝ))))).exists
  obtain ⟨hopen, hsq⟩ := screen_square_of_isCrossingTwist hK hr₂ (Real.exp_pos (-L)) htw
  have hRd : Differentiable ℝ R := htw.contDiff.differentiable (by simp)
  have hlegd : ∀ j t, HasDerivAt (leg j) (deriv (leg j) t) t := fun j t =>
    ((DualModel.contDiff_leg j).differentiable (by simp) t).hasDerivAt
  refine ⟨_, Real.exp_pos (-L), R, ⟨htw, fun j t ht h0 => ?_,
    fun j hj t ht => by rw [hR]; exact hclear j hj t ht,
    fun y hy => by rw [hR, twistFun_of_le hy]⟩, hopen, hsq, ?_⟩
  · obtain ⟨h, -⟩ := hseen j t ht 0 (by rw [abs_zero]; exact hδ.le)
    rw [shear_zero, ContinuousLinearMap.id_apply, ← hR] at h
    set v := fderiv ℝ R (leg j t) (deriv (leg j) t)
    have hd : HasDerivAt (fun t => poleScreen above i K (R (leg j t))) (poleScreen above i K v) t :=
      (((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (poleChart above i K : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)).hasFDerivAt.comp (leg j t)
          (hRd _).hasFDerivAt).comp_hasDerivAt t (hlegd j t)
    rw [hd.deriv] at h0
    simp only [poleScreen, Prod.mk_eq_zero] at h0
    refine h ?_
    rw [layerScreen_apply, Prod.mk_eq_zero]
    exact ⟨h0.1, by linear_combination h0.2 + outward i * K * h0.1⟩
  intro g x hx τ hτ j t ht Φ
  subst hx
  set p := leg j t with hp
  set q := layerScreen (regionAbove x) (R p) with hq
  set v := fderiv ℝ R p (deriv (leg j) t)
  set w := fderiv ℝ R p (legFraming j t)
  have hσ : |outward (regionAbove x)| = 1 := by cases regionAbove x <;> simp [outward]
  -- the place and the tilt
  obtain ⟨h₀, hP, hW, hv⟩ : 0 < 1 + outward (regionAbove x) * q.1 ∧
      |q.2.1| ≤ 1 + outward (regionAbove x) * q.1 ∧ q.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) ∧
      IsSeen (shear (outward (regionAbove x) * (q.2.1 / (1 + outward (regionAbove x) * q.1)))
          (layerScreen (regionAbove x) v))
        (shear (outward (regionAbove x) * (q.2.1 / (1 + outward (regionAbove x) * q.1)))
          (layerScreen (regionAbove x) w)) := by
    rcases lt_or_ge ‖R p‖ r with h | h
    · obtain ⟨hD, hP, hW⟩ := abs_layerScreen_le (regionAbove x) (R p)
      rw [← hq] at hD hP hW
      have hden : 98 / 100 ≤ 1 + outward (regionAbove x) * q.1 := by
        have : |outward (regionAbove x) * q.1| ≤ 2 / 100 := by
          rw [abs_mul, hσ, one_mul]
          linarith
        linarith [(abs_le.1 this).1]
      have hW' := abs_le.1 hW
      refine ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩, ?_⟩
      have := hseen j t ht (outward (regionAbove x) *
        (q.2.1 / (1 + outward (regionAbove x) * q.1))) (by
          have hpos : (0 : ℝ) < 1 + outward (regionAbove x) * q.1 := by linarith
          rw [abs_mul, hσ, one_mul, abs_div, abs_of_pos hpos,
            div_le_iff₀ hpos]
          nlinarith)
      simpa only [v, w, hp, hR] using this
    · rw [hR] at h
      have hpr := hprof _ h
      have hζ : 1 / 4 ≤ legDistance t := not_lt.1 fun hlt => by
        rw [twistProfile_of_le (norm_leg_lt j ht.1 (by linarith)).le] at hpr
        norm_num at hpr
      have e : R p = (Real.exp (L * (twistProfile ‖spaceEquiv p‖ - 1)) * legDistance t) •
          rayDir j := by
        rw [hR, twistFun_radial hpr, mul_smul]
        exact congrArg _ (leg_eq_ray j ht.1 hζ)
      set s := Real.exp (L * (twistProfile ‖spaceEquiv p‖ - 1)) * legDistance t with hs
      have hs' : s ∈ Icc (0 : ℝ) (1 / 3) := by
        refine ⟨mul_nonneg (Real.exp_pos _).le (by linarith), ?_⟩
        refine le_trans (mul_le_of_le_one_left (by linarith) (Real.exp_le_one_iff.2 ?_)) ?_
        · exact mul_nonpos_of_nonneg_of_nonpos hL.le
            (by linarith [(twistProfile_mem ‖spaceEquiv p‖).2])
        · simp only [legDistance]
          linarith [ht.2]
      obtain ⟨hD, hP, hW⟩ := layerScreen_smul_rayDir (regionAbove x) j hs'
      rw [← e, ← hq] at hD hP hW
      refine ⟨by linarith, by linarith, hW, ?_⟩
      simpa only [v, w, hp, hR] using isSeen_twistFun_of_ge j ht hL hpr _
  obtain ⟨hd, hview⟩ := isSeen_fderiv_screenPoint h₀ hP (hτ _ hW).1 (hτ _ hW).2 hv
  have hS := ((layerScreen (regionAbove x)).toContinuousLinearMap.hasFDerivAt.comp p
    (hRd p).hasFDerivAt)
  have hΦ : HasFDerivAt Φ ((fderiv ℝ (screenPoint x τ) q).comp
      ((layerScreen (regionAbove x) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp
        (fderiv ℝ R p))) p :=
    HasFDerivAt.comp (f := fun y => layerScreen (regionAbove x) (R y))
      (g := screenPoint x τ) p hd.hasFDerivAt hS
  rw [(hΦ.comp_hasDerivAt t (hlegd j t)).deriv, hΦ.fderiv]
  refine ⟨hview.1, fun b hb c => ?_⟩
  simpa [v, w] using (hview.smul_add one_ne_zero hb c).2

end FurtherProofs.Orbifold

end
