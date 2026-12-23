/-
An inserted birth gives a cancelling pair.
-/
import Canon.Lemmas.LinearAlgebra.LagrangianSignature
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Defs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.BirthCancel.Model

/-!
# An inserted birth gives a cancelling pair

In the band of an inserted birth the second function has exactly the two points `(±1, 0, 0)` of
the chart as critical points, of values `c ∓ 2 α / 3` and of consecutive indices, the number of
negative signs `s`, `s'` and one more.  For index one the two discs of the model, moved so that
their origins are the critical points, have boundaries which cross once in the level `c`.

## Main results

* `BordismPresentation.IsBirthOn.morseIndex_point`: the indices of the two points.
* `BordismPresentation.IsBirthOn.exists_discs`: the two discs.
* `BordismPresentation.IsBirthOn.exists_isCancellingPair`: the cancelling pair.
-/

open Set Filter Metric Function Canon.BirthModel
open scoped Manifold ContDiff Topology
open BordismPresentation.Surgery.BirthCancel

noncomputable section

namespace BordismPresentation

namespace Surgery.BirthCancel

/-- The exchange of the last two coordinates of the model space. -/
def swapSigns : Space ≃L[ℝ] Space :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)).toContinuousLinearEquiv

theorem swapSigns_apply (p : Space) (i : Fin 3) :
    swapSigns p i = p (Equiv.swap (1 : Fin 3) 2 i) := by
  simp [swapSigns, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem norm_swapSigns (p : Space) : ‖swapSigns p‖ = ‖p‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)).norm_map p

/-- The exchange carries the models of the signs `s`, `s'` to those of `s'`, `s`. -/
theorem flat_height_swapSigns (s s' : ℝ) (p : Space) :
    flat s' s (swapSigns p) = flat s s' p ∧
      height s' s 0 (swapSigns p) = height s s' 0 p := by
  have e0 : swapSigns p 0 = p 0 := by
    rw [swapSigns_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have e1 : swapSigns p 1 = p 2 := by rw [swapSigns_apply, Equiv.swap_apply_left]
  have e2 : swapSigns p 2 = p 1 := by rw [swapSigns_apply, Equiv.swap_apply_right]
  have ec : coeff 0 (swapSigns p) = coeff 0 p := by simp only [coeff, cutoff, norm_swapSigns]
  simp only [flat, height, ec, e0, e1, e2]
  constructor <;> ring

theorem swapSigns_axisPoint (u : ℝ) : swapSigns (axisPoint u) = axisPoint u := by
  ext i
  rw [swapSigns_apply]
  fin_cases i <;> simp [axisPoint, Equiv.swap_apply_of_ne_of_ne]

/-- The points `(±1, 0, 0)` of the model have norm one. -/
theorem norm_axisPoint {u : ℝ} (hu : u ^ 2 = 1) : ‖axisPoint u‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu]

/-- The discs of the model read on the plane, with origins at the critical points. -/
def planeDisc (d : ℂ → Space) (v : EuclideanSpace ℝ (Fin 2)) : Space :=
  d (centreShift (Complex.orthonormalBasisOneI.repr.symm v))

theorem contDiff_planeDisc {d : ℂ → Space} (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (planeDisc d) :=
  hd.comp (contDiff_centreShift.comp
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff)

/-- The derivative of a moved disc at the origin is injective if that of the disc at its centre
is. -/
theorem injective_fderiv_planeDisc {d : ℂ → Space} (hd : ContDiff ℝ ∞ d)
    (hi : Injective (fderiv ℝ d discCentre)) : Injective (fderiv ℝ (planeDisc d) 0) := by
  let e := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have h1 : HasFDerivAt centreShift (ContinuousLinearMap.id ℝ ℂ) (e 0) := by
    rw [map_zero, ← fderiv_centreShift_zero]
    exact (contDiff_centreShift.differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt d (fderiv ℝ d discCentre) (centreShift (e 0)) := by
    rw [map_zero, centreShift_zero]
    exact (hd.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (planeDisc d)
      ((fderiv ℝ d discCentre).comp ((ContinuousLinearMap.id ℝ ℂ).comp
        (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) 0 :=
    h2.comp 0 (h1.comp 0 e.hasFDerivAt)
  rw [h3.fderiv]
  exact hi.comp e.injective

/-- A coordinate which vanishes on a map vanishes on its derivative. -/
theorem fderiv_apply_eq_zero {d : EuclideanSpace ℝ (Fin 2) → Space} (hd : ContDiff ℝ ∞ d)
    {i : Fin 3} (h0 : ∀ z, d z i = 0) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ d 0 v i = 0 := by
  have h1 := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2))
    (hd.differentiable (by simp) _).hasFDerivAt
  have h2 := h1.fderiv
  rw [show ((EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ d) = fun _ => 0 from funext h0,
    fderiv_fun_const] at h2
  exact (DFunLike.congr_fun h2 v).symm

end Surgery.BirthCancel

namespace IsBirthOn

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Space H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G G' : M → ℝ} {s s' α c η : ℝ} {ψ : OpenPartialHomeomorph M Space}

/-- The signs of an inserted birth may be exchanged. -/
theorem swap (h : IsBirthOn I G G' s s' α c η ψ) :
    IsBirthOn I G G' s' s α c η (ψ.transHomeomorph swapSigns.toHomeomorph) where
  sq := h.sq'
  sq' := h.sq
  scale_pos := h.scale_pos
  isSmoothChart :=
    h.isSmoothChart.transHomeomorph _ swapSigns.contDiff swapSigns.symm.contDiff
  closedBall_subset := fun p hp => by
    refine h.closedBall_subset (mem_closedBall_zero_iff.2 ?_)
    rw [← norm_swapSigns]
    change ‖swapSigns (swapSigns.symm p)‖ ≤ 128
    rw [swapSigns.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hp
  eq_flat x hx := (h.eq_flat x hx).trans
    (congrArg (fun t => α * t + c) (flat_height_swapSigns s s' (ψ x)).1.symm)
  eq_height x hx := (h.eq_height x hx).trans
    (congrArg (fun t => α * t + c) (flat_height_swapSigns s s' (ψ x)).2.symm)
  eq_outside := h.eq_outside
  mem_band := h.mem_band
  regular_outside := h.regular_outside

variable (h : IsBirthOn I G G' s s' α c η ψ)
include h

/-- The two points of the birth are in the chart. -/
theorem axisPoint_mem_target {u : ℝ} (hu : u ^ 2 = 1) : axisPoint u ∈ ψ.target :=
  h.closedBall_subset (mem_closedBall_zero_iff.2 (by rw [norm_axisPoint hu]; norm_num))

/-- The value at a point of the birth. -/
theorem apply_point {u : ℝ} (hu : u ^ 2 = 1) :
    G' (ψ.symm (axisPoint u)) = c - 2 * α / 3 * u := by
  have ht := h.axisPoint_mem_target hu
  rw [h.eq_height _ (ψ.map_target ht), ψ.right_inv ht, height, coeff,
    cutoff_eq_one (by rw [norm_axisPoint hu]; norm_num)]
  simp [axisPoint]
  rcases sq_eq_one_iff.1 hu with rfl | rfl <;> ring

/-- The second function in the chart. -/
theorem comp_symm_eventuallyEq {y : Space} (hy : y ∈ ψ.target) :
    G' ∘ ψ.symm =ᶠ[𝓝 y] fun z => α * height s s' 0 z + c :=
  (ψ.open_target.eventually_mem hy).mono fun z hz => by
    simp [h.eq_height _ (ψ.map_target hz), ψ.right_inv hz]

/-- The derivative of the second function in the chart. -/
theorem fderiv_comp_symm {y : Space} (hy : y ∈ ψ.target) :
    fderiv ℝ (G' ∘ ψ.symm) y = α • fderiv ℝ (height s s' 0) y := by
  have hd : DifferentiableAt ℝ (height s s' 0) y :=
    (contDiff_height s s' 0).differentiable (by simp) _
  rw [(h.comp_symm_eventuallyEq hy).fderiv_eq,
    fderiv_fun_add (hd.const_mul α) (differentiableAt_const c), fderiv_const_mul hd]
  simp

/-- The second derivative of the second function in the chart, at a point of the birth. -/
theorem fderiv_fderiv_comp_symm {u : ℝ} (hu : u ^ 2 = 1) (v w : Space) :
    fderiv ℝ (fderiv ℝ (G' ∘ ψ.symm)) (axisPoint u) v w =
      2 * α * (u * (v 0 * w 0) + s * (v 1 * w 1) + s' * (v 2 * w 2)) := by
  have hev : fderiv ℝ (G' ∘ ψ.symm) =ᶠ[𝓝 (axisPoint u)]
      fun y => α • fderiv ℝ (height s s' 0) y :=
    (ψ.open_target.eventually_mem (h.axisPoint_mem_target hu)).mono fun y hy =>
      h.fderiv_comp_symm hy
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (height s s' 0)) (axisPoint u) :=
    (((contDiff_height s s' 0).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _
  rw [hev.fderiv_eq,
    show fderiv ℝ (fun y => α • fderiv ℝ (height s s' 0) y) (axisPoint u) =
      α • fderiv ℝ (fderiv ℝ (height s s' 0)) (axisPoint u) from
      (hd2.hasFDerivAt.const_smul α).fderiv, smul_apply, smul_apply,
    (fderiv_height_point s s' 0 hu).2, smul_eq_mul]
  ring

variable [IsManifold I ∞ M]

/-- In the chart the first function has no critical point. -/
theorem not_isCriticalPoint (hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G) {x : M}
    (hx : x ∈ ψ.source) : ¬Manifold.IsCriticalPoint I G x := by
  rw [h.isSmoothChart.isCriticalPoint_iff hG hx]
  intro h0
  have hev : G ∘ ψ.symm =ᶠ[𝓝 (ψ x)] fun z => α * flat s s' z + c :=
    (ψ.open_target.eventually_mem (ψ.map_source hx)).mono fun z hz => by
      simp [h.eq_flat _ (ψ.map_target hz), ψ.right_inv hz]
  have hd : DifferentiableAt ℝ (flat s s') (ψ x) := (contDiff_flat s s').differentiable (by simp) _
  rw [hev.fderiv_eq, fderiv_fun_add (hd.const_mul α) (differentiableAt_const c),
    fderiv_const_mul hd] at h0
  have e1 : HasDerivAt (fun r : ℝ => flat s s' (ψ x + r • EuclideanSpace.single (0 : Fin 3) 1))
      (ψ x 0 ^ 2 + 1) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => (ψ x 0 + r) ^ 3 / 3 + (ψ x 0 + r) +
        (s * ψ x 1 ^ 2 + s' * ψ x 2 ^ 2)) ((3 : ℕ) * (ψ x 0 + 0) ^ 2 * 1 / 3 + 1) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_add (ψ x 0)).pow 3).div_const 3).add
        ((hasDerivAt_id (0 : ℝ)).const_add (ψ x 0))).add_const _
    simpa [flat] using h1
  have e2 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add
      (ψ x)) (by simp))
  have e3 := e1.unique e2
  have h4 := DFunLike.congr_fun h0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  simp only [fderiv_fun_const, Pi.zero_apply, add_zero, smul_apply, zero_apply, smul_eq_mul,
    mul_eq_zero, h.scale_pos.ne', false_or] at h4
  simp only [one_smul] at e3
  rw [h4] at e3
  nlinarith

/-- In the chart the critical points of the second function are the two points. -/
theorem isCriticalPoint_iff (hG' : ContMDiff I 𝓘(ℝ, ℝ) ∞ G') {x : M}
    (hx : x ∈ ψ.source) : Manifold.IsCriticalPoint I G' x ↔
      ψ x = axisPoint 1 ∨ ψ x = axisPoint (-1) := by
  rw [h.isSmoothChart.isCriticalPoint_iff hG' hx, h.fderiv_comp_symm (ψ.map_source hx)]
  simp only [smul_eq_zero, h.scale_pos.ne', false_or]
  refine ⟨fun h0 => by_contra fun hne => ?_, ?_⟩
  · push Not at hne
    have := fderiv_height_field_pos h.sq h.sq' (left_mem_Icc.2 zero_le_one) hne.1 hne.2
    simp [h0] at this
  · rintro (e | e) <;> rw [e]
    exacts [(fderiv_height_point s s' 0 (one_pow 2)).1,
      (fderiv_height_point s s' 0 (by norm_num)).1]

/-- **The indices.**  The index of the point `(u, 0, 0)`, `u = ±1`, is the number of negative
signs among `u`, `s`, `s'`. -/
theorem morseIndex_point (hG' : ContMDiff I 𝓘(ℝ, ℝ) ∞ G') {u : ℝ} (hu : u ^ 2 = 1) :
    Manifold.morseIndexB I G' (ψ.symm (axisPoint u)) =
      (if u < 0 then 1 else 0) + (if s < 0 then 1 else 0) + if s' < 0 then 1 else 0 := by
  have ht := h.axisPoint_mem_target hu
  have hp := ψ.map_target ht
  have hc : Manifold.IsCriticalPoint I G' (ψ.symm (axisPoint u)) :=
    (h.isCriticalPoint_iff hG' hp).2 (by
      rw [ψ.right_inv ht]; rcases sq_eq_one_iff.1 hu with rfl | rfl <;> simp)
  rw [← Manifold.morseIndex_comp_of_isLocalDiffeomorphAt
    (h.isSmoothChart.isLocalDiffeomorphAt_symm ht) hG'.contMDiffAt hc
    BoundarylessManifold.isInteriorPoint (h.isSmoothChart.isInteriorPoint hp),
    Manifold.morseIndex_eq_sigNeg_fderiv,
    QuadraticForm.sigNeg_eq_card_of_span (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ))]
  · have ha := h.scale_pos
    simp only [LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, h.fderiv_fderiv_comp_symm hu,
      Finset.card_filter, Fin.sum_univ_three]
    rcases sq_eq_one_iff.1 hu with rfl | rfl <;> rcases sq_eq_one_iff.1 h.sq with rfl | rfl <;>
      rcases sq_eq_one_iff.1 h.sq' with rfl | rfl <;>
      simp [show ¬(2 * α < 0) by linarith, show ¬((1 : ℝ) < 0) by norm_num, ha]
  · intro i j hij
    simp only [QuadraticMap.polar, LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, h.fderiv_fderiv_comp_symm hu]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)
  · intro x
    refine ⟨fun i => x i, ?_⟩
    rw [show x - ∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ) = 0 from by
      ext l; fin_cases l <;> simp [Fin.sum_univ_three]]
    exact Submodule.zero_mem _

omit [IsManifold I ∞ M] in
/-- Near a point outside the closed ball of radius `46` the two functions agree. -/
theorem eventuallyEq [T2Space M] {x : M} (hx : x ∉ ψ.symm '' closedBall 0 46) :
    G' =ᶠ[𝓝 x] G := by
  have hK : IsClosed (ψ.symm '' closedBall 0 46) :=
    ((isCompact_closedBall (0 : Space) 46).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans h.closedBall_subset))).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
  by_cases hys : y ∈ ψ.source
  · rw [h.eq_height y hys, h.eq_flat y hys, height_zero_eq_flat]
    have h46 : (46 : ℝ) ≤ ‖ψ y‖ := (lt_of_not_ge fun hle =>
      hy ⟨ψ y, mem_closedBall_zero_iff.2 hle, ψ.left_inv hys⟩).le
    nlinarith
  · exact h.eq_outside y hys

/-- The critical points of the second function in the band are the two points. -/
theorem isCriticalPoint_iff_band [T2Space M] (hG' : ContMDiff I 𝓘(ℝ, ℝ) ∞ G') {x : M}
    (hx : G' x ∈ Icc (c - η) (c + η)) :
    Manifold.IsCriticalPoint I G' x ↔ x = ψ.symm (axisPoint 1) ∨ x = ψ.symm (axisPoint (-1)) := by
  by_cases hxs : x ∈ ψ.source
  · have key : ∀ u : ℝ, u ^ 2 = 1 → (ψ x = axisPoint u ↔ x = ψ.symm (axisPoint u)) := fun u hu =>
      ⟨fun e => by rw [← e, ψ.left_inv hxs],
        fun e => by rw [e, ψ.right_inv (h.axisPoint_mem_target hu)]⟩
    rw [h.isCriticalPoint_iff hG' hxs, key 1 (one_pow 2), key (-1) (by norm_num)]
  · have hev : G' =ᶠ[𝓝 x] G := h.eventuallyEq fun ⟨y, hy, hyx⟩ =>
      hxs (hyx ▸ ψ.map_target (h.closedBall_subset
        (closedBall_subset_closedBall (by norm_num) hy)))
    constructor
    · intro hc
      refine absurd ?_ (h.regular_outside x hxs (hev.eq_of_nhds ▸ hx))
      exact ⟨hc.1.congr_of_eventuallyEq hev.symm, hev.symm.mfderiv_eq.trans hc.2⟩
    · rintro (rfl | rfl) <;>
        exact absurd (ψ.map_target (h.axisPoint_mem_target (by norm_num))) hxs

end IsBirthOn

namespace IsBirthOn

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Space H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G G' : M → ℝ} {s s' α c η : ℝ} {ψ : OpenPartialHomeomorph M Space}

/-- The second derivative along a disc with origin at a point of the birth. -/
theorem fderiv_fderiv_disc (h : IsBirthOn I G G' s s' α c η ψ) {u : ℝ} (hu : u ^ 2 = 1)
    {d : EuclideanSpace ℝ (Fin 2) → Space} (hd : ContDiff ℝ ∞ d) (hd0 : d 0 = axisPoint u)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (G' ∘ fun z => ψ.symm (d z))) 0 v v =
      2 * α * (u * fderiv ℝ d 0 v 0 ^ 2 + s * fderiv ℝ d 0 v 1 ^ 2 +
        s' * fderiv ℝ d 0 v 2 ^ 2) := by
  have ht := h.axisPoint_mem_target hu
  have hg : ContDiffAt ℝ 2 (G' ∘ ψ.symm) (d 0) := by
    rw [hd0]
    exact (((contDiffAt_const.mul (contDiff_height s s' 0).contDiffAt).add contDiffAt_const
      ).congr_of_eventuallyEq (h.comp_symm_eventuallyEq ht)).of_le (by norm_cast)
  have h0 : fderiv ℝ (G' ∘ ψ.symm) (d 0) = 0 := by
    rw [hd0, h.fderiv_comp_symm ht, (fderiv_height_point s s' 0 hu).1, smul_zero]
  rw [show (G' ∘ fun z => ψ.symm (d z)) = (G' ∘ ψ.symm) ∘ d from rfl,
    SecondDerivative.fderiv_fderiv_comp (hd.contDiffAt.of_le (by norm_cast)) hg h0 v v, hd0,
    h.fderiv_fderiv_comp_symm hu]
  ring

/-- **The two discs** of an inserted birth with the signs `1`, `-1`. -/
theorem exists_discs (h : IsBirthOn I G G' 1 (-1) α c η ψ) :
    ∃ σ τ : EuclideanSpace ℝ (Fin 2) → M,
      ContMDiff (𝓡 2) I ∞ σ ∧ ContMDiff (𝓡 2) I ∞ τ ∧
      σ 0 = ψ.symm (axisPoint 1) ∧ τ 0 = ψ.symm (axisPoint (-1)) ∧
      (∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (G' ∘ σ)) 0 v v) ∧
      (∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ (G' ∘ τ)) 0 v v < 0) ∧
      InjOn σ (closedBall 0 1) ∧ InjOn τ (closedBall 0 1) ∧
      (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, v ≠ 0 →
        G' (ψ.symm (axisPoint 1)) < G' (σ v) ∧ G' (σ v) < c) ∧
      (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, v ≠ 0 →
        c < G' (τ v) ∧ G' (τ v) < G' (ψ.symm (axisPoint (-1)))) ∧
      (∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G' (σ v) = c ∧ G' (τ v) = c) ∧
      Surface.CrossOnce ((Subtype.val : {x // G' x = c} → M) ⁻¹' (σ '' sphere 0 1))
        (Subtype.val ⁻¹' (τ '' sphere 0 1)) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hmem : ∀ v, planeDisc upperDisc v ∈ ψ.target ∧ planeDisc lowerDisc v ∈ ψ.target :=
    fun v => ⟨h.closedBall_subset (mem_closedBall_zero_iff.2 (by
      simp only [planeDisc]; linarith [norm_upperDisc_le (centreShift (e v))])),
      h.closedBall_subset (mem_closedBall_zero_iff.2 (by
      simp only [planeDisc]; linarith [norm_lowerDisc_le (centreShift (e v))]))⟩
  have hval : ∀ y ∈ ψ.target, G' (ψ.symm y) = α * height 1 (-1) 0 y + c := fun y hy => by
    rw [h.eq_height _ (ψ.map_target hy), ψ.right_inv hy]
  have hu₀ : planeDisc upperDisc 0 = axisPoint 1 := by
    simp [planeDisc, centreShift_zero, upperDisc_discCentre]
  have hl₀ : planeDisc lowerDisc 0 = axisPoint (-1) := by
    simp [planeDisc, centreShift_zero, lowerDisc_discCentre]
  have hsphere : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 → ∃ z : Circle,
      planeDisc upperDisc v = upperDisc z ∧ planeDisc lowerDisc v = lowerDisc z := fun v hv =>
    ⟨⟨e v, mem_sphere_zero_iff_norm.2 ((e.norm_map v).trans hv)⟩, by
      simp only [planeDisc]
      rw [centreShift_circle ((e.norm_map v).trans hv)]
      exact ⟨rfl, rfl⟩⟩
  have hcs : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 1 →
      ‖centreShift (e v)‖ < 1 ∧ (v ≠ 0 → centreShift (e v) ≠ discCentre) := fun v hv =>
    ⟨norm_centreShift_lt ((e.norm_map v).trans_lt hv), fun hv0 he => hv0 <| e.injective <| by
      rw [map_zero]
      exact injOn_centreShift (mem_closedBall_zero_iff.2 ((e.norm_map v).trans_lt hv).le)
        (mem_closedBall_self zero_le_one) (he.trans centreShift_zero.symm)⟩
  have hinj : ∀ (σ : ℝ) (i : Fin 3), σ ^ 2 = 1 → i ≠ 0 →
      InjOn (fun v => planeDisc (ovalDisc σ i) v) (closedBall 0 1) :=
    fun σ i hσ hi v hv w hw h' => by
    rw [mem_closedBall_zero_iff] at hv hw
    have hv' := mem_closedBall_zero_iff.2 ((e.norm_map v).trans_le hv)
    have hw' := mem_closedBall_zero_iff.2 ((e.norm_map w).trans_le hw)
    exact e.injective (injOn_centreShift hv' hw' (injOn_ovalDisc hσ hi
      (mem_closedBall_zero_iff.2 (norm_centreShift_le (mem_closedBall_zero_iff.1 hv')))
      (mem_closedBall_zero_iff.2 (norm_centreShift_le (mem_closedBall_zero_iff.1 hw'))) h'))
  have hlt : ∀ z : ℂ, ‖z‖ < 1 → height 1 (-1) 0 (upperDisc z) < 0 := fun z hz => by
    rw [upperDisc, height_ovalDisc (by norm_num) (Or.inl ⟨rfl, rfl⟩) z, one_mul,
      squash_eq_self (by nlinarith [norm_nonneg z])]
    exact mul_neg_of_pos_of_neg
      (ovalWidth_pos (((Complex.abs_re_le_norm z).trans hz.le).trans (by norm_num)))
      (by nlinarith [norm_nonneg z])
  refine ⟨fun v => ψ.symm (planeDisc upperDisc v), fun v => ψ.symm (planeDisc lowerDisc v),
    h.isSmoothChart.contMDiffOn_symm.comp_contMDiff
      (contDiff_planeDisc contDiff_upperDisc).contMDiff (fun v => (hmem v).1),
    h.isSmoothChart.contMDiffOn_symm.comp_contMDiff
      (contDiff_planeDisc contDiff_lowerDisc).contMDiff (fun v => (hmem v).2),
    by simp only [hu₀], by simp only [hl₀], fun v hv => ?_, fun v hv => ?_,
    fun v hv w hw e' => hinj 1 1 (by norm_num) (by decide) hv hw
      (ψ.symm.injOn (hmem v).1 (hmem w).1 e'),
    fun v hv w hw e' => hinj (-1) 2 (by norm_num) (by decide) hv hw
      (ψ.symm.injOn (hmem v).2 (hmem w).2 e'),
    fun v hv hv0 => ?_, fun v hv hv0 => ?_, fun v hv => ?_, ?_⟩
  · rw [h.fderiv_fderiv_disc (one_pow 2) (contDiff_planeDisc contDiff_upperDisc) hu₀,
      fderiv_apply_eq_zero (contDiff_planeDisc contDiff_upperDisc) (fun z => upperDisc_two _)]
    set w := fderiv ℝ (planeDisc upperDisc) 0 v
    have hw : w ≠ 0 := fun h' => hv (injective_fderiv_planeDisc contDiff_upperDisc
      (fderiv_ovalDisc_injective (by norm_num) (by decide) norm_discCentre_lt.le)
      (h'.trans (map_zero _).symm))
    have h2 : w 2 = 0 :=
      fderiv_apply_eq_zero (contDiff_planeDisc contDiff_upperDisc) (fun z => upperDisc_two _) v
    have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
      have : 0 < ‖w‖ ^ 2 := by positivity
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h2] using this
    nlinarith [h.scale_pos]
  · rw [h.fderiv_fderiv_disc (by norm_num) (contDiff_planeDisc contDiff_lowerDisc) hl₀,
      fderiv_apply_eq_zero (contDiff_planeDisc contDiff_lowerDisc) (fun z => lowerDisc_one _)]
    set w := fderiv ℝ (planeDisc lowerDisc) 0 v
    have hw : w ≠ 0 := fun h' => hv (injective_fderiv_planeDisc contDiff_lowerDisc
      (fderiv_ovalDisc_injective (by norm_num) (by decide) norm_discCentre_lt.le)
      (h'.trans (map_zero _).symm))
    have h1 : w 1 = 0 :=
      fderiv_apply_eq_zero (contDiff_planeDisc contDiff_lowerDisc) (fun z => lowerDisc_one _) v
    have hpos : 0 < w 0 ^ 2 + w 2 ^ 2 := by
      have : 0 < ‖w‖ ^ 2 := by positivity
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1] using this
    nlinarith [h.scale_pos]
  · obtain ⟨hn, hne⟩ := hcs v (mem_ball_zero_iff.1 hv)
    rw [hval _ (hmem v).1, h.apply_point (one_pow 2)]
    change _ < α * height 1 (-1) 0 (upperDisc (centreShift (e v))) + c ∧
      α * height 1 (-1) 0 (upperDisc (centreShift (e v))) + c < c
    exact ⟨by nlinarith [neg_two_thirds_lt_height_upperDisc hn.le (hne hv0), h.scale_pos],
      by nlinarith [hlt _ hn, h.scale_pos]⟩
  · obtain ⟨hn, hne⟩ := hcs v (mem_ball_zero_iff.1 hv)
    have e1 : height 1 (-1) 0 (planeDisc lowerDisc v) =
        -height 1 (-1) 0 (upperDisc (centreShift (e v))) := by
      simp only [planeDisc]
      rw [lowerDisc_eq, height_flip]
    rw [hval _ (hmem v).2, h.apply_point (by norm_num), e1]
    exact ⟨by nlinarith [hlt _ hn, h.scale_pos],
      by nlinarith [neg_two_thirds_lt_height_upperDisc hn.le (hne hv0), h.scale_pos]⟩
  · obtain ⟨z, hz, hz'⟩ := hsphere v (mem_sphere_zero_iff_norm.1 hv)
    simp only
    rw [hval _ (hmem v).1, hval _ (hmem v).2, hz, hz', height_upperDisc_circle,
      height_lowerDisc_circle, mul_zero, zero_add]
    exact ⟨rfl, rfl⟩
  have hsub : modelLevel ⊆ ψ.target := fun p hp =>
    h.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith [hp.1]))
  let j : modelLevel → {x : M // G' x = c} := fun p => ⟨ψ.symm p, by
    rw [hval _ (hsub p.2), p.2.2, mul_zero, zero_add]⟩
  have hj : Topology.IsOpenEmbedding j := by
    refine ⟨Topology.IsEmbedding.codRestrict
      (Topology.IsEmbedding.subtypeVal.comp (ψ.symm.toHomeomorphSourceTarget.isEmbedding.comp
        (Topology.IsEmbedding.inclusion hsub))) {x | G' x = c} (fun p => (j p).2), ?_⟩
    have hr : range j = Subtype.val ⁻¹' (ψ.source ∩ ψ ⁻¹' ball 0 32) := by
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨p, hp⟩
        obtain rfl : ψ.symm p = x := congrArg Subtype.val hp
        refine ⟨ψ.map_target (hsub p.2), ?_⟩
        rw [mem_preimage, ψ.right_inv (hsub p.2), mem_ball_zero_iff]
        exact p.2.1
      · rintro ⟨hxs, hxn⟩
        have e' := h.eq_height x hxs
        rw [hx] at e'
        exact ⟨⟨ψ x, mem_ball_zero_iff.1 hxn,
          (mul_eq_zero.1 (by linarith : α * height 1 (-1) 0 (ψ x) = 0)).resolve_left
            h.scale_pos.ne'⟩, Subtype.ext (ψ.left_inv hxs)⟩
    rw [hr]
    exact (ψ.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val
  have himage : ∀ (d : ℂ → Space) (O : Circle → modelLevel), (∀ z, (O z : Space) = d z) →
      (Subtype.val : {x // G' x = c} → M) ⁻¹' ((fun v => ψ.symm (planeDisc d v)) '' sphere 0 1) =
        j '' range O := by
    intro d O hO
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hn := (e.norm_map v).trans (mem_sphere_zero_iff_norm.1 hv)
      refine ⟨O ⟨e v, mem_sphere_zero_iff_norm.2 hn⟩, mem_range_self _, Subtype.ext ?_⟩
      simp only [j, planeDisc]
      rw [centreShift_circle hn]
      exact congrArg ψ.symm (hO _)
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      refine ⟨e.symm z, mem_sphere_zero_iff_norm.2 ((e.symm.norm_map _).trans (Circle.norm_coe z)),
        ?_⟩
      rw [← congrArg Subtype.val hz]
      simp only [j, hO, planeDisc]
      rw [show Complex.orthonormalBasisOneI.repr.symm (e.symm z) = (z : ℂ) from
        e.apply_symm_apply _, centreShift_circle (Circle.norm_coe z)]
  rw [himage _ upperOval fun z => rfl, himage _ lowerOval fun z => rfl]
  exact crossOnce_ovals.image hj

variable [IsManifold I ∞ M] [T2Space M]

/-- **An inserted birth gives a cancelling pair.** -/
theorem exists_isCancellingPair (h : IsBirthOn I G G' s s' α c η ψ)
    (hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G) (hG' : ContMDiff I 𝓘(ℝ, ℝ) ∞ G') :
    ∃ p q k, IsCancellingPair I G G' p q c η k := by
  refine ⟨ψ.symm (axisPoint 1), ψ.symm (axisPoint (-1)),
    (if s < 0 then 1 else 0) + (if s' < 0 then 1 else 0),
    { eventuallyEq := fun x hx => h.eventuallyEq fun ⟨y, hy, hyx⟩ => ?_
      regular := fun x hx => ?_
      critical_iff := fun x hx => h.isCriticalPoint_iff_band hG' hx
      low := ?_
      high := ?_
      index_low := by rw [h.morseIndex_point hG' (one_pow 2)]; simp
      index_high := by rw [h.morseIndex_point hG' (by norm_num)]; simp; ring
      discs := fun hk => ?_ }⟩
  · have hxs : x ∈ ψ.source := hyx ▸ ψ.map_target
      (h.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy))
    rcases hx with hx | hx
    exacts [hx (h.mem_band x hxs).1, hx (h.mem_band x hxs).2]
  · by_cases hxs : x ∈ ψ.source
    exacts [h.not_isCriticalPoint hG hxs, h.regular_outside x hxs hx]
  · have ht := ψ.map_target (h.axisPoint_mem_target (one_pow 2))
    refine ⟨(h.mem_band _ ht).2.1, ?_⟩
    rw [h.apply_point (one_pow 2)]
    linarith [h.scale_pos]
  · have ht := ψ.map_target (h.axisPoint_mem_target (u := -1) (by norm_num))
    refine ⟨?_, (h.mem_band _ ht).2.2⟩
    rw [h.apply_point (by norm_num)]
    linarith [h.scale_pos]
  · rcases sq_eq_one_iff.1 h.sq with rfl | rfl <;> rcases sq_eq_one_iff.1 h.sq' with rfl | rfl <;>
      norm_num at hk
    · exact h.exists_discs
    · have e : ∀ u, (ψ.transHomeomorph swapSigns.toHomeomorph).symm (axisPoint u) =
          ψ.symm (axisPoint u) := fun u =>
        congrArg ψ.symm (swapSigns.symm_apply_eq.2 (swapSigns_axisPoint u).symm)
      have := h.swap.exists_discs
      rwa [e, e] at this

end IsBirthOn

end BordismPresentation
