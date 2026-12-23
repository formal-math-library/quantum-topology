import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Shrink

/-!
# Zooming rows and a function at a point

A family of maps smooth along fibres on an open set star-shaped about the origin, rescaled to
`s⁻¹ (T (s y) - T 0)`, extends over `s = 0` by the derivative at the origin, as the rescaled
functions `s⁻² (f (s y) - f 0)` at a critical point extend by half the second derivative.  Both are
homogeneous in the point and the scale, and so is the derivative of the second.

## Main definitions

* `CobordismGeneral.Generation.rowZoom`: the rescaled maps.

## Main results

* `CobordismGeneral.Generation.smul_rowZoom`, `rowZoom_zero`, `rowZoom_smul`.
* `CobordismGeneral.Generation.isSmoothAlongFibres_rowZoom`, `fibreDeriv_rowZoom`.
* `CobordismGeneral.Generation.fibreDeriv_zoom`, `fibreDeriv_zoom_at_zero`, `fibreDeriv_zoom_smul`.
* `CobordismGeneral.Generation.fibreDeriv_fibreDeriv_zoom_of_mem`: second derivatives at every
  scale.
-/

open Set Filter Function Canon.Bordism MeasureTheory
open CobordismLow.DimensionTwo (zoom zoom_zero sq_mul_zoom_of_mem isSmoothAlongFibres_zoom_of_mem
  isSmoothAlongFibres_unitIntegral_of_mem)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {P : Type*}

/-- The maps rescaled about the origin. -/
def rowZoom (T : E × P → G) (q : E × (P × ℝ)) : G :=
  ∫ u in (0 : ℝ)..1, fibreDeriv T ((q.2.2 * u) • q.1, q.2.1) q.1

/-- The rescaled maps at a multiple of a point. -/
theorem rowZoom_smul (T : E × P → G) (w : E) (p : P) (x t : ℝ) :
    rowZoom T (t • w, p, x) = t • rowZoom T (w, p, x * t) := by
  simp only [rowZoom, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [map_smul, smul_smul]
  rw [show x * u * t = x * t * u by ring]

/-- At scale zero the rescaled maps are the derivative at the origin. -/
theorem rowZoom_zero [CompleteSpace G] (T : E × P → G) (y : E) (p : P) :
    rowZoom T (y, p, 0) = fibreDeriv T (0, p) y := by
  simp [rowZoom]

variable [TopologicalSpace P] {T : E × P → G} {f : E × P → ℝ} {D : Set (E × P)} (hD : IsOpen D)
  (hstar : ∀ q ∈ D, ∀ u ∈ Icc (0 : ℝ) 1, (u • q.1, q.2) ∈ D)

include hD hstar in
/-- The rescaled maps are smooth along fibres where the rescaled point is in the domain. -/
theorem isSmoothAlongFibres_rowZoom (hT : IsSmoothAlongFibres T D) :
    IsSmoothAlongFibres (rowZoom T) {q | (q.2.2 • q.1, q.2.1) ∈ D} := by
  have hs : IsSmoothAlongFibres (fun q : E × ((P × ℝ) × ℝ) ↦ (q.2.1.2 * q.2.2) • q.1) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : E × ℝ ↦ z.2 • z.1)
      (contDiff_snd.smul contDiff_fst)
      (by fun_prop : Continuous fun r : (P × ℝ) × ℝ ↦ r.1.2 * r.2) univ
  set V : Set (E × ((P × ℝ) × ℝ)) := {q | ((q.2.1.2 * q.2.2) • q.1, q.2.1.1) ∈ D}
  have hV : IsOpen V := hD.preimage (by fun_prop)
  have hd : IsSmoothAlongFibres
      (fun q : E × ((P × ℝ) × ℝ) ↦ fibreDeriv T ((q.2.1.2 * q.2.2) • q.1, q.2.1.1)) V :=
    ((hT.fibreDeriv hD).pullback (continuous_fst.comp continuous_fst)).comp
      (hs.mono (subset_univ _)) hV (hD.preimage (by fun_prop)) fun q hq ↦ hq
  refine isSmoothAlongFibres_unitIntegral_of_mem
    (f := fun q : E × ((P × ℝ) × ℝ) ↦ fibreDeriv T ((q.2.1.2 * q.2.2) • q.1, q.2.1.1) q.1)
    hV ?_ (hD.preimage (by fun_prop)) fun q hq u hu ↦ ?_
  · exact IsSmoothAlongFibres.comp_contDiff (g := fun z : (E →L[ℝ] G) × E ↦ z.1 z.2)
      (contDiff_fst.clm_apply contDiff_snd)
      (hd.prodMk (IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id)) hV
  · change ((q.2.2 * u) • q.1, q.2.1) ∈ D
    rw [mul_comm, mul_smul]
    exact hstar _ hq u hu

include hD in
/-- Rescaling recovers a family of maps on the segment from the origin. -/
theorem smul_rowZoom [CompleteSpace G] (hT : IsSmoothAlongFibres T D) {p : P} {y : E} {s : ℝ}
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1, ((s * u) • y, p) ∈ D) :
    s • rowZoom T (y, p, s) = T (s • y, p) - T (0, p) := by
  have h₁ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ T ((s * u) • y, p))
      (s • fibreDeriv T ((s * u) • y, p) y) u := fun u hu ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ (s * u) • y) (s • y) u := by
      simpa using ((hasDerivAt_id u).const_mul s).smul_const y
    have h := HasFDerivAt.comp_hasDerivAt (l := fun e ↦ T (e, p)) u (hT.hasFDerivAt (hseg u hu)) hd
    rwa [map_smul] at h
  have hc : ContinuousOn (fun u : ℝ ↦ s • fibreDeriv T ((s * u) • y, p) y) (Icc 0 1) :=
    continuousOn_const.smul (((hT.fibreDeriv hD).continuousOn.comp
      (Continuous.continuousOn (by fun_prop)) hseg).clm_apply continuousOn_const)
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ h₁ u (hI ▸ hu)) ((hI.symm ▸ hc).intervalIntegrable)
  rw [intervalIntegral.integral_smul] at h
  simpa [rowZoom] using h

include hD hstar in
/-- The derivative of the rescaled maps is that of the maps at the rescaled point. -/
theorem fibreDeriv_rowZoom [CompleteSpace G] (hT : IsSmoothAlongFibres T D) {p : P} {y : E}
    {s : ℝ} (hy : (s • y, p) ∈ D) :
    fibreDeriv (rowZoom T) (y, p, s) = fibreDeriv T (s • y, p) := by
  change fderiv ℝ (fun e ↦ rowZoom T (e, p, s)) y = _
  rcases eq_or_ne s 0 with rfl | hs
  · rw [funext fun e ↦ rowZoom_zero T e p, zero_smul]
    exact (fibreDeriv T (0, p)).fderiv
  have hev : (fun e ↦ rowZoom T (e, p, s)) =ᶠ[𝓝 y] fun e ↦ s⁻¹ • (T (s • e, p) - T (0, p)) := by
    have hc : Continuous fun e : E ↦ (s • e, p) := by fun_prop
    filter_upwards [(hD.preimage hc).mem_nhds hy] with e he
    rw [← smul_rowZoom hD hT fun u hu ↦ ?_, inv_smul_smul₀ hs]
    rw [mul_comm, mul_smul]
    exact hstar _ he u hu
  have h₁ : HasFDerivAt (fun e : E ↦ T (s • e, p))
      ((fibreDeriv T (s • y, p)).comp (s • ContinuousLinearMap.id ℝ E)) y :=
    HasFDerivAt.comp (g := fun e ↦ T (e, p)) y (hT.hasFDerivAt hy)
      ((hasFDerivAt_id y).const_smul s)
  rw [hev.fderiv_eq,
    show fderiv ℝ (fun e ↦ s⁻¹ • (T (s • e, p) - T (0, p))) y = _ from
      ((h₁.sub_const _).const_smul s⁻¹).fderiv]
  ext v
  simp [hs]

/-- At scale zero the derivative of the rescaled functions is the second derivative at the
origin. -/
theorem fibreDeriv_zoom_at_zero (hf : IsSmoothAlongFibres f D) {p : P}
    (h0 : ((0 : E), p) ∈ D) (y : E) :
    fibreDeriv (zoom f) (y, p, 0) = fibreDeriv (fibreDeriv f) (0, p) y := by
  have hsymm : ∀ v w, fibreDeriv (fibreDeriv f) (0, p) v w = fibreDeriv (fibreDeriv f) (0, p) w v :=
    fun v w ↦ ((hf.1 (0, p) h0).isSymmSndFDerivAt (by simp; decide)).eq v w
  have h₁ := (((fibreDeriv (fibreDeriv f) (0, p)).hasFDerivAt (x := y)).clm_apply
    (hasFDerivAt_id y)).const_mul (2⁻¹ : ℝ)
  change fderiv ℝ (fun e ↦ zoom f (e, p, 0)) y = _
  rw [funext fun e ↦ zoom_zero (f := f) (p := p) e]
  refine h₁.fderiv.trans ?_
  ext v
  simp [hsymm v y]
  ring

include hD hstar in
/-- The derivative of the rescaled functions at a scale which is not zero. -/
theorem fibreDeriv_zoom (hf : IsSmoothAlongFibres f D) {p : P}
    (hc : fibreDeriv f (0, p) = 0) {y : E} {s : ℝ} (hs : s ≠ 0) (hy : (s • y, p) ∈ D) :
    fibreDeriv (zoom f) (y, p, s) = s⁻¹ • fibreDeriv f (s • y, p) := by
  change fderiv ℝ (fun e ↦ zoom f (e, p, s)) y = _
  have hev : (fun e ↦ zoom f (e, p, s)) =ᶠ[𝓝 y]
      fun e ↦ (s ^ 2)⁻¹ * (f (s • e, p) - f (0, p)) := by
    have hcs : Continuous fun e : E ↦ (s • e, p) := by fun_prop
    filter_upwards [(hD.preimage hcs).mem_nhds hy] with e he
    rw [← sq_mul_zoom_of_mem hD hf hc (fun u hu ↦ ?_), inv_mul_cancel_left₀ (pow_ne_zero 2 hs)]
    rw [mul_comm, mul_smul]
    exact hstar _ he u hu
  have h₁ : HasFDerivAt (fun e : E ↦ f (s • e, p))
      ((fibreDeriv f (s • y, p)).comp (s • ContinuousLinearMap.id ℝ E)) y :=
    HasFDerivAt.comp (g := fun e ↦ f (e, p)) y (hf.hasFDerivAt hy)
      ((hasFDerivAt_id y).const_smul s)
  rw [hev.fderiv_eq,
    show fderiv ℝ (fun e ↦ (s ^ 2)⁻¹ * (f (s • e, p) - f (0, p))) y = _ from
      ((h₁.sub_const (f (0, p))).const_mul (s ^ 2)⁻¹).fderiv]
  ext v
  simp [smul_eq_mul]
  field_simp

include hD hstar in
-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3 in
/-- The second derivatives of the rescaled functions are those of the function at the rescaled
point, at every scale. -/
theorem fibreDeriv_fibreDeriv_zoom_of_mem (hf : IsSmoothAlongFibres f D) {p : P}
    (hc : fibreDeriv f (0, p) = 0) {y : E} {r : ℝ} (hy : (r • y, p) ∈ D) :
    fibreDeriv (fibreDeriv (zoom f)) (y, p, r) = fibreDeriv (fibreDeriv f) (r • y, p) := by
  change fderiv ℝ (fun e ↦ fibreDeriv (zoom f) (e, p, r)) y = _
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_smul] at hy ⊢
    rw [funext fun e ↦ fibreDeriv_zoom_at_zero hf hy e]
    exact (fibreDeriv (fibreDeriv f) (0, p)).fderiv
  have hev : (fun e ↦ fibreDeriv (zoom f) (e, p, r)) =ᶠ[𝓝 y]
      fun e ↦ r⁻¹ • fibreDeriv f (r • e, p) := by
    have hcs : Continuous fun e : E ↦ (r • e, p) := by fun_prop
    filter_upwards [(hD.preimage hcs).mem_nhds hy] with e he
    exact fibreDeriv_zoom hD hstar hf hc hr he
  have hd : HasFDerivAt (fun e ↦ fibreDeriv f (r • e, p))
      ((fibreDeriv (fibreDeriv f) (r • y, p)).comp (r • ContinuousLinearMap.id ℝ E)) y :=
    HasFDerivAt.comp (g := fun e ↦ fibreDeriv f (e, p)) y ((hf.fibreDeriv hD).hasFDerivAt hy)
      ((hasFDerivAt_id y).const_smul r)
  rw [hev.fderiv_eq,
    show fderiv ℝ (fun e ↦ r⁻¹ • fibreDeriv f (r • e, p)) y = _ from (hd.const_smul r⁻¹).fderiv]
  ext v w
  simp [hr]

include hD hstar in
/-- The derivative of the rescaled functions at a multiple of a point. -/
theorem fibreDeriv_zoom_smul (hf : IsSmoothAlongFibres f D) {p : P}
    (hc : fibreDeriv f (0, p) = 0) (h0 : ((0 : E), p) ∈ D) {w : E} {x t : ℝ}
    (hw : ((x * t) • w, p) ∈ D) :
    fibreDeriv (zoom f) (t • w, p, x) = t • fibreDeriv (zoom f) (w, p, x * t) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_mul, fibreDeriv_zoom_at_zero hf h0, fibreDeriv_zoom_at_zero hf h0, map_smul]
  rw [fibreDeriv_zoom hD hstar hf hc hx (by rwa [smul_smul]), smul_smul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hc]
  rw [fibreDeriv_zoom hD hstar hf hc (mul_ne_zero hx ht) hw, smul_smul]
  congr 1
  field_simp

end CobordismGeneral.Generation
