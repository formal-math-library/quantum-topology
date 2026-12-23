/-
Shifts of the thickened collar as moves which fix the wall.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Straighten.CollarChart
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Straighten.WallMove

/-!
# Shifts of the thickened collar

A periodic family of small shifts of the wall, one for each depth, which is zero on the wall and
deep in the collar, extends by the identity to a map of the thickened surface.  It is a move which
fixes the wall.

## Main definitions and results

* `Skein.MarkedBridge.collarShift`: the map.
* `Skein.MarkedBridge.IsCollarStrip.isWallMove_collarShift`: it is a move.
* `Skein.MarkedBridge.IsWallMove.restrict`: the move of the thickened punctured surface.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- The shift of the coordinates (angle, depth, height) by `s • V`. -/
def shiftCoord (V : (ℝ × ℝ) × ℝ → ℝ × ℝ) (s : ℝ) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  collarPoint q.1.2 ((q.1.1, q.2) + s • V ((q.1.1, q.2), q.1.2))

open scoped Classical in
/-- The shift of the thickened collar, extended by the identity. -/
def collarShift (π : ℝ × ℝ → S.carrier) (V : (ℝ × ℝ) × ℝ → ℝ × ℝ) (s : ℝ)
    (y : S.carrier × ℝ) : S.carrier × ℝ :=
  if h : ∃ q ∈ collarDomain, collarMap π q = y then collarMap π (shiftCoord V s h.choose) else y

/-- A periodic family of small shifts, zero on the wall, deep in the collar and outside the
heights between zero and one. -/
structure IsShift (V : (ℝ × ℝ) × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  periodic : ∀ (y : ℝ × ℝ) r (k : ℤ), V ((y.1 + k, y.2), r) = V (y, r)
  wall : ∀ y, V (y, 0) = 0
  deep : ∀ y r, 1 ≤ r → V (y, r) = 0
  heights : ∀ (y : ℝ × ℝ) r, y.2 ∉ Ioo (0 : ℝ) 1 → V (y, r) = 0
  small : ∀ y y' r, 0 ≤ r → ‖V (y, r) - V (y', r)‖ ≤ 2⁻¹ * ‖y - y'‖

namespace IsShift

variable {V : (ℝ × ℝ) × ℝ → ℝ × ℝ} (hV : IsShift V)
include hV

omit hV in
theorem shiftCoord_mem (s : ℝ) {q : (ℝ × ℝ) × ℝ} (hq : q ∈ collarDomain) :
    shiftCoord V s q ∈ collarDomain :=
  collarPoint_mem hq.1.2 _

theorem shiftCoord_add_int (s : ℝ) (q : (ℝ × ℝ) × ℝ) (k : ℤ) :
    shiftCoord V s ((q.1.1 + k, q.1.2), q.2) =
      (((shiftCoord V s q).1.1 + k, (shiftCoord V s q).1.2), (shiftCoord V s q).2) := by
  simp only [shiftCoord, collarPoint]
  rw [hV.periodic (q.1.1, q.2)]
  ext <;> simp
  ring

/-- Shifts of a fraction of the family are injective on every slice. -/
theorem injective_add_smul {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    Injective fun y : ℝ × ℝ => y + s • V (y, r) := fun y y' h => by
  have e : y - y' = s • (V (y', r) - V (y, r)) := by
    simp only at h
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
  have h1 : ‖y - y'‖ ≤ 2⁻¹ * ‖y - y'‖ := by
    conv_lhs => rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ?_
    rw [norm_sub_rev y y']
    exact hV.small y' y r hr
  have : ‖y - y'‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- The differential of the shift is injective. -/
theorem injective_fderiv_shiftCoord {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : (ℝ × ℝ) × ℝ}
    (hq : 0 ≤ q.1.2) : Injective (fderiv ℝ (shiftCoord V s) q) := by
  set r := q.1.2
  set y : ℝ × ℝ := (q.1.1, q.2)
  have hc : ContDiff ℝ ∞ (shiftCoord V s) := by
    have := hV.smooth
    unfold shiftCoord collarPoint
    fun_prop
  have hVy : ContDiff ℝ ∞ fun z : ℝ × ℝ => V (z, r) :=
    hV.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hD : ‖fderiv ℝ (fun z : ℝ × ℝ => V (z, r)) y‖ ≤ 2⁻¹ := by
    refine norm_fderiv_le_of_lip' ℝ (by norm_num) (Eventually.of_forall fun z => ?_)
    exact hV.small z y r hq
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set L := fderiv ℝ (shiftCoord V s) q
  -- the depth is kept
  let dep : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have h1 : dep (L v) = dep v := by
    have e : fderiv ℝ (dep ∘ shiftCoord V s) q = dep.comp L :=
      (dep.hasFDerivAt.comp q ((hc.differentiable (by simp)) q).hasFDerivAt).fderiv
    rw [show dep ∘ shiftCoord V s = dep from funext fun z => rfl, dep.fderiv] at e
    exact (congrArg (fun M => M v) e).symm
  have hv2 : v.1.2 = 0 := by
    have : dep (L v) = 0 := by rw [hv, map_zero]
    exact h1.symm.trans this
  -- on the slice the shift is the identity plus a contraction
  let emb : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hemb : ∀ z, emb z = ((z.1, 0), z.2) := fun z => rfl
  have hline : HasFDerivAt (fun z : ℝ × ℝ => collarPoint r z) emb y := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y)).prodMk
      (hasFDerivAt_const r y)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y))
    exact h
  have h2 : fderiv ℝ (fun z : ℝ × ℝ => shiftCoord V s (collarPoint r z)) y = L.comp emb := by
    have hq' : collarPoint r y = q := rfl
    exact ((hq' ▸ ((hc.differentiable (by simp)) q).hasFDerivAt).comp y hline).fderiv
  have h3 : fderiv ℝ (fun z : ℝ × ℝ => shiftCoord V s (collarPoint r z)) y =
      emb.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ) +
        s • fderiv ℝ (fun z : ℝ × ℝ => V (z, r)) y) := by
    have h := (hasFDerivAt_id y).add ((hVy.differentiable (by simp) y).hasFDerivAt.const_smul s)
    have h' : HasFDerivAt (fun z : ℝ × ℝ => collarPoint r z) emb (y + s • V (y, r)) := by
      have h := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y + s • V (y, r))).prodMk
        (hasFDerivAt_const r _)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
          (p := y + s • V (y, r)))
      exact h
    exact (h'.comp y h).fderiv
  have hv' : v = emb (v.1.1, v.2) := by
    rw [hemb]
    ext <;> simp [hv2]
  have h4 : emb ((v.1.1, v.2) + s • fderiv ℝ (fun z : ℝ × ℝ => V (z, r)) y (v.1.1, v.2)) = 0 := by
    have := congrArg (fun M => M ((v.1.1, v.2) : ℝ × ℝ)) (h2.symm.trans h3)
    simp only [ContinuousLinearMap.comp_apply, ← hv', hv] at this
    exact this.symm
  set u : ℝ × ℝ := (v.1.1, v.2)
  have h5 : u + s • fderiv ℝ (fun z : ℝ × ℝ => V (z, r)) y u = 0 := by
    rw [hemb] at h4
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h4 ⊢
    exact ⟨h4.1.1, h4.2⟩
  have hu : ‖u‖ ≤ 2⁻¹ * ‖u‖ := by
    conv_lhs => rw [eq_neg_of_add_eq_zero_left h5, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
      (ContinuousLinearMap.le_of_opNorm_le _ hD _)
  have hu0 : u = 0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg u))
  rw [hv', hu0, map_zero]

variable (h : IsCollarStrip S π)
include h

omit hV in
/-- Two points of the coordinates lie over one point only when they differ by whole turns. -/
theorem exists_int_of_collarMap_eq {q q' : (ℝ × ℝ) × ℝ} (hq : q ∈ collarDomain)
    (hq' : q' ∈ collarDomain) (e : collarMap π q = collarMap π q') :
    ∃ k : ℤ, q' = ((q.1.1 + k, q.1.2), q.2) := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain ⟨hr, k, hk⟩ := (h.strip.eq_iff q.1 hq.1 q'.1 hq'.1).1 e1
  exact ⟨k, Prod.ext (Prod.ext hk hr.symm) e2.symm⟩

/-- The shift in coordinates. -/
theorem collarShift_collarMap (s : ℝ) {q : (ℝ × ℝ) × ℝ} (hq : q ∈ collarDomain) :
    collarShift π V s (collarMap π q) = collarMap π (shiftCoord V s q) := by
  have hex : ∃ q' ∈ collarDomain, collarMap π q' = collarMap π q := ⟨q, hq, rfl⟩
  rw [collarShift, dif_pos hex]
  obtain ⟨k, hk⟩ := exists_int_of_collarMap_eq h hq hex.choose_spec.1 hex.choose_spec.2.symm
  rw [hk, hV.shiftCoord_add_int s q k]
  exact Prod.ext (h.strip.apply_add_int (shiftCoord_mem s hq).1 k) rfl

/-- Off the closed collar nothing moves. -/
theorem collarShift_of_notMem (s : ℝ) {y : S.carrier × ℝ} (hy : y.1 ∉ closedCollar π) :
    collarShift π V s y = y := by
  by_cases hex : ∃ q ∈ collarDomain, collarMap π q = y
  · obtain ⟨q, hq, rfl⟩ := hex
    rw [hV.collarShift_collarMap h s hq]
    have hr : 1 ≤ q.1.2 := le_of_not_gt fun hlt => hy ⟨q.1, ⟨trivial, hq.1.2.1, hlt.le⟩, rfl⟩
    simp [shiftCoord, collarPoint, hV.deep _ _ hr]
  · rw [collarShift, dif_neg hex]

/-- At time zero nothing moves. -/
theorem collarShift_zero (y : S.carrier × ℝ) : collarShift π V 0 y = y := by
  by_cases hex : ∃ q ∈ collarDomain, collarMap π q = y
  · obtain ⟨q, hq, rfl⟩ := hex
    rw [hV.collarShift_collarMap h 0 hq]
    simp [shiftCoord, collarPoint]
  · rw [collarShift, dif_neg hex]

/-- The shifts depend smoothly on the time and the point. -/
theorem contMDiff_collarShift :
    ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (S.carrier × ℝ) => collarShift π V p.1 p.2 := by
  intro p
  by_cases hex : p.2.1 ∈ π '' stripDomain
  · obtain ⟨q₀, hq₀, hq₀'⟩ := hex
    obtain ⟨W, κ, hW, hpW, -, hκ, hκW⟩ := h.exists_localInverse hq₀
    have hsm : ContMDiffOn (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
        (fun p : ℝ × (S.carrier × ℝ) => collarMap π (shiftCoord V p.1 (κ p.2.1, p.2.2)))
        {p | p.2.1 ∈ W} := by
      have hc : ContDiff ℝ ∞ fun z : ℝ × ((ℝ × ℝ) × ℝ) => shiftCoord V z.1 z.2 := by
        have := hV.smooth
        unfold shiftCoord collarPoint
        fun_prop
      have h1 : ContMDiff (𝓘(ℝ).prod thickeningModel) 𝓘(ℝ) ∞
          fun p : ℝ × (S.carrier × ℝ) => p.1 := contMDiff_fst
      have h2 : ContMDiff (𝓘(ℝ).prod thickeningModel) (𝓡∂ 2) ∞
          fun p : ℝ × (S.carrier × ℝ) => p.2.1 := contMDiff_fst.comp contMDiff_snd
      have h3 : ContMDiff (𝓘(ℝ).prod thickeningModel) 𝓘(ℝ) ∞
          fun p : ℝ × (S.carrier × ℝ) => p.2.2 := contMDiff_snd.comp contMDiff_snd
      exact h.contMDiffOn_collarMap.comp (hc.contMDiff.comp_contMDiffOn
        (h1.contMDiffOn.prodMk_space
          ((hκ.comp h2.contMDiffOn fun _ hz => hz).prodMk_space h3.contMDiffOn))) fun z hz =>
            shiftCoord_mem _ ⟨(hκW _ hz).1, trivial⟩
    have hmem : {p : ℝ × (S.carrier × ℝ) | p.2.1 ∈ W} ∈ 𝓝 p :=
      (hW.preimage (continuous_fst.comp continuous_snd)).mem_nhds
        (show p.2.1 ∈ W from hq₀' ▸ hpW)
    refine (hsm.contMDiffAt hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with z hz
    have hcm : collarMap π (κ z.2.1, z.2.2) = z.2 := Prod.ext (hκW _ hz).2 rfl
    conv_lhs => rw [← hcm]
    exact hV.collarShift_collarMap h z.1 ⟨(hκW _ hz).1, trivial⟩
  · have hnot : p.2.1 ∉ closedCollar π := fun hc => hex (image_mono closedStrip_subset hc)
    refine (contMDiff_snd p).congr_of_eventuallyEq ?_
    filter_upwards [(h.strip.isClosed_closedCollar.isOpen_compl.preimage
      (continuous_fst.comp continuous_snd)).mem_nhds hnot] with z hz
    exact hV.collarShift_of_notMem h z.1 hz

/-- The differential of a shift is injective. -/
theorem injective_mfderiv_collarShift {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : S.carrier × ℝ) :
    Injective (mfderiv thickeningModel thickeningModel (collarShift π V s) y) := by
  by_cases hex : y.1 ∈ π '' stripDomain
  · obtain ⟨q₀, hq₀, hq₀'⟩ := hex
    obtain ⟨W, κ, hW, hpW, -, hκ, hκW⟩ := h.exists_localInverse hq₀
    rw [hq₀'] at hpW
    set Λ : S.carrier × ℝ → (ℝ × ℝ) × ℝ := fun z => (κ z.1, z.2)
    set O : Set (S.carrier × ℝ) := {z | z.1 ∈ W}
    have hO : IsOpen O := hW.preimage continuous_fst
    have hΛ : ContMDiffOn thickeningModel 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ Λ O :=
      (hκ.comp contMDiff_fst.contMDiffOn fun _ hz => hz).prodMk_space contMDiff_snd.contMDiffOn
    have hΛd := ((hΛ.contMDiffAt (hO.mem_nhds hpW)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have hmΛ : MapsTo Λ O collarDomain := fun z hz => ⟨(hκW _ hz).1, trivial⟩
    have hid : ∀ z ∈ O, collarMap π (Λ z) = z := fun z hz => Prod.ext (hκW _ hz).2 rfl
    have hcd : ∀ q ∈ collarDomain, HasMFDerivWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel
        (collarMap π) collarDomain q
        (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) collarDomain q) :=
      fun q hq =>
      ((h.contMDiffOn_collarMap q hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hsc : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (shiftCoord V s) (Λ y)
        (fderiv ℝ (shiftCoord V s) (Λ y)) := by
      have hc : ContDiff ℝ ∞ (shiftCoord V s) := by
        have := hV.smooth
        unfold shiftCoord collarPoint
        fun_prop
      exact ((hc.differentiable (by simp)) (Λ y)).hasFDerivAt.hasMFDerivAt
    -- the identity in coordinates
    have e1 := ((hcd _ (hmΛ hpW)).comp y (hΛd.hasMFDerivWithinAt (s := O)) hmΛ).hasMFDerivAt
      (hO.mem_nhds hpW)
    have hΛi : Injective (mfderiv thickeningModel 𝓘(ℝ, (ℝ × ℝ) × ℝ) Λ y) := by
      have e2 := (e1.congr_of_eventuallyEq (f₁ := id)
        (by filter_upwards [hO.mem_nhds hpW] with z hz using (hid z hz).symm)).mfderiv
      rw [mfderiv_id] at e2
      refine fun v w hvw => ?_
      have e3 := congrArg (fun M => M v) e2
      have e4 := congrArg (fun M => M w) e2
      simp only [ContinuousLinearMap.coe_id', id_eq] at e3 e4
      rw [e3, e4]
      exact congrArg (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) collarDomain
        (Λ y)) hvw
    have hm2 : MapsTo (shiftCoord V s ∘ Λ) O collarDomain := fun z hz => shiftCoord_mem s (hmΛ hz)
    have e5 := ((hcd _ (hm2 hpW)).comp y ((hsc.comp y hΛd).hasMFDerivWithinAt (s := O))
      hm2).hasMFDerivAt (hO.mem_nhds hpW)
    have e6 := e5.congr_of_eventuallyEq (f₁ := collarShift π V s) (by
      filter_upwards [hO.mem_nhds hpW] with z hz
      conv_lhs => rw [← hid z hz]
      exact hV.collarShift_collarMap h s (hmΛ hz))
    rw [e6.mfderiv]
    exact (h.bijective_collarMap (hm2 hpW)).1.comp
      ((hV.injective_fderiv_shiftCoord hs (hmΛ hpW).1.2.1).comp hΛi)
  · have hnot : y.1 ∉ closedCollar π := fun hc => hex (image_mono closedStrip_subset hc)
    have e : collarShift π V s =ᶠ[𝓝 y] id := by
      filter_upwards [(h.strip.isClosed_closedCollar.isOpen_compl.preimage
        continuous_fst).mem_nhds hnot] with z hz
      exact hV.collarShift_of_notMem h s hz
    rw [e.mfderiv_eq, mfderiv_id]
    exact injective_id

/-- **The shifts are moves which fix the wall.** -/
theorem isWallMove_collarShift {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsWallMove (collarShift π V s) := by
  have hcases : ∀ y : S.carrier × ℝ, (∃ q ∈ collarDomain, collarMap π q = y) ∨
      (¬(∃ q ∈ collarDomain, collarMap π q = y) ∧ collarShift π V s y = y) := fun y =>
    (em _).imp_right fun hn => ⟨hn, by rw [collarShift, dif_neg hn]⟩
  refine ⟨?_, ?_, hV.injective_mfderiv_collarShift h hs, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · exact (hV.contMDiff_collarShift h).comp (contMDiff_const.prodMk contMDiff_id)
  · intro y y' e
    rcases hcases y with ⟨q, hq, rfl⟩ | ⟨hy, ey⟩ <;>
      rcases hcases y' with ⟨q', hq', rfl⟩ | ⟨hy', ey'⟩
    · rw [hV.collarShift_collarMap h s hq, hV.collarShift_collarMap h s hq'] at e
      obtain ⟨k, hk⟩ := exists_int_of_collarMap_eq h (shiftCoord_mem s hq) (shiftCoord_mem s hq') e
      rw [← hV.shiftCoord_add_int s q k] at hk
      set q'' : (ℝ × ℝ) × ℝ := ((q.1.1 + k, q.1.2), q.2)
      have hr : q'.1.2 = q''.1.2 := (congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) hk :
        (shiftCoord V s q').1.2 = (shiftCoord V s q'').1.2)
      have hy2 := congrArg (fun z : (ℝ × ℝ) × ℝ => ((z.1.1, z.2) : ℝ × ℝ)) hk
      simp only [shiftCoord, collarPoint, Prod.mk.eta, hr] at hy2
      have h3 := hV.injective_add_smul hs (hq.1.2.1 : 0 ≤ q''.1.2) hy2
      simp only [Prod.mk.injEq] at h3
      have : q' = q'' := Prod.ext (Prod.ext h3.1 hr) h3.2
      rw [this]
      exact (Prod.ext (h.strip.apply_add_int hq.1 k) rfl : collarMap π q'' = collarMap π q).symm
    · rw [hV.collarShift_collarMap h s hq, ey'] at e
      exact absurd ⟨_, shiftCoord_mem s hq, e⟩ hy'
    · rw [hV.collarShift_collarMap h s hq', ey] at e
      exact absurd ⟨_, shiftCoord_mem s hq', e.symm⟩ hy
    · rwa [ey, ey'] at e
  · rcases hcases y with ⟨q, hq, rfl⟩ | ⟨-, ey⟩
    · rw [hV.collarShift_collarMap h s hq]
      refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
      have hr : q.1.2 = 0 := (h.strip.mem_boundary_iff _ (shiftCoord_mem s hq).1).1 hb
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
        ((h.strip.mem_boundary_iff q.1 hq.1).2 hr) hy
    · rwa [ey]
  · rcases hcases y with ⟨q, hq, rfl⟩ | ⟨-, ey⟩
    · rw [hV.collarShift_collarMap h s hq]
      set z : ℝ × ℝ := (q.1.1, q.2)
      by_contra hout
      set z' : ℝ × ℝ := z + s • V (z, q.1.2)
      have hout' : z'.2 ∉ Ioo (0 : ℝ) 1 := hout
      have hfix : z' + s • V (z', q.1.2) = z' := by simp [hV.heights z' _ hout']
      have hzz : z = z' := hV.injective_add_smul hs hq.1.2.1 hfix.symm
      exact hout' (hzz ▸ hy)
    · rwa [ey]
  · rcases hcases y with ⟨q, hq, rfl⟩ | ⟨-, ey⟩
    · rw [hV.collarShift_collarMap h s hq]
      have hr : q.1.2 = 0 := (h.strip.mem_boundary_iff q.1 hq.1).1 hy
      refine congrArg (collarMap π) ?_
      obtain ⟨⟨a, r⟩, c⟩ := q
      simp only at hr
      subst hr
      simp [shiftCoord, collarPoint, hV.wall]
    · exact ey

end IsShift

open scoped Classical in
/-- A map of the thickened surface read on the thickened punctured surface. -/
def restrictMove (G : S.carrier × ℝ → S.carrier × ℝ) (y : S.punctured × ℝ) : S.punctured × ℝ :=
  if h : (G (inclMap S.punctured y)).1 ∈ S.punctured then
    (⟨(G (inclMap S.punctured y)).1, h⟩, (G (inclMap S.punctured y)).2)
  else y

variable {G : S.carrier × ℝ → S.carrier × ℝ}

/-- The restricted move agrees with the move. -/
theorem IsWallMove.inclMap_restrictMove (hG : IsWallMove G) (hb : S.BoundaryMarked)
    (y : S.punctured × ℝ) : inclMap S.punctured (restrictMove G y) = G (inclMap S.punctured y) := by
  have hmem : (G (inclMap S.punctured y)).1 ∈ S.punctured := by
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (y.1 : S.carrier) with hi | hi
    · exact fun hm => ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 (hb hm)
        (hG.interior (inclMap S.punctured y) hi)
    · rw [hG.fix (inclMap S.punctured y) hi]
      exact y.1.2
  rw [restrictMove, dif_pos hmem]
  rfl

/-- **A move of the thickened surface is a move of the thickened punctured surface.** -/
theorem IsWallMove.restrict (hG : IsWallMove G) (hb : S.BoundaryMarked) :
    IsWallMove (restrictMove G) := by
  have e := hG.inclMap_restrictMove hb
  have hsm : ContMDiff thickeningModel thickeningModel ∞ (restrictMove G) := by
    have h1 := hG.smooth.comp (contMDiff_inclMap (U := S.punctured))
    refine ContMDiff.prodMk (f := fun y => (restrictMove G y).1) ?_ ?_
    · refine (ContMDiff.subtypeVal_comp_iff (U := S.punctured) _).1 ?_
      exact (contMDiff_fst.comp h1).congr fun y => congrArg Prod.fst (e y)
    · exact (contMDiff_snd.comp h1).congr fun y => congrArg Prod.snd (e y)
  refine ⟨hsm, fun y y' h => ?_, fun y => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hy := congrArg (inclMap S.punctured) h
    rw [e, e] at hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hG.injective hy)
    exact Prod.ext (Subtype.ext h1) h2
  · have hc := mfderiv_comp y (contMDiff_inclMap.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) y)
    have hc' := mfderiv_comp y (hG.smooth.mdifferentiable (by simp) _)
      ((contMDiff_inclMap (U := S.punctured)).mdifferentiable (by simp) y)
    rw [show inclMap S.punctured ∘ restrictMove G = G ∘ inclMap S.punctured from funext e, hc',
      mfderiv_inclMap, mfderiv_inclMap] at hc
    intro v w hvw
    refine hG.immersive (inclMap S.punctured y) ?_
    exact (congrArg (fun L => L v) hc).trans (hvw.trans (congrArg (fun L => L w) hc).symm)
  · refine (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 ?_
    show (𝓡∂ 2).IsInteriorPoint (inclMap S.punctured (restrictMove G y)).1
    rw [e]
    exact hG.interior _ ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 hy)
  · show (inclMap S.punctured (restrictMove G y)).2 ∈ _
    rw [e]
    exact hG.height _ hy
  · have h1 := (e y).trans (hG.fix _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hy))
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact Prod.ext (Subtype.ext h2) h3

end Skein.MarkedBridge
