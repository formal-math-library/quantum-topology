/-
The standard structure sheared by the Reeb flow over a ball.
-/
import Canon.KnotContact.CauchyRiemann
import Canon.Lemmas.KnotContact.FlowStructure
import Canon.Lemmas.KnotContact.StandardStructure

/-!
# The standard structure sheared over a ball

`cutStructure` is `KnotContact.flowStructure` over the ball of radius `3` of `ℝ³` and the standard
structure outside that of radius `4`, the time of the flow being cut off in between.  So it is
cylindrical and standard far away, and near the covectors over the smaller ball it has the
linearisation of `flowStructure`.

## Main statements

* `ContactCurves.EnhancedRegularity.isCylindrical_cutStructure`.
* `ContactCurves.EnhancedRegularity.cutStructure_eq_standard`: beyond radius `4` it is the
  standard structure.
* `ContactCurves.EnhancedRegularity.linearPotential_cutStructure`: over the smaller ball the
  term of order zero along a map is that of `flowStructure`.
-/

noncomputable section

namespace ContactCurves.EnhancedRegularity

open KnotContact
open scoped RealInnerProductSpace ContDiff Topology
open StructureModels (standard standard_apply contDiffAt_standard)

/-- The cut-off: `1` up to radius `3` and `0` from radius `4`. -/
def cutoff (q : Space) : ℝ :=
  Real.smoothTransition ((16 - ‖q‖ ^ 2) / 7)

theorem cutoff_eq_one {q : Space} (h : ‖q‖ ≤ 3) : cutoff q = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg q])

theorem cutoff_eq_zero {q : Space} (h : 4 ≤ ‖q‖) : cutoff q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg q])

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- The standard structure carried by the flow for the cut-off height. -/
def cutStructure (x : Phase) : Phase →L[ℝ] Phase :=
  (flowMap (cutoff x.1) x).comp ((standard x).comp (flowMap (-cutoff x.1) x))

theorem contDiffAt_cutStructure {x : Phase} (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ cutStructure x := by
  have hF : ∀ f : Phase → ℝ, ContDiff ℝ ∞ f →
      ContDiffAt ℝ ∞ (fun y => flowMap (f y) y) x := fun f hf => by
    have e : (fun y => flowMap (f y) y) = fun y => ContinuousLinearMap.id ℝ Phase +
        f y • (flowMap 1 y - ContinuousLinearMap.id ℝ Phase) := by
      funext y
      simp [flowMap]
    rw [e]
    exact contDiffAt_const.add
      (hf.contDiffAt.smul ((contDiffAt_flowMap 1 hx).sub contDiffAt_const))
  have hc : ContDiff ℝ ∞ fun y : Phase => cutoff y.1 := contDiff_cutoff.comp contDiff_fst
  exact (hF _ hc).clm_comp ((contDiffAt_standard hx).clm_comp (hF _ hc.neg))

theorem isCylindrical_cutStructure : IsCylindrical cutStructure where
  contDiffOn _ hx := (contDiffAt_cutStructure hx).contDiffWithinAt
  apply_apply x hx v := by
    have e : ∀ (s : ℝ) (w : Phase), flowMap (-s) x (flowMap s x w) = w := fun s w => by
      simpa using flowMap_flowMap (-s) x w
    simp only [cutStructure, ContinuousLinearMap.comp_apply, e,
      isCylindrical_standardModel.apply_apply x hx, map_neg, flowMap_flowMap]
  apply_radial x hx := by
    have e : ∀ s : ℝ, flowMap s x ((0 : Space), x.2) = (0, x.2) := fun s => by
      simp [flowMap_apply, flowShear_self hx]
    simp only [cutStructure, ContinuousLinearMap.comp_apply, e,
      isCylindrical_standardModel.apply_radial x hx]
    simp [flowMap_apply]
  mapsTo_contact x hx v hv :=
    flowMap_mem_contact hx
      (isCylindrical_standardModel.mapsTo_contact x hx _ (flowMap_mem_contact hx hv))
  pairing_pos x hx v hv hne := by
    set s := cutoff x.1 with hs
    set u := flowMap (-s) x v with hu
    have hne' : u ≠ 0 := fun e => hne (by rw [← flowMap_flowMap s x v, ← hu, e, map_zero])
    have := isCylindrical_standardModel.pairing_pos x hx u (flowMap_mem_contact hx hv) hne'
    rw [← liouvillePairing_flowMap s x, hu, flowMap_flowMap] at this
    exact this
  pairing_map x hx v hv w hw := by
    simp only [cutStructure, ContinuousLinearMap.comp_apply, liouvillePairing_flowMap]
    rw [isCylindrical_standardModel.pairing_map x hx _ (flowMap_mem_contact hx hv) _
      (flowMap_mem_contact hx hw), liouvillePairing_flowMap]
  apply_scale x c hx hc v := by
    have hS : ∀ w, flowShear (x.1, c • x.2) (c • w) = flowShear x w := fun w => by
      have := norm_ne_zero_iff.2 hx
      simp only [flowShear_apply, norm_smul, Real.norm_of_nonneg hc.le, real_inner_smul_left,
        real_inner_smul_right, smul_sub, smul_smul]
      congr 1 <;> congr 1 <;> field_simp
    have hF : ∀ (s : ℝ) (u : Phase), flowMap s (x.1, c • x.2) (u.1, c • u.2) =
        ((flowMap s x u).1, c • (flowMap s x u).2) := fun s u => by
      simp [flowMap_apply, hS]
    simp only [cutStructure, ContinuousLinearMap.comp_apply, hF,
      isCylindrical_standardModel.apply_scale x c hx hc]

theorem cutStructure_eq_standard {x : Phase} (h : 4 ≤ ‖x.1‖) : cutStructure x = standard x :=
  ContinuousLinearMap.ext fun v => by simp [cutStructure, cutoff_eq_zero h, flowMap_apply]

theorem cutStructure_eq_flowStructure {x : Phase} (h : ‖x.1‖ ≤ 3) :
    cutStructure x = flowStructure x := by
  rw [cutStructure, flowStructure, cutoff_eq_one h]

theorem complexFrame_cutStructure {x : Phase} (h : ‖x.1‖ ≤ 3) :
    complexFrame cutStructure x = complexFrame flowStructure x := by
  rw [complexFrame, complexFrame, cutStructure_eq_flowStructure h]

/-- Along a map into the covectors over the ball of radius `3` the linearisation is that of
`flowStructure`. -/
theorem linearPotential_cutStructure {u : ℂ → Phase} {S : Set ℂ} {z : ℂ}
    (hu : ∀ w ∈ S, ‖(u w).1‖ < 3) (hz : z ∈ S) :
    linearPotential cutStructure u S z = linearPotential flowStructure u S z := by
  have hev : cutStructure =ᶠ[𝓝 (u z)] flowStructure := by
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds
      (show ‖(u z).1‖ < 3 from hu z hz)] with y hy
    exact cutStructure_eq_flowStructure (le_of_lt hy)
  have hf : Set.EqOn (fun w => complexFrame cutStructure (u w))
      (fun w => complexFrame flowStructure (u w)) S :=
    fun w hw => complexFrame_cutStructure (hu w hw).le
  simp only [linearPotential, hev.fderiv_eq, fderivWithin_congr hf (hf hz),
    complexFrame_cutStructure (hu z hz).le, cutStructure_eq_flowStructure (hu z hz).le]

end ContactCurves.EnhancedRegularity

end
