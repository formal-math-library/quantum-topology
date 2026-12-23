/-
The tracks of the points near a point at which an isotopy keeps a direction.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.UnitInterval

/-!
# Tracks near a fixed point

Let a smooth homotopy of a manifold fix a point and keep a tangent direction at it.  The points in
this direction near the fixed point stay in a half space during the homotopy, so if they come back
then their tracks contract off the fixed point.

## Main results

* `Manifold.frequently_contractible_track`.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function of a time and a number which vanishes for the number `0` and has a positive
derivative there is positive for small positive numbers, at all times at once. -/
theorem eventually_pos_of_deriv {h : ℝ × ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hh : ∀ t ∈ K, ContDiffAt ℝ 1 h (t, 0)) (h0 : ∀ t, h (t, 0) = 0)
    (hd : ∀ t ∈ K, ∃ c > (0 : ℝ), HasDerivAt (fun r => h (t, r)) c 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ K, 0 < h (t, r) := by
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ K, 0 < r → 0 < h (t, r) := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    obtain ⟨c, hc, hd⟩ := hd t ht
    have hs := (hh t ht).hasStrictFDerivAt (by simp)
    have hc' : fderiv ℝ h (t, 0) (0, 1) = c := by
      have h2 : HasDerivAt (fun r : ℝ => ((t, r) : ℝ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
      exact (hs.hasFDerivAt.comp_hasDerivAt 0 h2).unique hd
    have h3 : Tendsto (fun z : ℝ × ℝ => (((z.2, z.1) : ℝ × ℝ), ((z.2, 0) : ℝ × ℝ))) (𝓝 (0, t))
        (𝓝 ((t, 0), (t, 0))) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [h3.eventually (hs.isLittleO.def (half_pos hc))] with z hz hr
    have h4 : fderiv ℝ h (t, 0) ((z.2, z.1) - (z.2, 0)) = z.1 * c := by
      rw [← hc', ← smul_eq_mul, ← map_smul]
      congr 1
      simp
    have h5 : ‖((z.2, z.1) : ℝ × ℝ) - (z.2, 0)‖ = z.1 := by
      rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, Real.norm_of_nonneg hr.le,
        max_eq_right hr.le]
    rw [h4, h5, h0, sub_zero, Real.norm_eq_abs] at hz
    have h6 := neg_le_of_abs_le hz
    nlinarith [mul_pos hc hr]
  exact (h1.filter_mono nhdsWithin_le_nhds).mp
    (eventually_mem_nhdsWithin.mono fun r hr h t ht => h t ht hr)

variable [IsManifold I ∞ M]

/-- **Points near a fixed point with a fixed direction have contractible tracks.** -/
theorem frequently_contractible_track {F : ℝ × M → M}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F) {p : M} (hp : I.IsInteriorPoint p)
    (hFp : ∀ t, F (t, p) = p) (hF0 : ∀ y, F (0, y) = y) (hF1 : ∀ᶠ y in 𝓝 p, F (1, y) = y)
    {v : E} (hv : v ≠ 0)
    (hdir : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (mfderiv I I (fun y => F (t, y)) p v : E) = c • v)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ᶠ x in 𝓝[≠] p, ∃ G : C(unitInterval × unitInterval, M),
      (∀ t : unitInterval, G (0, t) = F (t, x)) ∧ (∀ t, G (1, t) = x) ∧
        (∀ s, G (s, 0) = x ∧ G (s, 1) = x) ∧ ∀ w, G w ∈ U \ {p} := by
  set e := extChartAt I p with he
  set c : E := e p with hc
  have htarget : e.target ∈ 𝓝 c := by
    have h1 := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hp)] at h1
  have hrange : range I ∈ 𝓝 c := mem_interior_iff_mem_nhds.1 hp
  have hcp : e.symm c = p := by rw [hc, extChartAt_to_inv]
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm c :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt htarget
  obtain ⟨l, hl⟩ : ∃ l : E →L[ℝ] ℝ, l v = 1 := SeparatingDual.exists_eq_one hv
  -- the points in the direction of the vector
  let x : ℝ → M := fun r => e.symm (c + r • v)
  have hline : Tendsto (fun r : ℝ => c + r • v) (𝓝 0) (𝓝 c) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hx0 : x 0 = p := by
    show e.symm (c + (0 : ℝ) • v) = p
    rw [zero_smul, add_zero, hcp]
  have hxs : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ x 0 := by
    refine ContMDiffAt.comp (0 : ℝ) (g := e.symm) (f := fun r : ℝ => c + r • v) ?_
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
    rwa [zero_smul, add_zero]
  have hxp : Tendsto x (𝓝 0) (𝓝 p) := by
    have h1 := hxs.continuousAt.tendsto
    rwa [hx0] at h1
  -- their coordinates in this direction stay positive
  let h : ℝ × ℝ → ℝ := fun z => l (e (F (z.1, x z.2)) - c)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, 0 < h (t, r) := by
    refine eventually_pos_of_deriv isCompact_Icc (fun t ht => ?_) (fun t => ?_) fun t ht => ?_
    · have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ => x z.2) (t, 0) :=
        ContMDiffAt.comp (t, (0 : ℝ)) (g := x) (f := fun z : ℝ × ℝ => z.2) hxs
          contDiff_snd.contMDiff.contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ => F (z.1, x z.2)) (t, 0) :=
        hF.contMDiffAt.comp (t, (0 : ℝ)) (contDiff_fst.contMDiff.contMDiffAt.prodMk h1)
      have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z : ℝ × ℝ => e (F (z.1, x z.2))) (t, 0) :=
        ContMDiffAt.comp (t, (0 : ℝ)) (g := e) (f := fun z : ℝ × ℝ => F (z.1, x z.2))
          (by rw [hx0, hFp]; exact contMDiffAt_extChartAt) h2
      exact (l.contDiff.contDiffAt.comp _ (h3.contDiffAt.sub contDiffAt_const)).of_le (by simp)
    · show l (e (F (t, x 0)) - c) = 0
      rw [hx0, hFp, sub_self, map_zero]
    · obtain ⟨a, ha, hav⟩ := hdir t ht
      refine ⟨a, ha, ?_⟩
      have hFt : ContMDiff I I ∞ fun y => F (t, y) := hF.comp (contMDiff_const.prodMk contMDiff_id)
      have h1 : HasFDerivAt (writtenInExtChartAt I I p fun y => F (t, y))
          (mfderiv I I (fun y => F (t, y)) p : E →L[ℝ] E) (c + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact ((hFt.mdifferentiableAt (by simp)).hasMFDerivAt).2.hasFDerivAt hrange
      have h2 : HasDerivAt (fun r : ℝ => c + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c
      have h3 := l.hasFDerivAt.comp_hasDerivAt 0 ((h1.comp_hasDerivAt 0 h2).sub_const c)
      have h4 : l ((mfderiv I I (fun y => F (t, y)) p : E →L[ℝ] E) v) = a := by
        rw [show (mfderiv I I (fun y => F (t, y)) p : E →L[ℝ] E) v = a • v from hav, map_smul, hl,
          smul_eq_mul, mul_one]
      refine (h3.congr_deriv h4).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      show l (e (F (t, e.symm (c + r • v))) - c) =
        l (extChartAt I (F (t, p)) (F (t, e.symm (c + r • v))) - c)
      rw [hFp]
  -- and they stay in a small ball
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ w ∈ Metric.ball (0 : E) δ, c + w ∈ e.target ∧
      e.symm (c + w) ∈ U := by
    have h1 : Tendsto (fun w : E => c + w) (𝓝 0) (𝓝 c) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h2 : ∀ᶠ z in 𝓝 c, z ∈ e.target ∧ e.symm z ∈ U :=
      (eventually_mem_set.2 htarget).and (hsymm.continuousAt.eventually_mem (by rwa [hcp]))
    exact Metric.eventually_nhds_iff_ball.1 (h1.eventually h2)
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      F (t, x r) ∈ e.source ∧ e (F (t, x r)) - c ∈ Metric.ball (0 : E) δ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : Tendsto (fun z : ℝ × ℝ => F (z.2, x z.1)) (𝓝 (0, t)) (𝓝 p) := by
      have h2 := hF.continuous.tendsto (t, p)
      rw [hFp] at h2
      exact h2.comp ((continuous_snd.tendsto (0, t)).prodMk_nhds (hxp.comp
        (continuous_fst.tendsto ((0 : ℝ), t))))
    refine (h1.eventually_mem (extChartAt_source_mem_nhds (I := I) p)).and ?_
    have h3 : Tendsto (fun y => e y - c) (𝓝 p) (𝓝 0) := by
      have h2 := (continuousAt_extChartAt (I := I) p).tendsto.sub_const c
      rwa [← he, ← hc, sub_self] at h2
    exact (h3.comp h1).eventually_mem (Metric.ball_mem_nhds _ hδ)
  have hlin : ∀ᶠ r in 𝓝 (0 : ℝ), r • v ∈ Metric.ball (0 : E) δ :=
    (Continuous.tendsto' (f := fun r : ℝ => r • v) (by fun_prop) _ _
      (zero_smul ℝ v)).eventually_mem (Metric.ball_mem_nhds _ hδ)
  have hne : ∀ w ∈ Metric.ball (0 : E) δ, 0 < l w → e.symm (c + w) ≠ p := fun w hw hlw h => by
    have h1 := e.symm.injOn (hball w hw).1 (mem_of_mem_nhds htarget) (h.trans hcp.symm)
    rw [add_eq_left.1 h1, map_zero] at hlw
    exact lt_irrefl _ hlw
  have hgood : ∀ᶠ r in 𝓝[>] (0 : ℝ), x r ≠ p ∧ ∃ G : C(unitInterval × unitInterval, M),
      (∀ t : unitInterval, G (0, t) = F (t, x r)) ∧ (∀ t, G (1, t) = x r) ∧
        (∀ s, G (s, 0) = x r ∧ G (s, 1) = x r) ∧ ∀ w, G w ∈ U \ {p} := by
    filter_upwards [hpos, hnear.filter_mono nhdsWithin_le_nhds, hlin.filter_mono nhdsWithin_le_nhds,
      (hxp.eventually hF1).filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
      with r hr hrn hrl hr1 hr0
    have hr0 : 0 < r := hr0
    have hex : e (x r) - c = r • v := by
      show e (e.symm (c + r • v)) - c = r • v
      rw [e.right_inv (hball _ hrl).1, add_sub_cancel_left]
    let w : unitInterval × unitInterval → E := fun z =>
      (1 - (z.1 : ℝ)) • (e (F (z.2, x r)) - c) + (z.1 : ℝ) • (r • v)
    have hw : ∀ z, w z ∈ Metric.ball (0 : E) δ := fun z =>
      convex_ball (0 : E) δ (hrn z.2 z.2.2).2 hrl (sub_nonneg.2 z.1.2.2) z.1.2.1 (by ring)
    have hlw : ∀ z, 0 < l (w z) := fun z => by
      have h1 : l (w z) = (1 - (z.1 : ℝ)) * h (z.2, r) + (z.1 : ℝ) * r := by
        simp only [w, h, map_add, map_smul, smul_eq_mul, hl, mul_one]
      rw [h1]
      rcases z.1.2.1.eq_or_lt with h2 | h2
      · rw [← h2]
        linarith [hr z.2 z.2.2]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 z.1.2.2) (hr z.2 z.2.2).le)
          (mul_pos h2 hr0)
    have hwc : Continuous w := by
      have h1 : Continuous fun z : unitInterval × unitInterval => e (F (z.2, x r)) :=
        (continuousOn_extChartAt p).comp_continuous (hF.continuous.comp
          ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const))
          fun z => (hrn z.2 z.2.2).1
      have h2 : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h2).smul (h1.sub continuous_const)).add
        (h2.smul continuous_const)
    refine ⟨?_, ⟨fun z => e.symm (c + w z), (continuousOn_extChartAt_symm p).comp_continuous
      (continuous_const.add hwc) fun z => (hball _ (hw z)).1⟩, fun t => ?_, fun t => ?_,
      fun s => ⟨?_, ?_⟩, fun z => ⟨(hball _ (hw z)).2, hne _ (hw z) (hlw z)⟩⟩
    · refine hne _ hrl ?_
      rw [map_smul, hl, smul_eq_mul, mul_one]
      exact hr0
    · show e.symm (c + ((1 - ((0 : unitInterval) : ℝ)) • (e (F (t, x r)) - c) +
        ((0 : unitInterval) : ℝ) • (r • v))) = _
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel,
        e.left_inv (hrn t t.2).1]
    · show e.symm (c + ((1 - ((1 : unitInterval) : ℝ)) • (e (F (t, x r)) - c) +
        ((1 : unitInterval) : ℝ) • (r • v))) = _
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    · show e.symm (c + ((1 - (s : ℝ)) • (e (F (((0 : unitInterval) : ℝ), x r)) - c) +
        (s : ℝ) • (r • v))) = _
      rw [Set.Icc.coe_zero, hF0, hex, ← add_smul, sub_add_cancel, one_smul]
    · show e.symm (c + ((1 - (s : ℝ)) • (e (F (((1 : unitInterval) : ℝ), x r)) - c) +
        (s : ℝ) • (r • v))) = _
      rw [Set.Icc.coe_one, hr1, hex, ← add_smul, sub_add_cancel, one_smul]
  have hxt : Tendsto x (𝓝[>] 0) (𝓝[≠] p) := tendsto_nhdsWithin_iff.2
    ⟨hxp.mono_left nhdsWithin_le_nhds, hgood.mono fun r hr => hr.1⟩
  exact hxt.frequently (hgood.mono fun r hr => hr.2).frequently

end Manifold

end
