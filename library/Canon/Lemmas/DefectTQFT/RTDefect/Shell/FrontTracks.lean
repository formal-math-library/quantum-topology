/-
The tracks of the points of a curve that leaves a fixed point in a fixed direction.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tracks of a curve at a fixed point

Let a smooth homotopy of a manifold fix a point and keep a tangent direction at it, and let a
function vanish at the point and grow in this direction.  A curve that leaves the point in this
direction then stays where the function is positive, near the point and during the whole homotopy.

## Main results

* `Manifold.eventually_pos_track`.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function of a time and a point which vanishes at `a` and grows there in the direction of `v`
is positive on a curve that leaves `a` in this direction, at all times at once. -/
theorem eventually_pos_along {h : ℝ × E → ℝ} {K : Set ℝ} (hK : IsCompact K) {a v : E}
    (hh : ∀ t ∈ K, ContDiffAt ℝ 1 h (t, a)) (h0 : ∀ t, h (t, a) = 0)
    (hd : ∀ t ∈ K, 0 < fderiv ℝ h (t, a) (0, v)) {w : ℝ → E} (hw0 : w 0 = a)
    (hw : HasDerivWithinAt w v (Icc 0 1) 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ K, 0 < h (t, w r) := by
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ K, r ∈ Ioc (0 : ℝ) 1 → 0 < h (t, w r) := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    set D := fderiv ℝ h (t, a) with hD
    have hs := (hh t ht).hasStrictFDerivAt (by simp)
    set c := D (0, v) with hc
    have hc0 : 0 < c := hd t ht
    have hfst : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝[Icc 0 1 ×ˢ univ] (0, t)) (𝓝[Icc 0 1] 0) := by
      rw [nhdsWithin_prod_eq]
      exact tendsto_fst
    have hsnd : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝[Icc 0 1 ×ˢ univ] (0, t)) (𝓝 t) :=
      (continuous_snd.tendsto (0, t)).mono_left nhdsWithin_le_nhds
    have hwt : Tendsto (fun z : ℝ × ℝ => w z.1) (𝓝[Icc 0 1 ×ˢ univ] (0, t)) (𝓝 a) := by
      have := hw.continuousWithinAt.tendsto.comp hfst
      rwa [hw0] at this
    have h3 : Tendsto (fun z : ℝ × ℝ => (((z.2, w z.1) : ℝ × E), ((z.2, a) : ℝ × E)))
        (𝓝[Icc 0 1 ×ˢ univ] (0, t)) (𝓝 ((t, a), (t, a))) :=
      (hsnd.prodMk_nhds hwt).prodMk_nhds (hsnd.prodMk_nhds tendsto_const_nhds)
    -- the two errors
    have hε : 0 < c / (4 * (‖v‖ + 1)) := by positivity
    have hδ : 0 < min 1 (c / (4 * (‖D‖ + 1))) := by positivity
    have e1 := h3.eventually (hs.isLittleO.def hε)
    have e2 := hfst.eventually ((hasDerivWithinAt_iff_isLittleO.1 hw).def hδ)
    filter_upwards [eventually_nhdsWithin_iff.1 (e1.and e2)] with z hz hr
    obtain ⟨e1, e2⟩ := hz ⟨Ioc_subset_Icc_self hr, trivial⟩
    have hr0 : 0 < z.1 := hr.1
    rw [hw0, sub_zero, Real.norm_of_nonneg hr0.le] at e2
    have e3 : ‖w z.1 - a‖ ≤ (‖v‖ + 1) * z.1 := by
      have : w z.1 - a = (w z.1 - a - z.1 • v) + z.1 • v := by abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      nlinarith [min_le_left 1 (c / (4 * (‖D‖ + 1)))]
    have e4 : ((z.2, w z.1) : ℝ × E) - (z.2, a) = (0, w z.1 - a) := by simp
    rw [e4, h0, sub_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at e1
    have e5 : D (0, w z.1 - a) = z.1 * c + D (0, w z.1 - a - z.1 • v) := by
      rw [hc, ← smul_eq_mul, ← map_smul, ← map_add]
      simp
    have e6 : |D (0, w z.1 - a - z.1 • v)| ≤ c / 4 * z.1 := by
      refine (D.le_opNorm _).trans ?_
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      calc ‖D‖ * ‖w z.1 - a - z.1 • v‖
          ≤ (‖D‖ + 1) * (c / (4 * (‖D‖ + 1)) * z.1) := by
            gcongr
            · linarith
            · exact e2.trans (by gcongr; exact min_le_right _ _)
        _ = c / 4 * z.1 := by field_simp
    have e7 : |h (z.2, w z.1) - D (0, w z.1 - a)| ≤ c / 4 * z.1 := by
      refine (Real.norm_eq_abs _ ▸ e1).trans ?_
      calc c / (4 * (‖v‖ + 1)) * ‖w z.1 - a‖
          ≤ c / (4 * (‖v‖ + 1)) * ((‖v‖ + 1) * z.1) := by gcongr
        _ = c / 4 * z.1 := by field_simp
    rw [e5] at e7
    have := neg_le_of_abs_le e6
    have := neg_le_of_abs_le e7
    nlinarith [mul_pos hc0 hr0]
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2] with r hr hr' t ht using hr t ht hr'

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Tracks of a curve at a fixed point.**  Let a smooth homotopy `ψ` fix the point `p` and the
direction of the vector `v`, and let the function `u` vanish at `p` and grow in this direction.  The
points near `p` of a curve that leaves `p` in this direction stay near `p`, where `u` is
positive. -/
theorem eventually_pos_track {ψ : ℝ × M → M} (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ ψ) {p : M}
    (hp : I.IsInteriorPoint p) (hψp : ∀ t, ψ (t, p) = p) {v : E}
    (hdir : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ),
      (mfderiv I I (fun y => ψ (t, y)) p v : E) = c • v)
    {u : M → ℝ} (hu : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u p) (hu0 : u p = 0)
    (hd : (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) u p v) {w : ℝ → M} (hw0 : w 0 = p)
    (hw : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I w (Icc 0 1) 0 (ContinuousLinearMap.toSpanSingleton ℝ v))
    {V : Set M} (hV : V ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ψ (t, w r) ∈ V ∧ 0 < u (ψ (t, w r)) := by
  have hwp : Tendsto w (𝓝[>] 0) (𝓝 p) := by
    have h1 := hw.1.tendsto
    rw [hw0] at h1
    exact h1.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))
  have hnear : ∀ᶠ y in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1, ψ (t, y) ∈ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : Tendsto (fun z : M × ℝ => ψ (z.2, z.1)) (𝓝 (p, t)) (𝓝 p) := by
      have h2 := hψ.continuous.tendsto (t, p)
      rw [hψp] at h2
      exact h2.comp ((continuous_snd.prodMk continuous_fst).tendsto (p, t))
    exact h1 hV
  set e := extChartAt I p with he
  set a : E := e p with ha
  have htarget : e.target ∈ 𝓝 a := by
    have h1 := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hp)] at h1
  have hrange : range I ∈ 𝓝 a := mem_interior_iff_mem_nhds.1 hp
  have hap : e.symm a = p := by rw [ha, extChartAt_to_inv]
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm a :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt htarget
  let h : ℝ × E → ℝ := fun z => u (ψ (z.1, e.symm z.2))
  have hh (t : ℝ) : ContDiffAt ℝ 1 h (t, a) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) I ∞ (fun z : ℝ × E => e.symm z.2) (t, a) :=
      ContMDiffAt.comp (t, a) (g := e.symm) (f := fun z : ℝ × E => z.2) hsymm
        contDiff_snd.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E) I ∞ (fun z : ℝ × E => ψ (z.1, e.symm z.2)) (t, a) :=
      hψ.contMDiffAt.comp (t, a) (contDiff_fst.contMDiff.contMDiffAt.prodMk h1)
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ h (t, a) :=
      ContMDiffAt.comp (t, a) (g := u) (f := fun z : ℝ × E => ψ (z.1, e.symm z.2))
        (by rwa [hap, hψp]) h2
    exact h3.contDiffAt.of_le (by simp)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, 0 < h (t, e (w r)) := by
    refine eventually_pos_along (v := v) isCompact_Icc (fun t _ => hh t) (fun t => ?_)
      (fun t ht => ?_) (congrArg e hw0) ?_
    · show u (ψ (t, e.symm a)) = 0
      rw [hap, hψp, hu0]
    · obtain ⟨c, hc, hcv⟩ := hdir t ht
      have hψt : MDifferentiableAt I I (fun y => ψ (t, y)) p :=
        (hψ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
      let L : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) u p
      let L' : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun y => u (ψ (t, y))) p
      have hut : ∀ q, q = p → MDifferentiableAt I 𝓘(ℝ, ℝ) u q ∧
          (mfderiv I 𝓘(ℝ, ℝ) u q : E →L[ℝ] ℝ) = L := by
        rintro _ rfl
        exact ⟨hu.mdifferentiableAt (by simp), rfl⟩
      obtain ⟨hu1, hu2⟩ := hut _ (hψp t)
      have h1 : L' v = c * L v := by
        refine (mfderiv_comp_apply p (g := u) (f := fun y => ψ (t, y)) hu1 hψt v).trans ?_
        exact (congrArg₂ (fun (L : E →L[ℝ] ℝ) x => L x) hu2 hcv).trans (L.map_smul c v)
      have hline : HasDerivAt (fun r : ℝ => a + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
      have h2 : HasDerivAt (fun r : ℝ => h (t, a + r • v)) (L' v) 0 := by
        have h3 : HasFDerivAt (fun y => u (ψ (t, e.symm y))) L' (a + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]
          exact (MDifferentiableAt.hasMFDerivAt (MDifferentiableAt.comp p hu1 hψt)).2.hasFDerivAt
            hrange
        exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun r : ℝ => a + r • v) h3 hline
      have h3 : HasDerivAt (fun r : ℝ => h (t, a + r • v)) (fderiv ℝ h (t, a) (0, v)) 0 := by
        have h4 : HasFDerivAt h (fderiv ℝ h (t, a)) (t, a + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]
          exact ((hh t).differentiableAt (by simp)).hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun r : ℝ => ((t, a + r • v) : ℝ × E)) h4
          ((hasDerivAt_const (0 : ℝ) t).prodMk hline)
      rw [h3.unique h2, h1]
      exact mul_pos hc hd
    · subst hw0
      have h1 : HasFDerivWithinAt (fun r => e (w r)) (ContinuousLinearMap.toSpanSingleton ℝ v)
          (Icc 0 1) 0 := by
        have h2 := hw.2
        simp only [mfld_simps] at h2
        exact h2
      exact h1.hasDerivWithinAt.congr_deriv (by simp)
  filter_upwards [hpos, hwp.eventually hnear, hwp (extChartAt_source_mem_nhds (I := I) p)]
    with r h1 h2 h3 t ht
  refine ⟨h2 t ht, ?_⟩
  have h4 : 0 < u (ψ (t, e.symm (e (w r)))) := h1 t ht
  rwa [e.left_inv h3] at h4

end Manifold

end
