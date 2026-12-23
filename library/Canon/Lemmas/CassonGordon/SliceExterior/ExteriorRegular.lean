/-
The level function of the exterior of a slice disc is regular.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.ExteriorHomology
import Canon.Lemmas.Tangle.StrandLinking
import Canon.Lemmas.TopManifold.AmbientChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The level function of the exterior is regular

At a point of level one half either the depth is strictly between `0` and `1`, and the level
varies along the ray, where the cut function is constant, or the depth is `1`, the cut-off is one
half and the level varies along the fibre of the tube.  So the exterior is modelled on convex
subsets of `ℝ⁴`.

## Main results

* `Knot.ConicalTube.CutFunction.fderiv_level_ne_zero`.
* `Knot.ConicalTube.CutFunction.convexModel_exterior`.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.ConicalTube.CutFunction

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : ConicalTube K}
  (G : CutFunction E)

/-- Along a ray the level varies where the depth is strictly between zero and one. -/
theorem fderiv_level_ne_zero_of_depth_lt_one {y : EuclideanSpace ℝ (Fin 4)}
    (hy : G.level y = 1 / 2) (hd : E.depth y < 1) : fderiv ℝ G.level y ≠ 0 := by
  intro h0
  set a := 1 - E.δ / 2 with ha
  have ha0 : 0 < a := by linarith [E.δ_lt_one]
  set den := 1 - a ^ 2 with hden
  have hden0 : 0 < den := E.depthDen_pos
  set cut := Real.smoothTransition (64 * ‖G.toFun y‖ ^ 2) with hcut
  have hy' : E.depth y * cut = 1 / 2 := hy
  have hna : a < ‖y‖ := by
    by_contra h
    exact hd.ne (E.depthProfile_of_le (norm_nonneg _) (not_lt.1 h))
  have hn1 : ‖y‖ < 1 := by
    by_contra h
    rw [show E.depth y = 0 from E.depthProfile_of_one_le (not_lt.1 h), zero_mul] at hy'
    norm_num at hy'
  obtain ⟨d, hd0, hdd⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition
    (x := (1 - ‖y‖ ^ 2) / den) (div_pos (by nlinarith [norm_nonneg y]) hden0)
    ((div_lt_one hden0).2 (by rw [hden]; nlinarith [norm_nonneg y]))
  -- the level along the ray
  have hray : (fun s : ℝ => G.level (s • y)) =ᶠ[𝓝 1]
      fun s => Real.smoothTransition ((1 - (s * ‖y‖) ^ 2) / den) * cut := by
    have hev : ∀ᶠ s : ℝ in 𝓝 1, 0 < s ∧ a < s * ‖y‖ :=
      (eventually_gt_nhds one_pos).and
        (((continuous_id.mul continuous_const).tendsto 1).eventually
          (eventually_gt_nhds (by simpa using hna)))
    filter_upwards [hev] with s ⟨hs0, hsa⟩
    have hn : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
    rw [level, depth, hn, hcut, ← G.radial (s • y) (hn ▸ hsa.le), ← G.radial y hna.le, hn,
      smul_smul, mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one]
    rfl
  have hinner : HasDerivAt (fun s : ℝ => (1 - (s * ‖y‖) ^ 2) / den)
      (-(2 * ‖y‖ ^ 2) / den) 1 := by
    have h := ((((hasDerivAt_id (1 : ℝ)).mul_const ‖y‖).pow 2).const_sub 1).div_const den
    refine h.congr_deriv ?_
    simp
    ring
  have h1 : HasDerivAt (fun s : ℝ => Real.smoothTransition ((1 - (s * ‖y‖) ^ 2) / den))
      (d * (-(2 * ‖y‖ ^ 2) / den)) 1 :=
    HasDerivAt.comp (h₂ := Real.smoothTransition) 1 (by rw [one_mul]; exact hdd) hinner
  have h2 : HasDerivAt (fun s : ℝ => G.level (s • y))
      (d * (-(2 * ‖y‖ ^ 2) / den) * cut) 1 := (h1.mul_const cut).congr_of_eventuallyEq hray
  have h3 : HasFDerivAt G.level (fderiv ℝ G.level y) ((1 : ℝ) • y) := by
    rw [one_smul]
    exact ((G.contDiff_level.differentiable (by simp)) y).hasFDerivAt
  have h5 : HasDerivAt (fun s : ℝ => G.level (s • y))
      (fderiv ℝ G.level y ((1 : ℝ) • y)) 1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • y) (1 : ℝ) h3
      ((hasDerivAt_id (1 : ℝ)).smul_const y)
  have h4 := h2.unique h5
  rw [h0, zero_apply] at h4
  have hcut0 : cut ≠ 0 := fun h => by rw [h, mul_zero] at hy'; norm_num at hy'
  have hq : -(2 * ‖y‖ ^ 2) / den ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (by positivity [show y ≠ 0 from norm_pos_iff.1 (ha0.trans hna)]))
      hden0.ne'
  exact mul_ne_zero (mul_ne_zero hd0.ne' hq) hcut0 h4

/-- In the tube the level varies along the fibre where the depth is one. -/
theorem fderiv_level_ne_zero_of_depth_eq_one {y : EuclideanSpace ℝ (Fin 4)}
    (hy : G.level y = 1 / 2) (hd : E.depth y = 1) : fderiv ℝ G.level y ≠ 0 := by
  intro h0
  have hcut : Real.smoothTransition (64 * ‖G.toFun y‖ ^ 2) = 1 / 2 := by
    rw [← hy, level, hd, one_mul]
  have hlt : 64 * ‖G.toFun y‖ ^ 2 < 1 := by
    by_contra h
    rw [Real.smoothTransition.one_of_one_le (not_lt.1 h)] at hcut
    norm_num at hcut
  have hpos : 0 < 64 * ‖G.toFun y‖ ^ 2 := by
    by_contra h
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 h)] at hcut
    norm_num at hcut
  obtain ⟨z, w, hw, rfl⟩ := G.mem_tube y (by nlinarith [norm_nonneg (G.toFun y)])
  rw [G.apply_tube z w (by linarith)] at hlt hpos
  obtain ⟨d, hd0, hdd⟩ :=
    TangleB.Curve.exists_pos_hasDerivAt_smoothTransition (x := 64 * ‖w‖ ^ 2) hpos hlt
  rw [E.depth_apply (by linarith)] at hd
  have hfib : (fun s : ℝ => G.level (E.toFun (z, s • w))) =ᶠ[𝓝 1]
      fun s => Real.smoothTransition (64 * (s * ‖w‖) ^ 2) := by
    have hev : ∀ᶠ s : ℝ in 𝓝 1, ‖s • w‖ < 1 / 2 :=
      ((continuous_id.smul continuous_const).norm.tendsto 1).eventually
        (eventually_lt_nhds (by simp; linarith))
    filter_upwards [hev] with s hs
    rw [G.level_apply_tube hs, hd, one_mul, norm_smul, Real.norm_eq_abs]
    congr 2
    rw [mul_pow, mul_pow, sq_abs]
  have hinner : HasDerivAt (fun s : ℝ => 64 * (s * ‖w‖) ^ 2) (128 * ‖w‖ ^ 2) 1 := by
    refine ((((hasDerivAt_id (1 : ℝ)).mul_const ‖w‖).pow 2).const_mul 64).congr_deriv ?_
    simp
    ring
  have h1 : HasDerivAt (fun s : ℝ => Real.smoothTransition (64 * (s * ‖w‖) ^ 2))
      (d * (128 * ‖w‖ ^ 2)) 1 :=
    HasDerivAt.comp (h₂ := Real.smoothTransition) 1 (by rw [one_mul]; exact hdd) hinner
  have h2 : HasDerivAt (fun s : ℝ => G.level (E.toFun (z, s • w))) (d * (128 * ‖w‖ ^ 2)) 1 :=
    h1.congr_of_eventuallyEq hfib
  have hcurve : HasDerivAt (fun s : ℝ => E.toFun (z, s • w))
      (fderiv ℝ E.toFun (z, w) ((0 : ℂ), (1 : ℝ) • w)) 1 := by
    have hc : ContDiffAt ℝ ∞ E.toFun (z, (1 : ℝ) • w) := E.contDiffOn.contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds
        ⟨mem_univ _, mem_ball_zero_iff.2 (by rw [one_smul]; linarith)⟩)
    have h := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_const (1 : ℝ) z).prodMk ((hasDerivAt_id (1 : ℝ)).smul_const w))
    rwa [one_smul] at h ⊢
  have h3 : HasFDerivAt G.level (fderiv ℝ G.level (E.toFun (z, w)))
      (E.toFun (z, (1 : ℝ) • w)) := by
    rw [one_smul]
    exact ((G.contDiff_level.differentiable (by simp)) _).hasFDerivAt
  have h5 : HasDerivAt (fun s : ℝ => G.level (E.toFun (z, s • w))) _ 1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => E.toFun (z, s • w)) (1 : ℝ) h3 hcurve
  have h4 := h2.unique h5
  rw [h0, zero_apply] at h4
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hpos; norm_num at hpos
  exact mul_ne_zero hd0.ne' (by positivity) h4

/-- **The level function is regular at one half.** -/
theorem fderiv_level_ne_zero {y : EuclideanSpace ℝ (Fin 4)} (hy : G.level y = 1 / 2) :
    fderiv ℝ G.level y ≠ 0 := by
  rcases (Real.smoothTransition.le_one _ : E.depth y ≤ 1).lt_or_eq with h | h
  · exact G.fderiv_level_ne_zero_of_depth_lt_one hy h
  · exact G.fderiv_level_ne_zero_of_depth_eq_one hy h

/-- **The exterior is modelled on convex subsets of `ℝ⁴`.** -/
theorem convexModel_exterior (x : ↥G.exterior) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 4))), Convex ℝ C ∧
      ∃ Φ : OpenPartialHomeomorph ↥G.exterior C, x ∈ Φ.source := by
  have hx : (1 : ℝ) / 2 ≤ G.level x.1 := x.2
  rcases hx.lt_or_eq with h | h
  · -- inside
    have hO : IsOpen {y | (1 : ℝ) / 2 < G.level y} :=
      isOpen_lt continuous_const G.contDiff_level.continuous
    let inc : ↥{y | (1 : ℝ) / 2 < G.level y} → ↥G.exterior := fun y =>
      ⟨y.1, (le_of_lt y.2 : (1 : ℝ) / 2 ≤ G.level y.1)⟩
    have hι : Topology.IsOpenEmbedding inc :=
      ⟨Topology.IsEmbedding.inclusion fun y (hy : (1 : ℝ) / 2 < G.level y) => le_of_lt hy, by
        convert hO.preimage (continuous_subtype_val (p := (· ∈ G.exterior))) using 1
        ext y
        exact ⟨fun hy => hy.elim fun z hz => hz ▸ z.2, fun hy => ⟨⟨y.1, hy⟩, rfl⟩⟩⟩
    have : Nonempty ↥{y | (1 : ℝ) / 2 < G.level y} := ⟨⟨x.1, h⟩⟩
    refine ⟨univ, convex_univ, ((hι.toOpenPartialHomeomorph _).symm.trans
      (hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).transHomeomorph
        (Homeomorph.Set.univ _).symm, ?_, ?_⟩
    · exact ⟨⟨x.1, h⟩, mem_univ _, rfl⟩
    · exact mem_univ _
  · -- on the boundary
    set f' := fderiv ℝ G.level x.1
    have hne : f' ≠ 0 := G.fderiv_level_ne_zero h.symm
    have hrange : f'.range = ⊤ := by
      obtain ⟨v, hv⟩ : ∃ v, f' v ≠ 0 := by
        by_contra! hv
        exact hne (ContinuousLinearMap.ext hv)
      exact LinearMap.range_eq_top.2 fun c => ⟨(c / f' v) • v, by
        show f' ((c / f' v) • v) = c
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    have hstrict : HasStrictFDerivAt G.level f' x.1 :=
      G.contDiff_level.contDiffAt.hasStrictFDerivAt (by simp)
    have hrk : Module.finrank ℝ f'.ker = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      have h1 := f'.toLinearMap.finrank_range_add_finrank_ker
      rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h1
      rw [finrank_euclideanSpace_fin]
      omega
    let ι := ContinuousLinearEquiv.ofFinrankEq hrk
    let Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin (3 + 1))) :=
      (hstrict.implicitToOpenPartialHomeomorph G.level f' hrange).transHomeomorph
        (((Homeomorph.prodComm _ _).trans
          (ι.toHomeomorph.prodCongr (Homeomorph.subRight (1 / 2 : ℝ)))).trans
            (TopManifold.consCoord 3))
    have hΘ : ∀ z, Θ z 0 = G.level z - 1 / 2 := fun z =>
      (TopManifold.consCoord_apply_zero 3 _).trans rfl
    obtain ⟨Φ, hΦ, -⟩ := TopManifold.exists_halfSpace_chart_of_ambient Θ G.exterior
      (fun z _ => by rw [hΘ, sub_nonneg]; rfl) x
      (HasStrictFDerivAt.mem_implicitToOpenPartialHomeomorph_source hstrict hrange)
    exact ⟨{v : EuclideanSpace ℝ (Fin 4) | 0 ≤ v 0},
      convex_halfSpace_ge (𝕜 := ℝ) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0, Φ, hΦ⟩

end Knot.ConicalTube.CutFunction

end
