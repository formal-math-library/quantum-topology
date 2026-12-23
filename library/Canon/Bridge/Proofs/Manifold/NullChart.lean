import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SideChart

/-!
# A chart about a disc for a null core

The level `H = 0` of a side of a smooth three-manifold is an annulus with collar `ι`, and a map of
the disc into the side spans its core.  The map is pushed off the level inside its rim, and then
the core bounds a disc with a chart in which the side is the inside of the round cylinder.  No
regularity is asked of the map that spans the core.

## Main results

* `Canon.Smoothing.exists_disc_off_level`: pushing a disc off a level;
* `Canon.Smoothing.exists_nullChart`: the chart about the disc.
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A singular disc on the nonnegative side of a regular level can be pushed off the level inside
its rim. -/
theorem exists_disc_off_level {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ h (F z)) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧ (∀ z, ‖z‖ = 1 → F' z = F z) ∧
      ∀ z, ‖z‖ < 1 → 0 < h (F' z) := by
  have hD : IsCompact (F '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hF
  have hDh : ∀ y ∈ F '' closedBall 0 1, 0 ≤ h y := by
    rintro _ ⟨z, hz, rfl⟩
    exact hF0 z hz
  obtain ⟨Φ, X, δ, Ω, hc, hΩ, -, hδ⟩ := exists_isFlowCollar isOpen_univ hh.contMDiffOn
    (hD.inter_right (isClosed_singleton.preimage hh.continuous)) (subset_univ _)
    (fun y hy => hreg y hy.2) fun y hy => hy.2
  -- the points of the disc near the level, and the others
  have hΩ' : IsOpen (Ω ∩ h ⁻¹' Iio (δ / 2)) := hc.isOpen.inter (isOpen_Iio.preimage hh.continuous)
  obtain ⟨ε, hε, hmove⟩ := Metric.eventually_nhds_iff.1
    ((hD.diff hΩ').eventually_forall_of_forall_eventually
      (P := fun t y => Φ t y ∈ h ⁻¹' Ioi 0) (x₀ := (0 : ℝ)) fun y hy =>
        (hc.continuous_flow.tendsto (0, y)).eventually_mem
          ((isOpen_Ioi.preimage hh.continuous).mem_nhds (by
            rw [hc.zero]
            exact (hDh y hy.1).lt_of_ne fun h0 =>
              hy.2 ⟨hΩ ⟨hy.1, h0.symm⟩, (h0.symm.trans_lt (half_pos hδ) : h y < δ / 2)⟩)))
  set r : ℝ := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  have hrε : r < ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)
  have hrδ : r ≤ δ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  refine ⟨fun z => Φ (r * (1 - ‖z‖)) (F z), hc.continuous_flow.comp_continuousOn
    ((by fun_prop : Continuous fun z : ℂ => r * (1 - ‖z‖)).continuousOn.prodMk hF),
    fun z hz => by simp only [hz, sub_self, mul_zero, hc.zero], fun z hz => ?_⟩
  have ht0 : 0 < r * (1 - ‖z‖) := mul_pos hr (by linarith)
  have ht1 : r * (1 - ‖z‖) ≤ r := mul_le_of_le_one_right hr.le (by linarith [norm_nonneg z])
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  by_cases hy : F z ∈ Ω ∩ h ⁻¹' Iio (δ / 2)
  · have h0 := hF0 z hz'
    have h1 : h (F z) < δ / 2 := hy.2
    rw [(hc.move _ hy.1 (r * (1 - ‖z‖)) (abs_lt.2 ⟨by linarith, by linarith⟩)).2]
    exact add_pos_of_nonneg_of_pos h0 ht0
  · exact hmove (y := r * (1 - ‖z‖))
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht1.trans_lt hrε) _
      ⟨mem_image_of_mem F hz', hy⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The differential of a function is not zero where it is a coordinate of some map. -/
theorem mfderiv_ne_zero_of_comp_eq_snd {h : N → ℝ} {j : ℂ × ℝ → N} {p : ℂ × ℝ}
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (j p))
    (hj : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) j p) (hhj : h ∘ j =ᶠ[𝓝 p] Prod.snd) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (j p) ≠ 0 := fun h0 => by
  have h1 := mfderiv_comp p hh hj
  rw [h0, hhj.mfderiv_eq, mfderiv_eq_fderiv, fderiv_snd] at h1
  have h2 : (1 : ℝ) = 0 := DFunLike.congr_fun h1 ((0, 1) : ℂ × ℝ)
  exact one_ne_zero h2

/-- A chart about a disc that spans the core of an annulus in the level `H = 0`. -/
theorem exists_nullChart {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) {W : Set N}
    (hW : IsOpen W) {H : N → ℝ} (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W) {ι : ℂ × ℝ → N}
    (hinj : InjOn ι ({z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1))
    (hd : ∀ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p)
    (hιW : MapsTo ι ({z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1) W)
    (hιH : ∀ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1, H (ι p) = p.2)
    (hlevel : ∀ y ∈ W, H y = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo a b ∧ ι (z, 0) = y)
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y})
    (hFι : ∀ z ∈ sphere (0 : ℂ) 1, F z = ι (z, 0)) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧ closedBall 0 1 ×ˢ {0} ⊆ e.source ∧
      e.target ⊆ W ∧
      (∀ p ∈ e.source, (0 < H (e p) ↔ ‖p.1‖ < 1) ∧ (H (e p) = 0 ↔ ‖p.1‖ = 1)) ∧
      (fun z => e (z, 0)) '' sphere 0 1 = (fun z => ι (z, 0)) '' sphere 0 1 := by
  classical
  set A : Set (ℂ × ℝ) := {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1
  have hA : IsOpen A := (isOpen_Ioo.preimage continuous_norm).prod isOpen_Ioo
  have hA0 : ∀ z : ℂ, ‖z‖ ∈ Ioo a b → (z, (0 : ℝ)) ∈ A := fun z hz => ⟨hz, by simp⟩
  let U : TopologicalSpace.Opens N := ⟨W, hW⟩
  have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → N) := U.isLocalDiffeomorph_val
  let u₀ : U := ⟨F 0, (hFW (mem_closedBall_self zero_le_one)).1⟩
  let lift : N → U := fun y => if hy : y ∈ W then ⟨y, hy⟩ else u₀
  have hlift : ∀ {y : N}, y ∈ W → (lift y : N) = y := fun {y} hy => by simp only [lift, dif_pos hy]
  let j : ℂ × ℝ → U := fun p => lift (ι p)
  have hj : ∀ p ∈ A, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ j p := fun p hp => by
    have h1 : Subtype.val ∘ j =ᶠ[𝓝 p] ι :=
      (hA.eventually_mem hp).mono fun q hq => hlift (hιW hq)
    exact (hval _).of_comp (Topology.IsInducing.subtypeVal.continuousAt_iff.2
      ((hd p hp).contMDiffAt.continuousAt.congr h1.symm)) ((hd p hp).congr_of_eventuallyEq h1)
  let h : U → ℝ := fun x => H x
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h :=
    hH.comp_contMDiff contMDiff_subtype_val fun x => x.2
  have hhj : ∀ p ∈ A, h (j p) = p.2 := fun p hp => by
    change H (lift (ι p)) = _
    rw [hlift (hιW hp), hιH p hp]
  have hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := fun x hx => by
    obtain ⟨z, hz, hzx⟩ := hlevel x x.2 hx
    have h1 : j (z, 0) = x := Subtype.ext ((hlift (hιW (hA0 z hz))).trans hzx)
    rw [← h1]
    exact mfderiv_ne_zero_of_comp_eq_snd (hh.mdifferentiableAt (by simp))
      ((hj _ (hA0 z hz)).mdifferentiableAt (by simp)) ((hA.eventually_mem (hA0 z hz)).mono hhj)
  obtain ⟨F', hF', hF'1, hF'0⟩ := exists_disc_off_level hh hreg (F := fun z => lift (F z))
    (Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (hF.congr fun z hz => hlift (hFW hz).1)) fun z hz => by
      change 0 ≤ H (lift (F z))
      rw [hlift (hFW hz).1]
      exact (hFW hz).2
  obtain ⟨e, he, he', hsrc, hsides, hrim⟩ := Chartwise.exists_meridianChart_of_pos hh hreg
    (a := fun z => j (z, 0)) ha ha1 hb
    (fun z hz => ((hj _ (hA0 z hz)).contMDiffAt.comp z
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt).contMDiffWithinAt)
    (fun z hz w hw hzw => congrArg Prod.fst (hinj (hA0 z hz) (hA0 w hw) (by
      rw [← hlift (hιW (hA0 z hz)), ← hlift (hιW (hA0 w hw))]
      exact congrArg Subtype.val hzw)))
    (fun z hz => ⟨fun x => ((hj _ (hA0 z hz)).localInverse x).1,
      contDiff_fst.contMDiff.contMDiffAt.comp _ (hj _ (hA0 z hz)).localInverse_contMDiffAt,
      ((by fun_prop : Continuous fun w : ℂ => (w, (0 : ℝ))).continuousAt.eventually
        (hj _ (hA0 z hz)).localInverse_eventuallyEq_left).mono fun w hw => congrArg Prod.fst hw⟩)
    (fun z hz => hhj _ (hA0 z hz)) hF' hF'0 fun z hz => by
      rw [hF'1 z hz, hFι z (mem_sphere_zero_iff_norm.2 hz)]
  let v : OpenPartialHomeomorph U N := U.openPartialHomeomorphSubtypeCoe ⟨u₀⟩
  refine ⟨e.trans v, contMDiff_subtype_val.comp_contMDiffOn (he.mono inter_subset_left), ?_,
    fun p hp => ⟨hsrc hp, mem_univ _⟩, fun y hy => ?_, fun p hp => hsides p hp.1, ?_⟩
  · rintro _ ⟨⟨x, -, rfl⟩, hx⟩
    have hv : ∀ x : U, v.symm x = x := fun x => v.left_inv (mem_univ x)
    refine ((hval x).contMDiffAt_comp_iff_o.1 ?_).contMDiffWithinAt
    rw [show (e.trans v).symm ∘ Subtype.val = e.symm from funext fun x => congrArg e.symm (hv x)]
    exact he'.contMDiffAt (e.open_target.mem_nhds (hv x ▸ hx))
  · obtain ⟨x, -, rfl⟩ := hy.1
    exact x.2
  · exact ((image_image Subtype.val (fun z => e (z, (0 : ℝ))) (sphere 0 1)).symm.trans
      (congrArg (Subtype.val '' ·) hrim)).trans ((image_image _ _ _).trans (image_congr fun z hz =>
        hlift (hιW (hA0 z (by rw [mem_sphere_zero_iff_norm.1 hz]; exact ⟨ha1, hb⟩)))))

end Canon.Smoothing

end
