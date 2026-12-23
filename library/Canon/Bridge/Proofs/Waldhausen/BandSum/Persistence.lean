/-
Crossings persist under a small push of a core.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Turn
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Persistence of crossings

If the core of a band crosses that of another transversely then so does every nearby parallel of
it, as often, on any interval of parameters whose ends are off the other core.

## Main results

* `WaldhausenSphere.Band.Tube.eventually_level`: crossings with the parallels.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere.Band

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {a k : Band h}

namespace Tube

variable (T : k.Tube)

/-- A point of the surface in the tube is on the core exactly where the radius vanishes. -/
theorem mem_core_iff {x : N} (h0 : h x = 0) : x ∈ k.core ↔ x ∈ T.dom ∧ T.radial x = 0 := by
  refine ⟨fun hx => ?_, fun ⟨hx, hr⟩ => ?_⟩
  · rw [← k.range_strip_zero] at hx
    obtain ⟨y, rfl⟩ := hx
    exact T.strip_mem (p := (0, y)) (by simpa using T.width_pos)
  · rw [← k.range_strip_zero]
    exact ⟨T.angle 0 x, by simpa [hr] using T.strip_angle hx h0 0⟩

/-- **Persistence of crossings.**  On an interval with ends off the core of `k` the parallels of
the core of `a` cross that of `k` transversely and as often as the core of `a` does. -/
theorem eventually_level [T2Space N] [IsManifold (𝓡 3) ∞ N] (hak : a.IsTransverse k) {c d : ℝ}
    (hc : a.strip (0, c) ∉ k.core) (hd : a.strip (0, d) ∉ k.core) :
    {y ∈ Icc c d | a.strip (0, y) ∈ k.core}.Finite ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < Real.log 2 ∧
        {y ∈ Icc c d | a.strip (ε, y) ∈ k.core}.Finite ∧
        {y ∈ Icc c d | a.strip (ε, y) ∈ k.core}.ncard =
          {y ∈ Icc c d | a.strip (0, y) ∈ k.core}.ncard ∧
        ∀ y ∈ Icc c d, a.strip (ε, y) ∈ k.core →
          a.strip (ε, y) ∈ T.dom ∧ deriv (fun u => T.radial (a.strip (ε, u))) y ≠ 0 := by
  classical
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B : Set (ℝ × ℝ) := {p | |p.1| < Real.log 2}
  have hB : IsOpen B := isOpen_lt continuous_fst.abs continuous_const
  have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ a.strip B := fun p hp =>
    (a.contMDiffAt_strip hp).contMDiffWithinAt
  set U : Set (ℝ × ℝ) := B ∩ a.strip ⁻¹' T.dom
  have hU : IsOpen U := hA.continuousOn.isOpen_inter_preimage hB T.isOpen_dom
  set F : ℝ × ℝ → ℝ := fun p => T.radial (a.strip p)
  have hF : ContDiffOn ℝ ∞ F U := fun p hp => (contMDiffAt_iff_contDiffAt.1
    ((T.contMDiffAt_radial hp.2).comp p (a.contMDiffAt_strip hp.1))).contDiffWithinAt
  set G : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1)
  have hG : ContinuousOn G U :=
    (hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hslice : ∀ p ∈ U, HasDerivAt (fun u => F (p.1, u)) (G p) p.2 := fun p hp =>
    ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl
  have hmem : ∀ p ∈ U, (a.strip p ∈ k.core ↔ F p = 0) := fun p hp =>
    (T.mem_core_iff (a.map_strip hp.1)).trans (and_iff_right hp.2)
  have hcoreU : ∀ p ∈ B, a.strip p ∈ k.core → p ∈ U := fun p hp hx =>
    ⟨hp, ((T.mem_core_iff (a.map_strip hp)).1 hx).1⟩
  set Z : Set ℝ := {y ∈ Icc c d | a.strip (0, y) ∈ k.core}
  have h0B : ∀ y : ℝ, ((0 : ℝ), y) ∈ B := fun y => by simpa [B] using hl
  -- one crossing
  have hone : ∀ y ∈ Z, ∃ r > 0, Icc (y - r) (y + r) ⊆ Ioo c d ∧ ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ u ∈ Icc (y - r) (y + r), (ε, u) ∈ U ∧ G (ε, u) ≠ 0) ∧
        ∃! u, u ∈ Ioo (y - r) (y + r) ∧ F (ε, u) = 0 := by
    rintro y ⟨hy, hyk⟩
    have hyI : y ∈ Ioo c d := ⟨lt_of_le_of_ne hy.1 fun h => hc (h ▸ hyk),
      lt_of_le_of_ne hy.2 fun h => hd (h ▸ hyk)⟩
    have hp : ((0 : ℝ), y) ∈ U := hcoreU _ (h0B y) hyk
    rw [← k.range_strip_zero] at hyk
    obtain ⟨w, hw⟩ := hyk
    have hG0 : G (0, y) ≠ 0 := by
      rw [← (hslice _ hp).deriv]
      exact (T.deriv_radial_ne_zero hak.symm hw).2
    have hF0 : F (0, y) = 0 := (hmem _ hp).1 (k.range_strip_zero ▸ ⟨w, hw⟩)
    have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), y), p ∈ U ∧ 0 < G (0, y) * G p := by
      refine Filter.Eventually.and (hU.mem_nhds hp) ?_
      exact ((continuousAt_const.mul (hG.continuousAt (hU.mem_nhds hp))).tendsto.eventually_const_lt
        (mul_self_pos.2 hG0))
    obtain ⟨ρ, hρ, hρev⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨r₀, hr₀, hr₀sub⟩ := Metric.isOpen_iff.1 isOpen_Ioo y hyI
    set r := min (r₀ / 2) (ρ / 2)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    refine ⟨r, hr, fun u hu => hr₀sub ?_, ?_⟩
    · rw [Real.ball_eq_Ioo]
      constructor <;> linarith [hu.1, hu.2, min_le_left (r₀ / 2) (ρ / 2)]
    have hbox : ∀ ε : ℝ, |ε| < ρ → ∀ u ∈ Icc (y - r) (y + r),
        (ε, u) ∈ U ∧ 0 < G (0, y) * G (ε, u) := fun ε hε u hu => hρev (by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [Real.dist_eq] using hε, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, min_le_right (r₀ / 2) (ρ / 2)])
    set σ := G (0, y)
    have hmono : ∀ ε : ℝ, |ε| < ρ →
        StrictMonoOn (fun u => σ * F (ε, u)) (Icc (y - r) (y + r)) := fun ε hε => by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u hu => ?_) fun u hu => ?_
      · exact ((hslice _ (hbox ε hε u hu).1).const_mul σ).continuousAt.continuousWithinAt
      · rw [interior_Icc] at hu
        rw [((hslice _ (hbox ε hε u (Ioo_subset_Icc_self hu)).1).const_mul σ).deriv]
        exact (hbox ε hε u (Ioo_subset_Icc_self hu)).2
    have h00 : |(0 : ℝ)| < ρ := by simpa using hρ
    have hlow : σ * F (0, y - r) < 0 := by
      have := hmono 0 h00 ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
        (show y - r < y by linarith)
      simpa [hF0] using this
    have hup : 0 < σ * F (0, y + r) := by
      have := hmono 0 h00 ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
        (show y < y + r by linarith)
      simpa [hF0] using this
    have hcont : ∀ u ∈ Icc (y - r) (y + r), ContinuousAt (fun ε => σ * F (ε, u)) 0 := fun u hu =>
      continuousAt_const.mul (ContinuousAt.comp (g := F) (f := fun ε : ℝ => (ε, u))
        (hF.continuousOn.continuousAt (hU.mem_nhds (hbox 0 h00 u hu).1))
        (continuous_id.prodMk continuous_const).continuousAt)
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hρ,
      (hcont (y - r) ⟨le_rfl, by linarith⟩).tendsto.eventually_lt_const hlow,
      (hcont (y + r) ⟨by linarith, le_rfl⟩).tendsto.eventually_const_lt hup] with ε hε h1 h2
    refine ⟨fun u hu => ⟨(hbox ε hε u hu).1, fun h => ?_⟩, ?_⟩
    · have := (hbox ε hε u hu).2
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo (show y - r ≤ y + r by linarith)
      (fun u hu => ((hslice _ (hbox ε hε u hu).1).const_mul σ).continuousAt.continuousWithinAt)
      ⟨h1, h2⟩
    refine ⟨u, ⟨hu, (mul_eq_zero.1 hu0).resolve_left hG0⟩, fun u' ⟨hu', hu'0⟩ => ?_⟩
    exact (hmono ε hε).injOn (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hu)
      ((by rw [hu'0, mul_zero] : σ * F (ε, u') = 0).trans hu0.symm)
  -- the crossings are finitely many
  choose! r hr hrI hrev using hone
  have hZc : IsCompact Z := by
    have hcont : Continuous fun y : ℝ => a.strip (0, y) := continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (g := a.strip) (f := fun y : ℝ => ((0 : ℝ), y))
        (a.contMDiffAt_strip (h0B y)).continuousAt (continuous_const.prodMk
            continuous_id).continuousAt
    have hkc : IsClosed k.core := ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      (k.contMDiffOn.continuousOn.mono fun _ hz =>
        Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))).isClosed
    exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hkc.preimage hcont)) fun _ h => h.1
  have huniq : ∀ z ∈ Z, ∀ z' ∈ Z, z' ∈ Ioo (z - r z) (z + r z) → z' = z := by
    intro z hz z' hz' hzz
    obtain ⟨h1, u, -, hu⟩ := (hrev z hz).self_of_nhds
    have e1 : F (0, z') = 0 := (hmem _ (h1 z' (Ioo_subset_Icc_self hzz)).1).1 hz'.2
    have hzI : z ∈ Ioo (z - r z) (z + r z) := ⟨by linarith [hr z hz], by linarith [hr z hz]⟩
    have e2 : F (0, z) = 0 := (hmem _ (h1 z (Ioo_subset_Icc_self hzI)).1).1 hz.2
    exact (hu z' ⟨hzz, e1⟩).trans (hu z ⟨hzI, e2⟩).symm
  have hZfin : Z.Finite := by
    obtain ⟨t, ht⟩ := hZc.elim_finite_subcover
      (fun z : Z => Ioo ((z : ℝ) - r z) ((z : ℝ) + r z)) (fun _ => isOpen_Ioo) fun z hz =>
        mem_iUnion.2 ⟨⟨z, hz⟩, by linarith [hr z hz], by linarith [hr z hz]⟩
    refine (t.finite_toSet.image Subtype.val).subset fun z hz => ?_
    obtain ⟨z', hz't, hzz⟩ := mem_iUnion₂.1 (ht hz)
    exact ⟨z', hz't, (huniq z' z'.2 z hz hzz).symm⟩
  refine ⟨hZfin, ?_⟩
  -- disjoint windows about them
  obtain ⟨s, hs, hssep⟩ : ∃ s : ℝ → ℝ, (∀ z ∈ Z, 0 < s z ∧ s z ≤ r z) ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (Ioo (z - s z) (z + s z)) (Ioo (z' - s z') (z' + s z'))
          := by
    refine ⟨fun z => r z / 2, fun z hz => ⟨half_pos (hr z hz), half_le_self (hr z hz).le⟩,
      fun z hz z' hz' hne => disjoint_left.2 fun u hu hu' => ?_⟩
    rcases le_total (r z) (r z') with hle | hle
    · exact hne (huniq z' hz' z hz ⟨by linarith [hu.2, hu'.1], by linarith [hu.1, hu'.2]⟩)
    · exact hne (huniq z hz z' hz' ⟨by linarith [hu.1, hu'.2], by linarith [hu.2, hu'.1]⟩).symm
  set C : Set ℝ := Icc c d \ ⋃ z ∈ Z, Ioo (z - s z) (z + s z)
  have hC : IsCompact C := isCompact_Icc.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)
  have hCev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u ∈ C, |ε| < Real.log 2 ∧ a.strip (ε, u) ∉ k.core := by
    refine hC.eventually_forall_of_forall_eventually
      (P := fun ε u => |ε| < Real.log 2 ∧ a.strip (ε, u) ∉ k.core) fun u hu => ?_
    have hkc : IsClosed k.core := ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      (k.contMDiffOn.continuousOn.mono fun _ hz =>
        Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))).isClosed
    have hnot : a.strip (0, u) ∉ k.core := fun h => hu.2 (mem_iUnion₂.2
      ⟨u, ⟨hu.1, h⟩, by linarith [(hs u ⟨hu.1, h⟩).1], by linarith [(hs u ⟨hu.1, h⟩).1]⟩)
    filter_upwards [hB.mem_nhds (h0B u), (a.contMDiffAt_strip (h0B u)).continuousAt.eventually_mem
      (hkc.isOpen_compl.mem_nhds hnot)] with p hp1 hp2 using ⟨hp1, hp2⟩
  have hwin : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ Z, |ε| < Real.log 2 ∧
      (∀ u ∈ Icc (z - r z) (z + r z), (ε, u) ∈ U ∧ G (ε, u) ≠ 0) ∧
      (∃! u, u ∈ Ioo (z - r z) (z + r z) ∧ F (ε, u) = 0) ∧
      ∃ u ∈ Ioo (z - s z) (z + s z), F (ε, u) = 0 := by
    refine (eventually_all_finite hZfin).2 fun z hz => ?_
    have hsz := hs z hz
    have hedge : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < Real.log 2 :=
      (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hl
    -- the zero in the large window is in the small one, the rest of it being free of crossings
    set C' : Set ℝ := Icc (z - r z) (z + r z) \ Ioo (z - s z) (z + s z)
    have hC' : IsCompact C' := isCompact_Icc.diff isOpen_Ioo
    have hC'ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u ∈ C', F (ε, u) ≠ 0 := by
      refine hC'.eventually_forall_of_forall_eventually (P := fun ε u => F (ε, u) ≠ 0)
        fun u hu => ?_
      obtain ⟨h1, -⟩ := (hrev z hz).self_of_nhds
      have huU : ((0 : ℝ), u) ∈ U := (h1 u hu.1).1
      refine (hF.continuousOn.continuousAt (hU.mem_nhds huU)).eventually_ne fun h0 => ?_
      -- a second zero would give a critical point
      have hzI : z ∈ Icc (z - r z) (z + r z) := ⟨by linarith [hr z hz], by linarith [hr z hz]⟩
      have huz : u ≠ z := fun h => hu.2 (by rw [h]; exact ⟨by linarith [hsz.1], by linarith
        [hsz.1]⟩)
      have hF0z : F (0, z) = 0 := (hmem _ (h1 z hzI).1).1 hz.2
      have hsubI : Icc (min u z) (max u z) ⊆ Icc (z - r z) (z + r z) :=
        Icc_subset_Icc (le_min hu.1.1 hzI.1) (max_le hu.1.2 hzI.2)
      obtain ⟨w, hw, hw0⟩ := exists_deriv_eq_zero (f := fun v => F (0, v)) (min_lt_max.2 huz)
        (fun v hv => (hslice _ (h1 v (hsubI hv)).1).continuousAt.continuousWithinAt) (by
          rcases le_total u z with hle | hle
          · rw [min_eq_left hle, max_eq_right hle, h0, hF0z]
          · rw [min_eq_right hle, max_eq_left hle, h0, hF0z])
      have hwI := hsubI (Ioo_subset_Icc_self hw)
      exact (h1 w hwI).2 ((hslice _ (h1 w hwI).1).deriv ▸ hw0)
    filter_upwards [hedge, hrev z hz, hC'ev] with ε h1 ⟨h2, h3⟩ h4
    refine ⟨h1, h2, h3, ?_⟩
    obtain ⟨u, ⟨hu, hu0⟩, -⟩ := h3
    exact ⟨u, by_contra fun hn => h4 u ⟨Ioo_subset_Icc_self hu, hn⟩ hu0, hu0⟩
  filter_upwards [hCev, hwin, (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hl]
    with ε hε₁ hε₂ hεl
  choose! u hu hu0 using fun z hz => (hε₂ z hz).2.2.2
  have hsub : ∀ z ∈ Z, Ioo (z - s z) (z + s z) ⊆ Ioo (z - r z) (z + r z) := fun z hz =>
    Ioo_subset_Ioo (by linarith [(hs z hz).2]) (by linarith [(hs z hz).2])
  have himage : {y ∈ Icc c d | a.strip (ε, y) ∈ k.core} = u '' Z := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hyk⟩
      by_cases hyC : y ∈ C
      · exact absurd hyk (hε₁ y hyC).2
      · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (by_contra fun h => hyC ⟨hy, h⟩)
        obtain ⟨-, h2, ⟨v, -, hv⟩, -⟩ := hε₂ z hz
        refine ⟨z, hz, ?_⟩
        exact (hv (u z) ⟨hsub z hz (hu z hz), hu0 z hz⟩).trans
          (hv y ⟨hsub z hz hyz, (hmem _ (h2 y (Ioo_subset_Icc_self (hsub z hz hyz))).1).1 hyk⟩).symm
    · rintro _ ⟨z, hz, rfl⟩
      have hm := Ioo_subset_Icc_self (hsub z hz (hu z hz))
      exact ⟨Ioo_subset_Icc_self (hrI z hz hm),
        (hmem _ ((hε₂ z hz).2.1 _ hm).1).2 (hu0 z hz)⟩
  have hinj : InjOn u Z := fun z hz z' hz' he => by
    by_contra hne
    exact disjoint_left.1 (hssep z hz z' hz' hne) (hu z hz) (he ▸ hu z' hz')
  refine ⟨hεl, himage ▸ hZfin.image u, himage ▸ hinj.ncard_image, fun y hy hyk => ?_⟩
  obtain ⟨z, hz, rfl⟩ := himage.subset ⟨hy, hyk⟩
  obtain ⟨-, h2, -, -⟩ := hε₂ z hz
  obtain ⟨h3, h4⟩ := h2 _ (Ioo_subset_Icc_self (hsub z hz (hu z hz)))
  exact ⟨h3.2, by rwa [← (hslice _ h3).deriv] at h4⟩

end Tube

end WaldhausenSphere.Band
