import Canon.Lemmas.Clasper.HopfClasp.Calculus
import Canon.Lemmas.Clasper.RadialMap
import Canon.Lemmas.Clasper.StdTube
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Squeezes of the plane into starlike regions

A radial map of the plane (`Clasper.radialMap`) whose radii are left alone up to a smooth radius and
stay bounded beyond it embeds the plane in a given open set and fixes a given compact set, as soon
as the open set contains the segments from the origin to the compact set.

## Main results

* `Clasper.smoothPosAt_planeMap`: a map of the plane with positive Jacobian, with the height
  kept, is smooth with positive Jacobian.
* `Clasper.exists_planeSqueeze`: the squeeze of the plane into a starlike region.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- A map of the plane with positive Jacobian, with the height kept, is smooth with positive
Jacobian. -/
theorem smoothPosAt_planeMap {f : ℂ → ℂ} {p : ℝ × ℂ} (hf : ContDiffAt ℝ ∞ f p.2)
    (hd : 0 < (fderiv ℝ f p.2).det) : SmoothPosAt (fun q : ℝ × ℂ => (q.1, f q.2)) p := by
  refine ⟨contDiffAt_fst.prodMk (hf.comp p contDiffAt_snd), ?_⟩
  have h : HasFDerivAt (fun q : ℝ × ℂ => (q.1, f q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ f p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk
      (((hf.differentiableAt (by simp)).hasFDerivAt).comp p hasFDerivAt_snd)
  have e : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ f p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.prodMap LinearMap.id (fderiv ℝ f p.2 : ℂ →ₗ[ℝ] ℂ) := by
    ext q <;> simp
  rw [h.fderiv, ContinuousLinearMap.det, e, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact hd

/-- The increasing map of the half line which is the identity up to `a` and stays below
`a + η`. -/
def radiusSqueeze (a η r : ℝ) : ℝ := a + η * compressProfile ((r - a) / η)

theorem radiusSqueeze_of_le {a η r : ℝ} (hη : 0 < η) (hr : r ≤ a) : radiusSqueeze a η r = r := by
  rw [radiusSqueeze, compressProfile_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) hη.le)]
  field_simp
  ring

theorem radiusSqueeze_le {a η : ℝ} (hη : 0 < η) (r : ℝ) : radiusSqueeze a η r ≤ a + η := by
  have h := mul_le_mul_of_nonneg_left (compressProfile_le_one ((r - a) / η)) hη.le
  rw [radiusSqueeze]
  linarith

theorem radiusSqueeze_pos {a η r : ℝ} (ha : 0 < a) (hη : 0 < η) (hr : 0 < r) :
    0 < radiusSqueeze a η r := by
  rcases le_or_gt r a with h | h
  · rwa [radiusSqueeze_of_le hη h]
  · have := mul_pos hη (compressProfile_pos (div_pos (sub_pos.2 h) hη))
    rw [radiusSqueeze]
    linarith

theorem strictMono_radiusSqueeze (a : ℝ) {η : ℝ} (hη : 0 < η) :
    StrictMono (radiusSqueeze a η) := fun r s h => by
  have h' : compressProfile ((r - a) / η) < compressProfile ((s - a) / η) :=
    strictMono_compressProfile (div_lt_div_of_pos_right (by linarith) hη)
  have := mul_lt_mul_of_pos_left h' hη
  show a + η * _ < a + η * _
  linarith

theorem exists_hasDerivAt_radiusSqueeze (a : ℝ) {η : ℝ} (hη : 0 < η) (r : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (radiusSqueeze a η) d r := by
  have h := ((hasDerivAt_compressProfile ((r - a) / η)).comp r
    (((hasDerivAt_id r).sub_const a).div_const η)).const_mul η |>.const_add a
  refine ⟨_, ?_, h⟩
  rw [mul_left_comm, mul_one_div_cancel hη.ne', mul_one]
  exact compressProfile_deriv_pos _

/-- **The squeeze of the plane into a starlike region.**  If an open set `U` contains the origin
and the segments from it to the points of a compact set `K`, then an orientation-preserving
embedding of the plane in `U` fixes every point of `K`. -/
theorem exists_planeSqueeze {U K : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hK : IsCompact K)
    (hseg : ∀ z ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, s • z ∈ U) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ Function.Injective g ∧ (∀ z, 0 < (fderiv ℝ g z).det) ∧
      (∀ z, g z ∈ U) ∧ EqOn g id K := by
  -- the admissible radii in a direction
  let T : ℂ → Set ℝ := fun u => {t | 0 < t ∧ (‖u‖ = 1 →
    (∀ w ∈ K, w = ‖w‖ • u → ‖w‖ < t) ∧ ∀ s ∈ Icc (0 : ℝ) t, s • u ∈ U)}
  have hT : ∀ u, Convex ℝ (T u) := fun u => by
    refine (convex_iff_ordConnected).2 ⟨fun x hx y hy t ht => ⟨hx.1.trans_le ht.1, fun h => ?_⟩⟩
    exact ⟨fun w hw he => ((hx.2 h).1 w hw he).trans_le ht.1,
      fun s hs => (hy.2 h).2 s ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hloc : ∀ u₀, ∃ t, ∀ᶠ u in 𝓝 u₀, t ∈ T u := by
    intro u₀
    by_cases h1 : ‖u₀‖ = 1
    swap
    · exact ⟨1, (continuous_norm.continuousAt.eventually_ne h1).mono
        fun u hu => ⟨one_pos, fun h => absurd h hu⟩⟩
    -- the farthest point of `K` in this direction
    obtain ⟨R, hR0, hRU, hRK⟩ : ∃ R : ℝ, 0 ≤ R ∧ (∀ s ∈ Icc (0 : ℝ) R, s • u₀ ∈ U) ∧
        ∀ w ∈ K, w = ‖w‖ • u₀ → ‖w‖ ≤ R := by
      have hc : IsCompact (K ∩ {w | w = ‖w‖ • u₀}) :=
        hK.inter_right (isClosed_eq continuous_id (by fun_prop))
      rcases (K ∩ {w | w = ‖w‖ • u₀}).eq_empty_or_nonempty with he | hne
      · refine ⟨0, le_rfl, fun s hs => ?_, fun w hw h => ?_⟩
        · rw [le_antisymm hs.2 hs.1, zero_smul]
          exact h0
        · exact absurd (show w ∈ K ∩ {w | w = ‖w‖ • u₀} from ⟨hw, h⟩) (he ▸ notMem_empty w)
      · obtain ⟨m, ⟨hmK, hm⟩, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
        refine ⟨‖m‖, norm_nonneg _, fun s hs => ?_, fun w hw h => hmax ⟨hw, h⟩⟩
        rcases eq_or_ne ‖m‖ 0 with hm0 | hm0
        · rw [le_antisymm (hs.2.trans hm0.le) hs.1, zero_smul]
          exact h0
        · have := hseg m hmK (s / ‖m‖) ⟨div_nonneg hs.1 (norm_nonneg _),
            div_le_one_of_le₀ hs.2 (norm_nonneg _)⟩
          have e : s • u₀ = (s / ‖m‖) • m := by
            calc s • u₀ = (s / ‖m‖ * ‖m‖) • u₀ := by rw [div_mul_cancel₀ _ hm0]
              _ = (s / ‖m‖) • ‖m‖ • u₀ := mul_smul _ _ _
              _ = (s / ‖m‖) • m := congrArg _ (show m = ‖m‖ • u₀ from hm).symm
          rwa [e]
    have hc : IsCompact ((fun s : ℝ => s • u₀) '' Icc 0 R) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨η, hη, hηU⟩ := hc.exists_cthickening_subset_open hU
      (image_subset_iff.2 hRU)
    have hRη : ∀ s ∈ Icc (0 : ℝ) (R + η), s • u₀ ∈ U := by
      intro s hs
      refine hηU (mem_cthickening_of_dist_le _ (min s R • u₀) η _
        (mem_image_of_mem _ ⟨le_min hs.1 hR0, min_le_right _ _⟩) ?_)
      rw [dist_eq_norm, ← sub_smul, norm_smul, h1, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
      rcases le_total s R with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [hs.2]
    refine ⟨R + η, ?_⟩
    have e1 : ∀ᶠ u in 𝓝 u₀, ∀ w ∈ K, w ≠ ‖w‖ • u ∨ ‖w‖ < R + η := by
      refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
      rcases eq_or_ne w (‖w‖ • u₀) with he | he
      · have ho : IsOpen {p : ℂ × ℂ | ‖p.2‖ < R + η} := isOpen_lt (by fun_prop) continuous_const
        exact Filter.mem_of_superset
          (ho.mem_nhds (show (u₀, w) ∈ {p : ℂ × ℂ | ‖p.2‖ < R + η} by
            show ‖w‖ < R + η; linarith [hRK w hw he])) fun p hp => Or.inr hp
      · have ho : IsOpen {p : ℂ × ℂ | p.2 ≠ ‖p.2‖ • p.1} :=
          isOpen_ne_fun continuous_snd (by fun_prop)
        exact Filter.mem_of_superset
          (ho.mem_nhds (show (u₀, w) ∈ {p : ℂ × ℂ | p.2 ≠ ‖p.2‖ • p.1} from he))
          fun p hp => Or.inl hp
    have e2 : ∀ᶠ u in 𝓝 u₀, ∀ s ∈ Icc (0 : ℝ) (R + η), s • u ∈ U := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      exact (hU.preimage (show Continuous fun p : ℂ × ℝ => p.2 • p.1 by fun_prop)).mem_nhds
        (hRη s hs)
    filter_upwards [e1, e2] with u hu1 hu2
    exact ⟨by linarith, fun _ => ⟨fun w hw he => (hu1 w hw).resolve_left (not_not.2 he), hu2⟩⟩
  obtain ⟨a, ha⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℂ) (n := ⊤) hT hloc
  have hac : ContDiff ℝ ∞ (a : ℂ → ℝ) := contMDiff_iff_contDiff.1 a.contMDiff
  have hapos : ∀ u, 0 < a u := fun u => (ha u).1
  -- room around the chosen segments
  have hSeg : IsCompact ((fun p : ℂ × ℝ => (p.2 * a p.1) • p.1) '' (sphere 0 1 ×ˢ Icc 0 1)) :=
    ((isCompact_sphere 0 1).prod isCompact_Icc).image
      ((continuous_snd.mul (hac.continuous.comp continuous_fst)).smul continuous_fst)
  obtain ⟨η, hη, hηU⟩ := hSeg.exists_cthickening_subset_open hU (by
    rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    exact ((ha u).2 (mem_sphere_zero_iff_norm.1 hu)).2 _ ⟨mul_nonneg hs.1 (hapos u).le,
      mul_le_of_le_one_left (hapos u).le hs.2⟩)
  set φ : ℂ → ℝ → ℝ := fun u => radiusSqueeze (a u) η with hφ
  have hpos : ∀ u r, ‖u‖ = 1 → 0 < r → 0 < φ u r := fun u r _ hr =>
    radiusSqueeze_pos (hapos u) hη hr
  have hsm : ∀ u r, ‖u‖ = 1 → 0 < r → ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => φ q.1 q.2) (u, r) :=
    fun u r _ _ => ((hac.comp contDiff_fst).add (contDiff_const.mul (contDiff_compressProfile.comp
      ((contDiff_snd.sub (hac.comp contDiff_fst)).div_const η)))).contDiffAt
  -- the identity near the origin
  obtain ⟨u₁, hu₁, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩
    hac.continuous.continuousOn
  have hid : ∀ z : ℂ, ‖z‖ ≤ a (‖z‖⁻¹ • z) → radialMap φ z = z := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h
    · simp [radialMap]
    · rw [radialMap, hφ]
      beta_reduce
      rw [radiusSqueeze_of_le hη hz, div_self (norm_ne_zero_iff.2 h), one_smul]
  have hnear : radialMap φ =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (hapos u₁)] with z hz
    rcases eq_or_ne z 0 with rfl | h
    · simp [radialMap]
    · exact hid z ((mem_ball_zero_iff.1 hz).le.trans
        (hmin (mem_sphere_zero_iff_norm.2 (norm_inv_smul_self h))))
  have hne : ∀ {z : ℂ}, z ≠ 0 → radialMap φ z ≠ 0 := fun {z} h e => by
    have := hpos _ _ (norm_inv_smul_self h) (norm_pos_iff.2 h)
    rw [← norm_radialMap hpos h, e, norm_zero] at this
    exact lt_irrefl _ this
  have hz0 : radialMap φ 0 = 0 := by simp [radialMap]
  refine ⟨radialMap φ, contDiff_iff_contDiffAt.2 fun z => ?_, fun z w h => ?_, fun z => ?_,
    fun z => ?_, fun z hz => ?_⟩
  · rcases eq_or_ne z 0 with rfl | h
    · exact contDiffAt_id.congr_of_eventuallyEq hnear
    · exact contDiffAt_radialMap hsm h
  · by_cases hz : z = 0
    · subst hz
      by_contra hw
      exact hne (Ne.symm hw) (h.symm.trans hz0)
    · by_cases hw : w = 0
      · subst hw
        exact absurd (h.trans hz0) (hne hz)
      · exact radialMap_injOn hpos (fun u _ => (strictMono_radiusSqueeze _ hη).strictMonoOn _)
          hz hw h
  · rcases eq_or_ne z 0 with rfl | h
    · rw [hnear.fderiv_eq, fderiv_id, ContinuousLinearMap.det]
      simp
    · exact det_fderiv_radialMap_pos hpos hsm
        (fun u r _ _ => exists_hasDerivAt_radiusSqueeze _ hη r) h
  · rcases eq_or_ne z 0 with rfl | h
    · rwa [hz0]
    · have hu := norm_inv_smul_self h
      rw [radialMap_eq]
      set u := ‖z‖⁻¹ • z
      have hp := hpos u ‖z‖ hu (norm_pos_iff.2 h)
      rcases le_or_gt (φ u ‖z‖) (a u) with hle | hgt
      · exact ((ha u).2 hu).2 _ ⟨hp.le, hle⟩
      · refine hηU (mem_cthickening_of_dist_le _ (a u • u) η _
          ⟨(u, 1), ⟨mem_sphere_zero_iff_norm.2 hu, right_mem_Icc.2 zero_le_one⟩, by simp⟩ ?_)
        rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one,
          Real.norm_of_nonneg (sub_nonneg.2 hgt.le)]
        have := radiusSqueeze_le (a := a u) hη ‖z‖
        simp only [hφ]
        linarith
  · rcases eq_or_ne z 0 with rfl | h
    · exact hz0
    · refine hid z (((ha _).2 (norm_inv_smul_self h)).1 z hz ?_).le
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

end Clasper

end
