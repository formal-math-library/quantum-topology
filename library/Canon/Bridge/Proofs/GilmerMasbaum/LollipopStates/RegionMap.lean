/-
The plane less the centres of the holes as the planar region.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.RadialSqueeze
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalStrands
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The plane less the centres of the holes

A drawing in the planar region sees no difference between the region and the plane less the
centres of its holes: a diffeomorphism of the second onto the first fixes any given compact set.
It pushes the points out of the holes along the rays from their centres and squeezes the plane
into the disc.

## Main results

* `Canon.BHMVPlanar.exists_regionMap`: the map;
* `Canon.BHMVPlanar.exists_diffeomorph_planarRegion`: a surface drawn in the plane less the
  centres, as the region.
-/

noncomputable section

open Set Filter Complex Module
open scoped ContDiff Topology Manifold

namespace Canon.BHMVPlanar

open Skein.Torus (planeManifoldOrientation)

variable {g : ℕ}

/-- Where a map agrees nearby with a moved radial map, it has its smoothness and its Jacobian. -/
theorem det_pos_of_eventuallyEq_rayStretch {F : ℂ → ℂ} {φ : ℝ → ℝ} {a b z : ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hz : z - a ≠ 0) (hpos : 0 < φ ‖z - a‖) (hd : 0 < deriv φ ‖z - a‖)
    (h : F =ᶠ[𝓝 z] fun w => b + rayStretch φ (w - a)) :
    ContDiffAt ℝ ∞ F z ∧ 0 < (fderiv ℝ F z).det := by
  have hc := contDiffAt_rayStretch hφ hz
  refine ⟨(contDiffAt_const.add
    (hc.comp z (contDiffAt_id.sub contDiffAt_const))).congr_of_eventuallyEq h, ?_⟩
  rw [h.fderiv_eq, fderiv_const_add, fderiv_comp_sub,
    det_fderiv_rayStretch hz (hφ.differentiable (by simp) _).hasDerivAt]
  exact mul_pos hd (div_pos hpos (norm_pos_iff.2 hz))

/-- The middles of different holes are three apart or more. -/
theorem three_le_norm_centre_sub {i j : Fin g} (h : i ≠ j) :
    3 ≤ ‖(petalCentre i : ℂ) - (petalCentre j : ℂ)‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, le_abs]
  rcases lt_or_gt_of_ne h with h | h <;> have := petalCentre_add_three_le h
  · exact .inr (by linarith)
  · exact .inl (by linarith)

/-- The middles of the holes are within the radius of the disc, less two. -/
theorem norm_centre_le (j : Fin g) : ‖(petalCentre j : ℂ)‖ ≤ 3 * g := by
  have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [petalCentre]
  constructor <;> linarith

/-- The planar region in terms of distances. -/
theorem mem_planarRegion_iff_norm {z : ℂ} :
    equivRealProdCLM z ∈ planarRegion g ↔
      ‖z‖ < 3 * g + 2 ∧ ∀ j : Fin g, 1 < ‖z - (petalCentre j : ℂ)‖ := by
  rw [mem_planarRegion, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by positivity)]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.lt_sqrt zero_le_one, one_pow]
  simp [petalCentre]

/-- The motion out of one hole. -/
def holeShift (φ : ℝ → ℝ) (c z : ℂ) : ℂ := rayStretch φ (z - c) - (z - c)

/-- The motion out of the holes. -/
def openHoles (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  z + ∑ j : Fin g, holeShift φ (petalCentre j : ℂ) z

/-- **The plane less the centres as the region**: an injective map with positive Jacobian onto
the planar region that fixes a given compact subset of it. -/
theorem exists_regionMap {K : Set ℂ} (hK : IsCompact K)
    (hKr : equivRealProdCLM '' K ⊆ (planarRegion g : Set (ℝ × ℝ))) :
    ∃ Φ : ℂ → ℂ, InjOn Φ (range fun j : Fin g => (petalCentre j : ℂ))ᶜ ∧
      Φ '' (range fun j : Fin g => (petalCentre j : ℂ))ᶜ =
        equivRealProdCLM ⁻¹' (planarRegion g : Set (ℝ × ℝ)) ∧
      (∀ z ∈ (range fun j : Fin g => (petalCentre j : ℂ))ᶜ,
        ContDiffAt ℝ ∞ Φ z ∧ 0 < (fderiv ℝ Φ z).det) ∧
      ∀ z ∈ K, Φ z = z := by
  set c : Fin g → ℂ := fun j => (petalCentre j : ℂ) with hc
  set P : ℝ := 3 * g + 2 with hP
  have hKm : ∀ z ∈ K, ‖z‖ < P ∧ ∀ j, 1 < ‖z - c j‖ := fun z hz =>
    mem_planarRegion_iff_norm.1 (hKr ⟨z, hz, rfl⟩)
  have hex : ∃ b, 1 < b ∧ b < 3 / 2 ∧ ∀ z ∈ K, ∀ j, b ≤ ‖z - c j‖ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨5 / 4, by norm_num, by norm_num, by simp⟩
    have hm : ∀ j, ∃ b, 1 < b ∧ ∀ z ∈ K, b ≤ ‖z - c j‖ := fun j => by
      obtain ⟨z₀, hz₀, hmin⟩ :=
        hK.exists_isMinOn hne ((continuous_id.sub continuous_const).norm.continuousOn
          (f := fun z => ‖z - c j‖))
      exact ⟨_, (hKm z₀ hz₀).2 j, fun z hz => hmin hz⟩
    choose b hb hbK using hm
    obtain ⟨β, hβ, hle⟩ : ∃ β, 1 < β ∧ ∀ j, β ≤ b j := by
      rcases (univ : Set (Fin g)).eq_empty_or_nonempty with he | hg
      · exact ⟨2, by norm_num, fun j => absurd (he ▸ mem_univ j) (notMem_empty j)⟩
      obtain ⟨j₀, -, hj₀⟩ := Set.exists_min_image univ b finite_univ hg
      exact ⟨b j₀, hb j₀, fun j => hj₀ j (mem_univ j)⟩
    exact ⟨min β (5 / 4), lt_min hβ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun z hz j => ((min_le_left _ _).trans (hle j)).trans (hbK j z hz)⟩
  obtain ⟨b, hb1, hb2, hbK⟩ := hex
  obtain ⟨a, haP, haD, haK⟩ : ∃ a, a < P ∧ 3 * (g : ℝ) + 1 ≤ a ∧ ∀ z ∈ K, ‖z‖ ≤ a := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨3 * g + 1, by rw [hP]; linarith, le_rfl, by simp⟩
    obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne (continuous_norm.continuousOn)
    exact ⟨max (3 * g + 1) ‖z₀‖, max_lt (by rw [hP]; linarith) (hKm z₀ hz₀).1, le_max_left _ _,
      fun z hz => le_trans (hmax hz) (le_max_right _ _)⟩
  obtain ⟨φ, hφc, hφd, hφ0, hφb⟩ := exists_openingProfile hb1
  obtain ⟨χ, hχc, hχd, hχP, hχa, hχlim⟩ := exists_squeezingProfile haP
  have hφm : StrictMonoOn φ (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hφc.continuous.continuousOn fun r hr =>
      hφd r (interior_subset hr : r ∈ Ici (0 : ℝ))
  have hφ1 : ∀ r, 0 < r → 1 < φ r := fun r hr => by
    rw [← hφ0]
    exact hφm self_mem_Ici hr.le hr
  have hχm : StrictMono χ := strictMono_of_deriv_pos hχd
  have ha0 : (0 : ℝ) ≤ a := le_trans (by positivity) haD
  have hχ0 : ∀ r, 0 < r → 0 < χ r := fun r hr => by
    rw [← hχa 0 ha0]
    exact hχm hr
  -- near one hole the motions out of the others are trivial
  have hfar : ∀ (j i : Fin g) (z : ℂ), i ≠ j → ‖z - c j‖ < 3 / 2 → 3 / 2 < ‖z - c i‖ :=
    fun j i z hij hz => by
      have := norm_sub_le_norm_sub_add_norm_sub (c i) z (c j)
      rw [norm_sub_rev (c i) z] at this
      linarith [show 3 ≤ ‖c i - c j‖ from three_le_norm_centre_sub hij]
  have hshift0 : ∀ (i : Fin g) (z : ℂ), b ≤ ‖z - c i‖ → holeShift φ (c i) z = 0 := fun i z h => by
    rw [holeShift, rayStretch_eq_self (hφb _ h), sub_self]
  have hnear : ∀ (j : Fin g) (z : ℂ), ‖z - c j‖ < 3 / 2 →
      openHoles (g := g) φ z = c j + rayStretch φ (z - c j) := fun j z hz => by
    rw [openHoles, Finset.sum_eq_single j
      (fun i _ hij => hshift0 i z (hb2.le.trans (hfar j i z hij hz).le))
      (fun h => absurd (Finset.mem_univ j) h)]
    show z + holeShift φ (c j) z = _
    rw [holeShift]
    ring
  have hout : ∀ z : ℂ, (∀ j, b ≤ ‖z - c j‖) → openHoles (g := g) φ z = z := fun z hz => by
    rw [openHoles, Finset.sum_eq_zero fun i _ => hshift0 i z (hz i), add_zero]
  have hU : ∀ z ∈ (range c)ᶜ, ∀ j, z - c j ≠ 0 := fun z hz j h =>
    hz ⟨j, (sub_eq_zero.1 h).symm⟩
  -- its distances from the middles
  have himg : ∀ z ∈ (range c)ᶜ, (∀ j, 1 < ‖openHoles (g := g) φ z - c j‖) ∧
      ∀ j, ‖z - c j‖ < 3 / 2 ↔ ‖openHoles (g := g) φ z - c j‖ < 3 / 2 := fun z hz => by
    by_cases hj : ∃ j, ‖z - c j‖ < 3 / 2
    · obtain ⟨j, hj⟩ := hj
      have hn : ‖openHoles (g := g) φ z - c j‖ = φ ‖z - c j‖ := by
        rw [hnear j z hj, add_sub_cancel_left,
          norm_rayStretch (hU z hz j) (zero_le_one.trans (hφ1 _ (norm_pos_iff.2 (hU z hz j))).le)]
      have hlt : φ ‖z - c j‖ < 3 / 2 := by
        have h3 : (3 / 2 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 (by norm_num)
        exact (hφm (norm_nonneg _) h3 hj).trans_le (hφb (3 / 2) hb2.le).le
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rcases eq_or_ne i j with rfl | hij
        · rw [hn]
          exact hφ1 _ (norm_pos_iff.2 (hU z hz i))
        · linarith [hfar j i _ hij (hn ▸ hlt)]
      · rcases eq_or_ne i j with rfl | hij
        · exact iff_of_true hj (hn ▸ hlt)
        · exact iff_of_false (hfar j i z hij hj).le.not_gt (hfar j i _ hij (hn ▸ hlt)).le.not_gt
    · push Not at hj
      rw [hout z fun j => hb2.le.trans (hj j)]
      exact ⟨fun j => by linarith [hj j], fun j => Iff.rfl⟩
  refine ⟨rayStretch χ ∘ openHoles (g := g) φ, ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · -- injective
    have h1 : InjOn (openHoles (g := g) φ) (range c)ᶜ := fun z hz w hw h => by
      by_cases hj : ∃ j, ‖z - c j‖ < 3 / 2
      · obtain ⟨j, hj⟩ := hj
        have hw' : ‖w - c j‖ < 3 / 2 := ((himg w hw).2 j).2 (h ▸ ((himg z hz).2 j).1 hj)
        rw [hnear j z hj, hnear j w hw', add_right_inj] at h
        refine sub_left_injective (injOn_rayStretch (s := {x : ℂ | x ≠ 0}) (by simp)
          (fun x hx => zero_lt_one.trans (hφ1 _ (norm_pos_iff.2 hx)))
          (hφm.injOn.mono fun r ⟨x, _, hx⟩ => hx ▸ norm_nonneg x) (hU z hz j) (hU w hw j) h)
      · push Not at hj
        have hw' : ∀ j, 3 / 2 ≤ ‖w - c j‖ := fun j => not_lt.1 fun hlt =>
          (hj j).not_gt (((himg z hz).2 j).2 (h ▸ ((himg w hw).2 j).1 hlt))
        rwa [hout z fun j => hb2.le.trans (hj j), hout w fun j => hb2.le.trans (hw' j)] at h
    intro z hz w hw h
    refine h1 hz hw ?_
    rcases eq_or_ne (openHoles (g := g) φ z) 0 with h0 | h0 <;>
      rcases eq_or_ne (openHoles (g := g) φ w) 0 with h0' | h0'
    · rw [h0, h0']
    · exfalso
      have := norm_rayStretch h0' (hχ0 _ (norm_pos_iff.2 h0')).le
      rw [← show rayStretch χ (openHoles (g := g) φ z) =
          rayStretch χ (openHoles (g := g) φ w) from h,
        h0] at this
      simp [rayStretch] at this
      exact (hχ0 _ (norm_pos_iff.2 h0')).ne this
    · exfalso
      have := norm_rayStretch h0 (hχ0 _ (norm_pos_iff.2 h0)).le
      rw [show rayStretch χ (openHoles (g := g) φ z) =
          rayStretch χ (openHoles (g := g) φ w) from h,
        h0'] at this
      simp [rayStretch] at this
      exact (hχ0 _ (norm_pos_iff.2 h0)).ne this
    · exact injOn_rayStretch (s := {x : ℂ | x ≠ 0}) (by simp)
        (fun x hx => hχ0 _ (norm_pos_iff.2 hx)) hχm.injective.injOn h0 h0' h
  · -- onto the region
    have hball : ∀ y : ℂ, (∀ j, 1 < ‖y - c j‖) →
        ‖rayStretch χ y‖ < P ∧ ∀ j, 1 < ‖rayStretch χ y - c j‖ := fun y hy => by
      rcases eq_or_ne y 0 with rfl | hy0
      · refine ⟨by simp only [rayStretch, smul_zero, norm_zero]; linarith, fun j => ?_⟩
        simpa [rayStretch] using hy j
      have hn := norm_rayStretch hy0 (hχ0 _ (norm_pos_iff.2 hy0)).le
      refine ⟨hn ▸ hχP _, fun j => ?_⟩
      rcases le_or_gt ‖y‖ a with hle | hgt
      · rw [rayStretch_eq_self (hχa _ hle)]
        exact hy j
      · have hlt : a < ‖rayStretch χ y‖ := by
          rw [hn, ← hχa a le_rfl]
          exact hχm hgt
        linarith [norm_sub_norm_le (rayStretch χ y) (c j), show ‖c j‖ ≤ 3 * g from norm_centre_le j]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_planarRegion_iff_norm.2 (hball _ (himg z hz).1)
    · obtain ⟨hyP, hyh⟩ := mem_planarRegion_iff_norm.1 hy
      obtain ⟨x, hxy, hxh⟩ : ∃ x, rayStretch χ x = y ∧ ∀ j, 1 < ‖x - c j‖ := by
        rcases le_or_gt ‖y‖ a with hle | hgt
        · exact ⟨y, rayStretch_eq_self (hχa _ hle), hyh⟩
        obtain ⟨r₁, hr₁, hr₁a⟩ :=
          ((hχlim.eventually (eventually_gt_nhds hyP)).and (eventually_ge_atTop a)).exists
        obtain ⟨r, hr, hre⟩ := intermediate_value_Icc hr₁a hχc.continuous.continuousOn
          (show ‖y‖ ∈ Icc (χ a) (χ r₁) from ⟨by rw [hχa a le_rfl]; exact hgt.le, hr₁.le⟩)
        have hra : a < r := lt_of_le_of_ne hr.1 fun e => by
          rw [← e, hχa a le_rfl] at hre
          linarith
        obtain ⟨x, hx, hxy⟩ := exists_rayStretch_eq
          (norm_pos_iff.1 (lt_of_le_of_lt ha0 hgt)) (lt_of_le_of_lt ha0 hra) hre
        exact ⟨x, hxy, fun j => by
          linarith [norm_sub_norm_le x (c j), show ‖c j‖ ≤ 3 * g from norm_centre_le j]⟩
      by_cases hj : ∃ j, ‖x - c j‖ < 3 / 2
      · obtain ⟨j, hj⟩ := hj
        obtain ⟨r, hr, hre⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 3 / 2 by norm_num)
          hφc.continuous.continuousOn
          (show ‖x - c j‖ ∈ Icc (φ 0) (φ (3 / 2)) from
            ⟨hφ0 ▸ (hxh j).le, by rw [hφb (3 / 2) hb2.le]; exact hj.le⟩)
        have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun e => by
          rw [← e, hφ0] at hre
          linarith [hxh j]
        have hr32 : r < 3 / 2 := lt_of_le_of_ne hr.2 fun e => by
          rw [e, hφb (3 / 2) hb2.le] at hre
          linarith
        obtain ⟨w, hw, hwx⟩ := exists_rayStretch_eq
          (norm_pos_iff.1 (lt_trans one_pos (hxh j))) hr0 hre
        refine ⟨c j + w, ?_, ?_⟩
        · rintro ⟨i, hi⟩
          rcases eq_or_ne i j with rfl | hij
          · rw [left_eq_add] at hi
            subst hi
            rw [norm_zero] at hw
            linarith
          · have := hfar j i (c j + w) hij (by rwa [add_sub_cancel_left, hw])
            rw [← hi, sub_self, norm_zero] at this
            linarith
        · show rayStretch χ (openHoles (g := g) φ (c j + w)) = y
          rw [hnear j _ (by rwa [add_sub_cancel_left, hw]), add_sub_cancel_left, hwx,
            add_sub_cancel, hxy]
      · push Not at hj
        refine ⟨x, fun ⟨j, h⟩ => ?_, ?_⟩
        · have := hj j
          rw [← h, sub_self, norm_zero] at this
          linarith
        · show rayStretch χ (openHoles (g := g) φ x) = y
          rw [hout x fun j => hb2.le.trans (hj j), hxy]
  · -- smooth, with positive Jacobian
    have h1 : ContDiffAt ℝ ∞ (openHoles (g := g) φ) z ∧
        0 < (fderiv ℝ (openHoles (g := g) φ) z).det := by
      by_cases hj : ∃ j, ‖z - c j‖ < 3 / 2
      · obtain ⟨j, hj⟩ := hj
        refine det_pos_of_eventuallyEq_rayStretch hφc (hU z hz j)
          (zero_lt_one.trans (hφ1 _ (norm_pos_iff.2 (hU z hz j)))) (hφd _ (norm_nonneg _))
          (a := c j) (b := c j) ?_
        filter_upwards [((continuous_id.sub continuous_const).norm.isOpen_preimage _ isOpen_Iio
          |>.mem_nhds (x := z) (show ‖z - c j‖ ∈ Iio (3 / 2 : ℝ) from hj))] with w hw
        exact hnear j w hw
      · push Not at hj
        have hev : openHoles (g := g) φ =ᶠ[𝓝 z] id := by
          have hall : ∀ᶠ w in 𝓝 z, ∀ j, b ≤ ‖w - c j‖ := eventually_all.2 fun j => by
            filter_upwards [((continuous_id.sub continuous_const).norm.isOpen_preimage _
              isOpen_Ioi).mem_nhds (x := z) (show ‖z - c j‖ ∈ Ioi b by
                exact lt_of_lt_of_le hb2 (hj j))] with w hw
            exact le_of_lt hw
          filter_upwards [hall] with w hw
          exact hout w hw
        refine ⟨contDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
        rw [hev.fderiv_eq, fderiv_id]
        simp [ContinuousLinearMap.det]
    set y := openHoles (g := g) φ z
    have h2 : ContDiffAt ℝ ∞ (rayStretch χ) y ∧ 0 < (fderiv ℝ (rayStretch χ) y).det := by
      rcases eq_or_ne y 0 with h0 | h0
      · have hev : rayStretch χ =ᶠ[𝓝 y] id := by
          have : {w : ℂ | ‖w‖ < a} ∈ 𝓝 y :=
            (isOpen_lt continuous_norm continuous_const).mem_nhds
              (by rw [mem_ofPred_eq, h0, norm_zero]; linarith)
          filter_upwards [this] with w hw
          exact rayStretch_eq_self (hχa _ (le_of_lt hw))
        refine ⟨contDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
        rw [hev.fderiv_eq, fderiv_id]
        simp [ContinuousLinearMap.det]
      · exact det_pos_of_eventuallyEq_rayStretch hχc (a := 0) (b := 0) (by simpa using h0)
          (by simpa using hχ0 _ (norm_pos_iff.2 h0)) (hχd _) (.of_forall fun w => by simp)
    refine ⟨h2.1.comp z h1.1, ?_⟩
    rw [fderiv_comp z (h2.1.differentiableAt (by simp)) (h1.1.differentiableAt (by simp)),
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos h2.2 h1.2
  · show rayStretch χ (openHoles (g := g) φ z) = z
    rw [hout z (hbK z hz), rayStretch_eq_self (hχa _ (haK z hz))]

/-- A linear map of positive determinant, read in pairs, carries the orientation of `ℂ` to that of
the coordinate plane. -/
theorem preservesOrientation_pair_comp {D : ℂ →L[ℝ] ℂ} (hD : 0 < D.det) :
    PreservesOrientation ((equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp D).toLinearMap
      PlanarDomain.complexOrientation Skein.Torus.planeOrientation := by
  refine PreservesOrientation.comp (preservesOrientation_self_iff_det_pos _ _ |>.2 hD) ?_
  set bC := Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)
  have hC : PlanarDomain.complexOrientation = bC.orientation := by
    rw [Basis.orientation_reindex]
    rfl
  set bP := (Basis.finTwoProd ℝ).reindex (finCongr (by simp : 2 = finrank ℝ (ℝ × ℝ)))
  rw [hC, show Skein.Torus.planeOrientation = bP.orientation from rfl, Basis.orientation,
    Basis.orientation, preservesOrientation_rayOfNeZero_iff _ _
      (by rw [Complex.finrank_real_complex]; simp) bC, bC.det_self, one_mul]
  have : frameMap (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).toLinearMap
      (by rw [Complex.finrank_real_complex]; simp) bC = bP := by
    funext i
    simp only [frameMap, bC, bP, Basis.reindex_apply]
    generalize hk : (finCongr _).symm (Fin.cast _ i) = k
    have hk' : (finCongr (by simp : 2 = finrank ℝ (ℝ × ℝ))).symm i = k := by
      subst hk; rfl
    rw [hk']
    fin_cases k <;> simp
  rw [this, bP.det_self]
  exact one_pos

/-- **A surface drawn in the plane less the centres, as the planar region**: what is drawn in a
compact subset of the region stays where it is. -/
theorem exists_diffeomorph_planarRegion {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {o : Manifold.Orientation (𝓡 2) F} {e : F → ℂ}
    (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (hinj : Function.Injective e)
    (hrange : range e = (range fun j : Fin g => (petalCentre j : ℂ))ᶜ)
    (ho : o.Preserves PlanarDomain.planeOrientation e) {K : Set ℂ} (hK : IsCompact K)
    (hKr : equivRealProdCLM '' K ⊆ (planarRegion g : Set (ℝ × ℝ))) :
    ∃ ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g,
      IsOrientationPreserving o.toOther (planeManifoldOrientation.restrict (planarRegion g)) ψ ∧
        ∀ x, e x ∈ K → (ψ x : ℝ × ℝ) = equivRealProdCLM (e x) := by
  obtain ⟨Φ, hΦi, hΦr, hΦd, hΦK⟩ := exists_regionMap hK hKr
  have hex : ∀ x, e x ∈ (range fun j : Fin g => (petalCentre j : ℂ))ᶜ := fun x =>
    hrange ▸ mem_range_self x
  set f : F → planarRegion g := fun x =>
    ⟨equivRealProdCLM (Φ (e x)),
      (hΦr ▸ mem_image_of_mem Φ (hex x) : Φ (e x) ∈ equivRealProdCLM ⁻¹' _)⟩
  have hfd : ∀ x, ContDiffAt ℝ ∞ (equivRealProdCLM ∘ Φ) (e x) := fun x =>
    equivRealProdCLM.contDiff.contDiffAt.comp _ (hΦd _ (hex x)).1
  have hF : ∀ x, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (Subtype.val ∘ f) x := fun x =>
    (hfd x).contMDiffAt.comp x (he x).contMDiffAt
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ f := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ f univ x).1 (hF x)
  -- the differential in the plane
  have hval : ∀ x, mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) f x =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ((equivRealProdCLM ∘ Φ) ∘ e) x := fun x => by
    rw [show (equivRealProdCLM ∘ Φ) ∘ e = Subtype.val ∘ f from rfl,
      mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((hf x).mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
    rfl
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => hinj (hΦi (hex x) (hex y) ?_), fun y => ?_⟩
    · exact equivRealProdCLM.injective (congrArg Subtype.val h)
    · have hy : equivRealProdCLM.symm y ∈ equivRealProdCLM ⁻¹' (planarRegion g : Set (ℝ × ℝ)) := by
        simp
      obtain ⟨z, hz, hzy⟩ := hΦr ▸ hy
      obtain ⟨x, rfl⟩ := hrange.symm ▸ hz
      exact ⟨x, Subtype.ext (by simp [f, hzy])⟩
  have hpres : ∀ x, PreservesOrientation
      (differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (equivRealProdCLM ∘ Φ) (e x)).toLinearMap
      PlanarDomain.complexOrientation Skein.Torus.planeOrientation := fun x => by
    have : fderiv ℝ (equivRealProdCLM ∘ Φ) (e x) =
        (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp (fderiv ℝ Φ (e x)) := by
      rw [fderiv_comp _ equivRealProdCLM.differentiableAt
        ((hΦd _ (hex x)).1.differentiableAt (by simp)), ContinuousLinearEquiv.fderiv]
    rw [differential, mfderiv_eq_fderiv, this]
    exact preservesOrientation_pair_comp (hΦd _ (hex x)).2
  have hcomp : ∀ x, o.PreservesAt (Manifold.Orientation.ofOther planeManifoldOrientation)
      ((equivRealProdCLM ∘ Φ) ∘ e) x := fun x =>
    Manifold.Orientation.PreservesAt.comp
      ((PlanarDomain.planeOrientation.preservesAt_iff_other
        (Manifold.Orientation.ofOther planeManifoldOrientation) _ _).2 (hpres x)) (ho x)
      ((hfd x).contMDiffAt.mdifferentiableAt (by simp))
      ((he x).contMDiffAt.mdifferentiableAt (by simp))
  have hd : ∀ x, Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) f x) := fun x => by
    obtain ⟨A, hA, -⟩ := hcomp x
    rw [hval x]
    exact (funext hA : ⇑A = _) ▸ A.bijective
  obtain ⟨ψ, hψ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hf hbij hd
  refine ⟨ψ, ?_, fun x hx => ?_⟩
  · rw [hψ, ← Manifold.Orientation.toOther_ofOther (planeManifoldOrientation),
      ← Manifold.Orientation.toOther_restrictOpens, Manifold.Orientation.preserves_toOther_iff]
    intro x
    exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      ((Manifold.Orientation.ofOther planeManifoldOrientation).restrictOpens_preserves _ (f x))
      (hcomp x) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hf x).mdifferentiableAt (by simp))
  · rw [hψ]
    show equivRealProdCLM (Φ (e x)) = _
    rw [hΦK _ hx]

end Canon.BHMVPlanar

end
