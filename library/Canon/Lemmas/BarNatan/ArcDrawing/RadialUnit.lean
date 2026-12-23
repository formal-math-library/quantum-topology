/-
A smoothing is homeomorphic to the smoothing placed into the radial picture.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Composite
import Canon.Lemmas.BarNatan.ArcDrawing.PlacingTrack
import Canon.Lemmas.BarNatan.ArcDrawing.RadialPicture
import Canon.Lemmas.BarNatan.EmbeddedLocal.SmoothingCollar
import Canon.Lemmas.Manifold.BallStretch

/-!
# Smoothings in the radial picture

A homeomorphism of the plane that keeps the points of the unit circle carries a smoothing to the
same smoothing placed into the radial picture: the smoothing is made radial near the circle, the
disc is squeezed into the hole, and the smoothing gets its old form there.

## Main results

* `RefinedNotions.exists_homeomorph_radialPicture`
-/

open Set Metric BarNatan CylinderCobordism Underlying RefinedNotions.EmbeddedLocal FurtherNotions

noncomputable section

namespace RefinedNotions

open ArcPicture (expand norm_two_mul_le shrink_two_mul)

variable {k : ℕ} {T : Set ℂ}

/-- The radial strands, in terms of the distance from the origin. -/
theorem mem_rays_iff {z : ℂ} :
    z ∈ rays k ↔ (1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1) ∧ ∃ j, z = ‖z‖ * markedPoint k j := by
  constructor
  · intro h
    obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 h
    have h1 : ‖polarPoint k j (r, 0)‖ = r := norm_polarPoint j (by linarith [hr.1])
    exact ⟨h1.symm ▸ hr, j, h1.symm ▸ polarPoint_zero j r⟩
  · rintro ⟨h, j, hj⟩
    exact mem_iUnion.2 ⟨j, ‖z‖, h, (polarPoint_zero j _).trans hj.symm⟩

/-- Points in the same direction lie on the same radial strand. -/
theorem smul_mem_rays_iff {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : 1 / 2 ≤ ‖z‖) (hz' : 1 / 2 ≤ ‖c • z‖)
    (h : ‖c • z‖ ≤ 1 ↔ ‖z‖ ≤ 1) : c • z ∈ rays k ↔ z ∈ rays k := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [mem_rays_iff, mem_rays_iff, and_iff_right hz, and_iff_right hz', h]
  refine and_congr_right fun _ => exists_congr fun j => ?_
  rw [norm_smul, Real.norm_of_nonneg hc.le, Complex.real_smul, Complex.ofReal_mul, mul_assoc,
    mul_right_inj' hc']

/-- The coordinate about the hole of the radial picture. -/
theorem coord_radialPicture (i : Fin 1) (z : ℂ) : (radialPicture k).coord i z = 4 * z := by
  simp only [ArcPicture.coord, radialPicture]
  ring

/-- Outside the hole of the radial picture there are the radial strands. -/
theorem mem_curve_radialPicture_iff {S : Fin 1 → Set ℂ} {z : ℂ} (hz : 1 / 2 < ‖z‖) :
    z ∈ (radialPicture k).curve S ↔ z ∈ rays k := by
  refine (radialPicture k).mem_curve_iff_of_notMem fun i => ?_
  rw [coord_radialPicture, norm_mul, Complex.norm_ofNat]
  linarith

/-- **A smoothing is made radial** outside the disc of radius `1 / 2` by a homeomorphism of the
plane that keeps the points of the unit circle. -/
theorem exists_homeomorph_mem_rays (hT : IsSmoothing (range (markedPoint k)) T) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ = 1 → F z = z) ∧ (∀ z, ‖F z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
      ∀ z, 1 / 2 ≤ ‖z‖ → (F.symm z ∈ T ↔ z ∈ rays k) := by
  obtain ⟨Θ, ρ, hΘ, hρ, h⟩ :=
    exists_isDiscIsotopy_collar hT ((radialPicture k).isSmoothing_curve fun _ => hT)
  obtain ⟨Θ', hΘ', hi⟩ := hΘ.exists_inverse
  obtain ⟨a, ha, ha1⟩ := exists_between (max_lt hρ one_half_lt_one)
  obtain ⟨hρa, ha2⟩ := max_lt_iff.1 ha
  obtain ⟨b, hab, hb⟩ := exists_between ha1
  obtain ⟨R, hRc, -, hRb, hRb', hRa⟩ :=
    Manifold.exists_radialStretch (E := ℂ) one_half_pos ha2.le hab
  have hR1 : ∀ z, ‖R z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    rcases le_total b ‖z‖ with h | h
    · rw [hRb z h]
    · exact ⟨fun _ => h.trans hb.le, fun _ => (hRb' z h).trans hb.le⟩
  let G : ℂ ≃ₜ ℂ :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun z => (hi 1 z).1
      right_inv := fun z => (hi 1 z).2
      continuous_toFun := hΘ.1.1.continuous.comp (Continuous.prodMk_right 1)
      continuous_invFun := hΘ'.1.1.continuous.comp (Continuous.prodMk_right 1) }
  refine ⟨G.trans R.symm.toHomeomorph, fun z hz => ?_, fun z => ?_, fun z hz => ?_⟩
  · exact R.symm_apply_eq.2 ((hΘ.2 1 z hz).trans (hRb z (hb.le.trans hz.ge)).symm)
  · refine (hR1 _).symm.trans ?_
    rw [show R ((G.trans R.symm.toHomeomorph) z) = Θ 1 z from R.apply_symm_apply _]
    exact ⟨fun h => (hi 1 z).1 ▸ hΘ'.norm_le_one h 1, fun h => hΘ.norm_le_one h 1⟩
  · have h1 : a ≤ ‖R z‖ := hRa z hz
    obtain ⟨c, hc, hcz⟩ := hRc z
    have h2 := Set.ext_iff.1 h (R z)
    rw [mem_sdiff, mem_sdiff, mem_closedBall_zero_iff, not_le, and_iff_left (hρa.trans_le h1),
      and_iff_left (hρa.trans_le h1), mem_curve_radialPicture_iff (ha2.trans_le h1)] at h2
    have h3 : R z ∈ Θ 1 '' T ↔ Θ' 1 (R z) ∈ T :=
      ⟨fun ⟨x, hx, e⟩ => e ▸ (hi 1 x).1.symm ▸ hx, fun h => ⟨_, h, (hi 1 _).2⟩⟩
    refine h3.symm.trans (h2.trans ?_)
    have h4 := hR1 z
    rw [hcz] at h1 h4 ⊢
    exact smul_mem_rays_iff hc hz (ha2.le.trans h1) h4

/-- **A smoothing placed into the radial picture** is carried to the given smoothing by a
homeomorphism of the plane that keeps the points of the unit circle. -/
theorem exists_homeomorph_radialPicture (hT : IsSmoothing (range (markedPoint k)) T) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ = 1 → e z = z) ∧ e '' T = ((radialPicture k).curve fun _ => T) ∧
      ∀ K ∈ pieces T, Disjoint K (sphere 0 1) → e '' K = (fun z => expand z / 4) '' K := by
  let P := radialPicture k
  obtain ⟨F, hF, hF1, hFT⟩ := exists_homeomorph_mem_rays hT
  have hF' : ∀ z, ‖z‖ = 1 → F.symm z = z := fun z hz => F.symm_apply_eq.2 (hF z hz).symm
  have hF1' : ∀ z, ‖z‖ ≤ 1 → ‖F.symm z‖ ≤ 1 := fun z hz =>
    (hF1 _).1 (by rwa [F.apply_symm_apply])
  obtain ⟨R, hRc, hRs, hRb, hRb', hRa⟩ := Manifold.exists_radialStretch (E := ℂ) (ε := 1 / 4)
    (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  let E : ℂ ≃ₜ ℂ :=
    { toFun := P.placedMap fun _ => F
      invFun := P.placedMap fun _ => F.symm
      left_inv := P.placedMap_placedMap (fun _ => hF) (fun _ z => (hF1 z).2) (fun _ => hF')
        fun _ => F.symm_apply_apply
      right_inv := P.placedMap_placedMap (fun _ => hF') (fun _ => hF1') (fun _ => hF)
        fun _ => F.apply_symm_apply
      continuous_toFun := P.continuous_placedMap (X := ℂ)
        (fun _ => F.continuous.comp continuous_snd) (fun _ _ z => (hF1 z).2) continuous_id
      continuous_invFun := P.continuous_placedMap (X := ℂ)
        (fun _ => F.symm.continuous.comp continuous_snd) (fun _ _ => hF1') continuous_id }
  have hE : E '' P.curve (fun _ => T) = P.curve fun _ => F '' T :=
    P.placedMap_image_curve (fun _ => hF) (fun _ z => (hF1 z).2) (fun _ => hF') (fun _ => hF1')
      (fun _ => F.symm_apply_apply) (fun _ => F.apply_symm_apply) fun _ => hT
  have hF2 : ∀ v, v ∈ F '' T ↔ F.symm v ∈ T := fun v =>
    Set.ext_iff.1 (F.toEquiv.image_eq_preimage_symm T) v
  have hhole : ∀ w, P.hole 0 (4 * w) = w := fun w =>
    coord_radialPicture 0 w ▸ P.hole_coord 0 w
  have key : ∀ w, F.symm (R w) ∈ T ↔ w ∈ P.curve fun _ => F '' T := fun w => by
    rcases lt_or_ge (3 / 4) ‖w‖ with hw | hw
    · rw [hRb w hw.le, hFT w (by linarith), mem_curve_radialPicture_iff (by linarith)]
    have hw4 : ‖4 * w‖ = 4 * ‖w‖ := by rw [norm_mul, Complex.norm_ofNat]
    have h1 := P.hole_mem_curve_iff (T := fun _ => F '' T) (fun _ z hz => by
      rw [hF2, hF' z hz, ← hT.2.2.2.2]
      exact (and_iff_left (mem_sphere_zero_iff_norm.2 hz)).symm) 0 (w := 4 * w) (by linarith)
    rw [hhole, hF2] at h1
    rw [h1]
    rcases le_total ‖w‖ (1 / 4) with hw' | hw'
    · have h2 : shrink (4 * w) = R w := by
        rw [shrink_of_le (by linarith), hRs w hw', Complex.real_smul, Complex.real_smul]
        push_cast
        ring
      rw [h2]
    · have h2 : 1 / 2 ≤ ‖shrink (4 * w)‖ := by
        obtain ⟨h3, h4⟩ := radialStep_mem (4 * w)
        rw [norm_shrink]
        nlinarith
      rw [hFT _ (hRa w hw'), hFT _ h2]
      obtain ⟨c, hc, hcw⟩ := hRc w
      have h3 : shrink (4 * w) = (shrinkFactor (4 * w) * 4 / c) • R w := by
        rw [hcw, smul_smul, div_mul_cancel₀ _ hc.ne', mul_smul, shrink, Complex.real_smul (x := 4),
          Complex.ofReal_ofNat]
      have h4 := norm_shrink_le (4 * w)
      have h5 := shrinkFactor_pos (4 * w)
      rw [h3] at h2 h4 ⊢
      exact (smul_mem_rays_iff (by positivity) (hRa w hw') h2
        (iff_of_true h4 ((hRb' w hw).trans (by norm_num)))).symm
  let e : ℂ ≃ₜ ℂ := F.trans (R.symm.toHomeomorph.trans E.symm)
  refine ⟨e, fun z hz => ?_, Set.ext fun z => ?_, fun K hK hKs => image_congr fun z hz => ?_⟩
  · have h1 : R.symm z = z := R.symm_apply_eq.2 (hRb z (by linarith)).symm
    change P.placedMap (fun _ => F.symm) (R.symm (F z)) = z
    rw [hF z hz, h1]
    refine P.placedMap_of_le (fun _ => hF') fun i => ?_
    rw [coord_radialPicture, norm_mul, Complex.norm_ofNat, hz]
    norm_num
  · exact (Set.ext_iff.1 (e.toEquiv.image_eq_preimage_symm T) z).trans
      ((key (E z)).trans (hE ▸ E.injective.mem_set_image))
  · have hFz : ‖F z‖ ≤ 1 / 2 := by
      by_contra! h
      have hzT : z ∈ T := subset_of_mem_pieces hK hz
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((hFT (F z) h.le).1 (by rwa [F.symm_apply_apply]))
      have h1 : F.symm '' ray k j ⊆ T := by
        rintro _ ⟨x, hx, rfl⟩
        have hx' := mem_iUnion.2 ⟨j, hx⟩
        exact (hFT x (mem_rays_iff.1 hx').1.1).2 hx'
      have h2 : IsPreconnected (F.symm '' ray k j) :=
        (isPreconnected_Icc.image _ ((continuous_polarPoint k j).comp
          (by fun_prop)).continuousOn).image _ F.symm.continuous.continuousOn
      obtain ⟨y, -, rfl⟩ := hK
      have h3 : markedPoint k j ∈ F.symm '' ray k j :=
        ⟨_, ⟨1, by norm_num, by simp [polarPoint_zero]⟩, hF' _ (norm_markedPoint j)⟩
      refine disjoint_left.1 hKs ?_ (mem_sphere_zero_iff_norm.2 (norm_markedPoint j))
      rw [connectedComponentIn_eq hz]
      exact h2.subset_connectedComponentIn ⟨F z, hj, F.symm_apply_apply z⟩ h1 h3
    have h1 : R.symm (F z) = P.hole 0 (2 * F z) := by
      rw [hole_radialPicture]
      refine R.symm_apply_eq.2 ((hRs _ ?_).trans ?_).symm
      · rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
        linarith
      · rw [Complex.real_smul]
        push_cast
        ring
    change P.placedMap (fun _ => F.symm) (R.symm (F z)) = expand z / 4
    rw [h1, P.placedMap_hole (fun _ => hF') 0 ((norm_two_mul_le hFz).trans one_le_two),
      hole_radialPicture, shrink_two_mul hFz, F.symm_apply_apply]

end RefinedNotions
