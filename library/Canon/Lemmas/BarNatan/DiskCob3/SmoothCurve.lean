/-
Every smoothing in the disc is carried to a smooth curve.
-/
import Canon.Lemmas.BarNatan.DiskCob3.AddDisc
import Canon.Lemmas.BarNatan.DiskCob3.CarriedCircle
import Canon.Lemmas.BarNatan.DiskCob3.CircleInduction
import Canon.Lemmas.BarNatan.DiskCob3.RadialStretch
import Canon.Lemmas.Jordan.SmoothCurve

/-!
# Smoothings are carried to smooth curves

The curve of an object of `DiskCob3 B` is locally flat.  A homeomorphism of the plane that moves
only points of a smaller disc makes it smooth: the arcs are carried to smooth arcs that are radial
near the unit circle, and the circles, added one after the other, to small round circles.

## Main results

* `BarNatan.DiskCob3.exists_carries_isHypersurface`
-/

open Set Metric Topology Filter
open FurtherNotions (IsHypersurface)

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S : DiskCob3 B} {g : ℂ ≃ₜ ℂ}

/-- A homeomorphism that moves only points of a smaller disc acts on smoothings. -/
theorem IsInner.exists_carries (hg : IsInner g) (S : DiskCob3 B) : ∃ T, Carries g S T := by
  obtain ⟨r', hr', h'⟩ := hg.symm
  obtain ⟨r, hr, h⟩ := id hg
  obtain ⟨s, hs, hS⟩ := exists_radial S
  refine ⟨⟨g '' S.curve, isSmoothing_of_radial S.finite S.subset_sphere
    (g.isClosedMap _ S.isCompact.isClosed) ?_ ⟨max r' s, max_lt hr' hs, fun z hz hz1 => ?_⟩ ?_⟩,
    hg, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => ?_)
    rw [g.injective (h _ (hr.trans h1))] at h1
    exact h1.not_ge (mem_closedBall_zero_iff.1 (S.subset_closedBall hz))
  · rw [max_lt_iff] at hz
    rw [g.image_eq_preimage_symm, mem_preimage, h' z hz.1, hS z hz.2 hz1]
  · rintro _ ⟨z, hz, rfl⟩ hz1
    refine (S.isFlat z hz (not_le.1 fun h1 => ?_)).image_homeomorph g
    rw [h z (hr.trans_le h1)] at hz1
    exact hz1.not_ge h1

/-- A set is a smooth curve if it is one near each of its points. -/
private theorem isHypersurface_of_local {X : Set ℂ} (h : ∀ z ∈ X, ∃ O Y : Set ℂ, IsOpen O ∧ z ∈ O ∧
    IsHypersurface Y ∧ ∀ w ∈ O, w ∈ X ↔ w ∈ Y) : IsHypersurface X := fun z hz => by
  obtain ⟨O, Y, hO, hzO, hY, hXY⟩ := h z hz
  obtain ⟨U, f, hU, hzU, hf, h0, hd⟩ := hY z ((hXY z hzO).1 hz)
  exact ⟨U ∩ O, f, hU.inter hO, ⟨hzU, hzO⟩, hf.mono inter_subset_left,
    fun w hw => (hXY w hw.2).trans (h0 w hw.1), hd⟩

/-- The arcs of a smoothing without circles are carried to smooth arcs. -/
theorem Smoothing.IsCircleFree.exists_carries_isHypersurface (hS : S.IsCircleFree) :
    ∃ (g : ℂ ≃ₜ ℂ) (T : DiskCob3 B), Carries g S T ∧ IsHypersurface (T.curve ∩ ball 0 1) := by
  obtain ⟨𝒜, hfin, hdisj, hcurve, hA⟩ := hS
  have : Finite 𝒜 := hfin.to_subtype
  choose p q hL hp hq hin using fun A : 𝒜 => hA A.1 A.2
  obtain ⟨f, hf, hfL⟩ := Jordan.exists_homeomorph_chords hL hp hq hin
    fun A A' hAA' => hdisj A.2 A'.2 fun h => hAA' (Subtype.ext h)
  set C := ⋃ A, segment ℝ (p A) (q A)
  have hfC : f '' C = S.curve := by
    rw [image_iUnion, hcurve, sUnion_eq_iUnion]
    exact iUnion_congr hfL
  obtain ⟨h, hh, hh'⟩ := Jordan.exists_homeomorph_toDisc
  obtain ⟨r, hr, hrad⟩ := exists_radial S
  let d : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero
  have hd : ∀ z, d z = (2 : ℝ) • z := fun _ => rfl
  have hfd : ∀ z : ℂ, 1 / 2 < ‖z‖ → f (d z) = d z := fun z hz => hf _ (by
    rw [hd, norm_smul, Real.norm_ofNat]
    linarith)
  have hF : IsInner (d.trans (f.symm.trans d.symm)) := ⟨1 / 2, by norm_num, fun z hz => by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, d.symm_apply_eq, f.symm_apply_eq, hfd z hz]⟩
  have hH : IsInner h.symm := ⟨1 / 2, by norm_num, fun z hz => by
    rw [h.symm_apply_eq, hh z hz.le]⟩
  obtain ⟨T, hT⟩ := ((isTrack_stretchTrack hr).isInner_right.trans (hF.trans hH)).exists_carries S
  refine ⟨_, T, hT, ?_⟩
  have key : ∀ w ∈ ball (0 : ℂ) 1, w ∈ T.curve ↔ Jordan.toDisc w ∈ C := fun w hw => by
    have h1 : w ∈ T.curve ↔ d.symm (f (d (h w))) ∈ taper B 2⁻¹ S.curve := by
      rw [← image_stretch hr S.subset_closedBall hrad, hT.mem_iff,
        (stretch hr).image_eq_preimage_symm]
      rfl
    have h2 : Jordan.toDisc w ∈ C ↔ f (Jordan.toDisc w) ∈ S.curve := by
      rw [← hfC, f.injective.mem_set_image]
    have hds : ∀ z, ((2⁻¹ : ℝ)⁻¹ : ℝ) * d.symm z = z := fun z => by
      rw [inv_inv]
      exact d.apply_symm_apply z
    rw [h1, h2, taper, mem_ofPred_eq]
    rcases le_or_gt ‖w‖ (1 / 2) with hw2 | hw2
    · have h3 : ‖f (Jordan.toDisc w)‖ ≤ 1 := not_lt.1 fun h4 => by
        have h5 := f.injective (hf _ h4.le)
        rw [h5] at h4
        exact h4.not_ge (Jordan.norm_toDisc_le w)
      have h4 : ‖d.symm (f (Jordan.toDisc w))‖ ≤ 2⁻¹ := by
        have h5 := congrArg norm (d.apply_symm_apply (f (Jordan.toDisc w)))
        rw [hd, norm_smul, Real.norm_ofNat] at h5
        linarith
      rw [hd, hh' w hw2, hds, or_iff_left fun h5 => h5.1.not_ge h4, and_iff_right h4]
    · have h3 : 0 < ‖w‖ := by linarith
      have h4 : Jordan.toDisc w = ((‖w‖⁻¹ : ℝ) : ℂ) * w := by
        rw [Jordan.toDisc, Jordan.smoothNorm_of_ge hw2.le, Complex.real_smul]
      have h5 : ‖Jordan.toDisc w‖ = 1 := by
        rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h3).le,
          inv_mul_cancel₀ h3.ne']
      rw [hh w hw2.le, hfd w hw2, d.symm_apply_apply,
        or_iff_right fun h6 => h6.1.not_gt (by linarith), and_iff_right (by linarith),
        and_iff_right (mem_ball_zero_iff.1 hw).le, hf _ h5.ge, hrad _ (hr.trans_eq h5.symm) h5.le,
        h4, mul_mem_rays_iff (inv_pos.2 h3)]
  refine isHypersurface_of_local fun z hz => ⟨ball 0 1, Jordan.toDisc ⁻¹' C, isOpen_ball, hz.2,
    Jordan.isHypersurface_toDisc_preimage hp hq (fun A => (hL A).ne) fun A A' hAA' => ?_,
    fun w hw => (and_iff_left hw).trans (key w hw)⟩
  rw [← disjoint_image_iff f.injective, hfL, hfL]
  exact hdisj A.2 A'.2 fun h => hAA' (Subtype.ext h)

theorem isHypersurface_sphere (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : IsHypersurface (sphere c ρ) :=
  fun p hp => by
    have h1 : ContDiff ℝ ⊤ fun z : ℂ => ‖z - c‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
    refine ⟨univ, fun z => ‖z - c‖ ^ 2 - ρ ^ 2, isOpen_univ, trivial,
      (h1.sub contDiff_const).contDiffOn.of_le le_top, fun x _ => ?_, fun h => ?_⟩
    · rw [mem_sphere_iff_norm, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) hρ.le]
    · rw [mem_sphere_iff_norm] at hp
      have h2 := (((hasFDerivAt_id p).sub_const c).norm_sq.sub_const (ρ ^ 2)).fderiv
      have h3 : 2 • inner ℝ (p - c) (p - c) = 0 := DFunLike.congr_fun (h2.symm.trans h) (p - c)
      rw [real_inner_self_eq_norm_sq, hp] at h3
      simp [hρ.ne'] at h3

/-- **Every smoothing is carried to a smooth curve** by a homeomorphism of the plane that moves only
points of a smaller disc. -/
theorem exists_carries_isHypersurface (S : DiskCob3 B) :
    ∃ (g : ℂ ≃ₜ ℂ) (T : DiskCob3 B), Carries g S T ∧ IsHypersurface (T.curve ∩ ball 0 1) := by
  refine induction_circles (fun S hS => hS.exists_carries_isHypersurface)
    (fun {S T D} h hS => ?_) S
  obtain ⟨g, S', hg, hS'⟩ := hS
  obtain ⟨T₁, hT₁⟩ := hg.isInner.exists_carries T
  have h₁ := h.image hg hT₁
  obtain ⟨r, hr, hDr⟩ := exists_lt_subset_ball h₁.isClosed h₁.subset
  obtain ⟨f, hf⟩ := h₁.isDisc
  -- the disc lies in an open disc off the rest of the smoothing
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    ((isOpen_ball.sdiff S'.isCompact.isClosed).preimage f.continuous)
    (show closedBall 0 1 ⊆ f ⁻¹' (ball 0 r \ S'.curve) from image_subset_iff.1
      (hf.subset.trans fun w hw => ⟨hDr hw, disjoint_right.1 h₁.disjoint hw⟩))
  set U := f '' thickening δ (closedBall 0 1)
  have hU : IsOpen U := f.isOpenMap _ isOpen_thickening
  have hUO : U ⊆ ball 0 r \ S'.curve := image_subset_iff.2 hδO
  have hUc : IsPreconnected U :=
    ((convex_closedBall (0 : ℂ) 1).thickening δ).isPreconnected.image _ f.continuous.continuousOn
  have hDU : g '' D ⊆ U := hf ▸ image_mono (self_subset_thickening hδ _)
  -- it is carried to a small round disc
  obtain ⟨c, hc⟩ : U.Nonempty := ⟨_, hDU (hf ▸ mem_image_of_mem f (mem_closedBall_self one_pos.le))⟩
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hc)
  let k : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft c)
  have hk : k '' closedBall 0 1 = closedBall c ρ := by
    rw [← affinity_unitClosedBall hρ.le, ← image_vadd, ← image_smul, image_image]
    rfl
  have hρO := hρU.trans hUO
  have hr1 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr.le
  obtain ⟨T₂, h₂⟩ := exists_addsDisc S' k (hk ▸ hρO.trans (sdiff_subset.trans hr1))
    (hk ▸ disjoint_left.2 fun w hw hw' => (hρO hw').2 hw)
  obtain ⟨g₁, hg₁, -⟩ := h₁.exists_carries h₂ hU hUc hr
    (hUO.trans (sdiff_subset.trans ball_subset_closedBall))
    (disjoint_left.2 fun w hw hw' => (hUO hw').2 hw) hDU (hk ▸ hρU)
  refine ⟨_, T₂, hT₁.trans hg₁, isHypersurface_of_local fun z hz => ?_⟩
  have h3 : ∀ w, w ∈ T₂.curve ↔ w ∈ S'.curve ∨ w ∈ sphere c ρ := fun w => by
    rw [h₂.curve_eq, hk, frontier_closedBall _ hρ.ne', mem_union]
  rcases (h3 z).1 hz.1 with h4 | h4
  · refine ⟨(closedBall c ρ)ᶜ, _, isClosed_closedBall.isOpen_compl, fun h5 => (hρO h5).2 h4, hS',
      fun w hw => and_congr_left fun _ => (h3 w).trans (or_iff_left fun h5 =>
        hw (sphere_subset_closedBall h5))⟩
  · refine ⟨ball 0 r \ S'.curve, _, isOpen_ball.sdiff S'.isCompact.isClosed,
      hρO (sphere_subset_closedBall h4), isHypersurface_sphere c hρ, fun w hw =>
        (and_iff_left (hr1 hw.1)).trans ((h3 w).trans (or_iff_right hw.2))⟩

end BarNatan.DiskCob3
