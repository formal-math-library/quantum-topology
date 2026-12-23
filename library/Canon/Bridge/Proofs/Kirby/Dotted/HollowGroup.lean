/-
The fundamental groups of the hollow ball and of its boundary.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.DiscFibration
import Canon.Bridge.Proofs.Kirby.Dotted.HollowRetraction
import Canon.Lemmas.Kirby.DottedConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The hollow ball and its boundary have one fundamental group

Both the hollow ball and its boundary project to the disc with holes by maps that are bijective
on fundamental groups, so the inclusion of the boundary is bijective on fundamental groups too.

## Main results

* `Kirby.bijective_map_hollowBallProj`: the hollow ball has the group of the disc with holes.
* `Kirby.bijective_map_hollowSphereIncl`: the boundary has the group of the hollow ball.
-/

open Set Metric Topology Kirby.Straightening
open scoped unitInterval

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {S : Set ℂ} {ε : ℝ}

/-- The disc with holes is path connected. -/
theorem IsDotConfiguration.pathConnectedSpace_hollowDisc (h : IsDotConfiguration S ε) :
    PathConnectedSpace (hollowDisc S ε) := by
  obtain ⟨r, hr, hmem, hfix⟩ := exists_retraction_hollowBall h
  set q : ℂ → E4 := fun w => join 0 ((max 1 ‖w‖)⁻¹ • w)
  have hq : Continuous q := continuous_join.comp (continuous_const.prodMk
    (((continuous_const.max continuous_norm).inv₀ fun w =>
      (zero_lt_one.trans_le (le_max_left 1 ‖w‖)).ne').smul continuous_id))
  have hqn : ∀ w, ‖q w‖ ≤ 1 := fun w => by
    have h1 : ‖q w‖ ^ 2 = ‖(max 1 ‖w‖)⁻¹ • w‖ ^ 2 := by simp [q, norm_sq_join]
    rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1, norm_smul, norm_inv,
      Real.norm_of_nonneg (le_trans zero_le_one (le_max_left 1 ‖w‖))]
    exact (inv_mul_le_one₀ (zero_lt_one.trans_le (le_max_left 1 ‖w‖))).2 (le_max_right _ _)
  have hqS : ∀ w ∈ Sᶜ, ∀ a ∈ S, secondCoord (q w) ≠ a := fun w hw a ha e => by
    simp only [q, secondCoord_join] at e
    rcases le_total ‖w‖ 1 with h1 | h1
    · rw [max_eq_left h1, inv_one, one_smul] at e
      exact hw (e ▸ ha)
    · have hn := congrArg norm e
      rw [max_eq_right h1, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (zero_lt_one.trans_le h1).ne'] at hn
      linarith [h.2.2.1 a ha, h.2.1]
  have himg : (fun w => secondCoord (r (q w))) '' Sᶜ = hollowDisc S ε := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨w, hw, rfl⟩
      have hb := hmem _ (hqn w) (hqS w hw)
      exact ⟨(norm_secondCoord_le _).trans hb.1, hb.2⟩
    · have hwS : w ∈ Sᶜ := fun hwS => by
        have := hw.2 w hwS
        rw [sub_self, norm_zero] at this
        linarith [h.2.1]
      have hqw : q w = join 0 w := by simp [q, max_eq_left hw.1]
      have hb : q w ∈ hollowBall S ε := ⟨hqn w, fun a ha => by simpa [hqw] using hw.2 a ha⟩
      exact ⟨w, hwS, by simp only [hfix _ hb]; simp [hqw]⟩
  refine isPathConnected_iff_pathConnectedSpace.1 (himg ▸ IsPathConnected.image'
    (h.1.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)) ?_)
  exact continuous_secondCoord'.comp_continuousOn
    (hr.comp hq.continuousOn fun w hw => ⟨hqn w, hqS w hw⟩)

/-- The projection of the hollow ball to the disc with holes. -/
def hollowBallProj (S : Set ℂ) (ε : ℝ) : C(hollowBall S ε, hollowDisc S ε) :=
  ⟨fun p => ⟨secondCoord p.1, (norm_secondCoord_le p.1).trans p.2.1, p.2.2⟩,
    (continuous_secondCoord'.comp continuous_subtype_val).subtype_mk _⟩

/-- The projection of the hollow ball is bijective on fundamental groups: its fibres are
convex. -/
theorem bijective_map_hollowBallProj (x : hollowBall S ε) :
    Function.Bijective (FundamentalGroup.map (hollowBallProj S ε) x) := by
  have hmem : ∀ w : hollowDisc S ε, join 0 (w : ℂ) ∈ hollowBall S ε := fun w => by
    refine ⟨?_, fun a ha => by simpa using w.2.2 a ha⟩
    have := norm_sq_join 0 (w : ℂ)
    nlinarith [norm_nonneg (join 0 (w : ℂ)), w.2.1, norm_nonneg (w : ℂ), norm_zero (E := ℂ)]
  set s : C(hollowDisc S ε, hollowBall S ε) := ⟨fun w => ⟨_, hmem w⟩,
    (continuous_join.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hlin : ∀ (p q : hollowBall S ε), secondCoord p.1 = secondCoord q.1 → ∀ t : I,
      (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 ∈ hollowBall S ε ∧
        secondCoord ((1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1) = secondCoord p.1 := fun p q h t => by
    have hs : secondCoord ((1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1) = secondCoord p.1 := by
      simp only [secondCoord, Complex.ext_iff] at h ⊢
      simp [h.1, h.2]
      constructor <;> ring
    refine ⟨⟨?_, fun a ha => by rw [hs]; exact p.2.2 a ha⟩, hs⟩
    exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : E4) 1
      (mem_closedBall_zero_iff.2 p.2.1) (mem_closedBall_zero_iff.2 q.2.1)
      (by linarith [t.2.2]) t.2.1 (by ring))
  have hsp : ∀ p, secondCoord p.1 = secondCoord (s (hollowBallProj S ε p)).1 := fun p =>
    (secondCoord_join _ _).symm
  -- the straight homotopy to the section
  let H : C(hollowBall S ε × I, hollowBall S ε) :=
    ⟨fun q => ⟨_, (hlin q.1 (s (hollowBallProj S ε q.1)) (hsp q.1) q.2).1⟩,
      Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp
        continuous_snd)).smul (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp
          (s.continuous.comp ((hollowBallProj S ε).continuous.comp continuous_fst))))) _⟩
  have hH0 : ∀ p, H (p, 0) = p := fun p => Subtype.ext (by simp [H])
  have hH1 : ∀ p, H (p, 1) = s (hollowBallProj S ε p) := fun p => Subtype.ext (by simp [H])
  let η : ∀ p, Path p (s (hollowBallProj S ε p)) := fun p =>
    ⟨⟨fun t => H (p, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      hH0 p, hH1 p⟩
  have hη : ∀ p t, hollowBallProj S ε (η p t) = hollowBallProj S ε p := fun p t =>
    Subtype.ext (hlin p _ (hsp p) t).2
  refine FundamentalGroup.bijective_map_of_fibrewise (s := s)
    (fun w => Subtype.ext (secondCoord_join _ _)) (fun p => ⟨η p, hη p⟩)
    (fun {y z} a b ha hb => ?_) (fun _ => ⟨univ, Filter.univ_mem, fun {y z} γ _ =>
      ⟨η y, η z, hη y, hη z, Path.Homotopic.of_square ⟨fun q => H (γ q.1, q.2),
        H.continuous.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
        γ (η z) (η y) (γ.map (s.comp (hollowBallProj S ε)).continuous)
        (fun t => (hH0 (γ t)).symm) (fun t => by simp [η]) (fun t => by simp [η])
        fun t => (hH1 (γ t)).symm⟩⟩) x
  have hab : ∀ t, secondCoord (a t).1 = secondCoord (b t).1 := fun t =>
    (congrArg Subtype.val (ha t)).trans (congrArg Subtype.val (hb t)).symm
  exact ⟨{
    toFun := fun q => ⟨_, (hlin (a q.2) (b q.2) (hab q.2) q.1).1⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by simp)
    prop' := fun u t ht => Subtype.ext (by
      rcases ht with rfl | ht
      · simp [← add_smul]
      · rw [mem_singleton_iff] at ht
        simp [ht, ← add_smul]) }⟩

/-- The inclusion of the boundary of the hollow ball. -/
def hollowSphereIncl (S : Set ℂ) (ε : ℝ) : C(hollowSphere S ε, hollowBall S ε) :=
  ⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- The boundary of the hollow ball is fibred over the disc with holes. -/
theorem hollowSphere_eq_discFibred (S : Set ℂ) (ε : ℝ) :
    hollowSphere S ε = discFibred (hollowDisc S ε) {v | ∃ a ∈ S, ‖v - a‖ = ε} := by
  ext p
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ⟨(norm_secondCoord_le p).trans h1, h2⟩, h3⟩,
    fun ⟨h1, ⟨_, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- The circle of the disc has a neighbourhood in the disc with holes that avoids the rims. -/
theorem IsDotConfiguration.exists_rim (h : IsDotConfiguration S ε) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ δ > 0, ∀ v, ‖v‖ ≤ 1 → ‖v - w‖ < δ →
      v ∈ hollowDisc S ε ∧ v ∉ {v | ∃ a ∈ S, ‖v - a‖ = ε} := by
  have hO : IsOpen (⋂ a ∈ S, {v : ℂ | ε < ‖v - a‖}) := h.1.isOpen_biInter fun a _ =>
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  obtain ⟨δ, hδ, hδO⟩ := isOpen_iff.1 hO w (mem_iInter₂.2 fun a ha => by
    show ε < ‖w - a‖
    linarith [norm_sub_norm_le w a, h.2.2.1 a ha])
  refine ⟨δ, hδ, fun v hv hd => ?_⟩
  have hv' := mem_iInter₂.1 (hδO (mem_ball_iff_norm.2 hd))
  exact ⟨⟨hv, fun a ha => (hv' a ha).le⟩, fun ⟨a, ha, he⟩ => (hv' a ha).ne' he⟩

/-- **The boundary of a hollow ball has its fundamental group.** -/
theorem bijective_map_hollowSphereIncl (h : IsDotConfiguration S ε) (x : hollowSphere S ε) :
    Function.Bijective (FundamentalGroup.map (hollowSphereIncl S ε) x) := by
  have := h.pathConnectedSpace_hollowDisc
  have h1 : (1 : ℂ) ∈ hollowDisc S ε := ⟨by simp, fun a ha => (h.lt_norm_one_sub ha).le⟩
  have hP : hollowDisc S ε ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1
  let e := Homeomorph.setCongr (hollowSphere_eq_discFibred S ε)
  have hb : Function.Bijective (FundamentalGroup.map
      ((discFibredProj _ _).comp (ContinuousMap.mk e e.continuous)) x) := by
    rw [funext (FundamentalGroup.map_comp_apply _ _ x)]
    exact (bijective_map_discFibredProj hP h1 (fun w hw => h.exists_rim hw) (e x)).comp
      (FundamentalGroup.map_homeomorph_bijective e x)
  have hb' : Function.Bijective (FundamentalGroup.map
      ((hollowBallProj S ε).comp (hollowSphereIncl S ε)) x) := hb
  rw [funext (FundamentalGroup.map_comp_apply _ _ x)] at hb'
  exact ((bijective_map_hollowBallProj _).of_comp_iff' _).1 hb'

/-- The boundary of a hollow ball is path connected. -/
theorem IsDotConfiguration.pathConnectedSpace_hollowSphere (h : IsDotConfiguration S ε) :
    PathConnectedSpace (hollowSphere S ε) := by
  have := h.pathConnectedSpace_hollowDisc
  rw [hollowSphere_eq_discFibred]
  exact pathConnectedSpace_discFibred fun w hw => mem_closedBall_zero_iff.2 hw.1

/-- The hollow ball is path connected. -/
theorem IsDotConfiguration.pathConnectedSpace_hollowBall (h : IsDotConfiguration S ε) :
    PathConnectedSpace (hollowBall S ε) := by
  have := h.pathConnectedSpace_hollowDisc
  rw [hollowBall_eq_image]
  exact isPathConnected_iff_pathConnectedSpace.1
    (((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩).prod
      (isPathConnected_iff_pathConnectedSpace.2 inferInstance) |>.image continuous_overDisc)

end Kirby

end
