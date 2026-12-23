import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Skein.MullerBasisProof.HalfDisc.Cap

/-!
# Closed discs of the plane

A closed disc of the plane is an injective continuous image of the unit disc; it is the closed
Jordan domain of its frontier.  Two discs which meet in one arc of both frontiers form a disc.

## Main results

* `Canon.ShadowRow.IsPlaneDisc.union`: the union of two discs along an arc;
* `Canon.ShadowRow.IsPlaneDisc.image`: the image of a disc and its frontier.
-/

open Set Metric Topology
open Jordan

noncomputable section

namespace Canon.ShadowRow

/-- An injective continuous image of the closed unit disc. -/
def IsPlaneDisc (A : Set ℂ) : Prop :=
  ∃ γ : ℂ → ℂ, ContinuousOn γ (closedBall 0 1) ∧ InjOn γ (closedBall 0 1) ∧
    γ '' closedBall 0 1 = A

/-- The frontier of an embedded disc is the image of the circle. -/
theorem frontier_image_closedBall {γ : ℂ → ℂ} (hc : ContinuousOn γ (closedBall 0 1))
    (hi : InjOn γ (closedBall 0 1)) :
    frontier (γ '' closedBall 0 1) = γ '' sphere 0 1 ∧
      IsJordanCurve (γ '' sphere 0 1) ∧ cell (γ '' sphere 0 1) = γ '' closedBall 0 1 := by
  have hJ : IsJordanCurve (γ '' sphere 0 1) :=
    IsJordanCurve.image_of_injOn
      ⟨fun ζ : Circle => (ζ : ℂ), continuous_subtype_val, Circle.coe_injective, range_coe_circle⟩
      (hc.mono sphere_subset_closedBall) (hi.mono sphere_subset_closedBall)
  have hcell : cell (γ '' sphere 0 1) = γ '' closedBall 0 1 := by
    rw [cell, inside_image_sphere hc hi, ← image_union, ball_union_sphere]
  refine ⟨?_, hJ, hcell⟩
  rw [← hcell, frontier, hJ.isCompact_cell.isClosed.closure_eq, hJ.interior_cell]
  exact (disjoint_inside _).sup_sdiff_cancel_left

/-- The closed domain of a Jordan curve is a disc. -/
theorem isPlaneDisc_cell {J : Set ℂ} (hJ : IsJordanCurve J) : IsPlaneDisc (cell J) := by
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  refine ⟨Ψ.symm, Ψ.symm.continuous.continuousOn, Ψ.symm.injective.injOn, ?_⟩
  have h : cell (Ψ '' J) = closedBall (0 : ℂ) 1 := by
    rw [hΨ, cell, inside_sphere one_pos, ball_union_sphere]
  rw [← h, cell_image, ← image_comp]
  simp

namespace IsPlaneDisc

variable {A B : Set ℂ}

theorem isCompact (hA : IsPlaneDisc A) : IsCompact A := by
  obtain ⟨γ, hc, -, rfl⟩ := hA
  exact (isCompact_closedBall _ _).image_of_continuousOn hc

theorem isJordanCurve_frontier (hA : IsPlaneDisc A) : IsJordanCurve (frontier A) := by
  obtain ⟨γ, hc, hi, rfl⟩ := hA
  obtain ⟨h₁, h₂, -⟩ := frontier_image_closedBall hc hi
  rwa [h₁]

theorem cell_frontier (hA : IsPlaneDisc A) : cell (frontier A) = A := by
  obtain ⟨γ, hc, hi, rfl⟩ := hA
  obtain ⟨h₁, -, h₃⟩ := frontier_image_closedBall hc hi
  rw [h₁, h₃]

theorem frontier_subset (hA : IsPlaneDisc A) : frontier A ⊆ A :=
  hA.isCompact.isClosed.frontier_subset

/-- An injective continuous image of a disc is the disc of the image of the frontier. -/
theorem image (hA : IsPlaneDisc A) {f : ℂ → ℂ} (hc : ContinuousOn f A) (hi : InjOn f A) :
    IsPlaneDisc (f '' A) ∧ frontier (f '' A) = f '' frontier A := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hA
  have hc' := hc.comp hγ (mapsTo_image _ _)
  have hi' := hi.comp hγi (mapsTo_image _ _)
  refine ⟨⟨f ∘ γ, hc', hi', image_comp _ _ _⟩, ?_⟩
  rw [← image_comp, (frontier_image_closedBall hc' hi').1, (frontier_image_closedBall hγ hγi).1,
    image_comp]

/-- **Two discs which meet in an arc of both frontiers form a disc.** -/
theorem union (hA : IsPlaneDisc A) (hB : IsPlaneDisc B) {p q : ℂ} (hS : IsArc (A ∩ B) p q)
    (hSA : A ∩ B ⊆ frontier A) (hSB : A ∩ B ⊆ frontier B) : IsPlaneDisc (A ∪ B) := by
  classical
  obtain ⟨A₁, hA₁, hA₁u, hA₁i⟩ := hA.isJordanCurve_frontier.exists_arc_compl hS hSA
  obtain ⟨B₁, hB₁, hB₁u, hB₁i⟩ := hB.isJordanCurve_frontier.exists_arc_compl hS hSB
  have hU : IsJordanCurve (sphere (0 : ℂ) 1) :=
    ⟨fun ζ : Circle => (ζ : ℂ), continuous_subtype_val, Circle.coe_injective, range_coe_circle⟩
  have hp : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hq : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hU.exists_arcs hp hq hne
  have hcut : IsCut (sphere (0 : ℂ) 1) J₁ J₂ (segment ℝ (-1) 1) (-1) 1 := by
    refine ⟨hU, h₁, h₂, hun, hint, isArc_segment hne, fun z hz => ?_⟩
    rw [inside_sphere one_pos]
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact .inr (.inl (by simp [← h0]))
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact .inr (.inr (by simp [h1]))
    refine .inl (mem_ball_zero_iff.2 ?_)
    simp only
    rw [show (1 - t) • (-1 : ℂ) + t • 1 = ((2 * t - 1 : ℝ) : ℂ) by
      simp [Complex.real_smul]; ring, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  obtain ⟨g, hgc, hgi, hgimg, hgp, hgq⟩ := hcut.arc.exists_map hS
  -- one side of the unit disc onto each disc, with the same map on the diameter
  have side : ∀ (C : Set ℂ) (C₁ J' : Set ℂ), IsPlaneDisc C → IsArc C₁ p q →
      (A ∩ B) ∪ C₁ = frontier C → (A ∩ B) ∩ C₁ = {p, q} → IsArc J' (-1) 1 →
      J' ∩ segment ℝ (-1) 1 = {-1, 1} → IsJordanCurve (J' ∪ segment ℝ (-1) 1) →
      ∃ H : ℂ → ℂ, ContinuousOn H (cell (J' ∪ segment ℝ (-1) 1)) ∧
        InjOn H (cell (J' ∪ segment ℝ (-1) 1)) ∧
        H '' cell (J' ∪ segment ℝ (-1) 1) = C ∧ EqOn H g (segment ℝ (-1) 1) := by
    intro C C₁ J' hC hC₁ hu hi' hJ' hJ'i hJ
    obtain ⟨k, hkc, hki, hkimg, hkp, hkq⟩ := hJ'.exists_map hC₁
    obtain ⟨m, hmc, hmi, hm₁, hm₂⟩ := exists_glue_of_isClosed hJ'.isClosed hcut.arc.isClosed
      hkc hgc hki hgi
      (by rw [hJ'i]; rintro z (rfl | rfl); exacts [hkp.trans hgp.symm, hkq.trans hgq.symm])
      (by rw [hkimg, hgimg, hJ'i, inter_comm, hi', image_pair, hkp, hkq])
    obtain ⟨H, hHc, hHi, hHimg, hH⟩ := Jordan.exists_homeomorph_cell hJ hC.isJordanCurve_frontier
      hmc hmi (by rw [image_union, hm₁.image_eq, hm₂.image_eq, hkimg, hgimg, union_comm, hu])
    exact ⟨H, hHc, hHi, hHimg.trans hC.cell_frontier, fun z hz => (hH (.inr hz)).trans (hm₂ hz)⟩
  obtain ⟨H₁, hH₁c, hH₁i, hH₁img, hH₁g⟩ := side A A₁ J₁ hA hA₁ hA₁u hA₁i h₁ hcut.left_inter_arc
    hcut.isJordanCurve_left
  obtain ⟨H₂, hH₂c, hH₂i, hH₂img, hH₂g⟩ := side B B₁ J₂ hB hB₁ hB₁u hB₁i h₂
    hcut.symm.left_inter_arc hcut.isJordanCurve_right
  obtain ⟨H, hHc, hHi, hE₁, hE₂⟩ := exists_glue_of_isClosed
    hcut.isJordanCurve_left.isCompact_cell.isClosed hcut.isJordanCurve_right.isCompact_cell.isClosed
    hH₁c hH₂c hH₁i hH₂i
    (by rw [hcut.cell_inter_cell]; exact fun z hz => (hH₁g hz).trans (hH₂g hz).symm)
    (by rw [hH₁img, hH₂img, hcut.cell_inter_cell, hH₁g.image_eq, hgimg])
  have hcell : cell (J₁ ∪ segment ℝ (-1) 1) ∪ cell (J₂ ∪ segment ℝ (-1) 1) = closedBall (0 : ℂ) 1 :=
    by rw [hcut.cell_union, cell, inside_sphere one_pos, ball_union_sphere]
  rw [hcell] at hHc hHi
  exact ⟨H, hHc, hHi, by rw [← hcell, image_union, hE₁.image_eq, hE₂.image_eq, hH₁img, hH₂img]⟩

end IsPlaneDisc

end Canon.ShadowRow

end
