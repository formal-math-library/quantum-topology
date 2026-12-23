/-
A circle that is born and dies at once gives a sphere.
-/
import Canon.BarNatan.Bracket.DiskCob3l
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# A circle that is born and dies

The birth of a circle followed by its death is a cobordism with a sphere among its components, so it
is zero modulo the local relations.

## Main results

* `BarNatan.DiskCob3.AddsDisc.birth_comp_death`
-/

open Set Metric Topology CategoryTheory

namespace BarNatan.DiskCob3

/-- The boundary of a solid cylinder is a sphere. -/
theorem nonempty_frontier_homeomorph_sphere {a b : ℝ} (hab : a < b) :
    Nonempty (frontier (closedBall (0 : ℂ) 1 ×ˢ Icc a b) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  set K : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc a b with hK
  have hint : (interior K).Nonempty := by
    rw [hK, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    exact (nonempty_ball.2 one_pos).prod (nonempty_Ioo.2 hab)
  have hL : ∀ W : Set (ℂ × ℝ), frontier (L '' W) = L '' frontier W := fun W =>
    (L.toHomeomorph.image_frontier W).symm
  obtain ⟨h, -, -, hh⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := L '' K) (((convex_closedBall 0 1).prod (convex_Icc a b)).linear_image L.toLinearMap)
    (by
      rw [show interior (L '' K) = L '' interior K from (L.toHomeomorph.image_interior K).symm]
      exact hint.image L)
    (((isCompact_closedBall 0 1).prod isCompact_Icc).image L.continuous).isBounded
  rw [hL, ← image_comp] at hh
  exact ⟨((L.toHomeomorph.trans h).image _).trans (Homeomorph.setCongr hh)⟩

open EmbeddedCob3 (stack curtain mem_stack)

variable {B : Set ℂ} {S T : DiskCob3 B} {D : Set ℂ}

/-- A circle that is born and dies at once gives a sphere, so the composite is zero. -/
theorem AddsDisc.birth_comp_death (h : AddsDisc S T D) :
    (DiskCob3l.proj B).map h.birth ≫ (DiskCob3l.proj B).map h.death = 0 := by
  have hK : ∀ z t, (z, t) ∈ frontier (D ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) ↔
      z ∈ D ∧ (t = 1 / 4 ∨ t = 3 / 4) ∨ z ∈ frontier D ∧ t ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    intro z t
    rw [frontier_prod_eq, h.isClosed.closure_eq, frontier_Icc (by norm_num), closure_Icc]
    rfl
  have hK' : ∀ z t, (z, t) ∈ frontier (D ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) → z ∈ D ∧ 0 < t ∧ t < 1 := by
    intro z t hp
    rcases (hK z t).1 hp with ⟨hz, rfl | rfl⟩ | ⟨hz, ht⟩
    · exact ⟨hz, by norm_num, by norm_num⟩
    · exact ⟨hz, by norm_num, by norm_num⟩
    · exact ⟨h.frontier_subset hz, by linarith [ht.1], by linarith [ht.2]⟩
  have hstack : stack (birthSurface S.curve D) (deathSurface S.curve D) =
      curtain S.curve ∪ frontier (D ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) := by
    ext ⟨z, t⟩
    rw [mem_stack, mem_union, hK]
    constructor
    · rintro ((⟨hz, ht⟩ | ⟨hz, ht⟩ | ⟨hz, ht⟩) | (⟨hz, ht⟩ | ⟨hz, ht⟩ | ⟨hz, ht⟩))
      · exact Or.inl ⟨hz, by linarith [ht.1], by linarith [ht.2]⟩
      · exact Or.inr (Or.inr ⟨hz, by linarith [ht.1], by linarith [ht.2]⟩)
      · exact Or.inr (Or.inl ⟨hz, Or.inl (by linarith [mem_singleton_iff.1 ht])⟩)
      · exact Or.inl ⟨hz, by linarith [ht.1], by linarith [ht.2]⟩
      · exact Or.inr (Or.inr ⟨hz, by linarith [ht.1], by linarith [ht.2]⟩)
      · exact Or.inr (Or.inl ⟨hz, Or.inr (by linarith [mem_singleton_iff.1 ht])⟩)
    · rintro (⟨hz, ht⟩ | ⟨hz, rfl | rfl⟩ | ⟨hz, ht⟩)
      · rcases le_total t (1 / 2) with h1 | h1
        · exact Or.inl (Or.inl ⟨hz, by linarith [ht.1], by linarith⟩)
        · exact Or.inr (Or.inl ⟨hz, by linarith, by linarith [ht.2]⟩)
      · exact Or.inl (Or.inr (Or.inr ⟨hz, by norm_num⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hz, by norm_num⟩))
      · rcases le_total t (1 / 2) with h1 | h1
        · exact Or.inl (Or.inr (Or.inl ⟨hz, by linarith [ht.1], by linarith⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hz, by linarith, by linarith [ht.2]⟩))
  have hdiff : stack (birthSurface S.curve D) (deathSurface S.curve D) \ curtain S.curve =
      frontier (D ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) := by
    rw [hstack, union_sdiff_cancel_left]
    rintro ⟨z, t⟩ ⟨hp, hp'⟩
    exact disjoint_left.1 h.disjoint hp.1 (hK' z t hp').1
  obtain ⟨g, hg⟩ := h.isDisc
  obtain ⟨k⟩ := nonempty_frontier_homeomorph_sphere (a := 1 / 4) (b := 3 / 4) (by norm_num)
  let G := g.prodCongr (Homeomorph.refl ℝ)
  have hG : G '' frontier (closedBall 0 1 ×ˢ Icc (1 / 4) (3 / 4)) =
      frontier (D ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) := by
    rw [G.image_frontier]
    refine congrArg frontier ((prodMap_image_prod g id _ _).trans ?_)
    rw [hg, image_id]
  rw [← Functor.map_comp]
  exact DiskCob3l.homMk_eq_zero (h.isCobordism_birth.stack h.isCobordism_death)
    (isCobordism_curtain S) (hstack ▸ subset_union_left)
    ((Homeomorph.setCongr (hdiff.trans hG.symm)).trans ((G.image _).symm.trans k))

end BarNatan.DiskCob3
