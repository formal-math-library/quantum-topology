/-
Cobordisms that begin at an empty smoothing.
-/
import Canon.Lemmas.BarNatan.Generation.Extremum
import Canon.Lemmas.BarNatan.Generation.Proofs.Generation

/-!
# Cobordisms that begin at an empty smoothing

## Main results

* `BarNatan.DiskCob3.exists_eq_birth_comp`: a cobordism whose upper edge is empty is the birth of a
  circle followed by a cobordism, or it is empty.
-/

open Set Metric CategoryTheory

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S T : DiskCob3 B}

/-- An elementary cobordism whose upper edge is empty is a birth, or it is empty. -/
theorem elementary.exists_eq_birth_comp {f : S ⟶ T} (hf : elementary B f) (hS : S.curve = ∅) :
    (∃ (U : DiskCob3 B) (D : Set ℂ) (h : AddsDisc S U D) (y : U ⟶ T), f = h.birth ≫ y) ∨
      ∃ e : S = T, f = eqToHom e := by
  cases hf with
  | ofCarries hg =>
    have hT : T.curve = ∅ := by rw [← hg.image_eq, hS, image_empty]
    obtain rfl : S = T := Subtype.ext (hS.trans hT.symm)
    refine .inr ⟨rfl, ?_⟩
    have hG := isTrack_track IsInner.refl hg.isInner
    rw [traceIso_hom, eqToHom_refl, id_eq_homMk, hG.move_homMk]
    refine homMk_eq_homMk.2 ?_
    rw [hS, EmbeddedCob3.curtain, empty_prod, image_empty]
  | @saddle _ _ C hC a r h =>
    -- the smoothing above the saddle is not empty
    obtain ⟨ε, hε, h1⟩ := hC.exists_top
    have hz : ‖(⟨1 / 2, 1 / 2⟩ : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      norm_num
    have h2 : (a + r * ⟨1 / 2, 1 / 2⟩, (1 : ℝ)) ∈ C := by
      refine (h.inside _ 1 (by nlinarith) ⟨zero_le_one, le_rfl⟩).2 ?_
      change crossingFun (ramp (-1) 1 1) ⟨1 / 2, 1 / 2⟩ = 0
      rw [crossingFun, hz, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero, sub_zero,
        sq, Complex.mul_re]
      norm_num
    rw [h1 _ 1 (by linarith) le_rfl, hS] at h2
    exact h2.elim
  | birth hC h =>
    obtain ⟨D, hD, e⟩ := exists_homMk_eq_birth hC h
    exact .inl ⟨T, D, hD, 𝟙 T, e.trans (Category.comp_id _).symm⟩
  | death hC h =>
    -- the smoothing above a death is not empty
    obtain ⟨D, ⟨⟨g, rfl⟩, -, -, e⟩, -⟩ := exists_homMk_eq_death hC h
    rw [hS, ← g.image_frontier, frontier_closedBall _ one_ne_zero] at e
    exact (e.symm.subset (.inr (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 norm_one)))).elim

/-- **A cobordism whose upper edge is empty** is the birth of a circle followed by a cobordism, or
it is empty. -/
theorem exists_eq_birth_comp (hS : S.curve = ∅) (f : S ⟶ T) :
    (∃ (U : DiskCob3 B) (D : Set ℂ) (h : AddsDisc S U D) (y : U ⟶ T), f = h.birth ≫ y) ∨
      ∃ e : S = T, f = eqToHom e := by
  have hf : (elementary B).multiplicativeClosure f := by
    rw [multiplicativeClosure_elementary S.finite fun b hb =>
      mem_sphere_zero_iff_norm.1 (S.subset_sphere hb)]
    trivial
  induction hf with
  | of f hf => exact hf.exists_eq_birth_comp hS
  | id S => exact .inr ⟨rfl, rfl⟩
  | comp_of f g hf hg ih =>
    rcases ih hS with ⟨U, D, h, y, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨U, D, h, y ≫ g, Category.assoc _ _ _⟩
    · rw [eqToHom_refl, Category.id_comp]
      exact hg.exists_eq_birth_comp hS

end BarNatan.DiskCob3
