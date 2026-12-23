/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Rows

/-!
# Rows exist where the passes are seen apart

At a height where finitely many passes are seen at different places the passes are a row.  So a
picture without closed ribbons between centred boundaries has its bottom and top rows.

## Main results

* `RibbonGraphB.Diagram.exists_row_of_injOn`: the row.
* `RibbonGraphB.Diagram.exists_row_level`: the rows at the bottom and at the top.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **Finitely many passes seen apart are a row.** -/
theorem exists_row_of_injOn {z : ℝ}
    (hfin : {p : Fin D.graph.ribbons × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ (D.strand p.1 p.2).2.2 = z}.Finite)
    (hinj : InjOn (fun p : Fin D.graph.ribbons × ℝ => (D.strand p.1 p.2).2.1)
      {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ (D.strand p.1 p.2).2.2 = z}) :
    ∃ P : D.Row, P.height = z := by
  set f : Fin D.graph.ribbons × ℝ → ℝ := fun p => (D.strand p.1 p.2).2.1
  set ys := (hfin.image f).toFinset
  have hy : ∀ i, ∃ p : Fin D.graph.ribbons × ℝ, (p.2 ∈ Icc (0 : ℝ) 1 ∧
      (D.strand p.1 p.2).2.2 = z) ∧ f p = ys.orderEmbOfFin rfl i := fun i =>
    (Set.mem_image _ _ _).1 ((hfin.image f).mem_toFinset.1 (ys.orderEmbOfFin_mem rfl i))
  choose p hp hpy using hy
  refine ⟨⟨z, ys.card, fun i => (p i).1, fun i => (p i).2, ⟨fun i => (hp i).1, fun i => (hp i).2,
    fun i j hij => ?_, fun r s hs hz => ?_⟩⟩, rfl⟩
  · show f (p i) < f (p j)
    rw [hpy, hpy]
    exact (ys.orderEmbOfFin rfl).strictMono hij
  · obtain ⟨i, hi⟩ : f (r, s) ∈ range (ys.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin, Finset.mem_coe, Set.Finite.mem_toFinset]
      exact mem_image_of_mem f (show s ∈ Icc (0 : ℝ) 1 ∧ (D.strand r s).2.2 = z from ⟨hs, hz⟩)
    exact ⟨i, (Prod.ext_iff.1 (hinj (hp i) ⟨hs, hz⟩ ((hpy i).trans hi))).imp Eq.symm Eq.symm⟩

/-- **The rows at the bottom and at the top** between centred boundaries. -/
theorem exists_row_level (h : ∀ r, D.graph.annular r = false) (top : Bool)
    (hA : (if top then B else A).IsCentred) : ∃ P : D.Row, P.height = level top := by
  have hend : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 = level top → ∃ e, s = level e ∧
      (D.strand r s).1 = 1 / 2 := by
    intro r s hs hz
    obtain ⟨e, hfree, he⟩ : ∃ e, D.graph.IsFree (r, e) ∧ s = level e := by
      by_contra hcon
      push Not at hcon
      have := (D.strand_mem_openCube r s hs hcon).2
      rw [hz] at this
      cases top <;> simp [level] at this
    obtain ⟨t, a, ha, -, -, hv⟩ := D.free_end (r, e) hfree
    rw [he, hv.1] at hz
    obtain rfl : t = top := by cases t <;> cases top <;> simp [level] at hz ⊢
    exact ⟨e, he, by rw [he, hv.1]; exact (hA a ha).1⟩
  refine exists_row_of_injOn ((finite_univ.prod (finite_range level)).subset ?_) ?_
  · rintro ⟨r, s⟩ ⟨hs, hz⟩
    obtain ⟨e, rfl, -⟩ := hend r s hs hz
    exact ⟨mem_univ _, e, rfl⟩
  · rintro ⟨r, s⟩ ⟨hs, hz⟩ ⟨r', s'⟩ ⟨hs', hz'⟩ e
    obtain ⟨-, -, h₁⟩ := hend r s hs hz
    obtain ⟨-, -, h₂⟩ := hend r' s' hs' hz'
    obtain ⟨rfl, hss | ⟨hann, -⟩⟩ := D.strand_injective r r' s s' hs hs'
      (Prod.ext (h₁.trans h₂.symm) (Prod.ext e (hz.trans hz'.symm)))
    · exact Prod.ext rfl hss
    · rw [h] at hann
      exact absurd hann Bool.false_ne_true

end RibbonGraphB.Diagram
