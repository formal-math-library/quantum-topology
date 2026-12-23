/-
Squares that cut straight segments of a diagram in disjoint small boxes.
-/
import Canon.Lemmas.RibbonGraph.InsertRow
import Canon.RibbonDiagram.Figure

/-!
# Segments cut in disjoint boxes

In finitely many disjoint boxes a diagram shows one straight segment each.  These segments are cut
by upright squares, and nothing else changes.

## Main definitions

* `SkeinStructure.GraphBasis.cutSquare`, `SkeinStructure.GraphBasis.cutSegment`: the square and
  the open segment in a box.

## Main results

* `SkeinStructure.GraphBasis.exists_cut_squares`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The upright square of half width in the box at `o` of size `ε`. -/
def cutSquare (o : ℝ × ℝ × ℝ) (ε : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  boxMap o ε (1 / 2, 1 / 2 + 1 / 2 * (q.1 - 1 / 2), q.2)

/-- The open segment over the centre in the box at `o` of size `ε`. -/
def cutSegment (o : ℝ × ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun t => boxMap o ε (1 / 2, 1 / 2, t)) '' Ioo 0 1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The segment lies in its box. -/
theorem cutSegment_subset (o : ℝ × ℝ × ℝ) (ε : ℝ) :
    cutSegment o ε ⊆ boxMap o ε '' boxColumn :=
  image_subset_iff.2 fun t ht => mem_image_of_mem _ ⟨⟨⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num⟩, by linarith [ht.1], by linarith [ht.2]⟩

/-- The square lies in its box. -/
theorem cutSquare_mem (o : ℝ × ℝ × ℝ) (ε : ℝ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    cutSquare o ε q ∈ boxMap o ε '' boxColumn :=
  mem_image_of_mem _ ⟨⟨⟨by norm_num, by norm_num⟩, by linarith [hq.1.1],
    by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩

/-- **Segments cut in disjoint boxes.** -/
theorem exists_cut_squares {ι : Type*} [Finite ι] (D : Diagram A B) (o : ι → ℝ × ℝ × ℝ)
    (ε : ι → ℝ) (c : ι → C × Bool)
    (hrow : ∀ i, D.HasRow (o i) (ε i) (1 / 2) (RibbonDiagramB.point (c i)) ∅)
    (hdisj : Pairwise fun i j =>
      Disjoint (boxMap (o i) (ε i) '' boxColumn) (boxMap (o j) (ε j) '' boxColumn)) :
    ∃ (D' : Diagram A B) (f : ι → Arrow C),
      D'.figure.1 = {z ∈ D.figure.1 | ∀ i, z.1 ∉ cutSegment (o i) (ε i)} ∧
      D'.figure.2 = D.figure.2 ∪
        range fun i => (unitSquare.domRestrict (cutSquare (o i) (ε i)), f i) := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ (D' : Diagram A B) (f : ι → Arrow C),
      D'.figure.1 = {z ∈ D.figure.1 | ∀ i ∈ s, z.1 ∉ cutSegment (o i) (ε i)} ∧
      D'.figure.2 = D.figure.2 ∪
        (fun i => (unitSquare.domRestrict (cutSquare (o i) (ε i)), f i)) '' ↑s by
    obtain ⟨D', f, h1, h2⟩ := key Finset.univ
    exact ⟨D', f, by simpa using h1, by simpa using h2⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨D, fun i => Arrow.mk (𝟙 (c i).1), by simp, by simp⟩
  | insert i s his ih =>
    obtain ⟨D₁, f, h1, h2⟩ := ih
    have hoff : ∀ j ∈ s, ∀ p ∈ boxMap (o i) (ε i) '' boxColumn,
        p ∉ boxMap (o j) (ε j) '' boxColumn :=
      fun j hj p hp => disjoint_left.1 (hdisj fun e : i = j => his (e ▸ hj)) hp
    have h := hrow i
    have hrow₁ : D₁.HasRow (o i) (ε i) (1 / 2) (RibbonDiagramB.point (c i)) ∅ :=
      { ε_pos := h.ε_pos
        w_pos := h.w_pos
        middle := h.middle
        margin := h.margin
        apart := h.apart
        subset := h.subset
        mem_openCube := h.mem_openCube
        squares := fun a ha => ha.elim
        coupons := fun x hx q hq => by
          rw [h2] at hx
          rcases hx with hx | ⟨j, hj, rfl⟩
          · exact h.coupons x hx q hq
          · exact absurd (cutSquare_mem _ _ q.2) (hoff j hj _ hq)
        ribbons := fun z => by
          rw [← h.ribbons z, h1]
          exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz =>
            ⟨⟨hz.1, fun j hj hmem => hoff j hj _ hz.2 (cutSegment_subset _ _ hmem)⟩, hz.2⟩⟩ }
    set a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool := ((1 / 2, 1 / 2), (1, 0), (c i).1, (c i).2)
    obtain ⟨D₂, -, e1, g, e2⟩ := hrow₁.exists_cut (a := a) rfl (notMem_empty _)
    refine ⟨D₂, update f i g, ?_, ?_⟩
    · rw [e1, h1]
      ext z
      simp only [mem_ofPred_eq, Finset.forall_mem_insert]
      exact ⟨fun hz => ⟨hz.1.1, hz.2, hz.1.2⟩, fun hz => ⟨⟨hz.1, hz.2.2⟩, hz.2.1⟩⟩
    · rw [e2, h2, Finset.coe_insert, image_insert_eq, union_insert, update_self]
      congr 2
      exact image_congr fun j hj => by
        rw [update_of_ne (show j ≠ i from fun e => his (e ▸ hj))]

end SkeinStructure.GraphBasis

end
