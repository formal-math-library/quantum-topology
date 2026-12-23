/-
Composites of edges in the nerve of a category.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Composites in the nerve of a category

## Main results

* `ComplementaryLemmas.NerveMonoidal.exists_triangle_iff`: an edge of the nerve is a composite of two
  others exactly when the morphism is.
-/

universe v u

open CategoryTheory Simplicial

namespace ComplementaryLemmas.NerveMonoidal

/-- In the nerve of a category, a triangle with given edges exists exactly when the third edge is
the composite of the other two. -/
theorem exists_triangle_iff {D : Type u} [Category.{v} D] {x y z : D} {f : x ⟶ y} {g : y ⟶ z}
    {h : x ⟶ z} : (∃ s : (nerve D) _⦋2⦌, (nerve D).δ 2 s = ComposableArrows.mk₁ f ∧
      (nerve D).δ 0 s = ComposableArrows.mk₁ g ∧ (nerve D).δ 1 s = ComposableArrows.mk₁ h) ↔
    f ≫ g = h := by
  rw [← nerve.nonempty_compStruct_iff]
  exact ⟨fun ⟨s, h₂, h₀, h₁⟩ => ⟨⟨s, h₂, h₀, h₁⟩⟩, fun ⟨s⟩ => ⟨s.simplex, s.d₂, s.d₀, s.d₁⟩⟩

end ComplementaryLemmas.NerveMonoidal
