/-
Shapes whose faces reach every component.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.ShapeGlue
import Canon.Lemmas.BordismPresentation.Model.ShapeReverseSum
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoEquiv

/-!
# Shapes whose faces reach every component

Two classes with one shape are equal when the four face maps reach every component of the shape.
This file proves this condition for products and for spaces covered by connected pieces which
meet a face.

## Main results

* `BordismPresentation.Model.CellShape.IsReached.of_isPreconnected`, `of_segments`: the criteria.
* `CellShape.isReached_cylinderShape`: products.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

namespace CellShape

variable {M N M' N' P : ClosedOrientedManifold 1} {S T U R : BordismB M N}
  {S' T' : BordismB M' N'}

/-- The points of the four face maps of a shape. -/
def faces (Q : CellShape S T) : Set Q.carrier :=
  (range Q.src ∪ range Q.tgt) ∪ (range Q.inSide ∪ range Q.outSide)

/-- A shape is reached when every point shares a preconnected set with a face point. -/
theorem IsReached.of_isPreconnected {Q : CellShape S T}
    (h : ∀ x, ∃ s : Set Q.carrier, IsPreconnected s ∧ x ∈ s ∧ ∃ b ∈ s, b ∈ Q.faces) :
    Q.IsReached := fun x => by
  obtain ⟨s, hs, hx, b, hb, hbf⟩ := h x
  exact ⟨b, hbf, hs.subset_connectedComponent hx hb⟩

/-- A shape which is the image of segments, each of them with a face point, is reached. -/
theorem IsReached.of_segments {A : Type*} [TopologicalSpace A] {Q : CellShape S T}
    {q : Icc (0 : ℝ) 1 × A → Q.carrier} (hq : Continuous q) (hs : Surjective q)
    (h : ∀ a, ∃ u, q (u, a) ∈ Q.faces) : Q.IsReached := by
  refine IsReached.of_isPreconnected fun x => ?_
  obtain ⟨⟨v, a⟩, rfl⟩ := hs x
  obtain ⟨u, hu⟩ := h a
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact ⟨range fun w => q (w, a), isPreconnected_range (hq.comp (Continuous.prodMk_left a)),
    ⟨v, rfl⟩, q (u, a), ⟨u, rfl⟩, hu⟩

/-- The product shape is reached by its source. -/
theorem isReached_cylinderShape (g : T.carrier → S.carrier) :
    (cylinderShape (S := S) g).IsReached :=
  IsReached.of_segments (Q := cylinderShape g) (q := id) continuous_id surjective_id fun a =>
    ⟨_, Or.inl (Or.inl ⟨a, rfl⟩)⟩

end CellShape

variable {M N P : ClosedOrientedManifold 1}

section Shapes

variable {S T : BordismB M N} {a : Class S T} {Q : CellShape S T} (ha : HasShape a Q)
include ha

end Shapes

end BordismPresentation.Model

namespace BordismPresentation.Fold

open BordismPresentation.Model

variable {M N : ClosedOrientedManifold 1} {S : BordismB M N} {S' : BordismB N M}
  {r : S.carrier → S'.carrier}

end BordismPresentation.Fold
