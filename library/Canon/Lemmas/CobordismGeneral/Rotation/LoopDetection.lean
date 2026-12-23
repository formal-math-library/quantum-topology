import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Loops in the nerve of a category

A loop of the nerve of a category whose morphism is not the identity is not the face of a
2-simplex whose other two faces are constant: it is not homotopic relative to its base point to
the constant loop.

## Main results

* `CobordismGeneral.Rotation.isEmpty_compStruct_nerve`
-/

universe v u

open CategoryTheory SSet

namespace CobordismGeneral.Rotation

/-- A loop with morphism other than the identity cannot be contracted. -/
theorem isEmpty_compStruct_nerve {C : Type u} [Category.{v} C] {x : ComposableArrows C 0}
    {e : (nerve C).Edge x x} (h : nerve.homEquiv e ≠ 𝟙 _) :
    IsEmpty (Edge.CompStruct e (Edge.id (X := nerve C) x) (Edge.id (X := nerve C) x)) :=
  ⟨fun s => h <| by simpa [nerve.homEquiv_id] using nerve.homEquiv_comp s⟩

end CobordismGeneral.Rotation
