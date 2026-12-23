import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineDiagonal

/-!
# Smooth affines over smooth stacks

What proofs use of smooth stacks, stated so that it holds for stacks without affine diagonal too.

## Main results

* `DerivedGeometry.Prestack.IsSmoothStack.isSmoothOverBase`
* `DerivedGeometry.Prestack.IsArtinStack.isSmoothStack_iff`
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **The affines smooth over a smooth stack are smooth over the ground ring.** -/
theorem IsSmoothStack.isSmoothOverBase (h : IsSmoothStack Y) {y : Y.points _⦋0⦌}
    (hy : IsSmoothPoint Y y) : animatedAlgebras.IsSmoothOverBase (Y.proj.app _ y) :=
  h.2 y (hy.isSmoothOver h.1.1)

/-- **An Artin stack with affine diagonal is smooth** when the affines smooth over it are smooth
over the ground ring. -/
theorem IsArtinStack.isSmoothStack_iff (h : IsArtinStack Y) :
    IsSmoothStack Y ↔ ∀ y : Y.points _⦋0⦌, IsSmoothPoint Y y →
      animatedAlgebras.IsSmoothOverBase (Y.proj.app _ y) :=
  ⟨fun hs _ => hs.isSmoothOverBase, fun hs =>
    ⟨(isArtinStack_iff.1 h).1, fun y hy => hs y (h.isSmoothOver_iff.1 hy)⟩⟩

end DerivedGeometry.Prestack
