import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineDiagonal

/-!
# Smooth charts of quasi-smooth stacks

What proofs use of quasi-smooth stacks, stated so that it holds for stacks without affine diagonal
too.

## Main results

* `DerivedGeometry.Prestack.IsQuasiSmoothStack.isQuasiSmoothAlgebra`
* `DerivedGeometry.Prestack.IsArtinStack.isQuasiSmoothStack_iff`
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- A quasi-smooth stack with affine diagonal is an Artin stack with affine diagonal. -/
theorem IsQuasiSmoothStack.isArtinStack (h : IsQuasiSmoothStack Y) (hd : HasAffineDiagonal Y.proj) :
    IsArtinStack Y :=
  isArtinStack_iff.2 ⟨h.1, hd⟩

/-- **The smooth charts of a quasi-smooth stack are quasi-smooth.** -/
theorem IsQuasiSmoothStack.isQuasiSmoothAlgebra (h : IsQuasiSmoothStack Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)) :=
  h.2.2 y.1 ((isSmoothPoint_of_mem_smoothPoints y).isSmoothOver h.1.1)

/-- **An Artin stack with affine diagonal is quasi-smooth** when it is laft and its smooth charts
are quasi-smooth. -/
theorem IsArtinStack.isQuasiSmoothStack_iff (h : IsArtinStack Y) :
    IsQuasiSmoothStack Y ↔ IsLocallyAlmostOfFiniteType Y ∧
      ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
        DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)) := by
  refine ⟨fun hY => ⟨hY.2.1, hY.isQuasiSmoothAlgebra⟩, fun hY => ?_⟩
  refine ⟨(isArtinStack_iff.1 h).1, hY.1, fun y hy => ?_⟩
  exact hY.2 ⟨y, mem_smoothPoints_of_isSmoothPoint (h.isSmoothOver_iff.1 hy)⟩

end DerivedGeometry.Prestack
