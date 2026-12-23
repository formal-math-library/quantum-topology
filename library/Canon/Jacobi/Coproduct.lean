import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.SplitSum
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The coproduct on the space of open Jacobi diagrams

An open diagram can be split in two by sending some of its connected components to one side and
the others to the other side. The sum of the tensor products of the two sides, over all ways of
doing this, is the coproduct of the diagram.

## Main definitions

* `Jacobi.OpenSpace.coproduct k`: the coproduct `δ`, a linear map from the space of open
  diagrams to its tensor square.
-/

noncomputable section

namespace Jacobi

open TensorProduct

/-- The coproduct `δ` on the space `B` of open Jacobi diagrams, a linear map from `B` to
`B ⊗ B`. It sends the class of a diagram `D` to the sum, over the sets `J` of connected
components of `D`, of `[D_J] ⊗ [D_J']`, where `D_J` is the diagram made of the components in
`J` and `D_J'` the diagram made of the other components. A set `J` is given by a colouring of
the vertices and legs of `D` with the colours `0` and `1` that is constant along the edges, the
components of colour `0` being those of `J`; the empty set and the set of all components are
among them, so the sum runs over all ways of sending each component to the left or to the
right.

See more: cdm-vassiliev-book p.145
See more: cdm-vassiliev-book p.145 -/
def OpenSpace.coproduct (k : Type*) [CommRing k] :
    OpenSpace k →ₗ[k] OpenSpace k ⊗[k] OpenSpace k :=
  TangleSpace.lift
    (fun D => ∑ c : D.V ⊕ D.L → Fin 2, if h : D.IsNodeColoring c then
      TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) (D.part c h 0) ⊗ₜ[k]
        TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) (D.part c h 1) else 0)
    (fun _ _ h =>
      TangleDiagram.splitSum_iso (TensorProduct.mk k (OpenSpace k) (OpenSpace k)) h)
    (fun D v i j hij =>
      TangleDiagram.splitSum_swapSlots (TensorProduct.mk k (OpenSpace k) (OpenSpace k)) D v i j hij)
    (fun D v w hD hvw =>
      TangleDiagram.splitSum_ihx (TensorProduct.mk k (OpenSpace k) (OpenSpace k)) D v w hD hvw)
    (fun _ _ _ _ _ _ _ hs _ => by rcases hs with hs | hs <;> exact absurd hs (by decide))
    (fun _ _ _ hs _ => absurd hs (by decide))

end Jacobi

end
