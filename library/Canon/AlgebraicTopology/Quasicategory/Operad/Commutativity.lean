import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Components of a homotopy of simplicial sets

The edge traced by a vertex under a homotopy, and homotopies all of whose components are
invertible.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

namespace Homotopy

variable {X Y : SSet.{u}} {f g : X ⟶ Y}

/-- The edge from `f x` to `g x` traced by the vertex `x` under the homotopy `H`. -/
noncomputable def component (H : Homotopy f g) (x : X _⦋0⦌) : Edge (f.app _ x) (g.app _ x) :=
  (fun K : SimplicialObject.Homotopy f g ↦ Edge.mk (K.h (n := 0) 0 x)
    (ConcreteCategory.congr_hom (K.h_last_comp_δ_last 0) x)
    (ConcreteCategory.congr_hom (K.h_zero_comp_δ_zero 0) x)) H.toSimplicialObjectHomotopy

/-- Every component of the homotopy has an inverse edge. -/
def ComponentwiseInvertible (H : Homotopy f g) : Prop :=
  ∀ x : X _⦋0⦌, Nonempty (H.component x).InvStruct

end Homotopy

end SSet
