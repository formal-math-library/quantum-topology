/-
The torus and the 3-torus as cells of the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.SignatureClosed
import Canon.Lemmas.Bordism.SolidTorus

/-!
# The torus and the 3-torus with their bounding manifolds

The solid torus `S¹ × D²` is a componentwise bounding 3-manifold of the torus, and the
4-manifold `S¹ × (S¹ × D²)` is a componentwise bounding 4-manifold of the 3-torus `S¹ × T²`:
both are connected with connected boundary.  So the torus is a 1-morphism of the
componentwise-signature bordism bicategory between objects without points, and the 3-torus
represents a 2-morphism between 1-morphisms whose closed-up surfaces have no points.

## Main definitions

* `BordismB.SolidTorus.bounding`: the 4-manifold `S¹ × (S¹ × D²)`, as a bounding manifold of
  the 3-torus.
* `BordismB.SolidTorus.hom A B`: the torus with the solid torus, as a 1-morphism between two
  objects without points.
* `BordismB.SolidTorus.twoHom f g`: the 3-torus with `S¹ × (S¹ × D²)`, as a representative of
  a 2-morphism between two 1-morphisms whose closed-up surfaces have no points.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace SolidTorus

open ClosedOrientedManifold (empty)

/-- The solid torus is connected with connected boundary: each of its components contains
exactly one component of the torus. -/
theorem isComponentwise_solidTorus :
    IsComponentwise fun p : Manifold.TorusOverHalfSpace =>
      solidTorus.targetCollar (Manifold.halfLineMk 0, p) :=
  ⟨fun w => ⟨Manifold.TorusOverHalfSpace.mk 1 1, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _⟩,
    fun x y _ => by
      have := Manifold.TorusOverHalfSpace.connectedSpace
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _⟩

/-- The 4-manifold `S¹ × (S¹ × D²)`, the product of the circle with the solid torus, as a
bounding manifold of the 3-torus: its collar is the product of the circle with the collar of the
solid torus, and its orientation is the opposite of the product orientation. -/
def bounding : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ThreeTorus threeTorusOrientation where
  carrier := CircleSolidTorus
  orientation := circleSolidTorusOrientation
  collar := circleCollar
  isLocalDiffeomorph_collar := isLocalDiffeomorph_circleCollar
  injective_collar := injective_circleCollar
  reverses_collar := reverses_circleCollar
  boundary_eq := boundary_circleSolidTorus

/-- The bounding 4-manifold of the 3-torus is connected. -/
instance connectedSpace_bounding : ConnectedSpace bounding.carrier :=
  connectedSpace_circleSolidTorus

/-- The 4-manifold `S¹ × (S¹ × D²)` is connected with connected boundary: each of its
components contains exactly one component of the 3-torus. -/
theorem isComponentwise_bounding :
    IsComponentwise fun p : ThreeTorus => bounding.collar (Manifold.halfLineMk 0, p) :=
  ⟨fun w => ⟨((1 : Circle), Manifold.TorusOverHalfSpace.mk 1 1), by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _⟩,
    fun x y _ => by
      have := Manifold.TorusOverHalfSpace.connectedSpace
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _⟩

/-- The torus with the solid torus as its bounding 3-manifold: a 1-morphism of the
componentwise-signature bordism bicategory between two objects `A` and `B` without points. -/
def hom (A B : CSig.Obj) [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier] :
    CSig.Hom A B :=
  CSig.Hom.ofClosed A B Manifold.TorusOverHalfSpace Manifold.TorusOverHalfSpace.orientation
    solidTorus isComponentwise_solidTorus

/-- The 3-torus with the 4-manifold `S¹ × (S¹ × D²)` as its bounding 4-manifold: a
representative of a 2-morphism of the componentwise-signature bordism bicategory between two
1-morphisms `f` and `g` whose closed-up surfaces have no points. -/
def twoHom {A B : CSig.Obj} (f g : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] : CSig.TwoHom f g :=
  CSig.TwoHom.ofClosed f g ThreeTorus threeTorusOrientation bounding isComponentwise_bounding

end SolidTorus

end BordismB
