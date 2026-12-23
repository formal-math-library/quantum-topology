/-
The straight collar system of a pattern and two of its points.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.VertexLayerSystem

/-!
# The straight collar system

Over the cylinder of the flags lie two layers: the inner one at the point `below`, with the new
vertex directly after the old one, and the outer one at the point `above`, with the new vertex
directly before it.  Every point of the cylinder outside the layers is moved down under the roofs,
and the pattern is again the top.

## Main definitions

* `FieldTheoryResults.Orbifold.SurfacePattern.straightCollar`: the system.
* `FieldTheoryResults.Orbifold.SurfacePattern.straightTop`: its faces at the top.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.isTop_straightCollar`: the pattern is its top.
-/

open DefectTQFT
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S) (above below : S.carrier)

/-- The inner layer over the cylinder of the flags. -/
def innerLayer : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier) :=
  P.vertexLayer below true P.isTop_flagCylinder

/-- The top faces of the inner layer. -/
def innerTop : Fin P.card → Fin (P.innerLayer below).card × Fin 4 :=
  P.layerTopFace below true P.flagTopFace

/-- The pattern is the top of the inner layer. -/
theorem isTop_innerLayer : P.IsTop (P.innerLayer below) (P.innerTop below) :=
  P.isTop_vertexLayer P.isTop_flagCylinder

/-- **The straight collar system.** -/
def straightCollar : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier) :=
  P.vertexLayer above false (P.isTop_innerLayer below)

/-- The top faces of the straight collar system. -/
def straightTop : Fin P.card → Fin (P.straightCollar above below).card × Fin 4 :=
  P.layerTopFace above false (P.innerTop below)

/-- **The pattern is the top of the straight collar system.** -/
theorem isTop_straightCollar :
    P.IsTop (P.straightCollar above below) (P.straightTop above below) :=
  P.isTop_vertexLayer (P.isTop_innerLayer below)

end SurfacePattern

end FieldTheoryResults.Orbifold
