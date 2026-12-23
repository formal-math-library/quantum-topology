import Canon.Lemmas.Bicategory.Companions.Symmetric
import Canon.Lemmas.CobordismLow.Companions.Tensor
import Canon.Lemmas.CobordismLow.Companions.Families
import Canon.Lemmas.CobordismLow.Companions.Canonical
import Canon.Lemmas.CobordismLow.Companions.CoherenceCores

/-!
# The symmetric monoidal companions of framed bordisms

Rebracketing, the removal of empty summands and the exchange of the summands of disjoint unions
are natural families of relabellings, canonical on arcs, which satisfy the pentagon, triangle and
hexagon equations. So the framed bordism bicategory has the data of a symmetric monoidal
bicategory. These data serve to prove the laws of the structure, which is written out as arcs,
cells and comparisons in `Companions/ExplicitStructure`.

## Main definitions

* `CobordismLow.FramedPoints.monoidalCompanions`, `symMonCompanions`: the data.
-/

open CategoryTheory Bicategory Set
open scoped CategoryTheory.Prod

noncomputable section

namespace CobordismLow

namespace FramedPoints

open FramedBordism (Relabelling SquareCore)

/-- The monoidal data of the framed bordism bicategory. -/
def monoidalCompanions : MonoidalCompanions tensorCompanions where
  unit := FramedPoints.empty
  assoc := assocFamily.naturalEquiv
  left := leftUnitFamily.naturalEquiv
  right := rightUnitFamily.naturalEquiv
  assoc_hom_canonical φ ψ χ := isCanonical_cell_assoc φ ψ χ _
  assoc_inv_canonical φ ψ χ := isCanonical_cell_assocInv φ ψ χ _
  pentagon_app A B C D := Bijection.pentagon A B C D
  left_triangle_app A B := Bijection.left_triangle A B
  middle_triangle_app A B := Bijection.triangle A B
  right_triangle_app A B := Bijection.right_triangle A B
  pentagon_core f g h k := SquareCore.pentagon f g h k
  left_triangle_core f g := SquareCore.left_triangle f g
  middle_triangle_core f g := SquareCore.middle_triangle f g
  right_triangle_core f g := SquareCore.right_triangle f g

/-- The symmetric monoidal data of the framed bordism bicategory. -/
def symMonCompanions : SymMonCompanions tensorCompanions where
  toMonoidalCompanions := monoidalCompanions
  braid := braidFamily.naturalEquiv
  braid_canonical φ ψ := isCanonical_cell_braid φ ψ _
  symm_app A B := (Bijection.braid_symm B A).symm
  hexR_app A B C := Bijection.hexagon A B C
  hexS_app A B C := Bijection.hexagon_symm A B C
  symm_core f g := SquareCore.braid_symm f g
  hexR_core f g h := SquareCore.hexagon f g h
  hexS_core f g h := SquareCore.hexagon_symm f g h

end FramedPoints

end CobordismLow
