import Canon.CategoryTheory.Bicategory.Morita
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject


universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The core `K(D)` of the fully dualizable objects of a monoidal bicategory `D`: its objects
are the fully dualizable objects of `D`, its 1-cells are the equivalences of `D` between them,
and its 2-cells are the invertible 2-cells of `D` between these. It is a bicategory, all of
whose 1-cells are equivalences and all of whose 2-cells are invertible.

The source takes `D` symmetric monoidal; the symmetry is not used here.

See more: dsps-dualizable-tensor-categories p.90 -/
def CoreOfFullyDualizable : Type u :=
  UnderlyingTwoGroupoid (InducedBicategory B (Subtype.val : {x : B // M.IsFullyDualizableObject x} → B))

instance : Bicategory.{w, v} M.CoreOfFullyDualizable :=
  inferInstanceAs (Bicategory (UnderlyingTwoGroupoid _))

end CategoryTheory.Bicategory.MonoidalBicategory
