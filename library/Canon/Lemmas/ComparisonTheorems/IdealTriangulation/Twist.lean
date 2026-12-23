/-
Two tetrahedra whose gluing reverses an edge in two steps.
-/
import Canon.TuraevViro.IdealTriangulation

/-!
# A gluing that reverses an edge in two steps

Two tetrahedra with all vertices cut off are glued along corresponding sides, three of them by the
identity of the vertices and one by the transposition of two vertices.  The edge between these two
vertices comes back reversed after two gluings, one followed forwards and one backwards.
-/

open TuraevViro

namespace ComparisonTheorems.IdealTriangulation

/-- The gluing map of the side opposite to `3` exchanges the vertices `0` and `1`; the others are
the identity. -/
def twistPerm (f : Fin 4) : Equiv.Perm (Fin 4) :=
  if f = 3 then Equiv.swap 0 1 else 1

/-- Two tetrahedra with all vertices cut off, glued by these maps along corresponding sides. -/
abbrev twist :
    GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) twistPerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm := twistPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

end ComparisonTheorems.IdealTriangulation
