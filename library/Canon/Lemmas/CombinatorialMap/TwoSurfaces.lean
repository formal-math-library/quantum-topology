import Canon.CombinatorialMap.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Maps with two components and Euler characteristic zero

Two tori, and a sphere with a surface of genus two: both surfaces have two components and Euler
characteristic zero, and they are not homeomorphic.

## Main definitions

* `CombinatorialMapB.twoSquareTori`: two squares with opposite sides glued.
* `CombinatorialMapB.sphereAndDouble`: an octagon with opposite sides glued and a segment.
-/

namespace CombinatorialMapB

/-- Two squares with opposite sides glued; the dart `(i, a)` is the dart `a` of the square `i`. -/
def twoSquareTori :
    CombinatorialMapB (ZMod 2 × ZMod 4) (ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) where
  rot := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  flip := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 2)
  vert := Prod.fst
  edge d := (d.1, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) d.2)
  face := Prod.fst
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := Prod.fst_surjective
  edge_surjective := by decide
  face_surjective := Prod.fst_surjective
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- An octagon with opposite sides glued, of genus two, and a segment on a sphere. -/
def sphereAndDouble : CombinatorialMapB (ZMod 8 ⊕ ZMod 2) (Unit ⊕ ZMod 2) (ZMod 4 ⊕ Unit)
    (Unit ⊕ Unit) where
  rot := Equiv.Perm.sumCongr (Equiv.addRight 1) 1
  flip := Equiv.Perm.sumCongr (Equiv.addRight 4) (Equiv.addRight 1)
  vert := Sum.map (fun _ => ()) id
  edge := Sum.map (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) fun _ => ()
  face := Sum.map (fun _ => ()) fun _ => ()
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

end CombinatorialMapB
