import Canon.AlgebraicTopology.Theta.SegalSheaf
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Morphisms, objects, source and target of a presheaf of spaces on `Θ_n`

For a presheaf of spaces `C` on `Θ_n`, the value of `C` on the `k`-cell is its space of
`k`-morphisms, and its space of objects is the space of `0`-morphisms.  The two faces of the
`(k+1)`-cell induce the source and the target map from `(k+1)`-morphisms to `k`-morphisms.
-/

universe u

open CategoryTheory Opposite

namespace CategoryTheory.Theta

variable {n : ℕ}

/-- The space `C(c_k)` of k-morphisms of `C`, its value on the k-cell.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-k-morphisms-and-objects. -/
abbrev kMorphisms (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n) : TopCat.{u} :=
  C.obj (op (cell n k h))

/-- The space `obj(C) := C(c_0)` of objects of `C`.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-k-morphisms-and-objects. -/
abbrev objects (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) : TopCat.{u} := kMorphisms C 0 (Nat.zero_le n)

/-- The source `s : C(c_{k+1}) → C(c_k)`, restriction along `cellFace` (`false`).
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-source-target-map. -/
def source (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n) :
    C.obj (op (cell n (k + 1) h)) ⟶ C.obj (op (cell n k (Nat.le_of_succ_le h))) :=
  C.map (cellFace n k h false).op

/-- The target `t : C(c_{k+1}) → C(c_k)`, restriction along `cellFace` (`true`).
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-source-target-map. -/
def target (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n) :
    C.obj (op (cell n (k + 1) h)) ⟶ C.obj (op (cell n k (Nat.le_of_succ_le h))) :=
  C.map (cellFace n k h true).op

end CategoryTheory.Theta
