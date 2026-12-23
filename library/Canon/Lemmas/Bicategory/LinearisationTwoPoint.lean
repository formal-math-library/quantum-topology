/-
The category of two points with the cyclic group of order four as every set of morphisms.
-/
import Canon.Lemmas.Bicategory.LinearisationLinear

/-!
# Two points with morphisms in `ℤ/4`

`CategoryTheory.TwoPointZFour` is the category with two objects in which every set of morphisms
is `ℤ/4`, composed by addition.  Its linearisation over a field `k` is the bicategory with two
objects, both of whose categories of endomorphisms are the category of lines graded by `ℤ/4`,
with `k` as the 2-morphisms of a line.
-/

namespace CategoryTheory

/-- The two points. -/
inductive TwoPointZFour : Type
  /-- The first point. -/
  | left : TwoPointZFour
  /-- The second point. -/
  | right : TwoPointZFour

namespace TwoPointZFour

/-- The morphisms between any two of the points are the residues modulo `4`, composed by
addition. -/
instance : Category TwoPointZFour where
  Hom _ _ := ZMod 4
  id _ := (0 : ZMod 4)
  comp f g := (show ZMod 4 from f) + (show ZMod 4 from g)
  id_comp f := zero_add (show ZMod 4 from f)
  comp_id f := add_zero (show ZMod 4 from f)
  assoc f g h := add_assoc (show ZMod 4 from f) (show ZMod 4 from g) (show ZMod 4 from h)

/-- The morphism of a residue modulo `4` between two points. -/
def shift {X Y : TwoPointZFour} (n : ZMod 4) : X ⟶ Y := n

/-- Composition adds residues. -/
theorem shift_comp_shift {X Y Z : TwoPointZFour} (m n : ZMod 4) :
    (shift m : X ⟶ Y) ≫ (shift n : Y ⟶ Z) = shift (m + n) := rfl

/-- Morphisms of different residues are different. -/
theorem shift_injective {X Y : TwoPointZFour} :
    Function.Injective (shift : ZMod 4 → (X ⟶ Y)) := fun _ _ h => h

end TwoPointZFour

end CategoryTheory
