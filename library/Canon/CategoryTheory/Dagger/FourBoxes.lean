import Canon.CategoryTheory.Dagger.Pivotal
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The four boxes of a morphism in a dagger pivotal category

In the graphical language of dagger pivotal categories a morphism variable `f : A ⟶ B` is drawn
as a box, and the same variable labels three more boxes: the box of `f` rotated, which stands
for the adjoint mate `f* : B* ⟶ A*`, the mirror image of the box of `f`, which stands for the
adjoint `f† : B ⟶ A`, and the box both rotated and mirrored, which stands for `f*† : A* ⟶ B*`.

## Main definitions

* `CategoryTheory.fourBoxes f rotated mirrored`: the four boxes of `f`, each as the arrow that
  it stands for, a morphism together with its input wire and its output wire.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

/-- The *four boxes* of a morphism `f : A ⟶ B` of a dagger pivotal category, indexed by whether
the box of `f` is rotated and whether it is mirrored. Each box is given as the arrow of the
category that it stands for, that is, a morphism together with its source, the input wire of
the box, and its target, the output wire:

* the box of `f` itself, with input wire `A` and output wire `B`;
* the rotated box, the adjoint mate `f* : B* ⟶ A*`;
* the mirrored box, the adjoint `f† : B ⟶ A`;
* the rotated and mirrored box, `f*† : A* ⟶ B*`, the adjoint of the adjoint mate.

So rotating a box is taking the adjoint mate and mirroring it is taking the dagger.

The dual `A*` of an object is its left dual `ᘁA` in Mathlib's convention, whose unit is
`η : 𝟙 ⟶ ᘁA ⊗ A` and whose counit is `ε : A ⊗ ᘁA ⟶ 𝟙`, and the adjoint mate is Mathlib's
`leftAdjointMate`, the composite `ᘁB ⟶ (ᘁA ⊗ A) ⊗ ᘁB ⟶ (ᘁA ⊗ B) ⊗ ᘁB ⟶ ᘁA ⊗ (B ⊗ ᘁB) ⟶ ᘁA`.

See more: standard textbooks -/
def fourBoxes {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
    [LeftRigidCategory C] [PivotalCategory C] [IsDaggerPivotal C] {A B : C} (f : A ⟶ B) :
    (rotated mirrored : Bool) → Arrow C
  | false, false => Arrow.mk f
  | true, false => Arrow.mk (ᘁf)
  | false, true => Arrow.mk f†
  | true, true => Arrow.mk (ᘁf)†

end CategoryTheory
