/-
The classes of the cells of the oriented bordism bicategory in the category of classes of
bordisms.
-/
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval

/-!
# Classes of the 1-cells of the bordism bicategory

A 1-cell of `BordismBicat m` is a bordism, so it has a class in the category
`ClosedOrientedManifold m`.  Passing to classes carries gluing, disjoint union and the constraint
1-cells to composition, tensor product and the structure isomorphisms of that category, and two
1-cells with one class are isomorphic.

## Main results

* `BordismPresentation.Surfaces.nonempty_iso_of_classOf_eq`: equal classes give an invertible
  2-cell.
* `classOf_comp`, `classOf_tensorHom`: the operations on classes.
* `classOf_assocApp`, `classOf_lApp`, `classOf_rApp`, `classOf_bApp` and the inverses that are
  used: the classes of the constraints.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace BordismPresentation.Surfaces

variable {m : ℕ} {X Y Z X' Y' : (BordismBicat m).carrier}

/-- The closed oriented manifold which an object of the oriented bordism bicategory is. -/
def toManifold (X : (BordismBicat m).carrier) : ClosedOrientedManifold m :=
  X

/-- The class, in the category of closed oriented manifolds and classes of bordisms, of a 1-cell
of the oriented bordism bicategory. -/
def classOf (f : X ⟶ Y) : toManifold X ⟶ toManifold Y :=
  Hom.mk f

/-- Equivalent bordisms are isomorphic 1-cells. -/
theorem nonempty_iso_of_equiv {f g : X ⟶ Y} (h : BordismB.Equiv f g) : Nonempty (f ≅ g) :=
  (CollarDiffeo.nonempty_iff_equiv.2 h).map fun p => Oriented.CobBicat.mapCyl p

/-- 1-cells with the same class are isomorphic. -/
theorem nonempty_iso_of_classOf_eq {f g : X ⟶ Y} (h : classOf f = classOf g) :
    Nonempty (f ≅ g) :=
  nonempty_iso_of_equiv (Quotient.exact h)

/-- The class of a composite 1-cell is the composite of the classes. -/
theorem classOf_comp (f : X ⟶ Y) (g : Y ⟶ Z) : classOf (f ≫ g) = classOf f ≫ classOf g :=
  (Hom.comp_eq_of_isComp ⟨f, g, _, _, _, rfl, rfl, rfl, isGluing_glue f g⟩).symm

/-- The class of a tensor product of 1-cells is the tensor product of the classes. -/
theorem classOf_tensorHom (f : X ⟶ Y) (g : X' ⟶ Y') :
    classOf ((BordismBicat m).monoidal.tensorHom f g) = classOf f ⊗ₘ classOf g :=
  rfl

/-- The class of the associator is the associator of classes. -/
theorem classOf_assocApp (a b c : (BordismBicat m).carrier) :
    classOf ((BordismBicat m).monoidal.assocApp a b c) =
      (α_ (toManifold a) (toManifold b) (toManifold c)).hom :=
  rfl

/-- The class of the inverse associator is the inverse associator of classes. -/
theorem classOf_assocInvApp (a b c : (BordismBicat m).carrier) :
    classOf ((BordismBicat m).monoidal.assocInvApp a b c) =
      (α_ (toManifold a) (toManifold b) (toManifold c)).inv :=
  rfl

/-- The class of the left unitor is the left unitor of classes. -/
theorem classOf_lApp (a : (BordismBicat m).carrier) :
    classOf ((BordismBicat m).monoidal.tensorUnit.lApp a) = (λ_ (toManifold a)).hom :=
  rfl

/-- The class of the inverse left unitor is the inverse left unitor of classes. -/
theorem classOf_leftUnitor_inv_app (a : (BordismBicat m).carrier) :
    classOf ((BordismBicat m).monoidal.tensorUnit.leftUnitor.inv.app a) =
      (λ_ (toManifold a)).inv :=
  rfl

/-- The class of the right unitor is the right unitor of classes. -/
theorem classOf_rApp (a : (BordismBicat m).carrier) :
    classOf ((BordismBicat m).monoidal.tensorUnit.rApp a) = (ρ_ (toManifold a)).hom :=
  rfl

/-- The class of the inverse right unitor is the inverse right unitor of classes. -/
theorem classOf_rightUnitorInvApp (a : (BordismBicat m).carrier) :
    classOf ((BordismBicat m).rightUnitorInvApp a) = (ρ_ (toManifold a)).inv :=
  rfl

/-- The class of the braiding is the braiding of classes. -/
theorem classOf_bApp (a b : (BordismBicat m).carrier) :
    classOf ((BordismBicat m).symmetric.braiding.bApp a b) =
      (β_ (toManifold a) (toManifold b)).hom :=
  rfl

end BordismPresentation.Surfaces
