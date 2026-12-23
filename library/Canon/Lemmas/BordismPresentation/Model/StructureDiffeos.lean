/-
The structure cells of the bordism bicategory as mapping cylinders with point formulas.
-/
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.BordismPresentation.Model.UnitSegments

/-!
# The structure cells of the bordism bicategory as mapping cylinders

The comparisons of the tensor product with identities and composites, with an identity on one
side, and the cancellations of the associativity cylinders are the classes of mapping cylinders
of explicit isomorphisms of bordisms.  The counit tensored with an identity is a composite of such
classes with a disjoint union of classes.

## Main definitions

* `BordismPresentation.Model.compLeftDiffeo Z x y`, `compRightDiffeo x y Z`: the isomorphisms
  behind `tensorCompLeft` and `tensorCompRight`.
* `BordismPresentation.Model.companionCancelDiffeo φ ψ h`: the isomorphism which cancels the
  cylinders of two inverse diffeomorphisms.

## Main results

* `BordismPresentation.Model.tensorIdIso_eq`, `tensorCompLeft_eq`, `tensorCompRight_eq`,
  `assocCounitIso_eq`.
* `BordismPresentation.Model.leftTensorCounit_eq`, `rightTensorCounit_eq`.
-/

open scoped Manifold ContDiff
open Set CategoryTheory CategoryTheory.Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Unoriented.BordismB (stdShift stdReparam)

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {W X Y Z X' Y' Z' : CobBicat m}

/-! ### The comparisons of the tensor product -/

/-- The comparison with identities is the mapping cylinder of `cylinderSumIso`. -/
theorem tensorIdIso_eq (X Y : CobBicat m) :
    (BordismBicat m).monoidal.tensorIdIso X Y = mapCyl (cylinderSumIso X.as Y.as) :=
  Iso.ext (tensorMapId_hom X Y)

/-- The isomorphism from `(1 ⊔ x)` followed by `(1 ⊔ y)` onto `1 ⊔ (x followed by y)`: regroup
the four pieces and squeeze the two cylinders into one. -/
def compLeftDiffeo (Z : CobBicat m) (x : W ⟶ X) (y : X ⟶ Y) :
    CollarDiffeo (glue ((cylinder Z.as).sum x) ((cylinder Z.as).sum y))
      ((cylinder Z.as).sum (glue x y)) :=
  (sumGlueDiffeo (cylinder Z.as) x (cylinder Z.as) y).trans
    ((leftUnitDiffeo (cylinder Z.as) 1 one_pos).sum (CollarDiffeo.refl (glue x y)))

/-- The isomorphism from `(x ⊔ 1)` followed by `(y ⊔ 1)` onto `(x followed by y) ⊔ 1`: regroup
the four pieces and squeeze the two cylinders into one. -/
def compRightDiffeo (x : W ⟶ X) (y : X ⟶ Y) (Z : CobBicat m) :
    CollarDiffeo (glue (BordismB.sum x (cylinder Z.as)) (BordismB.sum y (cylinder Z.as)))
      (BordismB.sum (glue x y) (cylinder Z.as)) :=
  (sumGlueDiffeo x (cylinder Z.as) y (cylinder Z.as)).trans
    ((CollarDiffeo.refl (glue x y)).sum (leftUnitDiffeo (cylinder Z.as) 1 one_pos))

section Points

variable (x : W ⟶ X) (y : X ⟶ Y) (Z : CobBicat m)

end Points

/-- Tensoring a composite with an identity on the left is the mapping cylinder of
`compLeftDiffeo`. -/
theorem tensorCompLeft_eq (Z : CobBicat m) (x : W ⟶ X) (y : X ⟶ Y) :
    (BordismBicat m).monoidal.tensorCompLeft Z x y =
      (mapCyl (X := Z.sum W) (Y := Z.sum Y) (compLeftDiffeo Z x y)).symm := by
  refine Iso.ext ?_
  change Class.vcomp (Class.sum (Class.ofDiffeo (leftUnitDiffeo (cylinder Z.as) 1 one_pos).symm)
      (Class.id (glue x y))) (Class.ofDiffeo (sumGlueDiffeo (cylinder Z.as) x (cylinder Z.as)
      y).symm) = Class.ofDiffeo (compLeftDiffeo Z x y).symm
  rw [← Class.ofDiffeo_refl, Class.sum_ofDiffeo, Class.vcomp_ofDiffeo]
  exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun w => by rcases w with w | w <;> rfl)

/-- Tensoring a composite with an identity on the right is the mapping cylinder of
`compRightDiffeo`. -/
theorem tensorCompRight_eq (x : W ⟶ X) (y : X ⟶ Y) (Z : CobBicat m) :
    (BordismBicat m).monoidal.tensorCompRight x y Z =
      (mapCyl (X := W.sum Z) (Y := Y.sum Z) (compRightDiffeo x y Z)).symm := by
  refine Iso.ext ?_
  change Class.vcomp (Class.sum (Class.id (glue x y))
      (Class.ofDiffeo (leftUnitDiffeo (cylinder Z.as) 1 one_pos).symm))
      (Class.ofDiffeo (sumGlueDiffeo x (cylinder Z.as) y (cylinder Z.as)).symm) =
    Class.ofDiffeo (compRightDiffeo x y Z).symm
  rw [← Class.ofDiffeo_refl, Class.sum_ofDiffeo, Class.vcomp_ofDiffeo]
  exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun w => by rcases w with w | w <;> rfl)

/-- The counit tensored with an identity on the left, as classes. -/
theorem leftTensorCounit_eq (X : CobBicat m) {f : Y ⟶ Y'} {g : Y' ⟶ Y} (x : f ≫ g ⟶ 𝟙 Y) :
    (BordismBicat m).monoidal.leftTensorCounit X x =
      Class.vcomp (Class.ofDiffeo (compLeftDiffeo X f g))
        (Class.vcomp (Class.sum (Class.id (cylinder X.as)) x)
          (Class.ofDiffeo (cylinderSumIso X.as Y.as))) := by
  unfold TensorAssociator.leftTensorCounit
  rw [tensorIdIso_eq, tensorCompLeft_eq]
  rfl

/-- The counit tensored with an identity on the right, as classes. -/
theorem rightTensorCounit_eq {f : Y ⟶ Y'} {g : Y' ⟶ Y} (x : f ≫ g ⟶ 𝟙 Y) (Z : CobBicat m) :
    (BordismBicat m).monoidal.rightTensorCounit x Z =
      Class.vcomp (Class.ofDiffeo (compRightDiffeo f g Z))
        (Class.vcomp (Class.sum x (Class.id (cylinder Z.as)))
          (Class.ofDiffeo (cylinderSumIso Y.as Z.as))) := by
  unfold TensorAssociator.rightTensorCounit
  rw [tensorIdIso_eq, tensorCompRight_eq]
  rfl

/-! ### The associativity cylinders -/

/-- The isomorphism of the cylinders of two equal diffeomorphisms. -/
def companionCongr {φ φ' : Tight X Y} (h : φ = φ') :
    CollarDiffeo (companion φ) (companion φ') :=
  h ▸ CollarDiffeo.refl (companion φ)

/-- The isomorphism of the two stacked cylinders of inverse diffeomorphisms with one cylinder. -/
def companionCancelDiffeo (φ : Tight X Y) (ψ : Tight Y X) (h : φ.trans ψ = Tight.refl X) :
    CollarDiffeo (glue (companion φ) (companion ψ)) (companion (Tight.refl X)) :=
  ((rightUnitDiffeo (companion φ) 1 one_pos).relabelOut ψ).trans (companionCongr h)

/-- The isomorphism of an equation of companions is the mapping cylinder of `companionCongr`. -/
theorem eqToIso_companion {φ φ' : Tight X Y} (h : φ = φ') :
    eqToIso (congrArg companion h) = mapCyl (companionCongr h) := by
  subst h
  exact Iso.ext (Class.ofDiffeo_refl (companion φ)).symm

/-- The cancellation of two inverse companions is the mapping cylinder of
`companionCancelDiffeo`. -/
theorem cancelIso_eq (φ : Tight X Y) (ψ : Tight Y X) (h : φ.trans ψ = Tight.refl X) :
    (companions m).cancelIso (φ := φ) (ψ := ψ) h = mapCyl (companionCancelDiffeo φ ψ h) := by
  change companionComp φ ψ ≪≫ eqToIso (congrArg companion h) ≪≫ (Iso.refl (𝟙 X)).symm = _
  rw [companionComp_eq_outUnit, eqToIso_companion h]
  refine Iso.ext ?_
  exact (congrArg (fun t => Class.vcomp _ t) (Class.vcomp_id _)).trans (Class.vcomp_ofDiffeo _ _)

/-- The counit of the associativity equivalence is the mapping cylinder which cancels the two
cylinders. -/
theorem assocCounitIso_eq (X Y Z : CobBicat m) :
    (BordismBicat m).monoidal.assocCounitIso X Y Z =
      mapCyl (companionCancelDiffeo (Tight.sumAssoc X Y Z).symm (Tight.sumAssoc X Y Z)
        ((monoidalCompanions m).assoc.inv_hom_app ((X, Y), Z))) :=
  Iso.ext (congrArg Iso.hom (cancelIso_eq (Tight.sumAssoc X Y Z).symm (Tight.sumAssoc X Y Z)
    ((monoidalCompanions m).assoc.inv_hom_app ((X, Y), Z))))

end BordismPresentation.Model
