/-
Labelled pointings in the frames of labelled objects.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointedCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.LiftAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Closed

/-!
# Frames of labelled objects

The point of a labelled object is framed by the object itself. A labelled pointing in two such
frames is a label with an isomorphism of its image with the pointed 1-morphism.

* `BraidedDualizability.RigidField.labelFrame`: the frame.
* `BraidedDualizability.RigidField.LabelledPointing.labelIso`: the isomorphism.
* `BraidedDualizability.RigidField.LabelledPointing.labelCell_gen`: the pointing in its terms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}
  {i j : (oneLabels P).Bicat C₀}

variable (P C₀ R) in
/-- The point of a labelled object, in the frame of the object itself. -/
abbrev labelFrame (i : (oneLabels P).Bicat C₀) (hi : R.obj i.val.1) :
    PointFrame P C₀ R (labelHom P C₀ (pointLabel P C₀ i)) where
  obj := i
  mem := hi
  equiv := Bicategory.Equivalence.id _
  iso := ρ_ _

variable {hi : R.obj i.val.1} {hj : R.obj j.val.1} {g g' : labelObj P C₀ i ⟶ labelObj P C₀ j}
  {σ : labelHom P C₀ (pointLabel P C₀ j) ⟶ labelHom P C₀ (pointLabel P C₀ i) ≫ g}
  {σ' : labelHom P C₀ (pointLabel P C₀ j) ⟶ labelHom P C₀ (pointLabel P C₀ i) ≫ g'}

/-- The identification of a labelled pointing in the frames of labelled objects. -/
def LabelledPointing.labelIso
    (c : LabelledPointing (labelFrame P C₀ R i hi) (labelFrame P C₀ R j hj) σ) :
    labelHom P C₀ (i := i) (j := j) c.one ≅ g :=
  (ρ_ _).symm ≪≫ c.iso ≪≫ λ_ g

/-- The pointing, in terms of labels. -/
theorem LabelledPointing.labelCell_gen
    (c : LabelledPointing (labelFrame P C₀ R i hi) (labelFrame P C₀ R j hj) σ) :
    labelCell P C₀ (i := vectObj P C₀) (j := j) (g := pointLabel P C₀ i ≫ c.one) c.gen ≫
      (((oneLabels P).transportData C₀).mapComp (pointLabel P C₀ i) c.one).hom ≫
        labelHom P C₀ (pointLabel P C₀ i) ◁ c.labelIso.hom = σ :=
  (rightUnitor_inv_comp_pointing _ _ _).symm.trans c.eq

/-- A label between two labelled pointings, in terms of their identifications. -/
theorem LabelledPointing.labelIso_hom_comp
    (c : LabelledPointing (labelFrame P C₀ R i hi) (labelFrame P C₀ R j hj) σ)
    (c' : LabelledPointing (labelFrame P C₀ R i hi) (labelFrame P C₀ R j hj) σ')
    {θ : c.one ⟶ c'.one} {M : g ⟶ g'}
    (h : c.iso.hom ≫ (labelFrame P C₀ R i hi).equiv.hom ◁ M =
      labelCell P C₀ θ ▷ (labelFrame P C₀ R j hj).equiv.hom ≫ c'.iso.hom) :
    c.labelIso.hom ≫ M = labelCell P C₀ (i := i) (j := j) θ ≫ c'.labelIso.hom :=
  unitors_comp_eq h

end BraidedDualizability.RigidField
