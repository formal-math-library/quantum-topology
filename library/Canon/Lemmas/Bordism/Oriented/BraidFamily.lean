/-
The symmetry of disjoint unions as a natural family of squares.
-/
import Canon.Lemmas.Bordism.Oriented.NaturalSquares
import Canon.Lemmas.Bordism.Oriented.TightSum
import Canon.Lemmas.Bicategory.Companions.Symmetric

/-!
# The braiding of the bordism bicategory

Exchanging the summands of disjoint unions of manifolds, bordisms and bordisms between bordisms
is a pair of inverse natural families of squares from the tensor product to its swap, and it is
canonical on companions.

## Main definitions

* `Oriented.CobBicat.braidEquiv m`: the braiding as inverse natural families.
* `Oriented.CobBicat.markingCore`: the map of the cylinders underlying the marking of a
  disjoint union of companions.

## Main results

* `Oriented.CobBicat.braid_canonical`: it is canonical on companions.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open Set Function
open scoped CategoryTheory.Prod

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' Y Y' Z Z' : CobBicat m}

/-- Exchanging the summands, as a family of diffeomorphisms. -/
def braidFamily (m : ℕ) :
    SquareFamily (CobBicat.tensor m)
      ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
        (CobBicat.tensor m)) where
  app P := Tight.sumComm P.1 P.2
  core f := sumCommBordism f.1 f.2
  isOver f := isOver_sumCommBordism f.1 f.2
  related η := exists_related_sumComm η.1 η.2
  mapId P :=
    ⟨cylinderSumIso P.1.as P.2.as, cylinderSumIso P.2.as P.1.as, tensorMapId_hom _ _,
      ((congrArg (· ≫ _) ((CobBicat.tensor m).map₂_id _)).trans (Category.id_comp _)).trans
        (tensorMapId_hom _ _),
      sumCommBordism_cylinder⟩
  mapComp f g :=
    ⟨(sumGlueDiffeo f.1 f.2 g.1 g.2).symm, (sumGlueDiffeo f.2 f.1 g.2 g.1).symm, rfl,
      (congrArg (· ≫ _) ((CobBicat.tensor m).map₂_id _)).trans (Category.id_comp _),
      sumCommBordism_sumGlueDiffeo_glueL f.1 g.1 f.2 g.2,
      sumCommBordism_sumGlueDiffeo_glueR f.1 g.1 f.2 g.2⟩

/-- **The braiding of the bordism bicategory**, as inverse natural families of squares. -/
def braidEquiv (m : ℕ) :
    (tensorCompanions m).toCompanions.NaturalEquiv (tensorCompanions m).tensor
      ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
        (tensorCompanions m).tensor) :=
  (braidFamily m).naturalEquiv

/-- The map underlying the marking of a disjoint union of companions. -/
def markingCore (φ : Tight X X') (ψ : Tight Y Y') :
    (companions m).Core (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ)) :=
  fun x => companionSumDiffeo φ ψ x

/-- The marking of a disjoint union of companions is a mapping cylinder. -/
theorem isTwoCell_marking (φ : (tensorCompanions m).Tight X X') (ψ : (tensorCompanions m).Tight Y
    Y') :
    (companions m).IsTwoCell (Companions.Marked.iso (K := (tensorCompanions m).toCompanions)
        (self := TensorCompanions.markedTensor (tensorCompanions m) ((tensorCompanions m).companion
            φ) ((tensorCompanions m).companion ψ)))
      (markingCore φ ψ) :=
  isTwoCell_of_hom (f := homSum (companion φ) (companion ψ)) (g := companion (φ.sum ψ))
    (companionSumDiffeo φ ψ)
    ((congrArg (· ≫ (companionSum φ ψ).hom)
      ((CobBicat.tensor m).map₂_id (companion φ ×ₘ companion ψ))).trans
        ((Category.id_comp _).trans (companionSum_hom φ ψ)))

/-- The braiding is canonical on companions. -/
theorem braid_canonical (φ : (tensorCompanions m).Tight X X') (ψ : (tensorCompanions m).Tight Y Y')
    :
    letI := TensorCompanions.markedTensor (tensorCompanions m) ((tensorCompanions m).companion φ)
        ((tensorCompanions m).companion ψ)
    letI := TensorCompanions.markedSwap (tensorCompanions m) ((tensorCompanions m).companion φ)
        ((tensorCompanions m).companion ψ)
    (tensorCompanions m).toCompanions.IsCanonical ((tensorCompanions m).cell _ _
      ((braidEquiv m).hom.core ((tensorCompanions m).companion φ ×ₘ (tensorCompanions m).companion
          ψ))
      ((braidEquiv m).hom.isOver _)).hom :=
  isCanonical_cell (mf := TensorCompanions.markedTensor (tensorCompanions m)
      ((tensorCompanions m).companion φ) ((tensorCompanions m).companion ψ))
    (mg := TensorCompanions.markedSwap (tensorCompanions m) ((tensorCompanions m).companion φ)
        ((tensorCompanions m).companion ψ))
    _ (isTwoCell_marking φ ψ) (isTwoCell_marking ψ φ)
    (ClosedOrientedManifold.OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl)
    (funext fun x => by rcases x with x | x <;> rfl)

end CobBicat

end

end Oriented
