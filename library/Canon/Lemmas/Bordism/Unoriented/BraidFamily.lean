/-
The symmetry of disjoint unions as a natural family of squares.
-/
import Canon.Lemmas.Bordism.Unoriented.SquareCalculus
import Canon.Lemmas.Bicategory.Companions.Symmetric

/-!
# The braiding of the bordism bicategory

Exchanging the summands of disjoint unions of manifolds, bordisms and bordisms between bordisms
is a pair of inverse natural families of squares from the tensor product to its swap, and it is
canonical on companions.

## Main definitions

* `Unoriented.CobBicat.braidEquiv m`: the braiding as inverse natural families.
* `Unoriented.CobBicat.markingCore`: the map of the cylinders underlying the marking of a
  disjoint union of companions.

## Main results

* `Unoriented.CobBicat.braid_canonical`: it is canonical on companions.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open Set Function
open scoped CategoryTheory.Prod

namespace Unoriented

noncomputable section

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' Y Y' Z Z' : CobBicat m}

/-- The comparison of the tensor product with identities is a mapping cylinder. -/
theorem isTwoCell_tensorMapId (X Y : CobBicat m) :
    (companions m).IsTwoCell ((CobBicat.tensor m).mapId (X, Y))
      ((fun x => cylinderSumIso X Y x) : (companions m).Core ((CobBicat.tensor m).map (𝟙 (X, Y))) (𝟙
          (X.sum Y))) :=
  isTwoCell_of_hom (f := ((CobBicat.tensor m).map (𝟙 (X, Y)))) (g := 𝟙 (X.sum Y))
    (cylinderSumIso X Y) (tensorMapId_hom X Y)

/-- The comparison of the tensor product with composites is a mapping cylinder. -/
theorem isTwoCell_tensorMapComp {P Q R : CobBicat m × CobBicat m} (f : P ⟶ Q) (g : Q ⟶ R) :
    (companions m).IsTwoCell ((CobBicat.tensor m).mapComp f g)
      ((fun x => (sumGlueDiffeo f.1 f.2 g.1 g.2).symm x) :
        (companions m).Core ((CobBicat.tensor m).map (f ≫ g))
          ((CobBicat.tensor m).map f ≫ (CobBicat.tensor m).map g)) :=
  isTwoCell_of_hom (f := (CobBicat.tensor m).map (f ≫ g))
    (g := (CobBicat.tensor m).map f ≫ (CobBicat.tensor m).map g)
    (sumGlueDiffeo f.1 f.2 g.1 g.2).symm rfl

/-- The swapped tensor product compares identities as the tensor product does. -/
theorem isTwoCell_swapMapId (X Y : CobBicat m) :
    (companions m).IsTwoCell (((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).mapId (X, Y))
      ((fun x => cylinderSumIso Y X x) : (companions m).Core
          (((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).map (𝟙 (X, Y))) (𝟙 (Y.sum X))) :=
  isTwoCell_of_hom (f := (((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).map (𝟙 (X, Y)))) (g := 𝟙 (Y.sum X))
    (cylinderSumIso Y X)
    (((congrArg (· ≫ _) ((CobBicat.tensor m).map₂_id _)).trans (Category.id_comp _)).trans
      (tensorMapId_hom Y X))

/-- The swapped tensor product compares composites as the tensor product does. -/
theorem isTwoCell_swapMapComp {P Q R : CobBicat m × CobBicat m} (f : P ⟶ Q) (g : Q ⟶ R) :
    (companions m).IsTwoCell (((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).mapComp f g)
      ((fun x => (sumGlueDiffeo f.2 f.1 g.2 g.1).symm x) :
        (companions m).Core (((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).map (f ≫ g))
          (((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).map f ≫
          ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).map g)) :=
  isTwoCell_of_hom (f := ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).map (f ≫ g))
          (g := ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).map f ≫
          ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).map g)
    (sumGlueDiffeo f.2 f.1 g.2 g.1).symm
    ((congrArg (· ≫ _) ((CobBicat.tensor m).map₂_id _)).trans (Category.id_comp _))

theorem sumCommBordism_symm {M N M' N' : ClosedManifold m} (W : BordismB M N)
    (W' : BordismB M' N') (x : (W'.sum W).carrier) :
    (sumCommBordism W W').symm x = sumCommBordism W' W x :=
  ((sumCommBordism W W').symm_apply_eq).2 (by rcases x with x | x <;> rfl)

theorem sumComm_symm (X Y : CobBicat m) :
    (ClosedManifold.sumComm X Y).symm = ClosedManifold.sumComm Y X :=
  Diffeomorph.ext fun x => ((ClosedManifold.sumComm X Y).symm_apply_eq).2
    (by rcases x with x | x <;> rfl)

/-- The families of symmetry squares, in the two directions. -/
theorem isOver_sumComm_inv {P Q : CobBicat m × CobBicat m} (f : P ⟶ Q) :
    IsCellMap (f := ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)).map f) (g := (CobBicat.tensor m).map f)
      (ClosedManifold.sumComm P.1 P.2).symm (ClosedManifold.sumComm Q.1 Q.2).symm
      (sumCommBordism f.1 f.2).symm :=
  isCellMap_of_isOver (isCellMap_symm (isOver_sumCommBordism f.1 f.2))

/-- Exchanging the summands, from the tensor product to its swap. -/
def braidHom (m : ℕ) : (companions m).Natural (CobBicat.tensor m)
    ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
      (CobBicat.tensor m)) where
  app P := ClosedManifold.sumComm P.1 P.2
  core f := fun x => sumCommBordism f.1 f.2 x
  isOver f := isCellMap_of_isOver (isOver_sumCommBordism f.1 f.2)
  naturality₂ η := natural_of_related (isOver_sumCommBordism _ _) (isOver_sumCommBordism _ _)
    (exists_related_sumComm η.1 η.2)
  naturality_id P := Companions.cell_comm_id _ (isTwoCell_tensorMapId P.1 P.2)
    (isTwoCell_swapMapId P.1 P.2) (funext fun x => sumCommBordism_cylinder x)
  naturality_comp f g := Companions.cell_comm_comp f g _ _ _ (isTwoCell_tensorMapComp f g)
    (isTwoCell_swapMapComp f g) (funext fun x => by
      obtain ⟨y, rfl⟩ : ∃ y, sumGlueDiffeo f.1 f.2 g.1 g.2 y = x :=
        (sumGlueDiffeo f.1 f.2 g.1 g.2).toDiffeomorph.surjective x
      have hf := isCellMap_of_isOver (isOver_sumCommBordism f.1 f.2)
      have hg := isCellMap_of_isOver (isOver_sumCommBordism g.1 g.2)
      refine Eq.trans ?_ (congrArg (mapGlue _ _)
        (CollarDiffeo.symm_apply_apply (sumGlueDiffeo f.1 f.2 g.1 g.2) y)).symm
      refine ((sumGlueDiffeo f.2 f.1 g.2 g.1).toDiffeomorph.symm_apply_eq).2 ?_
      rcases glue_cases (f.1.sum f.2) (g.1.sum g.2) y with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact (sumCommBordism_sumGlueDiffeo_glueL f.1 g.1 f.2 g.2 w).trans
          (congrArg _ (mapGlue_glueL hf hg w).symm)
      · exact (sumCommBordism_sumGlueDiffeo_glueR f.1 g.1 f.2 g.2 w).trans
          (congrArg _ (mapGlue_glueR hf hg w).symm))

/-- Exchanging the summands, from the swapped tensor product back. -/
def braidInv (m : ℕ) : (companions m).Natural
    ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp (CobBicat.tensor m))
    (CobBicat.tensor m) where
  app P := (ClosedManifold.sumComm P.1 P.2).symm
  core f := fun x => (sumCommBordism f.1 f.2).symm x
  isOver f := isOver_sumComm_inv f
  naturality₂ η := natural_of_related_symm (isOver_sumCommBordism _ _) (isOver_sumCommBordism _ _)
    (exists_related_sumComm η.1 η.2)
  naturality_id P := Companions.cell_comm_id _ (isTwoCell_swapMapId P.1 P.2)
    (isTwoCell_tensorMapId P.1 P.2) (funext fun x => by
      rcases x with x | x <;> rfl)
  naturality_comp f g := Companions.cell_comm_comp f g _ _ _ (isTwoCell_swapMapComp f g)
    (isTwoCell_tensorMapComp f g) (funext fun x => by
      obtain ⟨y, rfl⟩ : ∃ y, sumGlueDiffeo f.2 f.1 g.2 g.1 y = x :=
        (sumGlueDiffeo f.2 f.1 g.2 g.1).toDiffeomorph.surjective x
      have hf := isOver_sumComm_inv f
      have hg := isOver_sumComm_inv g
      refine Eq.trans ?_ (congrArg (mapGlue _ _)
        (CollarDiffeo.symm_apply_apply (sumGlueDiffeo f.2 f.1 g.2 g.1) y)).symm
      refine ((sumGlueDiffeo f.1 f.2 g.1 g.2).toDiffeomorph.symm_apply_eq).2 ?_
      refine (sumCommBordism_symm _ _ _).trans ?_
      rcases glue_cases (f.2.sum f.1) (g.2.sum g.1) y with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · refine (sumCommBordism_sumGlueDiffeo_glueL f.2 g.2 f.1 g.1 w).trans (congrArg _ ?_)
        exact ((mapGlue_glueL hf hg w).trans (congrArg _ (sumCommBordism_symm f.1 f.2 w))).symm
      · refine (sumCommBordism_sumGlueDiffeo_glueR f.2 g.2 f.1 g.1 w).trans (congrArg _ ?_)
        exact ((mapGlue_glueR hf hg w).trans (congrArg _ (sumCommBordism_symm g.1 g.2 w))).symm)

/-- **The braiding of the bordism bicategory**, as inverse natural families of squares. -/
def braidEquiv (m : ℕ) :
    (tensorCompanions m).toCompanions.NaturalEquiv (tensorCompanions m).tensor
      ((Bicategory.Prod.swap (CobBicat m) (CobBicat m)).toPseudofunctor.comp
        (tensorCompanions m).tensor) where
  hom := braidHom m
  inv := braidInv m
  hom_inv_app P := Diffeomorph.ext fun x => (ClosedManifold.sumComm P.1 P.2).symm_apply_apply x
  inv_hom_app P := Diffeomorph.ext fun x => (ClosedManifold.sumComm P.1 P.2).apply_symm_apply x
  hom_inv_core f := funext fun x => (sumCommBordism f.1 f.2).symm_apply_apply x
  inv_hom_core f := funext fun x => (sumCommBordism f.1 f.2).apply_symm_apply x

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
    (Diffeomorph.ext fun x => by rcases x with x | x <;> rfl)
    (funext fun x => by rcases x with x | x <;> rfl)

end CobBicat

end

end Unoriented
