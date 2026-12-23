import Canon.AlgebraicTopology.SimplicialObject.Augmentation
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Finset.Max

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SimplexCategory

noncomputable def sdLastVertex : SimplexCategory.sd.{u} ⟶ SSet.stdSimplex.{u} where
  app n :=
    { app m := ↾fun s ↦ SSet.stdSimplex.objMk
        ⟨fun l ↦ (Finset.max' (α := ULift.{u} (Fin (n.len + 1))) (s.obj l).finset
          (s.obj l).nonempty).down, fun a b hab ↦ Finset.max'_subset
            (α := ULift.{u} (Fin (n.len + 1))) _ (leOfHom (s.map (homOfLE hab)))⟩
      naturality _ _ _ := rfl }
  naturality n n' f := by
    ext m s
    apply SSet.stdSimplex.objEquiv.injective
    ext l : 3
    have key (t : Finset (ULift.{u} (Fin (n.len + 1)))) (ht : t.Nonempty)
        (inst : DecidableEq (ULift.{u} (Fin (n'.len + 1)))) :
        (@Finset.image _ _ inst (fun x ↦ ULift.up.{u} (f.toOrderHom x.down)) t).max'
          (Finset.image_nonempty.2 ht) = ULift.up (f.toOrderHom (t.max' ht).down) := by
      apply le_antisymm
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (Finset.max'_mem
          (@Finset.image _ _ inst (fun x ↦ ULift.up.{u} (f.toOrderHom x.down)) t)
          (Finset.image_nonempty.2 ht))
        rw [← hxe]
        exact f.toOrderHom.monotone (Finset.le_max' _ _ hx)
      · exact Finset.le_max' _ (ULift.up (f.toOrderHom (t.max' ht).down))
          (Finset.mem_image_of_mem (fun x ↦ ULift.up.{u} (f.toOrderHom x.down))
            (Finset.max'_mem t ht))
    change (Finset.max' (α := ULift.{u} (Fin (n'.len + 1)))
      (PartialOrder.NonemptyFiniteChains.map (s.obj l) (toPartOrd.map f).hom).finset
      (PartialOrder.NonemptyFiniteChains.map (s.obj l) (toPartOrd.map f).hom).nonempty).down =
      f.toOrderHom (Finset.max' (α := ULift.{u} (Fin (n.len + 1))) (s.obj l).finset
        (s.obj l).nonempty).down
    exact congrArg ULift.down (key _ (s.obj l).nonempty _)

def invertedStdSimplex : SimplexCategory ⥤ SSet.{u} :=
  toPartOrd.{u} ⋙ forget PartOrd ⋙ Codiscrete.functorToCat ⋙ nerveFunctor

end SimplexCategory

namespace SSet

noncomputable def sdLastVertex : sd.{u} ⟶ 𝟭 SSet.{u} :=
  sd.descOfIsLeftKanExtension stdSimplex.sdIso.inv (𝟭 _)
    (SimplexCategory.sdLastVertex ≫ (Functor.rightUnitor _).inv)

noncomputable def toEx : 𝟭 SSet.{u} ⟶ ex :=
  sdExAdjunction.unit ≫ Functor.whiskerRight sdLastVertex ex ≫ (Functor.leftUnitor ex).hom

noncomputable def simplexInversion : SSet.{u} ⥤ SSet.{u} :=
  haveI : stdSimplex.{u}.HasLeftKanExtension SimplexCategory.invertedStdSimplex :=
    haveI : (stdSimplex.{u}.pointwiseLeftKanExtension SimplexCategory.invertedStdSimplex
        ).IsLeftKanExtension
        (stdSimplex.{u}.pointwiseLeftKanExtensionUnit SimplexCategory.invertedStdSimplex) :=
      ⟨⟨Functor.pointwiseLeftKanExtensionIsUniversal _ _⟩⟩
    Functor.HasLeftKanExtension.mk _
      (stdSimplex.{u}.pointwiseLeftKanExtensionUnit SimplexCategory.invertedStdSimplex)
  stdSimplex.leftKanExtension SimplexCategory.invertedStdSimplex

noncomputable def simplexInversionRightAdjoint : SSet.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} SimplexCategory.invertedStdSimplex

noncomputable def simplexInversionAdjunction :
    simplexInversion.{u} ⊣ simplexInversionRightAdjoint :=
  haveI : stdSimplex.{u}.HasLeftKanExtension SimplexCategory.invertedStdSimplex :=
    haveI : (stdSimplex.{u}.pointwiseLeftKanExtension SimplexCategory.invertedStdSimplex
        ).IsLeftKanExtension
        (stdSimplex.{u}.pointwiseLeftKanExtensionUnit SimplexCategory.invertedStdSimplex) :=
      ⟨⟨Functor.pointwiseLeftKanExtensionIsUniversal _ _⟩⟩
    Functor.HasLeftKanExtension.mk _
      (stdSimplex.{u}.pointwiseLeftKanExtensionUnit SimplexCategory.invertedStdSimplex)
  @Presheaf.uliftYonedaAdjunction.{0} _ _ _ _ _ _
    (stdSimplex.{u}.leftKanExtension SimplexCategory.invertedStdSimplex)
    (stdSimplex.{u}.leftKanExtensionUnit SimplexCategory.invertedStdSimplex)
    (⟨⟨Limits.initialIsInitial⟩⟩ : Functor.IsLeftKanExtension (H := SSet.{u})
      (D := SimplexCategoryᵒᵖ ⥤ Type u) (L := stdSimplex.{u})
      (Functor.leftKanExtension (H := SSet.{u}) (D := SimplexCategoryᵒᵖ ⥤ Type u)
        stdSimplex.{u} SimplexCategory.invertedStdSimplex)
      (Functor.leftKanExtensionUnit (H := SSet.{u}) (D := SimplexCategoryᵒᵖ ⥤ Type u)
        stdSimplex.{u} SimplexCategory.invertedStdSimplex))

namespace Augmented

open MonoidalCategory.ExternalProduct

noncomputable def presheafJoin :
    (AugmentedSimplexCategoryᵒᵖ ⥤ Type u) × (AugmentedSimplexCategoryᵒᵖ ⥤ Type u) ⥤
      (AugmentedSimplexCategoryᵒᵖ ⥤ Type u) :=
  externalProductBifunctor _ _ _ ⋙ (tensor AugmentedSimplexCategoryᵒᵖ).lan

noncomputable def join : SSet.Augmented.{u} × SSet.Augmented.{u} ⥤ SSet.Augmented.{u} :=
  (AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.prod
    AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse) ⋙ presheafJoin ⋙
    AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor

end Augmented

noncomputable def join : SSet.{u} × SSet.{u} ⥤ SSet.{u} :=
  ((SimplicialObject.trivAugmentation (Type u)).prod
    (SimplicialObject.trivAugmentation (Type u))) ⋙ Augmented.join ⋙
    SimplicialObject.Augmented.drop

end SSet
