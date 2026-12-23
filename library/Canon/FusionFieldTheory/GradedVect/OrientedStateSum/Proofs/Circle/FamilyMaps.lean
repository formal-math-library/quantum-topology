/-
Families of coherent transformations as maps into the cobar construction out of a product.
-/
import Canon.FusionFieldTheory.Proofs.FixedPoints.FamilyCurry
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.RowedFibres
import Canon.FusionFieldTheory.Proofs.Powers.FamilyTheory

/-!
# Families of theories as maps of diagrams

The families over a simplicial set `K` of coherent transformations from `F` to `G` form the
simplicial set of maps from `F ⋙ tensorRight K` into the cobar construction of `G`.  A family, as
a point, goes to the natural map of its theory, and the identification is natural in both
diagrams and in `K`.

## Main definitions

* `FusionFieldTheory.familyMaps`: the identification.

## Main results

* `FusionFieldTheory.familyMaps_curry`: a family goes to the map of its theory.
* `FusionFieldTheory.familyMaps_postcomp`, `familyMaps_precomp`, `familyMaps_pre`: naturality.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherCat
open Canon (mapSpace)
open Canon.mapSpace (tensorEquiv homEquiv homEquiv_tensorEquiv)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {F F' G G' : J ⥤ SSet.{0}} {K K' : SSet.{0}}

/-- **Families of coherent transformations as maps out of the product.** -/
def familyMaps (K : SSet.{0}) (F G : J ⥤ SSet.{0}) :
    (ihom K).obj (coherentNat F G) ≅
      mapSpace (F ⋙ tensorRight K) (Canon.InjectiveReplacement.obj G) :=
  haveI := isIso_familyCurry F (Canon.InjectiveReplacement.obj G) K
  (ihom K).mapIso (Bridge.coherentNatIso F G) ≪≫
    (asIso (familyCurry F (Canon.InjectiveReplacement.obj G) K)).symm

/-- Read back as families, the maps are the families. -/
theorem familyMaps_familyCurry (K : SSet.{0}) (F G : J ⥤ SSet.{0}) :
    (familyMaps K F G).hom ≫ familyCurry F (Canon.InjectiveReplacement.obj G) K =
      (ihom K).map (Bridge.coherentNatIso F G).hom := by
  simp [familyMaps]

/-- **A family goes to the natural map of its theory.** -/
theorem familyMaps_curry (φ : K ⟶ coherentNat F G) :
    curry (fst K Δ[0] ≫ φ) ≫ (familyMaps K F G).hom =
      SSet.const (Canon.mapSpace.ofHom (strictHom (familyTheory φ))) := by
  have := isIso_familyCurry F (Canon.InjectiveReplacement.obj G) K
  rw [← cancel_mono (familyCurry F (Canon.InjectiveReplacement.obj G) K), Category.assoc,
    familyMaps_familyCurry, ← curry_natural_right, Category.assoc, ← CircleValue.homEquiv_symm_proj]
  refine uncurry_injective ?_
  rw [uncurry_curry, uncurry_natural_left, familyCurry, uncurry_curry,
    ← CobordismLow.MappingTensor.tensorEquiv_naturality, Category.comp_id]
  refine homEquiv.injective (NatTrans.ext (funext fun j ↦ ?_))
  rw [homEquiv_tensorEquiv, Equiv.apply_symm_apply, strictHom_familyTheory,
    Canon.mapSpace.homEquiv_comp]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ rfl

/-- The identification is natural in the target. -/
theorem familyMaps_postcomp (β : G ⟶ G') :
    (ihom K).map (coherentNat.postcomp F β) ≫ (familyMaps K F G').hom =
      (familyMaps K F G).hom ≫
        Canon.mapSpace.postcomp _ (Canon.InjectiveReplacement.map β) := by
  have := isIso_familyCurry F (Canon.InjectiveReplacement.obj G') K
  rw [← cancel_mono (familyCurry F (Canon.InjectiveReplacement.obj G') K), Category.assoc,
    familyMaps_familyCurry, Category.assoc, ← familyCurry_postcomp, ← Category.assoc,
    familyMaps_familyCurry, ← Functor.map_comp, ← Functor.map_comp,
    Bridge.postcomp_coherentNatIso]

/-- The identification is natural in the source. -/
theorem familyMaps_precomp (α : F' ⟶ F) :
    (ihom K).map (coherentNat.precomp α G) ≫ (familyMaps K F' G).hom =
      (familyMaps K F G).hom ≫ Canon.mapSpace.precomp (Functor.whiskerRight α (tensorRight K))
        (Canon.InjectiveReplacement.obj G) := by
  have := isIso_familyCurry F' (Canon.InjectiveReplacement.obj G) K
  have e : familyCurry F (Canon.InjectiveReplacement.obj G) K ≫
        (ihom K).map (Canon.mapSpace.precomp α (Canon.InjectiveReplacement.obj G)) =
      Canon.mapSpace.precomp (Functor.whiskerRight α (tensorRight K)) _ ≫
        familyCurry F' (Canon.InjectiveReplacement.obj G) K := by
    refine uncurry_injective ?_
    rw [uncurry_natural_right, familyCurry, uncurry_curry, uncurry_natural_left, familyCurry,
      uncurry_curry, ← CobordismLow.MappingTensor.tensorEquiv_naturality, Category.comp_id,
      ← Canon.mapSpace.tensorEquiv_precomp, Category.id_comp]
  rw [← cancel_mono (familyCurry F' (Canon.InjectiveReplacement.obj G) K), Category.assoc,
    familyMaps_familyCurry, Category.assoc, ← e, ← Category.assoc,
    familyMaps_familyCurry, ← Functor.map_comp, ← Functor.map_comp,
    Bridge.precomp_coherentNatIso]

/-- The identification is natural in the parameters. -/
theorem familyMaps_pre (k : K' ⟶ K) :
    (MonoidalClosed.pre k).app (coherentNat F G) ≫ (familyMaps K' F G).hom =
      (familyMaps K F G).hom ≫ Canon.mapSpace.precomp
        (Functor.whiskerLeft F ((tensoringRight SSet.{0}).map k))
        (Canon.InjectiveReplacement.obj G) := by
  have := isIso_familyCurry F (Canon.InjectiveReplacement.obj G) K'
  have e : familyCurry F (Canon.InjectiveReplacement.obj G) K ≫
        (MonoidalClosed.pre k).app (mapSpace F (Canon.InjectiveReplacement.obj G)) =
      Canon.mapSpace.precomp (Functor.whiskerLeft F ((tensoringRight SSet.{0}).map k)) _ ≫
        familyCurry F (Canon.InjectiveReplacement.obj G) K' := by
    refine uncurry_injective ?_
    rw [familyCurry, curry_pre_app, uncurry_curry, uncurry_natural_left, familyCurry,
      uncurry_curry, ← CobordismLow.MappingTensor.tensorEquiv_naturality, Category.comp_id]
    have h := Canon.mapSpace.tensorEquiv_comp (X := F)
      (Z := Canon.InjectiveReplacement.obj G) k
      (𝟙 (mapSpace (F ⋙ tensorRight K) (Canon.InjectiveReplacement.obj G)))
      (𝟙 _)
    simp only [Category.id_comp, tensorHom_id] at h
    exact h.symm
  rw [← cancel_mono (familyCurry F (Canon.InjectiveReplacement.obj G) K'), Category.assoc,
    familyMaps_familyCurry, Category.assoc, ← e, ← Category.assoc,
    familyMaps_familyCurry]
  exact ((MonoidalClosed.pre k).naturality _).symm

end FusionFieldTheory
