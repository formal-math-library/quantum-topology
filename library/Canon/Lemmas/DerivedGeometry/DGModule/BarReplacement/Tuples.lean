import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Along

/-!
# Semifree tuples replacing tuples of modules

Over a field of characteristic zero the semifree resolution of algebras followed by the semifree
replacement of modules is a functor from all tuples to the semifree ones, so to the family of
modules, with a natural quasi-isomorphism to the tuple.

## Main definitions and results

* `DerivedGeometry.semifreeResolutionFunctor k`, `resolutionProjNat k`;
* `DerivedGeometry.ModuleTuple.toSemifreeTuples k`: the functor;
* `DerivedGeometry.ModuleTuple.toSemifreeTuplesMap k`: the natural map, with
  `isQuasiIso_toSemifreeTuplesMap`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable (k : Type u)

section Resolution

variable [CommRing k] [Algebra ℚ k]

/-- The semifree resolution of algebras, as a functor. -/
noncomputable def semifreeResolutionFunctor :
    CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k where
  obj := semifreeResolution
  map := resolutionMap
  map_id := resolutionMap_id
  map_comp := resolutionMap_comp

/-- The maps from the resolutions, as a natural transformation. -/
noncomputable def resolutionProjNat :
    semifreeResolutionFunctor k ⟶ 𝟭 (CommDGAlgCat.{u} k) where
  app := resolutionProj
  naturality _ _ f := resolutionMap_proj f

end Resolution

namespace ModuleTuple

variable [Field k] [Algebra ℚ k]

/-- The functorial replacement of tuples of modules by semifree tuples. -/
noncomputable def toSemifreeTuples : ModuleTuple.{u} k ⥤ SemifreeTuples k where
  obj X :=
    { alg := ⟨semifreeResolution X.alg, isSemifree_semifreeResolution X.alg⟩
      index := X.index
      obj := replacementModule (restrictObj (resolutionProjNat k) X) }
  map f := InducedCategory.homMk ((replacementAlong (resolutionProjNat k)).map f)
  map_id X := InducedCategory.hom_ext ((replacementAlong (resolutionProjNat k)).map_id X)
  map_comp f g := InducedCategory.hom_ext ((replacementAlong (resolutionProjNat k)).map_comp f g)

/-- The natural map from the semifree tuples to the tuples. -/
noncomputable def toSemifreeTuplesMap :
    toSemifreeTuples k ⋙ inducedFunctor SemifreeTuple.toModuleTuple ⟶
      𝟭 (ModuleTuple.{u} k) where
  app X := (replacementAlongMap (resolutionProjNat k)).app X
  naturality _ _ f := (replacementAlongMap (resolutionProjNat k)).naturality f

/-- The natural map is a quasi-isomorphism at every tuple. -/
theorem isQuasiIso_toSemifreeTuplesMap (X : ModuleTuple.{u} k) :
    IsQuasiIso ((toSemifreeTuplesMap k).app X) :=
  isQuasiIso_replacementAlongMap (resolutionProjNat k) X

end ModuleTuple

end DerivedGeometry
