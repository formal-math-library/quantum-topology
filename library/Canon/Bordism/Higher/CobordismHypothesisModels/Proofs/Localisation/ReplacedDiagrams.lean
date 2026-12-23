import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.CoherentFunctorOfStrict
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.ReplacementCategory

/-!
# Coherent functors from maps into the nerve of cobar constructions

A map from the nerve of a small category to the coherent nerve of the cobar constructions of the
values of `U` gives a coherent functor, and a strict diagram gives the coherent functor of the
cobar constructions of its values.

## Main definitions and results

* `CobordismGeneral.Models.cobarFunctor U`: the cobar construction of the values of `U`.
* `CobordismGeneral.Models.coherentOfMap U f`: the coherent functor of a map of nerves.
* `CobordismGeneral.Models.coherentOfMap_plainMap`.
-/

open CategoryTheory Opposite Simplicial

universe u

open CobordismGeneral.CoherentLimits

namespace CobordismGeneral.Models

open CobordismGeneral.Localisation (bigNerve plainMap)

variable {A : Type (u + 1)} [Category.{u} A] {I : Type} [SmallCategory I] (U : A ⥤ I ⥤ SSet.{u})

/-- The simplicial category of cobar constructions, forgetting to diagrams. -/
noncomputable def cobarFunctor : A ⥤ SpaceDiagram I where
  obj a := ((replace U).obj a).space
  map f := (replace U).map f
  map_id a := (replace U).map_id a
  map_comp f g := (replace U).map_comp f g

/-- The map of coherent nerves that forgets from cobar constructions to diagrams. -/
noncomputable def forgetNerve :
    SimplicialNerve (ReplacedObj U) ⟶ SimplicialNerve (SpaceDiagram I) where
  app _ := ↾fun S ↦ S.comp SSet.{u} (ReplacedObj.forget U)
  naturality _ _ _ := rfl

/-- Forgetting after the map from the nerve is the map of the functor to diagrams. -/
theorem toCoherentNerve_forgetNerve :
    toCoherentNerve U ≫ forgetNerve U =
      nerveMap (cobarFunctor U) ≫ CoherentNerve.ofNerve (SpaceDiagram I) := by
  refine SSet.hom_ext fun q ↦ ?_
  ext x
  rfl

variable {U} {P : Type} [SmallCategory P]

/-- The coherent functor of a map into the coherent nerve of cobar constructions. -/
noncomputable def coherentOfMap (f : bigNerve.{u} P ⟶ SimplicialNerve (ReplacedObj U)) :
    CoherentFunctor P I :=
  CoherentFunctor.ofNerve (f ≫ forgetNerve U)

/-- The values of the coherent functor of a map are cobar constructions of values of `U`. -/
theorem exists_coherentOfMap_obj (f : bigNerve.{u} P ⟶ SimplicialNerve (ReplacedObj U)) (x : P) :
    ∃ a, (coherentOfMap f).obj x = Canon.InjectiveReplacement.obj (U.obj a) :=
  ⟨((f.app (op ⦋0⦌) (ComposableArrows.mk₀ x ⋙ AsSmall.up) :
      EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) (ReplacedObj U)).obj
        ⟨⟨0⟩⟩).obj, rfl⟩

/-- The coherent functor of a strict diagram is that of the cobar constructions of its values. -/
theorem coherentOfMap_plainMap (G : P ⥤ A) :
    coherentOfMap (plainMap P G ≫ toCoherentNerve U) =
      CoherentFunctor.ofFunctor (G ⋙ cobarFunctor U ⋙ SpaceDiagram.toDiagram I) := by
  rw [coherentOfMap, Category.assoc, toCoherentNerve_forgetNerve]
  exact CoherentFunctor.ofNerve_strict (G ⋙ cobarFunctor U)

end CobordismGeneral.Models
