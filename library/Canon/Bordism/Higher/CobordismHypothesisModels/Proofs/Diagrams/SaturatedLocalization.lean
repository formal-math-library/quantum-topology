import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.Landing
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.Localization

/-!
# Diagrams in a localisation of a Kan saturated category

For a fully faithful Kan saturated `U : A ⥤ (I ⥤ SSet)` the diagrams of `A`, localised at the
levelwise weak equivalences, present the diagrams in every localisation of the nerve of `A`: the
coherent nerve of the cobar constructions has strictifications of its simplices and of the
simplices of its complexes of diagrams.

## Main results

* `CobordismGeneral.Models.isLocalizationAt_diagramMap_of_isKanSaturated`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat
open CobordismGeneral.Localisation (bigNerve diagramMap firstValue)
open CobordismGeneral.FirstVertex (FixesFirst firstVertex)

universe u

open CobordismGeneral.CoherentLimits

namespace CobordismGeneral.Models

variable {A : Type (u + 1)} [Category.{u} A] {I : Type} [SmallCategory I] (U : A ⥤ I ⥤ SSet.{u})

/-- From the values of `U` to their cobar constructions. -/
noncomputable def cobarUnit : U ⟶ cobarFunctor U ⋙ SpaceDiagram.toDiagram I where
  app a := Canon.InjectiveReplacement.unit (U.obj a)
  naturality _ _ f := (Canon.InjectiveReplacement.unit_map (U.map f)).symm

/-- The forgetful map reads strict diagrams as strict coherent diagrams. -/
theorem ofNerve_plainMap_forgetNerve (P : Type) [SmallCategory P] (g : P ⥤ A) :
    CoherentFunctor.ofNerve
        (Localisation.plainMap P g ≫ toCoherentNerve U ≫ forgetNerve U) =
      CoherentFunctor.ofFunctor (g ⋙ cobarFunctor U ⋙ SpaceDiagram.toDiagram I) :=
  (congrArg CoherentFunctor.ofNerve (Category.assoc _ _ _).symm).trans (coherentOfMap_plainMap g)

/-- A functor on simplices after the map of a composite is the functor after both maps. -/
theorem elementsComp_eq {B : Type*} [Category B] {X Y Z : SSet.{u + 1}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (e : f ≫ g = h) (G : Z.Elements ⥤ B) :
    CategoryOfElements.map h ⋙ G = CategoryOfElements.map f ⋙ CategoryOfElements.map g ⋙ G := by
  subst e
  rfl

/-- An equality of functors to diagrams is a levelwise weak equivalence. -/
theorem isWeakEquivalence_eqToHom_app {E : Type (u + 1)} [Category.{0} E] {F G : E ⥤ I ⥤ SSet.{u}}
    (h : F = G) (x : E) (d : I) : IsWeakEquivalence (((eqToHom h).app x).app d) := by
  subst h
  exact isWeakEquivalence_of_isIso (𝟙 _)

/-- An equality of functors to diagrams of diagrams is a levelwise weak equivalence. -/
theorem isWeakEquivalence_eqToHom_app_app {E : Type (u + 1)} [Category.{0} E] {J : Type}
    [SmallCategory J] {F G : E ⥤ J ⥤ I ⥤ SSet.{u}} (h : F = G) (x : E) (j : J) (d : I) :
    IsWeakEquivalence ((((eqToHom h).app x).app j).app d) := by
  subst h
  exact isWeakEquivalence_of_isIso (𝟙 _)

/-- From the first object of a chain to the strict diagram of its simplex. -/
noncomputable def chainToPoint :
    FirstVertex.firstObject A ⋙ U ⟶
      CategoryOfElements.map (toCoherentNerve U) ⋙ pointSpace U :=
  Functor.whiskerLeft _ (cobarUnit U) ≫
    firstToRigidify (cobarFunctor U ⋙ SpaceDiagram.toDiagram I) ≫
    eqToHom (elementsComp_eq (nerve_pointReading (forgetNerve U) (toCoherentNerve U) _
      (ofNerve_plainMap_forgetNerve U)) rigidifyPoint)

/-- The comparison on chains consists of levelwise weak equivalences. -/
theorem isWeakEquivalence_chainToPoint (x : (nerve A).Elements) (d : I) :
    IsWeakEquivalence (((chainToPoint U).app x).app d) := by
  exact (isWeakEquivalence_unit _ d).comp
    ((isWeakEquivalence_firstToRigidify _ x d).comp (isWeakEquivalence_eqToHom_app _ x d))

variable {U} in
/-- Composites of levelwise weak equivalences are levelwise weak equivalences. -/
theorem diagramEquivalences_comp {a b c : A} {f : a ⟶ b} {g : b ⟶ c}
    (hf : diagramEquivalences U f) (hg : diagramEquivalences U g) :
    diagramEquivalences U (f ≫ g) := fun d => by
  rw [U.map_comp, NatTrans.comp_app]
  exact (hf d).comp (hg d)

variable {U} in
/-- Isomorphisms are levelwise weak equivalences. -/
theorem diagramEquivalences_of_iso {a b : A} (e : a ≅ b) : diagramEquivalences U e.hom :=
  fun d => isWeakEquivalence_of_isIso (((U.mapIso e).app d).hom)

variable (J : Type) [SmallCategory J]

/-- From the first diagram of a chain to the strict diagram of its simplex. -/
noncomputable def chainToDiagram :
    FirstVertex.firstObject (J ⥤ A) ⋙ (Functor.whiskeringRight J A _).obj U ⟶
      CategoryOfElements.map (diagramMap J (toCoherentNerve U)) ⋙ diagramSpace U J :=
  Functor.whiskerLeft _ ((Functor.whiskeringRight J A _).map (cobarUnit U)) ≫
    firstToRigidifyFamily (cobarFunctor U ⋙ SpaceDiagram.toDiagram I) J ≫
    eqToHom (elementsComp_eq (diagramMap_diagramReading (forgetNerve U) J (toCoherentNerve U) _
      (ofNerve_plainMap_forgetNerve U)) (rigidify J I))

/-- The comparison on chains of diagrams consists of levelwise weak equivalences. -/
theorem isWeakEquivalence_chainToDiagram (x : (nerve (J ⥤ A)).Elements) (j : J) (d : I) :
    IsWeakEquivalence ((((chainToDiagram U J).app x).app j).app d) := by
  exact (isWeakEquivalence_unit _ d).comp
    ((isWeakEquivalence_firstToRigidifyFamily _ J x j d).comp
      (isWeakEquivalence_eqToHom_app_app _ x j d))

/-- Evaluation at the first vertex reads the uncurried strictification. -/
noncomputable def firstValueIso {X : SSet.{u + 1}}
    (R : ((ihom (bigNerve.{u} J)).obj X).Elements ⥤ J ⥤ A) :
    firstValue R ≅ firstPair J _ ⋙ Functor.uncurry.obj R :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    refine (Category.comp_id _).trans ((?_ : _ = _).trans (Category.id_comp _).symm)
    rfl

/-- The index of a chain and a simplex is natural in the simplex. -/
theorem firstPair_uncurry {B : Type*} [Category B] {Y Z : SSet.{u + 1}} (f : Y ⟶ Z)
    (R : Z.Elements ⥤ J ⥤ B) :
    firstPair J Y ⋙ Functor.uncurry.obj (CategoryOfElements.map f ⋙ R) =
      CategoryOfElements.map (bigNerve.{u} J ◁ f) ⋙ firstPair J Z ⋙ Functor.uncurry.obj R :=
  rfl

/-- From the value at the first object of a chain to the strict diagram of the evaluation. -/
noncomputable def evaluationComparison :
    firstPair J _ ⋙ Functor.uncurry.obj (diagramSpace U J) ⟶
      CategoryOfElements.map ((ihom.ev (bigNerve.{u} J)).app
        (SimplicialNerve (ReplacedObj U))) ⋙ pointSpace U :=
  eqToHom (firstPair_uncurry J (diagramReading (forgetNerve U) J) (rigidify J I)) ≫
    Functor.whiskerLeft (CategoryOfElements.map (bigNerve.{u} J ◁ diagramReading (forgetNerve U) J))
      (restrictFirst (J := J) (I := I)) ≫
    eqToHom ((congrArg (fun f => CategoryOfElements.map f ⋙ rigidifyPoint)
      (ev_pointReading (forgetNerve U) J).symm).trans (elementsComp_eq rfl rigidifyPoint))

/-- The comparison with evaluation consists of levelwise weak equivalences. -/
theorem isWeakEquivalence_evaluationComparison
    (x : (bigNerve.{u} J ⊗ (ihom (bigNerve.{u} J)).obj (SimplicialNerve (ReplacedObj U))).Elements)
    (d : I) : IsWeakEquivalence (((evaluationComparison U J).app x).app d) :=
  (isWeakEquivalence_eqToHom_app _ x d).comp
    ((isWeakEquivalence_restrictFirst _ d).comp (isWeakEquivalence_eqToHom_app _ x d))

variable {U} [U.Full] [U.Faithful]

/-- **Diagrams in a localisation of a Kan saturated category.** Granted that first vertex maps
are localisations, the diagrams in `A` present the diagrams in every localisation of the nerve of
`A` at the levelwise weak equivalences. -/
theorem isLocalizationAt_diagramMap_of_isKanSaturated (hU : IsKanSaturated U)
    (hfv : ∀ Y : SSet.{u + 1}, SSet.IsLocalizationAt (FixesFirst Y) (firstVertex Y))
    {L : SSet.{u + 1}} [SSet.Quasicategory L] {loc : nerve A ⟶ L}
    (hloc : SSet.IsLocalizationAt
      (fun e => diagramEquivalences U (e : ComposableArrows A 1).hom) loc) :
    SSet.IsLocalizationAt
      (fun e => (diagramEquivalences U).functorCategory J
        (e : ComposableArrows (J ⥤ A) 1).hom)
      (diagramMap J loc) := by
  have := quasicategory_coherentNerve hU
  refine Localisation.isLocalizationAt_diagramMap (pointValue hU) (diagramValue J hU) hfv
    (isInvertibleEdge_toCoherentNerve hU) hloc (diagramEquivalences_pointValue_map hU)
    (intoLand hU (isCovered_pointSpace U) (FirstVertex.firstObject A)
      (CategoryOfElements.map (toCoherentNerve U)) (chainToPoint U))
    (fun x => diagramEquivalences_intoLand hU _ _ _ _ (isWeakEquivalence_chainToPoint U) x)
    (functorCategory_diagramValue_map J hU)
    (intoLandDiagrams hU (isCovered_diagramSpace U J) (FirstVertex.firstObject (J ⥤ A))
      (CategoryOfElements.map (diagramMap J (toCoherentNerve U))) (chainToDiagram U J))
    (fun x => functorCategory_intoLandDiagrams hU _ _ _ _ (isWeakEquivalence_chainToDiagram U J) x)
    ((firstValueIso J (diagramValue J hU)).hom ≫
      Functor.whiskerLeft (firstPair J _)
        (uncurryLandDiagramsIso hU (diagramSpace U J) (isCovered_diagramSpace U J)).hom ≫
      landTrans hU (fun p => isCovered_diagramSpace U J p.1 p.2) (isCovered_pointSpace U)
        (firstPair J _) _ (evaluationComparison U J))
    fun x => diagramEquivalences_comp (diagramEquivalences_of_iso
        ((firstValueIso J (diagramValue J hU)).app x))
      (diagramEquivalences_comp (diagramEquivalences_of_iso
          ((uncurryLandDiagramsIso hU (diagramSpace U J) (isCovered_diagramSpace U J)).app
            ((firstPair J _).obj x)))
        (diagramEquivalences_landTrans hU _ _ _ _ _ (isWeakEquivalence_evaluationComparison U J) x))

end CobordismGeneral.Models
