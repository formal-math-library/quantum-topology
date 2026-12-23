import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.KanLift
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.SimplexReading
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.ReplacedDiagrams
import Canon.Lemmas.CobordismGeneral.Models.FirstVertex.Elements

/-!
# Strict diagrams of the simplices of the nerve of cobar constructions

Let `U : A ⥤ (I ⥤ SSet)` be fully faithful and Kan saturated, and `X` the coherent nerve of the
cobar constructions of its values.  The strict diagrams of the coherent diagrams read off the
simplices of `X` and of `Fun(N J, X)` are covered by values of `U`, so they lift to functors into
`A` and into `J ⥤ A`, which send maps of simplices that keep the first vertex to levelwise weak
equivalences.

## Main definitions and results

* `CobordismGeneral.Models.pointValue`, `CobordismGeneral.Models.diagramValue`.
* `CobordismGeneral.Models.diagramEquivalences_pointValue_map`,
  `CobordismGeneral.Models.functorCategory_diagramValue_map`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HigherCat
open CobordismGeneral.Localisation (bigNerve)
open CobordismGeneral.FirstVertex (FixesFirst)

universe u

open CobordismGeneral.CoherentLimits

namespace CobordismGeneral.Models

variable {A : Type (u + 1)} [Category.{u} A] {I : Type} [SmallCategory I] (U : A ⥤ I ⥤ SSet.{u})
  (J : Type) [SmallCategory J]

/-- The strict diagram of a coherent functor with covered values is covered. -/
theorem isCovered_rigidifyObj {J' : Type} [SmallCategory J'] {m : ℕ}
    (σ : CoherentFunctor (J' × Fin (m + 1)) I) (hσ : ∀ x, IsCovered U (σ.obj x)) (j : J') :
    IsCovered U ((rigidifyObj σ).obj j) := by
  refine (hσ (j, 0)).of_map ((σ.restrict (underProj J' j m)).extend (underInitial J' j m))
    fun d => ?_
  refine ((σ.restrict (underProj J' j m)).isWeakEquivalence_evalInitial
    (underInitial J' j m) d).of_comp_right ?_
  exact (congrArg IsWeakEquivalence (congrArg (fun τ => NatTrans.app τ d)
    ((σ.restrict (underProj J' j m)).extend_evalInitial (underInitial J' j m)))).mpr
      (isWeakEquivalence_of_isIso (𝟙 _))

/-- The strict diagrams of the simplices of the nerve of cobar constructions. -/
noncomputable def pointSpace : (SimplicialNerve (ReplacedObj U)).Elements ⥤ I ⥤ SSet.{u} :=
  CategoryOfElements.map (pointReading (forgetNerve U)) ⋙ rigidifyPoint

/-- The strict diagrams of the simplices of the complex of maps from the nerve of `J`. -/
noncomputable def diagramSpace :
    ((ihom (bigNerve.{u} J)).obj (SimplicialNerve (ReplacedObj U))).Elements ⥤
      J ⥤ I ⥤ SSet.{u} :=
  CategoryOfElements.map (diagramReading (forgetNerve U) J) ⋙ rigidify J I

/-- The values of the strict diagrams of simplices are covered. -/
theorem isCovered_pointSpace (x : (SimplicialNerve (ReplacedObj U)).Elements) :
    IsCovered U ((pointSpace U).obj x) :=
  isCovered_rigidifyObj U _ (fun y => by
    obtain ⟨a, ha⟩ := exists_coherentOfMap_obj
      (simplexPairing (Discrete PUnit.{1}) x.2 ≫ snd _ _) y
    refine Eq.subst (motive := IsCovered U) ?_ (isCovered_replacement (U := U) a)
    exact ha.symm) _

/-- The values of the strict diagrams of simplices of the complex of maps are covered. -/
theorem isCovered_diagramSpace
    (x : ((ihom (bigNerve.{u} J)).obj (SimplicialNerve (ReplacedObj U))).Elements) (j : J) :
    IsCovered U (((diagramSpace U J).obj x).obj j) :=
  isCovered_rigidifyObj U _ (fun y => by
    obtain ⟨a, ha⟩ := exists_coherentOfMap_obj
      (simplexPairing J x.2 ≫ (ihom.ev _).app (SimplicialNerve (ReplacedObj U))) y
    refine Eq.subst (motive := IsCovered U) ?_ (isCovered_replacement (U := U) a)
    exact ha.symm) j

variable {U} [U.Full] [U.Faithful] (hU : IsKanSaturated U)

/-- The object of `A` of a simplex. -/
noncomputable def pointValue : (SimplicialNerve (ReplacedObj U)).Elements ⥤ A :=
  land hU (pointSpace U) (isCovered_pointSpace U)

/-- The diagram in `A` of a simplex of the complex of maps. -/
noncomputable def diagramValue :
    ((ihom (bigNerve.{u} J)).obj (SimplicialNerve (ReplacedObj U))).Elements ⥤ J ⥤ A :=
  landDiagrams hU (diagramSpace U J) (isCovered_diagramSpace U J)

/-- Maps of simplices that keep the first vertex go to levelwise weak equivalences. -/
theorem diagramEquivalences_pointValue_map
    (e : (nerve (SimplicialNerve (ReplacedObj U)).Elements) _⦋1⦌) (he : FixesFirst _ e) :
    diagramEquivalences U ((pointValue hU).map (ComposableArrows.hom e)) :=
  diagramEquivalences_land_map hU _ _ _ fun d =>
    isWeakEquivalence_rigidify_map
      ((CategoryOfElements.map (pointReading (forgetNerve U))).map (ComposableArrows.hom e)) he
      ⟨PUnit.unit⟩ d

/-- Maps of simplices of the complex of maps that keep the first vertex go to levelwise weak
equivalences. -/
theorem functorCategory_diagramValue_map
    (e : (nerve ((ihom (bigNerve.{u} J)).obj (SimplicialNerve (ReplacedObj U))).Elements) _⦋1⦌)
    (he : FixesFirst _ e) :
    (diagramEquivalences U).functorCategory J
      ((diagramValue J hU).map (ComposableArrows.hom e)) :=
  functorCategory_landDiagrams_map hU _ _ _ fun j d =>
    isWeakEquivalence_rigidify_map
      ((CategoryOfElements.map (diagramReading (forgetNerve U) J)).map (ComposableArrows.hom e)) he
      j d

end CobordismGeneral.Models
