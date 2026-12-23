import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.CoherentFunctorOfNerve
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.RestrictFirst
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.StrictFamilies

/-!
# Simplices of complexes of maps read as coherent diagrams

A map `k : Y ⟶ N_hc` to the coherent nerve of diagrams reads the simplices of `Y` as coherent
diagrams over a point and those of `Fun(N J, Y)` as coherent `J`-diagrams.  The two readings agree
under evaluation, and on the chains of strict diagrams the reading is the strict one as soon as it
is so on single diagrams.

## Main definitions and results

* `CobordismGeneral.Models.pointReading`, `CobordismGeneral.Models.diagramReading`.
* `CobordismGeneral.Models.ev_pointReading`: compatibility with evaluation.
* `CobordismGeneral.Models.nerve_pointReading`, `CobordismGeneral.Models.diagramMap_diagramReading`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open CobordismGeneral.Localisation (bigNerve plainMap diagramMap diagramFamily chainFamily)

universe u

open CobordismGeneral.CoherentLimits

namespace CobordismGeneral.Models

variable {I : Type} [SmallCategory I] {Y : SSet.{u + 1}}
  (k : Y ⟶ SimplicialNerve (SpaceDiagram I)) (J : Type) [SmallCategory J]

/-- The simplices of `Y` as coherent diagrams over a point. -/
noncomputable def pointReading : Y ⟶ coherentDiagrams (Discrete PUnit.{1}) I :=
  toCoherentDiagrams (J := Discrete PUnit.{1}) (snd _ _ ≫ k)

/-- The simplices of `Fun(N J, Y)` as coherent `J`-diagrams. -/
noncomputable def diagramReading :
    (ihom (bigNerve.{u} J)).obj Y ⟶ coherentDiagrams J I :=
  toCoherentDiagrams ((ihom.ev (bigNerve.{u} J)).app Y ≫ k)

/-- The readings agree under evaluation: at a chain in `J` and a simplex of `Fun(N J, Y)` the
coherent diagram is restricted along the chain. -/
theorem ev_pointReading :
    (ihom.ev (bigNerve.{u} J)).app Y ≫ pointReading k =
      bigNerve.{u} J ◁ diagramReading k J ≫ evalChain J I := by
  refine SSet.hom_ext fun Δ => ?_
  ext ⟨c, σ⟩
  change CoherentFunctor.ofNerve (simplexPairing (Discrete PUnit.{1})
      (((ihom.ev (bigNerve.{u} J)).app Y).app Δ (c, σ)) ≫ snd _ _ ≫ k) =
    (CoherentFunctor.ofNerve (simplexPairing J σ ≫ (ihom.ev _).app Y ≫ k)).restrict (chainGraph c)
  rw [CoherentFunctor.restrict_ofNerve]
  refine congrArg CoherentFunctor.ofNerve (SSet.hom_ext fun e => ?_)
  ext s
  refine congrArg (k.app e) ?_
  exact (NatTrans.naturality_apply ((ihom.ev (bigNerve.{u} J)).app Y) (chainVertices s).op
    ((c, σ) : (bigNerve.{u} J).obj Δ × ((ihom (bigNerve.{u} J)).obj Y).obj Δ)).symm

variable {A : Type (u + 1)} [Category.{u} A] (ι : nerve A ⟶ Y)

/-- Evaluation of the simplex of a chain of diagrams. -/
theorem ev_diagramMap {q : SimplexCategoryᵒᵖ} (s : (bigNerve.{u} J).obj q)
    (d : (nerve (J ⥤ A)).obj q) :
    ((ihom.ev (bigNerve.{u} J)).app Y).app q (s, (diagramMap J ι).app q d) =
      ι.app q (Functor.prod' (𝟭 _) (s ⋙ AsSmall.down) ⋙ Functor.uncurry.obj d) := by
  have h : uncurry (SSet.yonedaEquiv.symm ((diagramMap J ι).app q d)) =
      chainFamily (q := q.unop) d ≫ ι := by
    change uncurry (SSet.yonedaEquiv.symm (((ihom (bigNerve.{u} J)).map ι).app q
      (SSet.yonedaEquiv (curry (chainFamily (q := q.unop) d))))) = _
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, ← curry_natural_right, uncurry_curry]
  have h' := congrArg (fun φ => φ.app q (s, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop))) h
  refine Eq.trans ?_ h'
  change _ = (uncurry (SSet.yonedaEquiv.symm ((diagramMap J ι).app q d))).app q
    (s, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop))
  rw [uncurry_eq]
  exact congrArg (fun t => ((ihom.ev (bigNerve.{u} J)).app Y).app q (s, t))
    (SSet.yonedaEquiv.apply_symm_apply ((diagramMap J ι).app q d)).symm

variable (V : A ⥤ I ⥤ SSet.{u})
  (hV : ∀ (P : Type) [SmallCategory P] (g : P ⥤ A),
    CoherentFunctor.ofNerve (plainMap P g ≫ ι ≫ k) = CoherentFunctor.ofFunctor (g ⋙ V))

include hV

/-- A chain of arrows is read as the strict coherent diagram. -/
theorem nerve_pointReading : ι ≫ pointReading k = strictDiagrams V := by
  refine SSet.hom_ext fun Δ => ?_
  ext c
  change CoherentFunctor.ofNerve (simplexPairing (Discrete PUnit.{1}) (ι.app Δ c) ≫ snd _ _ ≫ k) = _
  refine Eq.trans (congrArg CoherentFunctor.ofNerve (SSet.hom_ext fun e => ?_))
    (hV _ (CategoryTheory.Prod.snd (Discrete PUnit.{1}) (Fin (Δ.unop.len + 1)) ⋙ c))
  ext s
  exact congrArg (k.app e) (NatTrans.naturality_apply ι (chainVertices s).op c).symm

/-- A chain of diagrams is read as the strict coherent diagram. -/
theorem diagramMap_diagramReading : diagramMap J ι ≫ diagramReading k J = strictFamilies V J := by
  refine SSet.hom_ext fun Δ => ?_
  ext c
  change CoherentFunctor.ofNerve (simplexPairing J ((diagramMap J ι).app Δ c) ≫
    (ihom.ev (bigNerve.{u} J)).app Y ≫ k) = _
  refine Eq.trans (congrArg CoherentFunctor.ofNerve (SSet.hom_ext fun e => ?_))
    (hV _ (chainDiagram J c))
  ext s
  refine congrArg (k.app e) ?_
  change ((ihom.ev (bigNerve.{u} J)).app Y).app e (_, ((ihom (bigNerve.{u} J)).obj Y).map
    (chainVertices s).op ((diagramMap J ι).app Δ c)) = _
  rw [← NatTrans.naturality_apply (diagramMap J ι) (chainVertices s).op c]
  refine (ev_diagramMap J ι (q := e) _ _).trans ?_
  rfl

end CobordismGeneral.Models
