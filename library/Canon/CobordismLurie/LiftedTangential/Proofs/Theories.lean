import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Theories
import Canon.CobordismLurie.Completion.Proofs.Precomp
import Canon.CobordismLurie.FibrewiseBounded.Proofs
import Canon.CobordismLurie.Framed.Proofs.Levelwise
import Canon.CobordismLurie.LiftedFramed

/-!
# Theories on lifted fibrewise bounded bordisms

Fibrewise bounded bordisms, lifted to the universe of the target, receive a levelwise weak
equivalence from the lifted bordisms bounded over whole extended simplices. So theories on them
with values in a complete target are the theories of the cobordism hypothesis for targets of any
size: their spaces are Kan complexes and, if the target has duals, the structured theories form
`∞`-groupoids and evaluation of the framed ones at the point is a weak equivalence.

## Main results

* `CobordismLurie.LiftedTangential.isWeakEquivalence_liftGamma_map`
* `CobordismLurie.LiftedTangential.kanComplex_core_symmMonoidalFun`
* `CobordismLurie.LiftedTangential.isWeakEquivalence_evalObj_fibFramedTheories`
* `CobordismLurie.LiftedTangential.isEssentiallyConstant_fibStructuredTheories`
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismLurie.LiftedTangential

variable {n : ℕ}

/-- The map of lifted `Γ`-objects given by a map of small ones. -/
abbrev liftMap {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (t : A ⟶ A') :
    liftGamma.{w} A ⟶ liftGamma.{w} A' :=
  Functor.whiskerRight t ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})

/-- The lift of a levelwise weak equivalence is a levelwise weak equivalence. -/
theorem isWeakEquivalence_liftGamma_map {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (t : A ⟶ A') (ht : ∀ m K, IsWeakEquivalence ((t.app m).app K)) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((liftMap.{w} t).app m).app K) :=
  CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (ht m K)

section Generic

variable {A A' C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The space of symmetric monoidal functors into a complete target is a Kan complex. -/
theorem kanComplex_core_symmMonoidalFun (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hC : IsSymmetricMonoidalComplete C) : SSet.KanComplex (symmMonoidalFun A C).core :=
  AnyUniverse.kanComplex_symmMonoidalFun_obj_of_hasKanLevels A
    (AnyUniverse.hasKanLevels_of_complete hC) _

/-- Essential constancy of the functors into a complete target passes along a levelwise weak
equivalence of sources. -/
theorem isEssentiallyConstant_of_levelwise (t : A ⟶ A')
    (ht : ∀ m K, IsWeakEquivalence ((t.app m).app K)) (hC : IsSymmetricMonoidalComplete C)
    (h : IsEssentiallyConstant (symmMonoidalFun A C)) :
    IsEssentiallyConstant (symmMonoidalFun A' C) :=
  (isEssentiallyConstant_iff_of_levelwise _
    (Completion.isWeakEquivalence_symmMonoidalFun_precomp_of_levelwise t ht hC)).2 h

/-- Evaluation at the image of an object is a weak equivalence if evaluation at the object
is. -/
theorem isWeakEquivalence_evalObj_of_levelwise (t : A ⟶ A')
    (ht : ∀ m K, IsWeakEquivalence ((t.app m).app K)) (hC : IsSymmetricMonoidalComplete C)
    {p : (A.obj (1 : ℕ)).Obj} (h : IsWeakEquivalence (symmMonoidalFun.evalObj C p)) :
    IsWeakEquivalence
      (symmMonoidalFun.evalObj C (NUpleSimplicialSpace.objMap (t.app (1 : ℕ)) p)) := by
  rw [← Framed.precomp_app_evalObj]
  exact (Completion.isWeakEquivalence_symmMonoidalFun_precomp_of_levelwise t ht hC _).comp h

end Generic

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- The lifted inclusion of the framed bordisms among the fibrewise bounded ones is a levelwise
weak equivalence. -/
theorem isWeakEquivalence_liftMap_toFib_framed (n : ℕ) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((liftMap.{w} (PBordFrGamma.toFib n n)).app m).app K) :=
  isWeakEquivalence_liftGamma_map _ (isWeakEquivalence_toFib_proved n).2 m K

/-- With duals, evaluation of the theories on lifted fibrewise bounded framed bordisms at the
framed point is a weak equivalence. -/
theorem isWeakEquivalence_evalObj_fibFramedTheories (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    IsWeakEquivalence (symmMonoidalFun.evalObj C
      (NUpleSimplicialSpace.objMap ((liftMap.{w} (PBordFrGamma.toFib n n)).app (1 : ℕ))
        (ULift.up (PBordFrGamma.point n)))) :=
  isWeakEquivalence_evalObj_of_levelwise _ (isWeakEquivalence_liftMap_toFib_framed n) hC
    (AnyUniverse.isWeakEquivalence_liftedEvalPoint hC hd)

/-- With duals, evaluation at the framed point of the theories on the lifted fibrewise bounded
framed bordisms is a weak equivalence. -/
theorem isWeakEquivalence_liftedEvalFibPoint (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    IsWeakEquivalence
      (liftedEvalFibPoint n C) :=
  isWeakEquivalence_evalObj_fibFramedTheories hC hd

section Structured

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The lifted inclusion of the `(X, E)`-bordisms among the fibrewise bounded ones is a levelwise
weak equivalence. -/
theorem isWeakEquivalence_liftMap_toFib_structured (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (((liftMap.{w} (PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n)).app m).app K) :=
  isWeakEquivalence_liftGamma_map _
    (fun m K => ((isWeakEquivalence_toFib_proved n).1 X E m K).2.2) m K

variable [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- With duals, the theories on lifted fibrewise bounded `(X, E)`-bordisms form an
`∞`-groupoid. -/
theorem isEssentiallyConstant_fibStructuredTheories (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun
      (liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) :=
  isEssentiallyConstant_of_levelwise _ (isWeakEquivalence_liftMap_toFib_structured E) hC
    (AnyUniverse.isEssentiallyConstant_liftedStructuredTheories E hC hd)

end Structured

end CobordismLurie.LiftedTangential

end
