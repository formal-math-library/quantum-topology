import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Loops
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.UnderlyingFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreEquivalence

/-!
# The classifying diagram of the straightened quasicategory

Evaluation from the underlying quasicategory of the straightened symmetric monoidal quasicategory
to the fibre over `⟨1⟩` is a trivial fibration, so it gives a levelwise weak equivalence of
classifying diagrams.

## Main results

* `InfinityCat.Rectification.underlyingComparison`
* `InfinityCat.Rectification.isLevelwiseWeakEquivalence_underlyingComparison`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat.Rectification

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q)

/-- The map from the classifying diagram of the underlying quasicategory of the straightened
symmetric monoidal quasicategory to that of the underlying infinity-category. -/
noncomputable def underlyingComparison :
    Canon.classifyingDiagram (symmetricMonoidal hq).underlying ⟶
      ((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙
        classifyingDiagram (underlying q : SSet.{u}) : NUpleSimplicialSpace.{u} 1) :=
  have := quasicategory_underlying hq
  Canon.classifyingDiagramFunctor.map (evalFibre q (FinPtd.of.{u} 1)) ≫
    (HigherBord.classifyingDiagramIso (underlying q : SSet.{u})).hom

/-- The comparison of classifying diagrams is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_underlyingComparison :
    Canon.IsLevelwiseWeakEquivalence (underlyingComparison hq) := fun K ↦ by
  have := quasicategory_underlying hq
  have := quasicategory_straightenObj hq.isCoCartesianFibration (FinPtd.of.{u} 1)
  have : Quasicategory (fibre q (nerveEquiv.symm (FinPtd.of.{u} 1)) : SSet.{u}) := ‹_›
  exact (@SSet.isWeakEquivalence_coreMap (stdSimplex.obj (K.unop 0))
    (straightenObj q (FinPtd.of.{u} 1)) (fibre q (nerveEquiv.symm (FinPtd.of.{u} 1))) _ _ _
    (isCategoricalEquivalence_of_rlp
      (rlp_evalFibre hq.isCoCartesianFibration (FinPtd.of.{u} 1)))).comp
    (.of_isIso ((HigherBord.classifyingDiagramIso (underlying q : SSet.{u})).hom.app K))

include hq in
/-- The levels of the classifying diagram of the underlying infinity-category are Kan
complexes. -/
theorem kanComplex_underlying_classifyingDiagram (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    KanComplex (((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙
      classifyingDiagram (underlying q : SSet.{u}) : NUpleSimplicialSpace.{u} 1).obj K) :=
  have := quasicategory_underlying hq
  isInjectivelyFibrant_classifyingDiagram_oneIndex.kanComplex_obj K

end InfinityCat.Rectification
