/-
Composition of defects as a symmetric monoidal functor on composable pairs.
-/
import Canon.Lemmas.Supplements.ConformalNets.CompositeGeneration
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Pairs
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Braided
import Canon.FieldTheoryResults.ConformalNets.Functors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Split

/-!
# Composition of defects as a symmetric monoidal functor

On the pairs of defects with one middle net composition is a functor. The comparisons of
composites of tensor products with tensor products of composites make it symmetric monoidal; its
source and its target are, with their symmetric monoidal structures, those of the two
projections.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.compFunctor`: composition.
* `FieldTheoryResults.ConformalNets.Operations.compBraided`: its symmetric monoidal structure.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.isDefectFusionFunctor_compFunctor`: it is horizontal fusion.
* `FieldTheoryResults.ConformalNets.Operations.compFunctor_src`,
  `FieldTheoryResults.ConformalNets.Operations.compFunctor_tgt`: source and target, with their structures.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory DefectObj.srcBraided DefectObj.tgtBraided

namespace Operations

variable (op : Operations)

/-- Composition of defects as a functor on the pairs with one middle net. -/
def compFunctor : DefectPairs ⥤ DefectObj where
  obj x := op.compObj x.fst x.snd x.eq
  map {x y} f := op.compMap x.eq y.eq f.fst f.snd f.w
  map_id x := op.compMap_id x.eq _
  map_comp {x y z} _ _ := op.compMap_comp x.eq y.eq z.eq _ _ _ _ _ _ _

/-- **Composition is the horizontal fusion functor.** -/
theorem isDefectFusionFunctor_compFunctor : IsDefectFusionFunctor op.fusion op.compFunctor where
  map_eq {A A' B B' C C' D D' E E'} f γ ε := by
    let g : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B', C', E'⟩ := ⟨f.tgt, γ, ε⟩
    have w : f.tgt ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ g.src :=
      (Category.comp_id (X := B) (Y := B') f.tgt).trans
        (Category.id_comp (X := B) (Y := B') f.tgt).symm
    exact ⟨(op.compMap (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) (X' := ⟨A', B', D'⟩)
        (Y' := ⟨B', C', E'⟩) rfl rfl f g w).iso, rfl, rfl,
      op.isFusedIso_compMap (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) (X' := ⟨A', B', D'⟩)
        (Y' := ⟨B', C', E'⟩) rfl rfl f g w,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩
  isGenerated {_ B _} D E _ _ hH hK G _ := Supplements.CompositeGeneration.exists_isGeneratedBy
    (op.fusion D E) B.isConformal D.isDefect E.isDefect hH hK G

/-- The comparisons of composites of tensor products split composition. -/
def compSplitting : StrictPullback.Splitting op.compFunctor where
  split x y := @asIso _ _ _ _ (op.splitTensor x.eq y.eq) (IsGroupoid.all_isIso _)
  unit := @asIso _ _ _ _ op.compUnit (IsGroupoid.all_isIso _)
  natural {x x' y y'} f g :=
    op.splitTensor_natural x.eq y.eq x'.eq y'.eq f.fst f.snd g.fst g.snd f.w g.w _
  split_assoc x y z χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    rw [← tensorHom_id, ← id_tensorHom]
    exact op.splitTensor_reassociation x.eq y.eq z.eq w
  split_braiding x y χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    exact op.splitTensor_exchange x.eq y.eq w
  split_removal x χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    rw [← id_tensorHom]
    exact op.splitTensor_removal x.eq w

/-- **The symmetric monoidal structure of composition.** -/
abbrev compBraided : op.compFunctor.Braided :=
  op.compSplitting.braided

attribute [local instance] compBraided

/-- **The source of composition** is that of the first defect, with its structure. -/
theorem compFunctor_src :
    (⟨op.compFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :
        Σ J : DefectPairs ⥤ FiniteNet, J.Braided) =
      ⟨StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.srcFunctor,
        inferInstance⟩ :=
  op.compSplitting.comp_eq rfl ⟨rfl, op.compUnit_src⟩
    (fun x y => ⟨rfl, op.splitTensor_src x.eq y.eq⟩)
    (StrictPullback.comparisons_fst _).1 (StrictPullback.comparisons_fst _).2

/-- **The target of composition** is that of the second defect, with its structure. -/
theorem compFunctor_tgt :
    (⟨op.compFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
        Σ J : DefectPairs ⥤ FiniteNet, J.Braided) =
      ⟨StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.tgtFunctor,
        inferInstance⟩ :=
  op.compSplitting.comp_eq rfl ⟨rfl, op.compUnit_tgt⟩
    (fun x y => ⟨rfl, op.splitTensor_tgt x.eq y.eq⟩)
    (StrictPullback.comparisons_snd _).1 (StrictPullback.comparisons_snd _).2

end Operations

end FieldTheoryResults.ConformalNets
