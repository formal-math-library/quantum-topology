/-
Evaluation of morphisms between tensor products of module functors.
-/
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Tensor
import Canon.Lemmas.PrTensor.InternalHomAction

/-!
# Evaluation of morphisms between tensor products of module functors

For `d` in a `C`-module category `L` with an internal Hom `R` with invertible comparison, the
morphisms `X ⊗ d ⟶ Y ⊗ n` between tensor products of module functors into `C` are the morphisms
`X ⟶ Y ⊙ R n`, by applying a morphism and evaluating.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.1.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear
open Canon Canon.CocontinuousModuleFunctor

namespace BraidedDualizability

universe w v u₁ u₂ u₃

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [HasColimitsOfSize.{v, v} C]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C c)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [HasColimitsOfSize.{v, v} L] [IsBilinearAction k C C] [IsBilinearAction k C L]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  (hL : ∀ l : L, Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionRight C l : C ⥤ L))
  (hLl : ∀ c : C, Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionLeft L c))
  {d : L} {R : L ⥤ C} (adj : (MonoidalLeftAction.curriedAction C L).flip.obj d ⊣ R)

/-- The morphism `X ⊗ d ⟶ Y ⊗ n` of a morphism `v : X ⟶ Y ⊙ᵣ R n`. -/
noncomputable def tensorEvaluation (X Y : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (n : L)
    (v : X ⟶ Y ⊙ᵣ R.obj n) :
    ((tensorBalanced hL hLl).toFunctor.obj X).obj d ⟶
      ((tensorBalanced hL hLl).toFunctor.obj Y).obj n :=
  ((tensorBalanced hL hLl).toFunctor.map v).app d ≫
    ((tensorBalanced hL hLl).balance Y (R.obj n) d).hom ≫
      ((tensorBalanced hL hLl).toFunctor.obj Y).map (PrTensorLemmas.actionEval adj n)

/-- The components of `tensorEvaluation`. -/
theorem app_tensorEvaluation (X Y : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (n : L)
    (v : X ⟶ Y ⊙ᵣ R.obj n) (m : M) :
    app ((ShrinkHoms.inverse _).map (tensorEvaluation hL hLl adj X Y n v)) m =
      (app ((ShrinkHoms.inverse _).map v) m ⊵ₗ d :
        (ShrinkHoms.fromShrinkHoms X).obj.functor.obj m ⊙ₗ d ⟶ _) ≫
      (αₗ ((ShrinkHoms.fromShrinkHoms Y).obj.functor.obj m) (R.obj n) d).hom ≫
      (ShrinkHoms.fromShrinkHoms Y).obj.functor.obj m ⊴ₗ PrTensorLemmas.actionEval adj n := by
  rw [tensorEvaluation, app_inverse_map_comp, app_inverse_map_comp]
  change app ((ShrinkHoms.inverse _).map (((tensorShrink hL).map v).app d)) m ≫
      app ((ShrinkHoms.inverse _).map (tensorBalance hL Y (R.obj n) d).hom) m ≫
        app ((ShrinkHoms.inverse _).map (((tensorShrink hL).obj Y).map _)) m = _
  rw [app_tensorShrink_map, app_tensorBalance_hom, app_tensorShrink_obj_map]
  rfl

/-- Evaluation identifies the morphisms `X ⟶ Y ⊙ᵣ R n` with the morphisms `X ⊗ d ⟶ Y ⊗ n`. -/
theorem bijective_tensorEvaluation [∀ b n, IsIso (PrTensorLemmas.actionHomComparison adj b n)]
    (X Y : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (n : L) :
    Function.Bijective (tensorEvaluation hL hLl adj X Y n) := by
  let x := (ShrinkHoms.fromShrinkHoms X).obj.functor
  let y := (ShrinkHoms.fromShrinkHoms Y).obj.functor
  let τ (m : M) : y.obj m ⊗ R.obj n ⟶ R.obj (y.obj m ⊙ₗ n) :=
    PrTensorLemmas.actionHomComparison adj (y.obj m) n
  have hinj : ∀ (m : M) {a : C} {g g' : a ⟶ y.obj m ⊗ R.obj n},
      g ⊵ₗ d ≫ (αₗ (y.obj m) (R.obj n) d).hom ≫ y.obj m ⊴ₗ PrTensorLemmas.actionEval adj n =
        g' ⊵ₗ d ≫ (αₗ (y.obj m) (R.obj n) d).hom ≫
          y.obj m ⊴ₗ PrTensorLemmas.actionEval adj n → g = g' := by
    intro m a g g' h
    rw [← cancel_mono (τ m)]
    apply PrTensorLemmas.hom_ext_counit adj
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, τ,
      PrTensorLemmas.actionHomComparison_counit]
    exact h
  refine ⟨fun v v' h => shrink_hom_ext fun m => hinj m ?_, fun f => ?_⟩
  · have h' := congrArg (fun t => app ((ShrinkHoms.inverse _).map t) m) h
    exact ((app_tensorEvaluation hL hLl adj X Y n v m).symm.trans h').trans
      (app_tensorEvaluation hL hLl adj X Y n v' m)
  let F : ∀ m, x.obj m ⊙ₗ d ⟶ y.obj m ⊙ₗ n := fun m => app ((ShrinkHoms.inverse _).map f) m
  let g : ∀ m, x.obj m ⟶ y.obj m ⊗ R.obj n := fun m => adj.homEquiv _ _ (F m) ≫ inv (τ m)
  have hg : ∀ m, g m ⊵ₗ d ≫ (αₗ (y.obj m) (R.obj n) d).hom ≫
      y.obj m ⊴ₗ PrTensorLemmas.actionEval adj n = F m := by
    intro m
    rw [← PrTensorLemmas.actionHomComparison_counit adj,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    change (g m ≫ τ m) ⊵ₗ d ≫ _ = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  have hnat : ∀ {m m' : M} (p : m ⟶ m'), x.map p ≫ g m' = g m ≫ y.map p ▷ R.obj n := by
    intro m m' p
    apply hinj m'
    rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, hg,
      MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
    have hy : (y.map p ▷ R.obj n) ⊵ₗ d ≫ (αₗ (y.obj m') (R.obj n) d).hom =
        (αₗ (y.obj m) (R.obj n) d).hom ≫ y.map p ⊵ₗ (R.obj n ⊙ₗ d) := by simp
    rw [reassoc_of% hy, ← MonoidalLeftAction.action_exchange, reassoc_of% hg m]
    exact ((ShrinkHoms.inverse _).map f).hom.natTrans.naturality p
  have hlin : ∀ (c : C) (m : M), μₗ x c m ≫ g (c ⊙ₗ m) =
      c ◁ g m ≫ (α_ c (y.obj m) (R.obj n)).inv ≫ μₗ y c m ▷ R.obj n := by
    intro c m
    apply hinj (c ⊙ₗ m)
    rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, hg]
    have e : ((αₗ c (x.obj m) d).inv ≫ μₗ x c m ⊵ₗ d) ≫ F (c ⊙ₗ m) =
        c ⊴ₗ F m ≫ (αₗ c (y.obj m) n).inv ≫ μₗ y c m ⊵ₗ n :=
      app_μₗ ((ShrinkHoms.inverse _).map f) c m
    rw [← cancel_epi (αₗ c (x.obj m) d).inv, ← Category.assoc, e, ← hg m]
    have hy : (μₗ y c m ▷ R.obj n) ⊵ₗ d ≫ (αₗ (y.obj (c ⊙ₗ m)) (R.obj n) d).hom =
        (αₗ (c ⊗ y.obj m) (R.obj n) d).hom ≫ μₗ y c m ⊵ₗ (R.obj n ⊙ₗ d) := by simp
    simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
      MonoidalLeftAction.whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% hy, ← MonoidalLeftAction.action_exchange]
    simp only [selfLeftAction_actionObj, tensor_actionHomRight, Category.assoc]
    congr 1
    rw [← cancel_epi ((α_ c (y.obj m) (R.obj n)).hom ⊵ₗ d ≫ (αₗ c (y.obj m ⊗ R.obj n) d).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalLeftAction.hom_inv_actionHomLeft_assoc]
    rw [reassoc_of% MonoidalLeftAction.associator_actionHom]
  refine ⟨(ShrinkHoms.functor (CocontinuousModuleFunctor k C M C)).map
    (homMk (F := ShrinkHoms.fromShrinkHoms X) (G := ShrinkHoms.fromShrinkHoms Y ⊙ᵣ R.obj n)
    { app := g, naturality := fun _ _ p => hnat p }
    fun c m => hlin c m), shrink_hom_ext fun m => ?_⟩
  refine (app_tensorEvaluation hL hLl adj X Y n _ m).trans (Eq.trans ?_ (hg m))
  congr 2
  exact congrArg (fun t => app t m) (shrinkHoms_inverse_map_functor_map _)

end BraidedDualizability
