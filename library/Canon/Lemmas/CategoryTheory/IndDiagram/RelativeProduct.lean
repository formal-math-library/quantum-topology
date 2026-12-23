/-
The relative product of two ind-completions gives the relative product of the finitely cocomplete
categories.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.BalancedEmbedding
import Canon.Lemmas.CategoryTheory.IndDiagram.Balanced

/-!
# Relative products of finitely cocomplete categories from filtered diagrams

* `CategoryTheory.IndDiagram.balancedFunctorEmbedIso`: a balanced functor, applied to diagrams,
  gives itself at the objects.
* `CategoryTheory.IndDiagram.isRelativeDeligneKellyProduct_of_embed`: the objects that a universal
  balanced functor on diagrams generates from the objects of two categories are a relative product
  of these.
-/

universe u

namespace CategoryTheory.IndDiagram

open Limits MonoidalCategory PrTensor TensorCat SharedLemmasB.IndCompletions PrTensorLemmas

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [EssentiallySmall.{u} M] [HasFiniteColimits M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [EssentiallySmall.{u} N] [HasFiniteColimits N]
variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [HasFiniteColimits A]

attribute [local instance] leftAction rightAction

/-- A balanced functor, applied to diagrams, gives itself at the objects. -/
noncomputable def balancedFunctorEmbedIso (F : BalancedFunctor k C M N A) :
    (restrictBalancedAlong (IndDiagram A) (isRightExactLinear_embed k M)
        (isRightExactLinear_embed k N) embedRightLinear embedLeftLinear).obj
          ⟨balancedFunctor F, isCocontinuousBilinear_map₂ F.isRightExactBilinear⟩ ≅
      F.postcomp embed (isRightExactLinear_embed k A) :=
  BalancedFunctor.isoMk (compEmbedIso F.functor).symm fun m c n => hom_ext fun _ =>
    congrArg Point.mk (show ((F.functor.map (𝟙 (m ⊙ᵣ c))).app n ≫ (F.balancing m c n).hom ≫
        (F.functor.obj m).map (𝟙 (c ⊙ₗ n))) ≫ 𝟙 _ = 𝟙 _ ≫ (F.balancing m c n).hom by simp)

variable [EssentiallySmall.{u} C] [Preadditive C] [Linear k C] [HasFiniteColimits C]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [IsLocallyPresentable.{u} Q]
variable {Q₀ : Type (u + 1)} [Category.{u} Q₀] [Preadditive Q₀] [Linear k Q₀] [HasFiniteColimits Q₀]
  {K : Q₀ ⥤ Q}

/-- Let a balanced functor on diagrams be universal among cocontinuous ones and let its target be
the ind-completion of `Q₀`. A balanced functor `M × N → Q₀` that it extends is a relative product of
finitely cocomplete categories, if its values generate. -/
theorem isRelativeDeligneKellyProduct_of_embed
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M))
    {V : BalancedFunctor k (IndDiagram C) (IndDiagram M) (IndDiagram N) Q}
    (hV : IsCocontinuousBilinear k V.functor)
    (h : ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
      [HasColimitsOfSize.{u, u} L], (postcompBalanced k L V hV).IsEquivalence)
    (hK : IsIndCompletion K) (hK' : IsRightExactLinear k K) {B₀ : BalancedFunctor k C M N Q₀}
    (e : (restrictBalancedAlong Q (isRightExactLinear_embed k M) (isRightExactLinear_embed k N)
      embedRightLinear embedLeftLinear).obj ⟨V, hV⟩ ≅ B₀.postcomp K hK')
    (gen : ∀ (S : ObjectProperty Q₀) [S.IsClosedUnderIsomorphisms],
      (∀ (J : Type u) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J) →
        (∀ m n, S ((B₀.functor.obj m).obj n)) → ∀ q, S q) :
    TensorCat.IsRelativeDeligneKellyProduct k B₀ := by
  refine ⟨inferInstance, fun A _ _ _ _ => ?_⟩
  have hA := isCocontinuousBilinear_map₂ (T := (MonoidalRightAction.curriedAction C M).flip)
    ⟨hM.2, hM.1⟩
  have (Y : IndDiagram C) :
      PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight (IndDiagram M) Y) :=
    (hA.2 Y).2.2
  have (X : IndDiagram M) :
      PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft (IndDiagram C) X) :=
    (hA.1 X).2.2
  let L := IndDiagram A
  let R := restrictBalancedAlong L (isRightExactLinear_embed k M) (isRightExactLinear_embed k N)
    (embedRightLinear (C := C)) embedLeftLinear
  have : R.Full := full_restrictBalancedAlong isIndCompletion_embed isIndCompletion_embed
    isIndCompletion_embed _ _ _ _
  have : R.Faithful := faithful_restrictBalancedAlong isIndCompletion_embed isIndCompletion_embed
    _ _ _ _
  let W := restrictCocontinuous L hK'
  have : W.IsEquivalence := isEquivalence_restrictCocontinuous hK hK'
  have := h L
  let i : postcompBalanced k L V hV ⋙ R ≅ W ⋙ B₀.postcompFunctor L :=
    postcompRestrictBalancedAlongIso L _ _ hK' _ _ hV e
  let j : W.inv ⋙ postcompBalanced k L V hV ⋙ R ≅ B₀.postcompFunctor L :=
    Functor.isoWhiskerLeft W.inv i ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight W.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  have := Functor.Full.of_iso j
  have := Functor.Faithful.of_iso j
  have := (isIndCompletion_embed (M := A)).full
  have := (isIndCompletion_embed (M := A)).faithful
  refine isEquivalence_postcompFunctor_of_embedding (embed (M := A)) (isRightExactLinear_embed k A)
    B₀ (fun F => ?_) gen
  let F' :
      (cocontinuousBalanced k (IndDiagram C) (IndDiagram M) (IndDiagram N) L).FullSubcategory :=
    ⟨balancedFunctor F, isCocontinuousBilinear_map₂ F.isRightExactBilinear⟩
  let G := (postcompBalanced k L V hV).objPreimage F'
  exact ⟨W.obj G, ⟨(i.app G).symm ≪≫ R.mapIso ((postcompBalanced k L V hV).objObjPreimageIso F') ≪≫
    balancedFunctorEmbedIso F⟩⟩

end CategoryTheory.IndDiagram
