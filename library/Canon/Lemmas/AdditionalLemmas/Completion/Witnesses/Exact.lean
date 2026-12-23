import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.BaseChange
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.HigherCat.EssentiallyConstantComplete

/-!
# Completions keep homotopy fibre products over complete bases

## Main results

* `AdditionalLemmas.Completion.isHomotopyPullback_app_of_isCompletion`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open FurtherTheory.FusionLoops.HigherCat (hoPullbackFunctor.snd)

namespace AdditionalLemmas.Completion

variable {n : ℕ}

/-- **Completions keep homotopy fibre products.** When the corners of a levelwise homotopy pullback
square of n-fold Segal spaces with a complete base map to those of another commuting square by
completions, that one is a levelwise homotopy pullback square too. -/
theorem isHomotopyPullback_app_of_isCompletion {D A C B D' A' C' B' : NUpleSimplicialSpace.{u} n}
    {a : D ⟶ A} {c : D ⟶ C} {f : A ⟶ B} {g : C ⟶ B} {a' : D' ⟶ A'} {c' : D' ⟶ C'} {f' : A' ⟶ B'}
    {g' : C' ⟶ B'} {δ : D ⟶ D'} {α : A ⟶ A'} {γ : C ⟶ C'} {β : B ⟶ B'}
    (h : ∀ K, IsHomotopyPullback (a.app K) (c.app K) (f.app K) (g.app K))
    (w : a' ≫ f' = c' ≫ g') (wa : a ≫ α = δ ≫ a') (wc : c ≫ γ = δ ≫ c') (wf : f ≫ β = α ≫ f')
    (wg : g ≫ β = γ ≫ g') (kD : ∀ K, SSet.KanComplex (D.obj K))
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kC : ∀ K, SSet.KanComplex (C.obj K))
    (hB : IsCompleteNFoldSegal B) (hδ : IsCompletion δ) (hα : IsCompletion α)
    (hγ : IsCompletion γ) (hβ : IsCompletion β) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback (a'.app K) (c'.app K) (f'.app K) (g'.app K) := by
  have kA' : ∀ K, SSet.KanComplex (A'.obj K) := fun K => hα.2.1.2.1 K.unop
  have kB' : ∀ K, SSet.KanComplex (B'.obj K) := fun K => hβ.2.1.2.1 K.unop
  have kC' : ∀ K, SSet.KanComplex (C'.obj K) := fun K => hγ.2.1.2.1 K.unop
  have cE := isCompleteNFoldSegal_hoPullbackFunctor f' g' hα.2.1 hβ.2.1 hγ.2.1
  have cP := isCompleteNFoldSegal_hoPullbackFunctor f' (𝟙 B') hα.2.1 hβ.2.1 hβ.2.1
  let r : D' ⟶ hoPullbackFunctor f' g' := hoPullbackFunctor.lift w
  have w₁ : 𝟙 A' ≫ f' = f' ≫ 𝟙 B' := by simp
  let s : A' ⟶ hoPullbackFunctor f' (𝟙 B') := hoPullbackFunctor.lift w₁
  have hs : IsDwyerKanEquivalence (α ≫ s) := hα.2.2.comp_of_isNFoldSegal
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence s kA' (fun K => cP.2.1 K.unop) fun K =>
      isWeakEquivalence_hoPullback_lift_id (f'.app K)) cP.1
  have hr : IsDwyerKanEquivalence (δ ≫ r) := by
    refine isDwyerKanEquivalence_of_isHomotopyPullback h
      (isHomotopyPullback_toPathFibration_app f' g' kA' kB' kC') ?_ ?_ ?_ wg kD kA kC
      (fun K => hB.2.1 K.unop) cE cP hγ.2.1 hβ.2.1
      (hβ.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal hB hβ.2.1) hs hγ.2.2
    · have e : a' ≫ s = r ≫ toPathFibration f' g' := comp_hoPullbackFunctor_lift w _ _ _ rfl w
      rw [← Category.assoc, wa, Category.assoc, e, Category.assoc]
    · have e : r ≫ hoPullbackFunctor.snd f' g' = c' :=
        NatTrans.ext (funext fun K => hoPullback.lift_snd (NatTrans.congr_app w K))
      rw [Category.assoc, e, wc]
    · have e : s ≫ hoPullbackFunctor.snd f' (𝟙 B') = f' :=
        NatTrans.ext (funext fun K => hoPullback.lift_snd (NatTrans.congr_app w₁ K))
      rw [Category.assoc, e, wf]
  have := kA' K
  have := kB' K
  have := kC' K
  exact IsHomotopyPullback.of_isWeakEquivalence_lift (NatTrans.congr_app w K)
    ((hδ.2.2.of_comp_left_of_isCompleteNFoldSegal hr hδ.1 hδ.2.1
      cE).isWeakEquivalence_app_of_isCompleteNFoldSegal hδ.2.1 cE K)

end AdditionalLemmas.Completion
