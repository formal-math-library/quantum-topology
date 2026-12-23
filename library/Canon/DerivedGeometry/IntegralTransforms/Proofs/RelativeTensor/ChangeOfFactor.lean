import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarMapEquivalence
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal

/-!
# Relative tensor products and equivalent factors

A linear functor `N' ⟶ N` that is an equivalence of underlying infinity-categories carries a
relative tensor product of `M` and `N` to one of `M` and `N'`.

## Main results

* `FurtherTheory.IsRelativeTensor.barMap_comp`
* `FurtherTheory.IsRelativeTensor.of_barMap`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheory

variable {A M N N' : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}
  {l' : N' ⟶ A}

/-- **Change of the second factor** of a relative tensor product along an equivalence. -/
theorem IsRelativeTensor.barMap_comp {T : SSet.{w + 1}} {P : pullback r l ⟶ T}
    (hP : IsRelativeTensor.{w} p r l P) (hl' : IsCocontinuouslyTensored.{w} p l') {G : N' ⟶ N}
    (hG : IsLinearFunctor p l' l G) (hGe : InfinityCat.IsEquivalence hG.underlying) :
    IsRelativeTensor.{w} p r l' (barMap r G hG.1 ≫ P) := by
  have hR := RightTensored.isCoCartesianFibration hP.right.tensored
  have hr := RightTensored.isCoCartesianEdge_map hP.right.tensored
  have hl := hP.left.tensored
  have hl₁ := hl'.tensored
  obtain ⟨L, hL, K, H, hLe, ⟨K₀, K₁, hK, hKi⟩, H₀, H₁, hH, hHi⟩ :=
    hG.exists_linear_inverse hl₁ hl hGe
  have := hl.isIsofibration.2.2.1
  have := hl₁.isIsofibration.2.2.1
  have hLc : SSet.PreservesSmallColimits.{w} hL.underlying := by
    obtain ⟨hX, hY, -⟩ := id hLe
    exact hLe.preservesSmallColimits
  have hGc : SSet.PreservesSmallColimits.{w} hG.underlying := by
    obtain ⟨hX, hY, -⟩ := id hGe
    exact hGe.preservesSmallColimits
  have hLG := areNaturallyEquivalent_barMap_comp (r := r) hL.1 hG.1 H₀ H₁ hH hHi
  have hGL := areNaturallyEquivalent_barMap_comp (r := r) hG.1 hL.1 K₀ K₁ hK hKi
  have hb : IsBalancedCocontinuous.{w} p r l' (barMap r G hG.1 ≫ P) :=
    hP.isBalancedCocontinuous.comp_barMap hR hr hl₁ hl hG hGc
  have := hP.quasicategory
  refine
    { right := hP.right
      left := hl'
      quasicategory := hP.quasicategory
      hasSmallColimits := hP.hasSmallColimits
      isBalancedCocontinuous := hb
      universal := fun E hE hEc => ⟨_, balancedRestriction_ι hb E, ?_⟩ }
  obtain ⟨Q, hQ⟩ := exists_balancedFunctors_barMap.{w} hR hr hl₁ hl hG hGc E
  obtain ⟨Q', hQ'⟩ := exists_balancedFunctors_barMap.{w} hR hr hl hl₁ hL hLc E
  have key : ∀ {X : SSet.{w + 1}} (a : X ⟶ X), AreNaturallyEquivalent a (𝟙 X) →
      AreNaturallyEquivalent ((MonoidalClosed.pre a).app E) (𝟙 ((ihom X).obj E)) :=
    fun a ha => by
      obtain ⟨W, W₀, W₁, hW⟩ := ha
      have h := CatTransfer.areNaturallyEquivalent_pre (E := E) W hW
      rw [W₀, W₁, MonoidalClosed.pre_id] at h
      exact h
  have hQe : InfinityCat.IsEquivalence Q := by
    refine ⟨inferInstance, inferInstance, Q', areNaturallyEquivalent_of_comp_ι ?_,
      areNaturallyEquivalent_of_comp_ι ?_⟩
    · change AreNaturallyEquivalent (𝟙 _ ≫ (balancedFunctors.{w} p r l E).ι)
        ((Q ≫ Q') ≫ (balancedFunctors.{w} p r l E).ι)
      rw [Category.assoc, hQ', reassoc_of% hQ, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        Category.id_comp]
      simpa using (key _ hLG).symm.comp_left (balancedFunctors.{w} p r l E).ι
    · change AreNaturallyEquivalent ((Q' ≫ Q) ≫ (balancedFunctors.{w} p r l' E).ι)
        (𝟙 _ ≫ (balancedFunctors.{w} p r l' E).ι)
      rw [Category.assoc, hQ, reassoc_of% hQ', ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        Category.id_comp]
      simpa using (key _ hGL).comp_left (balancedFunctors.{w} p r l' E).ι
  rw [show balancedRestriction hb E = balancedRestriction hP.isBalancedCocontinuous E ≫ Q from
    (cancel_mono (balancedFunctors.{w} p r l' E).ι).1 (by
      rw [balancedRestriction_ι, Category.assoc, hQ, reassoc_of% balancedRestriction_ι,
        MonoidalClosed.pre_map, NatTrans.comp_app])]
  exact (hP.isEquivalence_balancedRestriction hEc).comp_isEquivalence hQe

/-- A functor whose restriction along an equivalence of the second factor exhibits a relative tensor
product does so itself. -/
theorem IsRelativeTensor.of_barMap {T : SSet.{w + 1}} {P₁ : pullback r l ⟶ T}
    (hP₁ : IsRelativeTensor.{w} p r l P₁) (hl' : IsCocontinuouslyTensored.{w} p l') {L : N ⟶ N'}
    (hL : IsLinearFunctor p l l' L) (hLe : InfinityCat.IsEquivalence hL.underlying)
    {P : pullback r l' ⟶ T} (h : AreNaturallyEquivalent (barMap r L hL.1 ≫ P) P₁) :
    IsRelativeTensor.{w} p r l' P := by
  have hl := hP₁.left.tensored
  have hl₁ := hl'.tensored
  obtain ⟨G, hG, -, H, hGe, -, H₀, H₁, hH, hHi⟩ := hL.exists_linear_inverse hl hl₁ hLe
  have := hl₁.isIsofibration.2.2.1
  have := hP₁.quasicategory
  refine (hP₁.barMap_comp hl' hG hGe).of_areNaturallyEquivalent ?_
  have e := (areNaturallyEquivalent_barMap_comp (r := r) hG.1 hL.1 H₀ H₁ hH hHi).comp_right P
  rw [Category.assoc, Category.id_comp] at e
  exact (h.symm.comp_left _).trans e

end FurtherTheory
