/-
The associativity equivalence of composites of bimodule categories in the presentable setting.
-/
import Canon.Lemmas.BraidedDualizability.Associator.Bimodule
import Canon.Lemmas.BraidedDualizability.Associator.Equivalence
import Canon.Lemmas.BraidedDualizability.Associator.LeftBracketing
import Canon.Lemmas.BraidedDualizability.Associator.RightBracketing

/-!
# Existence of the associator of relative Deligne–Kelly products of bimodule categories

Four relative Deligne–Kelly tensor products `bP : M × N → P`, `bX : P × K → X`,
`bQ : N × K → Q` and `bY : M × Q → Y` of bimodule categories, that is `(M ⊠ N) ⊠ K` and
`M ⊠ (N ⊠ K)`, are related by a cocontinuous bimodule functor in the relation
`TensorCat.IsAssociator` that is an equivalence of categories.
-/

namespace BraidedDualizability.Associator

open CategoryTheory MonoidalCategory PrTensor

open TensorCat (BalancedFunctor BimoduleFunctor IsAssociator)

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y]

variable [TensorCat.BimoduleCategory A B M] [TensorCat.BimoduleCategory B C N]
  [TensorCat.BimoduleCategory C D K] [TensorCat.BimoduleCategory A C P]
  [TensorCat.BimoduleCategory B D Q] [TensorCat.BimoduleCategory A D X]
  [TensorCat.BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]

/-- Existence of the associativity equivalence of four relative Deligne–Kelly tensor products of
bimodule categories, with actions cocontinuous and linear in the object acted on. -/
theorem exists_isAssociator_isEquivalence
    (hP : IsRelativeDeligneKellyProduct k bP) (hX : IsRelativeDeligneKellyProduct k bX)
    (hQ : IsRelativeDeligneKellyProduct k bQ) (hY : IsRelativeDeligneKellyProduct k bY)
    (hbP : bP.IsBimoduleBalanced A C) (hbX : bX.IsBimoduleBalanced A D)
    (hbQ : bQ.IsBimoduleBalanced B D) (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hQl : ∀ β : B, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (hXl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A X).obj a))
    (hXr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    (hYr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D Y).obj d)) :
    ∃ a : BimoduleFunctor k A D X Y, IsCocontinuousLinear k a.toFunctor ∧
      IsAssociator bP bX bQ bY a ∧ a.toFunctor.IsEquivalence := by
  have := hX.isLocallyPresentable
  have := hY.isLocallyPresentable
  obtain ⟨R, ψ, hR, hψ⟩ := exists_isRightBracketing (bY := bY) hP hQ.isCocontinuousBilinear
    hY.isCocontinuousBilinear hPr hbP hbQ
  obtain ⟨R', ψ', hR', hψ'⟩ := exists_isLeftBracketing (bX := bX) hQ hP.isCocontinuousBilinear
    hX.isCocontinuousBilinear hQl hbP hbQ
  obtain ⟨_, _, hbR, hl, hr⟩ := exists_isBimoduleBalanced hψ hR hP hbP hbQ hbY hPl hPr hYl hYr
  exact exists_isAssociator_of_bracketings hψ hψ' hR hR' hbR hl hr hP hX hQ hY hbP hbX hbQ hbY
    hPr hQl hXl hXr hYl hYr

end BraidedDualizability.Associator
