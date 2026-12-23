/-
A relative Deligne–Kelly tensor product from a balancing on dense generators.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.BalancedExtension
import Canon.Lemmas.BraidedDualizability.MopDual.BalancedIso
import Canon.Lemmas.BraidedDualizability.MopDual.Recognition

/-!
# Relative Deligne–Kelly products from generators

* `BraidedDualizability.TensDual.exists_isRelativeDeligneKellyProduct`: the presentable form
  of `TensorCat.BalancedData.exists_isRelativeDeligneProduct`: a functor with a balancing on
  dense generators whose functor extends cocontinuously, and through which every other such
  functor factors by a section, is the restriction of a relative Deligne–Kelly product.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensDual

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {Y : Type (u + 1)} [Category.{u} Y] [MonoidalRightAction X Y]
  {Y' : Type (u + 1)} [Category.{u} Y'] [MonoidalLeftAction X Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- A functor with a balancing `Ξ` on dense generators, restriction of a cocontinuous bilinear
`F` on `M × N`, such that `Ξ (y₀, S -)` is the identity and every functor with a balancing is
`Ξ` followed by its values at `(y₀, S -)`, is the restriction of a relative Deligne–Kelly
tensor product of `M` and `N` over `W`. -/
theorem exists_isRelativeDeligneKellyProduct [hL : IsLocallyPresentable.{u} L]
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (hU : IsCocontDense k U) (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (Ξ : BalancedData X Y Y' L)
    (F : M ⥤ N ⥤ L) (hF : IsCocontinuousBilinear k F)
    (e₀ : V ⋙ F ⋙ (Functor.whiskeringLeft Y' N L).obj V' ≅ Ξ.functor) (y₀ : Y) (S : L ⥤ Y')
    (hS : IsCocontinuousLinear k (S ⋙ V')) (e₁ : S ⋙ Ξ.functor.obj y₀ ≅ 𝟭 L)
    (hΞ : ∀ (R : Type (u + 1)) [Category.{u} R] (Γ : BalancedData X Y Y' R),
      Nonempty (Γ.Iso (Ξ.postcomp (S ⋙ Γ.functor.obj y₀)))) :
    ∃ B : BalancedFunctor k W M N L, IsRelativeDeligneKellyProduct k B ∧
      Nonempty ((B.restrictData r l).Iso Ξ) := by
  obtain ⟨B, hB, ⟨eB⟩⟩ := exists_balancedFunctor_functor_eq hM hN hU hV hV' r l Ξ F hF
    (fun y y' => (e₀.app y).app y')
    (fun g y' => congrArg (fun t => t.app y') (e₀.hom.naturality g))
    (fun y _ _ g => (e₀.hom.app y).naturality g)
  subst hB
  exact ⟨B, isRelativeDeligneKellyProduct_of_generators hL hV hV' r l B hF Ξ eB y₀ S hS e₁ hΞ
    fun L' _ _ _ _ G₁ G₂ h₁ h₂ e =>
      let ⟨φ, _⟩ := exists_iso_of_restrictData hM hN hU hV hV' r l G₁ G₂ h₁ h₂ e
      ⟨φ⟩, ⟨eB⟩⟩

end BraidedDualizability.TensDual
