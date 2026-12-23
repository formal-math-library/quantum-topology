/-
Laws of the actions in a sector, each as one statement.
-/
import Canon.Lemmas.ConformalNet.ElementAlgebra
import Canon.ConformalNet.Sector

/-!
# Laws of actions

A sector consists of actions of many algebras on one space that restrict to one another and commute.
Here each of these laws is one statement on two actions, and both pass to the actions composed with
maps of the algebras. A sector pulled back from another one is proved with them at no cost.

## Main definitions and results

* `ConformalNet.IsNormalAction`: an action is normal.
* `ConformalNet.RestrictsTo`: an action restricts to another one along a map of the algebras.
* `ConformalNet.ActionsCommute`: two actions commute.
* `ConformalNet.RestrictsTo.compHom`, `ConformalNet.ActionsCommute.compHom`: composed actions.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instElementsSemiring instElementsAlgebra

variable {M M' N N' : VonNeumannAlgCat.{0}} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V] {p q : Prop}

/-- The action `π` is normal. -/
def IsNormalAction (π : M.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)) : Prop := IsNormalMap fun x => π x

/-- The action `π` restricts along `f` to the action `ρ`. -/
def RestrictsTo (π : N.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)) (f : M.Elements →ₗ[ℂ] N.Elements)
    (ρ : M.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)) : Prop := ∀ x, π (f x) = ρ x

/-- The actions `π` and `ρ` commute. -/
def ActionsCommute (π : M.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)) (ρ : N.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)) :
    Prop := ∀ x y, π x * ρ y = ρ y * π x

/-- An action composed with a map of algebras is normal when it is. -/
theorem IsNormalAction.compHom {π : N.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)} (h : IsNormalAction π)
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ) (hp : p) :
    IsNormalAction (ConformalNet.compHom π φ hφ hp) :=
  isNormalMap_comp (φ := φ) (π := π) hφ.normal h

/-- Restriction passes to composed actions when the square of the maps commutes. -/
theorem RestrictsTo.compHom {π : N.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)} {f : M.Elements →ₗ[ℂ] N.Elements}
    {ρ : M.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)} (h : RestrictsTo π f ρ) {ψ : N'.Elements →ₗ[ℂ] N.Elements}
    (hψ : IsOrientedHom p ψ) (hp : p) {φ : M'.Elements →ₗ[ℂ] M.Elements} (hφ : IsOrientedHom q φ)
    (hq : q) {g : M'.Elements →ₗ[ℂ] N'.Elements} (hg : ∀ x, ψ (g x) = f (φ x)) :
    RestrictsTo (ConformalNet.compHom π ψ hψ hp) g (ConformalNet.compHom ρ φ hφ hq) :=
  fun x => (congrArg π (hg x)).trans (h (φ x))

/-- Composed actions commute with each other when the actions do. -/
theorem ActionsCommute.compHom {π : M.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)}
    {ρ : N.Elements →⋆ₐ[ℂ] (V →L[ℂ] V)} (h : ActionsCommute π ρ)
    {φ : M'.Elements →ₗ[ℂ] M.Elements} (hφ : IsOrientedHom p φ) (hp : p)
    {ψ : N'.Elements →ₗ[ℂ] N.Elements} (hψ : IsOrientedHom q ψ) (hq : q) :
    ActionsCommute (ConformalNet.compHom π φ hφ hp) (ConformalNet.compHom ρ ψ hψ hq) :=
  fun x y => h (φ x) (ψ y)

end ConformalNet
