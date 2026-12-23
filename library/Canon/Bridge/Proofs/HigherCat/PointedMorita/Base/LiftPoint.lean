import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Points of homotopy fibre products

A commuting square with a point at its corner is a point of the homotopy fibre product of the two
other sides, and maps of homotopy fibre products respect this.

## Main results

* `HigherCat.Bridge.hoPullback.map_app_yonedaEquiv_lift`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- A map of homotopy fibre products on a point given by a commuting square. -/
theorem hoPullback.map_app_yonedaEquiv_lift {A₁ B₁ C₁ A₂ B₂ C₂ : SSet.{u}} {f : A₁ ⟶ C₁}
    {g : B₁ ⟶ C₁} {f' : A₂ ⟶ C₂} {g' : B₂ ⟶ C₂} {α : A₁ ⟶ A₂} {β : B₁ ⟶ B₂} {γ : C₁ ⟶ C₂}
    {h₁ : f ≫ γ = α ≫ f'} {h₂ : g ≫ γ = β ≫ g'} {a : Δ[0] ⟶ A₁} {b : Δ[0] ⟶ B₁}
    {w : a ≫ f = b ≫ g} {a' : Δ[0] ⟶ A₂} {b' : Δ[0] ⟶ B₂} {w' : a' ≫ f' = b' ≫ g'}
    (ea : a ≫ α = a') (eb : b ≫ β = b') :
    (hoPullback.map α β γ h₁ h₂).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift w)) =
      SSet.yonedaEquiv (hoPullback.lift w') :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    ((hoPullback.lift_map w α β γ h₁ h₂).trans (hoPullback.lift_congr _ ea eb)))

end HigherCat.Bridge
