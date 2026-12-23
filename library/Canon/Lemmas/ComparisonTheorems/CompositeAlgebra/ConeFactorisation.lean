import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConePushforward
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.OperadicCriterion

/-!
# Weak operadic colimits and factorisations of cones

A cone of active morphisms in `C` factors as an active pushforward followed by a cone in the fibre
over the corolla.  It is a weak operadic colimit if and only if the latter is a colimit.

## Main results

* `ComparisonTheorems.CompositeAlgebra.FactorsThrough.isUnderlyingPushforward`
* `ComparisonTheorems.CompositeAlgebra.FactorsThrough.isWeakDeltaOperadicColimit_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C K K' : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- A cone `g` in `C` *factors through* the cone `h` in the fibre over the corolla if it is the
composite of an active pushforward and `h`. -/
def FactorsThrough (p : C ⟶ NDelta.{u} n) (g : K ⊗ Δ[1] ⟶ C)
    (h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})) : Prop :=
  ∃ G : K ⊗ Δ[2] ⟶ C, K ◁ stdSimplex.δ 1 ≫ G = g ∧
    IsActivePushforward p (K ◁ stdSimplex.δ 2 ≫ G) ∧
      K ◁ stdSimplex.δ 0 ≫ G = h ≫ (deltaUnderlying n p).ι

namespace FactorsThrough

/-- Factorisations restrict along maps of shapes. -/
theorem whiskerRight (f : K' ⟶ K) {g : K ⊗ Δ[1] ⟶ C}
    {h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})} (H : FactorsThrough p g h) :
    FactorsThrough p (f ▷ Δ[1] ≫ g) (f ▷ Δ[1] ≫ h) := by
  obtain ⟨G, rfl, h₂, h₀⟩ := H
  refine ⟨f ▷ Δ[2] ≫ G, whisker_exchange_assoc _ _ _, fun k => ?_, ?_⟩
  · rw [whisker_exchange_assoc, lift_whiskerRight_assoc, const_comp]
    exact h₂ _
  · rw [whisker_exchange_assoc, h₀, Category.assoc]

variable {F : cone K ⟶ (activePart p : SSet.{u})} {h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})}
  {x : (deltaUnderlying n p : SSet.{u}) _⦋0⦌}

/-- A cone on a nonempty shape and its factorisation have the same cone point. -/
theorem app_coneVertex (H : FactorsThrough p (pushout.inl _ _ ≫ F ≫ (activePart p).ι) h)
    (hx : ι₁ ≫ h = const x) (k : K _⦋0⦌) : (F.app _ (coneVertex K)).1 = x.1 := by
  obtain ⟨G, h₁, -, h₀⟩ := H
  have e : ι₁ ≫ pushout.inl _ _ ≫ F ≫ (activePart p).ι = ι₁ ≫ h ≫ (deltaUnderlying n p).ι := by
    rw [← h₁, ← h₀, ← reassoc_of% ι₁_whiskerLeft_δ_zero]
  rw [reassoc_of% ι₁_inl, reassoc_of% hx, const_comp, const_comp] at e
  exact (SSet.const_app_vertex _ k).symm.trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app e _) k).trans (SSet.const_app_vertex _ k))

/-- A factorisation pushes a cone forward. -/
theorem isUnderlyingPushforward (hp : InnerFibration p)
    (H : FactorsThrough p (pushout.inl _ _ ≫ F ≫ (activePart p).ι) h) (hx : ι₁ ≫ h = const x)
    (hF : (F.app _ (coneVertex K)).1 = x.1) :
    IsUnderlyingPushforward p (F ≫ (activePart p).ι) (coneDesc h x hx) := by
  obtain ⟨G, h₁, h₂, h₀⟩ := H
  exact isUnderlyingPushforward_coneDesc hp h₁ h₂ h₀ hx hF

/-- A cone of active morphisms is a weak operadic colimit if and only if the cone in the fibre over
the corolla through which it factors is a colimit. -/
theorem isWeakDeltaOperadicColimit_iff [Quasicategory C]
    (H : FactorsThrough p (pushout.inl _ _ ≫ F ≫ (activePart p).ι) h) (hx : ι₁ ≫ h = const x)
    (hF : (F.app _ (coneVertex K)).1 = x.1) :
    IsWeakDeltaOperadicColimit p F ↔ IsColimitCocone h x := by
  have hp : InnerFibration p := innerFibration_of_quasicategory_nerve p
  obtain ⟨P, hP, h₀, h₁⟩ := H.isUnderlyingPushforward hp hx hF
  rw [CompositeAlgebra.isWeakDeltaOperadicColimit_iff hP h₀ h₁, inl_coneDesc, coneDesc_coneVertex]

end FactorsThrough

end ComparisonTheorems.CompositeAlgebra
