/-
Lemmas only: curves whose closed components lie apart.
-/
import Canon.Lemmas.BareCurves.Value.Basic

/-!
# Curves with closed components in another open set

## Main definition

* `BareCurves.IsSeparated σ J i 𝒜 U₁ U₂`: the closed components of the curves lie in `U₁` and the
  others in `U₂`.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}

/-- For the curves with a class in `𝒜` that are holomorphic for `J`, or for structures nearby, the
closed components lie in the open set `U₁` and the other components in the open set `U₂`. -/
structure IsSeparated (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) (i : M → X)
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)) (U₁ U₂ : Set X) :
    Prop where
  isOpen_left : IsOpen U₁
  isOpen_right : IsOpen U₂
  nonempty_left : U₁.Nonempty
  nonempty_right : U₂.Nonempty
  isCompact_closure : IsCompact (closure (U₁ ∪ U₂))
  disjoint : Disjoint U₁ U₂
  disjoint_range : Disjoint U₁ (range i)
  exists_left : ∃ K ⊆ U₁, IsCompact K ∧ ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
    (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) → (∀ p, u.toFun p ∈ closure U₁) → ∀ p, u.toFun p ∈ K
  exists_right : ∃ K ⊆ U₂, IsCompact K ∧ ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
    (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) → (∀ p, u.toFun p ∈ closure U₂) → ∀ p, u.toFun p ∈ K
  exists_union : ∃ K ⊆ U₁ ∪ U₂, IsCompact K ∧ ∀ u : BareMap (range i),
    u.IsHolomorphic (fun _ => J) → (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) → ∀ p, u.toFun p ∈ K
  exists_near : ∀ n : ℤ, ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
    (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      n ≤ eulerCharacteristic u.carrier → (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) →
        (∀ p, u.toFun p ∈ U₁ ∪ U₂) ∧ (u ∈ BareMap.reduced (range i) → ∀ p, u.toFun p ∈ U₂)
  exists_reduced : ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
    (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      (∀ p, u.toFun p ∈ U₂) → u ∈ BareMap.reduced (range i)

end BareCurves
