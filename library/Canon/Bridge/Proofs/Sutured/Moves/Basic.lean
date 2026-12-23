/-
Sides of heights in the interior and their moves by flows with compact support.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# Sides and compactly supported moves

The surface of a diagram is followed through its lower side in a model of the interior.  Such
sides are changed by bends (`Bridge.Stable.IsBend`) and by flows of fields with compact support,
which leave a neighbourhood of the boundary alone.

## Main definitions

* `Sutured.Moves.lowerSide ι f`: the points of the model at negative height.
* `Sutured.Moves.IsCompactlyMovable U V`: flows with compact support carry `U` onto `V`.

## Main results

* `Sutured.Moves.IsCompactlyMovable.exists_compact`: moved sets agree off a compact set.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon

variable {M : Type*} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P]

/-- The points of the model whose image has negative height. -/
def lowerSide (ι : P → M) (f : M → ℝ) : Set P := {y | f (ι y) < 0}

/-- A finite chain of times-one maps of flows with compact support carries `U` onto `V`. -/
def IsCompactlyMovable (U V : Set P) : Prop :=
  Relation.ReflTransGen (fun A B => ∃ (ψ : ℝ → P → P) (Y : P → EuclideanSpace ℝ (Fin 3))
    (K : Set P), ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) P)) ∧
      IsFlowOf ψ Y ∧ IsCompact K ∧ (∀ x ∉ K, Y x = 0) ∧ ψ 1 '' A = B) U V

namespace IsCompactlyMovable

variable {U V : Set P}

/-- Being moved with compact support is symmetric: the reversed flows move back. -/
theorem symm (h : IsCompactlyMovable U V) : IsCompactlyMovable V U := by
  refine Relation.ReflTransGen.head_induction_on h .refl fun {A B} hAB _ hBV => hBV.tail ?_
  obtain ⟨ψ, Y, K, hY, hψ, hK, hYK, rfl⟩ := hAB
  refine ⟨fun t => ψ (-t), fun x => -Y x, K, hY.neg_section, hψ.reverse, hK,
    fun x hx => by simp [hYK x hx], ?_⟩
  rw [image_image]
  simp [hψ.neg_apply]

/-- A move with compact support is a move. -/
theorem isFlowMovable (h : IsCompactlyMovable U V) : IsFlowMovable 3 U V :=
  Relation.ReflTransGen.mono (fun _ _ ⟨ψ, Y, _, hY, hψ, _, _, h⟩ => ⟨ψ, Y, hY, hψ, h⟩) _ _ h

variable [T2Space P]

/-- Sets moved into one another with compact support agree off a compact set. -/
theorem exists_compact (h : IsCompactlyMovable U V) :
    ∃ K : Set P, IsCompact K ∧ ∀ x ∉ K, (x ∈ U ↔ x ∈ V) := by
  induction h with
  | refl => exact ⟨∅, isCompact_empty, fun _ _ => Iff.rfl⟩
  | tail _ hs ih =>
    obtain ⟨K₀, hK₀, h₀⟩ := ih
    obtain ⟨ψ, Y, K, hY, hψ, hK, hYK, rfl⟩ := hs
    refine ⟨K₀ ∪ K, hK₀.union hK, fun x hx => (h₀ x fun h => hx (.inl h)).trans ?_⟩
    have hfix : ∀ t, ψ t x = x :=
      hψ.eq_self_of_field_eq_zero hY (hYK x fun h => hx (.inr h))
    refine ⟨fun h' => ⟨x, h', hfix 1⟩, fun ⟨y, hy, hyx⟩ => ?_⟩
    have : y = x := by
      rw [← hψ.neg_apply 1 y, hyx]
      exact hfix (-1)
    exact this ▸ hy

end IsCompactlyMovable

end Sutured.Moves
