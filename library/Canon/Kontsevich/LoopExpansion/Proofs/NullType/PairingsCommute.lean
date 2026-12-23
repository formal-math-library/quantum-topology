import Canon.Kontsevich.LoopExpansion.Proofs.NullType.AllPairings
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PartialPairing

/-!
# Pairing with a fixed class commutes with joining in all pairings

Joining some legs of a graph and pairing some others with a fixed class are done in either order.

## Main results

* `SkeinStructure.NullType.partialPairCls_joinLegsCls`.
* `SkeinStructure.NullType.partialPairCls_joinAllPairings`: the same for all pairings.
-/

noncomputable section

namespace SkeinStructure.NullType

open Canon.FiniteType Canon.FiniteType.LeggedGraph

attribute [local instance] LeggedGraph.LegPairing.fintype

variable {R : Type} [CommRing R] {A J L L' : Type} [Fintype A] [Fintype J] [Fintype L] [Fintype L']

/-- The names `A ⊕ (J ⊕ L')` of the legs when `L` splits as `A ⊕ L'`. -/
def bringForward (e : L ≃ A ⊕ L') : J ⊕ L ≃ A ⊕ (J ⊕ L') :=
  (((Equiv.refl J).sumCongr e).trans (Equiv.sumAssoc J A L').symm).trans
    (((Equiv.sumComm J A).sumCongr (Equiv.refl L')).trans (Equiv.sumAssoc A J L'))

/-- Pairing with a fixed class commutes with joining other legs. -/
theorem partialPairCls_joinLegsCls {σ : Equiv.Perm J} (hσ : Function.Involutive σ)
    (hne : ∀ j, σ j ≠ j) (c : R) (w : LeggedSpace R A) (e : L ≃ A ⊕ L')
    (u : LeggedSpace R (J ⊕ L)) :
    partialPairCls c w (mapLegsCls R e (joinLegsCls R c hσ hne u)) =
      joinLegsCls R c hσ hne (partialPairCls c w (mapLegsCls R (bringForward e) u)) := by
  simp only [partialPairCls, LinearMap.compr₂_apply]
  rw [← joinLegsCls_mapLegsCls c hσ hne hσ hne (Equiv.refl J) e (fun _ => rfl) u,
    unionCls_comm (joinLegsCls R c hσ hne _) w, unionCls_joinLegsCls,
    ← joinLegsCls_mapLegsCls c hσ hne hσ hne (Equiv.refl J) _ (fun _ => rfl),
    ← joinLegsCls_mapLegsCls c hσ hne hσ hne (Equiv.refl J) _ (fun _ => rfl),
    joinLegsCls_compose, joinLegsCls_compose]
  refine (((joinLegsCls_mapLegsCls c
    (sumCongr_involutive.2 ⟨hσ, sumComm_involutive⟩) (sumCongr_ne hne sumComm_ne)
    (sumCongr_involutive.2 ⟨sumComm_involutive, hσ⟩) (sumCongr_ne sumComm_ne hne)
    (Equiv.sumComm J (A ⊕ A)) (Equiv.refl L') (by rintro (j | a | a) <;> rfl) _).trans
      (mapLegsCls_refl _)).symm).trans (congrArg _ ?_)
  rw [unionCls_comm (mapLegsCls R (bringForward e) u) w, unionCls_mapLegsCls_left,
    unionCls_mapLegsCls_left, mapLegsCls_trans, mapLegsCls_trans, mapLegsCls_trans,
    mapLegsCls_trans, mapLegsCls_trans, mapLegsCls_trans, mapLegsCls_trans, mapLegsCls_trans]
  refine congrArg (fun ε => mapLegsCls R ε (unionCls R u w)) (Equiv.ext ?_)
  rintro ((j | l) | a)
  · rfl
  · simp [bringForward]
    rcases e l with a | l' <;> rfl
  · rfl

/-- Pairing with a fixed class commutes with joining in all pairings. -/
theorem partialPairCls_joinAllPairings (c : R) (w : LeggedSpace R A) (e : L ≃ A ⊕ L')
    (u : LeggedSpace R (J ⊕ L)) :
    partialPairCls c w (mapLegsCls R e (joinAllPairings R J L c u)) =
      joinAllPairings R J L' c (partialPairCls c w (mapLegsCls R (bringForward e) u)) := by
  simp only [joinAllPairings_apply, map_sum, partialPairCls_joinLegsCls]

end SkeinStructure.NullType

end
