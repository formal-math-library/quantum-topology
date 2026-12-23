import Canon.Bridge.Proofs.HigherCat.HomotopyPullback
import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.HigherCat.CompleteSegalSpace

/-!
# Segal spaces and complete Segal spaces in the two parts of the library

A Segal space, or complete Segal space, of the library `Canon.SimplicialSpace` is one of the
library `HigherCat`.

## Main results

* `HigherCat.Bridge.isSegalSpace_of_canon`
* `HigherCat.Bridge.invertibleEdges_eq`: the two spaces of invertible edges are equal.
* `HigherCat.Bridge.isCompleteSegalSpace_of_canon`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {X : SimplicialObject SSet.{u}}

/-- The two notations for the front part of a simplex agree. -/
theorem frontIncl_eq (m l : ℕ) :
    Canon.SimplicialSpace.frontIncl m l =
      SimplexCategory.subinterval (n := m + l) 0 m (by omega) := by
  ext i
  rfl

/-- The two notations for the back part of a simplex agree. -/
theorem backIncl_eq (m l : ℕ) :
    Canon.SimplicialSpace.backIncl m l = SimplexCategory.subinterval (n := m + l) m l le_rfl := by
  ext i
  exact Nat.add_comm m i.val

/-- A Segal space of the first definition is one of the second. -/
theorem isSegalSpace_of_canon (h : Canon.SimplicialSpace.IsSegalSpace X) : IsSegalSpace X := by
  refine ⟨fun n => h.isKan _, fun m l => ?_⟩
  have := h.isKan (op ⦋0⦌)
  have := h.isKan (op ⦋m⦌)
  have := h.isKan (op ⦋l⦌)
  have hp := isHomotopyPullback_of_canon (h.segal m l)
  rwa [frontIncl_eq, backIncl_eq] at hp

/-- The spaces of invertible edges of the two parts of the library are equal. -/
theorem invertibleEdges_eq (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) :
    Canon.SimplicialSpace.invertibleEdges X = invSpace X := by
  ext l s
  refine forall_congr' fun i => ⟨?_, fun hs => ⟨_, rfl, (isInvertibleEdge_iff hX _).2 hs⟩⟩
  rintro ⟨f, hf, hi⟩
  exact (isInvertible_congr_of_π₀_mk_eq hX hf).1 ((isInvertibleEdge_iff hX f).1 hi)

/-- A complete Segal space of the first definition is one of the second. -/
theorem isCompleteSegalSpace_of_canon (h : Canon.SimplicialSpace.IsCompleteSegalSpace X) :
    IsCompleteSegalSpace X := by
  refine ⟨isSegalSpace_of_canon h.toIsSegalSpace, ?_⟩
  have key : ∀ (A B : (X _⦋1⦌).Subcomplex) (hA : SSet.Subcomplex.range (X.σ 0) ≤ A)
      (hB : SSet.Subcomplex.range (X.σ 0) ≤ B), A = B →
      IsWeakEquivalence (SSet.Subcomplex.lift (X.σ 0) hA) →
      IsWeakEquivalence (SSet.Subcomplex.lift (X.σ 0) hB) := by
    rintro A _ hA hB rfl hw
    exact hw
  exact key _ _ _ _ (invertibleEdges_eq fun m => h.isKan _)
    ((isWeakEquivalence_iff _).1 h.complete)

end HigherCat.Bridge
