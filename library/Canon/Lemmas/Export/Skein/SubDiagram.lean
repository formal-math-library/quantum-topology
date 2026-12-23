/-
Diagrams without crossings that consist of some of the curves of another.
-/
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Some of the curves of a diagram without crossings

A family of closed curves of period one has no crossings when two parameters give the same point
only on one curve and when they differ by an integer.  If two such families in a Hausdorff space
are given, and the points of the second are those of some curves of the first, then the second
consists of these curves, numbered and parametrised otherwise.

## Main results

* `Export.iUnion_range_eq_iff_exists_equiv`: the curves correspond.
* `Export.add_ncard_eq_of_equiv`: their number.
-/

open Set

namespace Export

variable {F : Type*} [TopologicalSpace F] [T2Space F] {n n' : ℕ} {γ : Fin n → ℝ → F}
  {γ' : Fin n' → ℝ → F}

/-- **The curves left over are curves of the diagram.**  A diagram without crossings has the points
of the curves of `γ` with index in `A` if and only if it consists of these curves. -/
theorem iUnion_range_eq_iff_exists_equiv (hc : ∀ i, Continuous (γ i))
    (hp : ∀ i, Function.Periodic (γ i) 1)
    (hγ : ∀ i i' t t', γ i t = γ i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    (hc' : ∀ i, Continuous (γ' i)) (hp' : ∀ i, Function.Periodic (γ' i) 1)
    (hγ' : ∀ i i' t t', γ' i t = γ' i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k) (A : Set (Fin n)) :
    ⋃ i, range (γ' i) = ⋃ i ∈ A, range (γ i) ↔
      ∃ σ : Fin n' ≃ A, ∀ i, range (γ' i) = range (γ (σ i)) := by
  refine ⟨fun h => ?_, fun ⟨σ, hσ⟩ => ?_⟩
  · refine FinitePieces.exists_equiv (D := fun i : A => range (γ i))
      (fun i => isConnected_range (hc' i))
      (fun i => ((hp' i).compact_of_continuous one_ne_zero (hc' i)).isClosed) ?_
      (fun i => isConnected_range (hc i))
      (fun i => ((hp i).compact_of_continuous one_ne_zero (hc i)).isClosed) ?_
      (h.trans (biUnion_eq_iUnion _ _))
    · rintro i j hij
      refine disjoint_left.2 ?_
      rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
      exact hij (hγ' _ _ _ _ ht').1.symm
    · rintro i j hij
      refine disjoint_left.2 ?_
      rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
      exact hij (Subtype.ext (hγ _ _ _ _ ht').1.symm)
  · rw [biUnion_eq_iUnion, ← σ.surjective.iUnion_comp fun i : A => range (γ i)]
    exact iUnion_congr hσ

/-- The number of curves left over. -/
theorem add_ncard_eq_of_equiv {A : Set (Fin n)} (σ : Fin n' ≃ ↥Aᶜ) : n' + A.ncard = n := by
  have h := Set.ncard_add_ncard_compl A
  rw [← Nat.card_coe_set_eq Aᶜ, ← Nat.card_congr σ, Nat.card_fin, Nat.card_fin] at h
  omega

end Export
