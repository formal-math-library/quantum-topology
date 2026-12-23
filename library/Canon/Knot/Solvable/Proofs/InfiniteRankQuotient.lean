/-
The quotient of two steps of the solvable filtration from an independent family of knots.
-/
import Canon.Knot.Solvable.Proofs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Infinite rank of a quotient of the filtration from an independent family

The classes of the `(n)`-solvable and of the `(n.5)`-solvable knots form subgroups of the
concordance group.  A sequence of `(n)`-solvable knots no non-trivial combination of which is
`(n.5)`-solvable spans a free abelian subgroup of infinite rank of the quotient.

## Main results

* `TopologicalFour.InfiniteRank.solvable_quotient_of_independent`: the reduction of the theorem
  to such a sequence.
* `TopologicalFour.InfiniteRank.independent_of_forall_pos`: it is enough to exclude combinations
  with a positive coefficient at a chosen knot.
-/

open scoped Manifold
open Metric Knot

noncomputable section

namespace TopologicalFour.InfiniteRank

/-- A combination of the classes of a sequence lies in a subgroup only trivially as soon as none
with a positive coefficient does. -/
theorem independent_of_forall_pos {G : Type*} [AddCommGroup G] (F : AddSubgroup G) (x : ℕ → G)
    (h : ∀ (l : ℕ →₀ ℤ) (j : ℕ), 0 < l j → (l.sum fun i a => a • x i) ∉ F)
    (l : ℕ →₀ ℤ) (hl : (l.sum fun i a => a • x i) ∈ F) : l = 0 := by
  ext j
  rcases lt_trichotomy (l j) 0 with hj | hj | hj
  · refine absurd ?_ (h (-l) j (by simpa using hj))
    rw [Finsupp.sum_neg_index (fun i => zero_smul ℤ (x i))]
    simp only [neg_smul, Finsupp.sum_neg]
    exact F.neg_mem hl
  · exact hj
  · exact absurd hl (h l j hj)

/-- **The reduction to an independent sequence.** If some sequence of `(n)`-solvable knots has no
combination with a positive coefficient in the classes of the `(n.5)`-solvable knots, the quotient of the two
subgroups has infinite rank and contains a free abelian group of countably infinite rank. -/
theorem solvable_quotient_of_independent (n : ℕ)
    (J : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hJ : ∀ j, IsSolvable (2 * n) (J j))
    (hpos : ∀ (G : Type) [AddCommGroup G]
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G), IsConcordanceGroup G c →
      ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1), IsSolvable (2 * n + 1) K →
        ∀ (l : ℕ →₀ ℤ) (i : ℕ), 0 < l i → (l.sum fun j a => a • c (J j)) ≠ c K) :
    (∀ (m : ℕ) (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      m = 2 * n ∨ m = 2 * n + 1 → Concordant K J → (IsSolvable m K ↔ IsSolvable m J)) ∧
    ∃ (G : Type) (_ : AddCommGroup G) (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c ∧ ∃ F F' : AddSubgroup G,
      (F : Set G) = c '' {K | IsSolvable (2 * n) K} ∧
      (F' : Set G) = c '' {K | IsSolvable (2 * n + 1) K} ∧
      F' ≤ F ∧ Cardinal.aleph0 ≤ Module.rank ℤ (F ⧸ F'.addSubgroupOf F) ∧
      ∃ e : (ℕ →₀ ℤ) →+ F ⧸ F'.addSubgroupOf F, Function.Injective e := by
  obtain ⟨hinv, G, inst, c, hc, S, hS, hanti⟩ := exists_solvable_filtration_proved
  have hsymm : ∀ {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      Concordant K K' → Concordant K' K :=
    fun h => (hc.eq_iff_concordant _ _).1 ((hc.eq_iff_concordant _ _).2 h).symm
  refine ⟨fun m K K' _ h => ⟨fun hK => hinv m K K' hK h, fun hK => hinv m K' K hK (hsymm h)⟩,
    G, inst, c, hc, S (2 * n), S (2 * n + 1), hS _, hS _, hanti _, ?_⟩
  have hmem : ∀ j, c (J j) ∈ S (2 * n) := fun j => by
    rw [← SetLike.mem_coe, hS]
    exact ⟨J j, hJ j, rfl⟩
  let g : (ℕ →₀ ℤ) →ₗ[ℤ] S (2 * n) ⧸ (S (2 * n + 1)).addSubgroupOf (S (2 * n)) :=
    Finsupp.linearCombination ℤ fun j => QuotientAddGroup.mk (⟨c (J j), hmem j⟩ : S (2 * n))
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun l hl => ?_
    have hl' : g l = QuotientAddGroup.mk
        (l.sum fun j a => a • (⟨c (J j), hmem j⟩ : S (2 * n))) := by
      simp only [g, Finsupp.linearCombination_apply]
      exact (map_finsuppSum (QuotientAddGroup.mk'
        ((S (2 * n + 1)).addSubgroupOf (S (2 * n)))) l _).symm
    rw [hl', QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hl
    refine independent_of_forall_pos (S (2 * n + 1)) (fun j => c (J j)) (fun l i hi hmem' => ?_) l ?_
    · rw [← SetLike.mem_coe, hS] at hmem'
      obtain ⟨K, hK, hKc⟩ := hmem'
      exact hpos G c hc K hK l i hi hKc.symm
    · rw [← AddSubgroup.subtype_apply, map_finsuppSum] at hl
      exact hl
  refine ⟨?_, g.toAddMonoidHom, hg⟩
  have h := LinearMap.rank_le_of_injective g hg
  simpa using h

end TopologicalFour.InfiniteRank

end
