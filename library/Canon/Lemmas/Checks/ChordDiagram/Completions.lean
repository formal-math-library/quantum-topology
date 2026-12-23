/-
The completed spaces of chord diagrams as graded completions.
-/
import Canon.Lemmas.Checks.ChordDiagram.Spaces
import Canon.ChordDiagram.CompletedSpace
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Graded completions of the spaces of chord diagrams

The graded completion of the space of chord diagrams consists of the formal infinite series of
chord diagrams, one term in every degree. Here it is shown that it is the completion for the
filtration by degree: every sequence of elements whose differences have higher and higher degrees
converges to exactly one series, and the partial sums of a series are such a sequence.

## Main results

* `Checks.Chords.existsUnique_series`: limits in the completion of a graded module.
* `Checks.Chords.existsUnique_completed`, `Checks.Chords.existsUnique_spaceCompleted`: limits in
  the completed spaces of chord diagrams.
* `Checks.Chords.completedEquiv`, `Checks.Chords.spaceCompletedEquiv`: series of drawings.
-/

open ChordDiagram

namespace Checks.Chords

variable {R : Type*} [CommRing R]

/-- The elements of a graded module with terms of degree at least `N` only. -/
def degreeFrom {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ℕ → Submodule R M) (N : ℕ) :
    Submodule R M :=
  ⨆ n, ⨆ (_ : N ≤ n), ℳ n

/-- An element has terms of degree at least `N` only when its components of lower degree vanish. -/
theorem mem_degreeFrom_iff {M : Type*} [AddCommGroup M] [Module R M] {ℳ : ℕ → Submodule R M}
    [DirectSum.Decomposition ℳ] {N : ℕ} {z : M} :
    z ∈ degreeFrom ℳ N ↔ ∀ n < N, (DirectSum.decompose ℳ z n : M) = 0 := by
  constructor
  · intro hz n hn
    have h : degreeFrom ℳ N ≤ LinearMap.ker ((ℳ n).subtype ∘ₗ DirectSum.component R ℕ _ n ∘ₗ
        (DirectSum.decomposeLinearEquiv ℳ).toLinearMap) :=
      iSup₂_le fun m hm x hx => DirectSum.decompose_of_mem_ne ℳ hx (hn.trans_le hm).ne'
    exact h hz
  · intro h
    classical
    rw [← DirectSum.sum_support_decompose ℳ z]
    refine sum_mem fun n hn => ?_
    have h1 : N ≤ n := by
      by_contra h2
      exact (DFinsupp.mem_support_iff.1 hn) (Subtype.ext (h n (not_le.1 h2)))
    exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem h1 (SetLike.coe_mem _))

/-- **The series are the completion of a graded module** for the filtration by degree: a sequence
whose steps have higher and higher degrees is approximated by the partial sums of one series. -/
theorem existsUnique_series {M : Type*} [AddCommGroup M] [Module R M] {ℳ : ℕ → Submodule R M}
    (h : DirectSum.IsInternal ℳ) {y : ℕ → M} (hy : ∀ N, y (N + 1) - y N ∈ degreeFrom ℳ N) :
    ∃! x : ∀ n, ℳ n, ∀ N, y N - ∑ n ∈ Finset.range N, (x n : M) ∈ degreeFrom ℳ N := by
  let := h.chooseDecomposition
  have hsum : ∀ (x : ∀ n, ℳ n) (N n : ℕ), n < N →
      (DirectSum.decompose ℳ (∑ m ∈ Finset.range N, (x m : M)) n : M) = x n := fun x N n hn => by
    rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
      Finset.sum_eq_single_of_mem n (Finset.mem_range.2 hn) fun m _ hm =>
        DirectSum.decompose_of_mem_ne ℳ (x m).2 hm, DirectSum.decompose_of_mem_same ℳ (x n).2]
  have hiff : ∀ x : ∀ n, ℳ n, (∀ N, y N - ∑ n ∈ Finset.range N, (x n : M) ∈ degreeFrom ℳ N) ↔
      ∀ N, ∀ n < N, DirectSum.decompose ℳ (y N) n = x n := fun x => by
    refine forall_congr' fun N => mem_degreeFrom_iff.trans (forall₂_congr fun n hn => ?_)
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, hsum x N n hn, sub_eq_zero,
      Subtype.ext_iff]
  have hstep : ∀ n N, n + 1 ≤ N →
      DirectSum.decompose ℳ (y N) n = DirectSum.decompose ℳ (y (n + 1)) n := fun n N hN => by
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      have h1 := mem_degreeFrom_iff.1 (hy N) n hN
      rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, sub_eq_zero] at h1
      exact (Subtype.ext h1).trans ih
  refine ⟨fun n => DirectSum.decompose ℳ (y (n + 1)) n, (hiff _).2 fun N n hn => hstep n N hn,
    fun x hx => funext fun n => ((hiff x).1 hx (n + 1) n n.lt_succ_self).symm⟩

variable (R)

/-- The series of framed chord diagrams are the completion of the space of chord diagrams for the
filtration by the number of chords. -/
theorem existsUnique_spaceCompleted {k : ℕ} {y : ℕ → Space R k}
    (hy : ∀ N, y (N + 1) - y N ∈ degreeFrom (Space.degree R k) N) :
    ∃! x : Space.Completed R k, ∀ N,
      y N - ∑ n ∈ Finset.range N, x.term n ∈ degreeFrom (Space.degree R k) N :=
  existsUnique_series (isInternal_space R k) hy

/-- The series of unframed chord diagrams are the completion of the space of unframed chord
diagrams for the filtration by the number of chords. -/
theorem existsUnique_completed {k : ℕ} {y : ℕ → ReducedSpace R k}
    (hy : ∀ N, y (N + 1) - y N ∈ degreeFrom (ReducedSpace.degree R k) N) :
    ∃! x : Completed R k, ∀ N,
      y N - ∑ n ∈ Finset.range N, x.term n ∈ degreeFrom (ReducedSpace.degree R k) N :=
  existsUnique_series (isInternal_reduced R k) hy

/-- Series of framed chord diagrams are series of combinations of drawings modulo relations. -/
noncomputable def spaceCompletedEquiv (k : ℕ) :
    (∀ n, (Drawing k n →₀ R) ⧸ relations R k n) ≃ₗ[R] Space.Completed R k :=
  LinearEquiv.piCongrRight fun n => spaceEquiv R k n

/-- Series of unframed chord diagrams are series of combinations of drawings modulo relations. -/
noncomputable def completedEquiv (k : ℕ) :
    (∀ n, (Drawing k n →₀ R) ⧸ framingRelations R k n) ≃ₗ[R] Completed R k :=
  LinearEquiv.piCongrRight fun n => reducedEquiv R k n

end Checks.Chords
