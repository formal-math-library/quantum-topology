import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Point

/-!
# Families of numbers as sums of weights

Every finite family of numbers in the unit interval consists of sums of the weights of a point of a
simplex from some vertex on. So the cube is a quotient of a finite union of simplices.

## Main results

* `ComplementaryLemmas.exists_upperWeight_eq`
-/

open Finset Function
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {N : ℕ}

theorem upperWeight_last (t : stdSimplex ℝ (Fin (N + 1))) :
    upperWeight t (Fin.last N) = t (Fin.last N) := by
  rw [upperWeight, show univ.filter (Fin.last N ≤ ·) = {Fin.last N} by
    ext i; simp [Fin.last_le_iff], sum_singleton]

theorem upperWeight_castSucc (t : stdSimplex ℝ (Fin (N + 1))) (j : Fin N) :
    upperWeight t j.castSucc = t j.castSucc + upperWeight t j.succ := by
  rw [upperWeight, upperWeight, ← sum_insert (f := fun i => t i)
    (by simp)]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
    Fin.val_castSucc]
  omega

/-- A decreasing family of numbers consists of the sums of the weights of a point. -/
theorem exists_upperWeight_succ_eq {v : Fin N → I} (hv : Antitone v) :
    ∃ t : stdSimplex ℝ (Fin (N + 1)), ∀ j : Fin N, upperWeight t j.succ = v j := by
  let w : ℕ → ℝ := fun j => match j with
    | 0 => 1
    | j + 1 => if h : j < N then v ⟨j, h⟩ else 0
  have hw (j : ℕ) : w (j + 1) ≤ w j := by
    cases j with
    | zero =>
      change (if h : 0 < N then (v ⟨0, h⟩ : ℝ) else 0) ≤ 1
      split_ifs
      exacts [(v _).2.2, zero_le_one]
    | succ j =>
      change (if h : j + 1 < N then (v ⟨j + 1, h⟩ : ℝ) else 0) ≤
        if h : j < N then (v ⟨j, h⟩ : ℝ) else 0
      split_ifs with h h'
      · exact hv (Fin.mk_le_mk.2 (Nat.le_succ j))
      · omega
      · exact (v _).2.1
      · exact le_rfl
  have hN : w (N + 1) = 0 := dif_neg (lt_irrefl N)
  let t : stdSimplex ℝ (Fin (N + 1)) := ⟨fun j => w j - w (j + 1), fun j => sub_nonneg.2 (hw j), by
    rw [Fin.sum_univ_eq_sum_range (fun j => w j - w (j + 1)), sum_range_sub', hN, sub_zero]⟩
  have ht (j : Fin (N + 1)) : upperWeight t j = w j := by
    induction j using Fin.reverseInduction with
    | last =>
      rw [upperWeight_last]
      change w N - w (N + 1) = w N
      rw [hN, sub_zero]
    | cast j ih =>
      rw [upperWeight_castSucc, ih]
      exact sub_add_cancel _ _
  exact ⟨t, fun j => (ht _).trans (dif_pos j.2)⟩

/-- Every finite family of numbers consists of sums of the weights of a point. -/
theorem exists_upperWeight_eq {ι : Type} [Fintype ι] (u : ι → I) :
    ∃ (pos : ι → Fin (Fintype.card ι + 1)) (t : stdSimplex ℝ (Fin (Fintype.card ι + 1))),
      ∀ i, upperWeight t (pos i) = u i := by
  let e := Fintype.equivFin ι
  let f : Fin (Fintype.card ι) → Iᵒᵈ := fun j => OrderDual.toDual (u (e.symm j))
  obtain ⟨t, ht⟩ := exists_upperWeight_succ_eq (v := OrderDual.ofDual ∘ f ∘ Tuple.sort f)
    fun i j hij => Tuple.monotone_sort f hij
  refine ⟨fun i => ((Tuple.sort f).symm (e i)).succ, t, fun i => (ht _).trans ?_⟩
  simp [f]

end ComplementaryLemmas
