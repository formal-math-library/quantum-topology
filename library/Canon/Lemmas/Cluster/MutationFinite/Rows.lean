import Canon.Lemmas.Cluster.MutationFinite.Basic

/-!
# Mutation of matrices given by lists of rows

Square integer matrices given by their lists of rows, for the computations that the kernel checks:
their mutations and the comparison with mutation of matrices.
-/

namespace Cluster.Quiv

/-- The entry of a list of rows, zero outside. -/
def entryAt (M : List (List ℤ)) (i j : ℕ) : ℤ := (M.getD i []).getD j 0

/-- The list of the rows of a matrix of size `n` given by a function. -/
def tabulate (n : ℕ) (f : ℕ → ℕ → ℤ) : List (List ℤ) :=
  (List.range n).map fun i => (List.range n).map (f i)

/-- The square matrix of size `n` with the given rows. -/
def ofRows (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => entryAt M i j

/-- The entries of a tabulated matrix are the values of the function. -/
theorem entryAt_tabulate {n : ℕ} (f : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    entryAt (tabulate n f) i j = f i j := by
  simp [entryAt, tabulate, hi, hj]

/-- Evaluation of a matrix given by rows. -/
theorem ofRows_apply (n : ℕ) (M : List (List ℤ)) (i j : Fin n) :
    ofRows n M i j = entryAt M i j := rfl

/-- The absolute value as the cast of the natural absolute value, which the kernel computes
quickly. -/
def absInt (x : ℤ) : ℤ := (x.natAbs : ℤ)

/-- The mutation at `k` of a matrix of size `n` given by rows. -/
def mutateRows (n : ℕ) (M : List (List ℤ)) (k : ℕ) : List (List ℤ) :=
  tabulate n fun i j =>
    if i = k ∨ j = k then -entryAt M i j
    else entryAt M i j +
      (absInt (entryAt M i k) * entryAt M k j + entryAt M i k * absInt (entryAt M k j)) / 2

/-- Successive mutations of a matrix given by rows, the first listed index first. -/
def mutateRowsList (n : ℕ) (M : List (List ℤ)) (ks : List ℕ) : List (List ℤ) :=
  ks.foldl (mutateRows n) M

/-- Mutation of rows is mutation of the matrix. -/
theorem ofRows_mutateRows (n : ℕ) (M : List (List ℤ)) (k : Fin n) :
    ofRows n (mutateRows n M k) = matrixMutation id (ofRows n M) k := by
  ext i j
  simp only [ofRows_apply, mutateRows, entryAt_tabulate _ i.isLt j.isLt, matrixMutation,
    Matrix.of_apply, id, absInt, Int.natCast_natAbs, Fin.ext_iff]

/-- Successive mutations of rows give a matrix reached by mutations. -/
theorem reach_ofRows_mutateRowsList {n : ℕ} (M : List (List ℤ)) (ks : List ℕ)
    (h : ∀ k ∈ ks, k < n) : Reach (ofRows n M) (ofRows n (mutateRowsList n M ks)) := by
  induction ks generalizing M with
  | nil => exact Reach.refl _
  | cons k ks ih =>
    have hk : k < n := h k (by simp)
    refine (Reach.step (ofRows n M) ⟨k, hk⟩).trans ?_
    rw [← ofRows_mutateRows]
    exact ih _ fun l hl => h l (by simp [hl])

end Cluster.Quiv
