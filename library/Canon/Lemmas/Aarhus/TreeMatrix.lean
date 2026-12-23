/-
Framed trees of meridians: their matrices.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Fintype.BigOperators

/-!
# The linking matrix of a tree

A tree on `N + 1` vertices is given by the parent of every vertex but the first, a vertex with a
smaller number. Its matrix has the framings on the diagonal and `1` at the pairs of a vertex and
its parent: it is the linking matrix of the link in which every component is a meridian of its
parent.

## Main definitions and results

* `Aarhus.parentOf`, `Aarhus.treeMatrix`: the parents and the matrix.
* `Aarhus.treeMatrix_forest`: every vertex has at most one smaller neighbour.
* `Aarhus.prod_treeMatrix_neighbours`: the pairs of neighbours.
-/

noncomputable section

namespace Aarhus

open Matrix

variable {N : ℕ}

/-- The parent of the vertex `j + 1`, as a vertex. -/
def parentOf (par : (j : Fin N) → Fin (j.val + 1)) (j : Fin N) : Fin (N + 1) :=
  Fin.castLE (Nat.succ_le_succ j.isLt.le) (par j)

/-- A parent comes before its child. -/
theorem parentOf_lt_succ (par : (j : Fin N) → Fin (j.val + 1)) (j : Fin N) :
    parentOf par j < j.succ :=
  Fin.lt_def.2 (par j).isLt

/-- The matrix of a tree with the framings `a`. -/
def treeMatrix (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  Matrix.of fun u v => if u = v then a u
    else if ∃ j, (j.succ = u ∧ parentOf par j = v) ∨ (j.succ = v ∧ parentOf par j = u) then 1
    else 0

variable (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ)

/-- The diagonal. -/
theorem treeMatrix_apply_self (u : Fin (N + 1)) : treeMatrix par a u u = a u := if_pos rfl

/-- The matrix is symmetric. -/
theorem treeMatrix_isSymm : (treeMatrix par a).IsSymm := by
  refine Matrix.IsSymm.ext fun u v => ?_
  by_cases h : u = v
  · subst h; rfl
  · simp only [treeMatrix, Matrix.of_apply, if_neg h, if_neg (Ne.symm h)]
    exact if_congr (exists_congr fun j => or_comm) rfl rfl

/-- An entry below the diagonal is one at the parent and zero elsewhere. -/
theorem treeMatrix_succ_of_lt (j : Fin N) {v : Fin (N + 1)} (hv : v < j.succ) :
    treeMatrix par a j.succ v = if v = parentOf par j then 1 else 0 := by
  simp only [treeMatrix, Matrix.of_apply, if_neg hv.ne']
  by_cases h : v = parentOf par j
  · rw [if_pos h, if_pos ⟨j, Or.inl ⟨rfl, h.symm⟩⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨i, ⟨hi, hp⟩ | ⟨hi, hp⟩⟩
    · exact h (Fin.succ_injective _ hi ▸ hp).symm
    · exact absurd ((hp ▸ parentOf_lt_succ par i : j.succ < i.succ).trans_eq hi) hv.le.not_gt

/-- Every vertex has at most one smaller neighbour. -/
theorem treeMatrix_forest (u v w : Fin (N + 1)) (hv : v < u) (hw : w < u)
    (h : treeMatrix par a u v ≠ 0) (h' : treeMatrix par a u w ≠ 0) : v = w := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 ((Fin.zero_le v).trans_lt hv))
  rw [treeMatrix_succ_of_lt par a j hv] at h
  rw [treeMatrix_succ_of_lt par a j hw] at h'
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h h'
  rw [h, h']

/-- The pairs of neighbours: there are `N` of them. -/
theorem prod_treeMatrix_neighbours {M : Type*} [CommMonoid M] (f : ℤ → M) (h0 : f 0 = 1) :
    ∏ u, ∏ v ∈ Finset.Iio u, f (treeMatrix par a u v) = f 1 ^ N := by
  rw [Fin.prod_univ_succ, show Finset.Iio (0 : Fin (N + 1)) = ∅ from
    Finset.eq_empty_of_forall_notMem fun v h => absurd (Finset.mem_Iio.1 h) (Fin.not_lt_zero v),
    Finset.prod_empty, one_mul]
  have h1 : ∀ j : Fin N, ∏ v ∈ Finset.Iio j.succ, f (treeMatrix par a j.succ v) = f 1 := by
    intro j
    rw [Finset.prod_eq_single (parentOf par j) (fun v hv hne => ?_)
      (fun h => absurd (Finset.mem_Iio.2 (parentOf_lt_succ par j)) h),
      treeMatrix_succ_of_lt par a j (parentOf_lt_succ par j), if_pos rfl]
    rw [treeMatrix_succ_of_lt par a j (Finset.mem_Iio.1 hv), if_neg hne, h0]
  rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

section succ

variable (par : (j : Fin (N + 1)) → Fin (j.val + 1)) (a : Fin (N + 2) → ℤ)

/-- The tree without its last vertex. -/
abbrev initTree (j : Fin N) : Fin (j.val + 1) := par j.castSucc

/-- The parent of the last vertex. -/
abbrev lastParent : Fin (N + 1) := par (Fin.last N)

/-- The parents are kept. -/
theorem parentOf_castSucc (j : Fin N) :
    parentOf par j.castSucc = (parentOf (initTree par) j).castSucc :=
  rfl

/-- The parent of the last vertex is an old vertex. -/
theorem parentOf_last : parentOf par (Fin.last N) = (lastParent par).castSucc :=
  Fin.ext rfl

/-- The new column. -/
theorem treeMatrix_last_castSucc (v : Fin (N + 1)) :
    treeMatrix par a (Fin.last (N + 1)) v.castSucc = if v = lastParent par then 1 else 0 := by
  rw [← Fin.succ_last, treeMatrix_succ_of_lt par a (Fin.last N)
    (Fin.succ_last N ▸ Fin.castSucc_lt_last v), parentOf_last]
  exact if_congr Fin.castSucc_inj rfl rfl

/-- The old entries are kept. -/
theorem treeMatrix_castSucc_castSucc (u v : Fin (N + 1)) :
    treeMatrix par a u.castSucc v.castSucc = treeMatrix (initTree par) (Fin.init a) u v := by
  simp only [treeMatrix, Matrix.of_apply, Fin.castSucc_inj, Fin.init]
  refine if_congr Iff.rfl rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
  · rintro ⟨j, h⟩
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h.symm (Fin.castSucc_ne_last _)
    | cast j =>
      simp only [Fin.succ_castSucc, parentOf_castSucc, Fin.castSucc_inj] at h
      exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    refine ⟨j.castSucc, ?_⟩
    simpa only [Fin.succ_castSucc, parentOf_castSucc, Fin.castSucc_inj] using h

end succ

end Aarhus

end
