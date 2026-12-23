import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The diagonal Cartan subalgebra of square matrices and its simple roots

The diagonal matrices form a Cartan subalgebra of the Lie algebra of square matrices over a field.
Its roots are the differences of two diagonal entries, and the differences of neighbouring entries
are a system of simple roots: they are linearly independent, and every root is a sum of them or the
negative of such a sum.

## Main definitions

* `ComplementaryLemmas.diagonalSubalgebra`: the diagonal matrices, as a Lie subalgebra.
* `ComplementaryLemmas.neighbourRoot`: the difference of the diagonal entries at `i` and `i + 1`.

## Main results

* `ComplementaryLemmas.isCartanSubalgebra_diagonalSubalgebra`: they form a Cartan subalgebra.
* `ComplementaryLemmas.exists_eq_sub_of_lie_eq_smul`: every weight is a difference of diagonal entries.
* `ComplementaryLemmas.linearIndependent_neighbourRoot`, `ComplementaryLemmas.mem_closure_neighbourRoot`: the
  differences of neighbouring entries are simple roots.
-/

namespace ComplementaryLemmas

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K n : Type*) [Field K] [Fintype n] [DecidableEq n]

/-- The diagonal matrices, as a Lie subalgebra of all square matrices. -/
def diagonalSubalgebra : LieSubalgebra K (Matrix n n K) where
  carrier := {A | A.IsDiag}
  add_mem' ha hb := Matrix.IsDiag.add ha hb
  zero_mem' := Matrix.isDiag_zero
  smul_mem' c _ ha := Matrix.IsDiag.smul c ha
  lie_mem' {a b} ha hb := by
    change Matrix.IsDiag (a * b - b * a)
    rw [← (Matrix.isDiag_iff_diagonal_diag a).1 ha, ← (Matrix.isDiag_iff_diagonal_diag b).1 hb,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)

variable {K n}

theorem mem_diagonalSubalgebra {A : Matrix n n K} : A ∈ diagonalSubalgebra K n ↔ A.IsDiag :=
  Iff.rfl

/-- The bracket with a diagonal matrix scales the entries by differences of diagonal entries. -/
theorem lie_diagonal_apply (d : n → K) (A : Matrix n n K) (i j : n) :
    ⁅Matrix.diagonal d, A⁆ i j = (d i - d j) * A i j := by
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- The diagonal matrix with given entries, as an element of the Lie subalgebra. -/
def diagonalElement (d : n → K) : diagonalSubalgebra K n := ⟨Matrix.diagonal d,
  Matrix.isDiag_diagonal d⟩

theorem diagonalElement_diag (t : diagonalSubalgebra K n) : diagonalElement t.1.diag = t :=
  Subtype.ext ((Matrix.isDiag_iff_diagonal_diag _).1 t.2)

/-- The bracket with an element of the diagonal subalgebra. -/
theorem lie_apply (t : diagonalSubalgebra K n) (A : Matrix n n K) (i j : n) :
    ⁅t.1, A⁆ i j = (t.1 i i - t.1 j j) * A i j := by
  conv_lhs => rw [← diagonalElement_diag t]
  exact lie_diagonal_apply _ A i j

/-- The diagonal matrices form a Cartan subalgebra. -/
theorem isCartanSubalgebra_diagonalSubalgebra : (diagonalSubalgebra K n).IsCartanSubalgebra where
  nilpotent := by
    have : IsLieAbelian (diagonalSubalgebra K n) := ⟨fun s t ↦ Subtype.ext <| by
      ext i j
      rw [LieSubalgebra.coe_bracket, lie_apply]
      rcases eq_or_ne i j with rfl | h
      · rw [sub_self, zero_mul]
        rfl
      · rw [t.2 h, mul_zero]
        rfl⟩
    infer_instance
  self_normalizing := by
    refine le_antisymm (fun y hy ↦ ?_) (LieSubalgebra.le_normalizer _)
    intro i j hij
    have h := (LieSubalgebra.mem_normalizer_iff' _ _).1 hy _
      (diagonalElement (K := K) (Pi.single i 1)).2
    have h' := h hij
    change ⁅Matrix.diagonal (Pi.single i (1 : K)), y⁆ i j = 0 at h'
    rw [lie_diagonal_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero, one_mul] at h'
    exact h'

/-- Every weight of the diagonal subalgebra is a difference of two diagonal entries. -/
theorem exists_eq_sub_of_lie_eq_smul {β : Module.Dual K (diagonalSubalgebra K n)}
    {y : Matrix n n K} (hy : y ≠ 0)
    (h : ∀ t : diagonalSubalgebra K n, ⁅t.1, y⁆ = β t • y) :
    ∃ i j, ∀ t : diagonalSubalgebra K n, β t = t.1 i i - t.1 j j := by
  obtain ⟨i, j, hij⟩ : ∃ i j, y i j ≠ 0 := by
    by_contra! h0
    exact hy (Matrix.ext h0)
  refine ⟨i, j, fun t ↦ ?_⟩
  have ht := congrFun (congrFun (h t) i) j
  rw [lie_apply, Matrix.smul_apply, smul_eq_mul] at ht
  exact (mul_right_cancel₀ hij ht).symm

section Simple

variable {m : ℕ}

/-- The difference of the diagonal entries at `i` and `i + 1`. -/
def neighbourRoot (i : Fin m) : Module.Dual K (diagonalSubalgebra K (Fin (m + 1))) where
  toFun t := t.1 i.castSucc i.castSucc - t.1 i.succ i.succ
  map_add' s t := add_sub_add_comm (s.1 _ _) (t.1 _ _) (s.1 _ _) (t.1 _ _)
  map_smul' c t := (mul_sub c (t.1 _ _) (t.1 _ _)).symm

theorem neighbourRoot_apply (i : Fin m) (t : diagonalSubalgebra K (Fin (m + 1))) :
    neighbourRoot i t =
      t.1 i.castSucc i.castSucc - t.1 i.succ i.succ := rfl

/-- The matrix unit above the diagonal is a root vector for the difference of neighbouring
entries. -/
theorem lie_single_castSucc_succ (t : diagonalSubalgebra K (Fin (m + 1))) (i : Fin m) :
    ⁅t.1, Matrix.single i.castSucc i.succ (1 : K)⁆ =
      neighbourRoot i t • Matrix.single i.castSucc i.succ (1 : K) := by
  ext a b
  rw [lie_apply, Matrix.smul_apply, smul_eq_mul, neighbourRoot_apply]
  by_cases h : i.castSucc = a ∧ i.succ = b
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [Matrix.single_apply, if_neg h, mul_zero, mul_zero]

/-- The differences of neighbouring diagonal entries are linearly independent. -/
theorem linearIndependent_neighbourRoot :
    LinearIndependent K (neighbourRoot (K := K) : Fin m → _) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := LinearMap.congr_fun hc (diagonalElement fun a ↦ if a ≤ i.castSucc then 1 else 0)
  rw [LinearMap.sum_apply, Finset.sum_eq_single i] at h
  · simpa [neighbourRoot_apply, diagonalElement, Fin.castSucc_lt_succ] using h
  · intro j _ hj
    rw [LinearMap.smul_apply, neighbourRoot_apply]
    simp only [diagonalElement, Matrix.diagonal_apply_eq]
    rcases lt_or_gt_of_ne hj with h | h
    · rw [if_pos (Fin.castSucc_le_castSucc_iff.2 h.le), if_pos (Fin.succ_le_castSucc_iff.2 h),
        sub_self, smul_zero]
    · rw [if_neg (not_le.2 (Fin.castSucc_lt_castSucc_iff.2 h)),
        if_neg (not_le.2 (Fin.castSucc_lt_succ_iff.2 h.le)), sub_self, smul_zero]
  · simp

/-- The difference of the diagonal entries at `a` and `b` is a sum of differences of neighbouring
entries for `a ≤ b`. -/
theorem mem_closure_neighbourRoot {β : Module.Dual K (diagonalSubalgebra K (Fin (m + 1)))}
    {a b : Fin (m + 1)} (hab : a ≤ b)
    (h : ∀ t : diagonalSubalgebra K (Fin (m + 1)),
      β t = t.1 a a - t.1 b b) :
    β ∈ AddSubmonoid.closure (Set.range (neighbourRoot (K := K) : Fin m → _)) := by
  induction b using Fin.induction generalizing β with
  | zero =>
    have : β = 0 := LinearMap.ext fun t ↦ by
      rw [h, Fin.le_zero_iff.1 hab, sub_self, LinearMap.zero_apply]
    rw [this]
    exact zero_mem _
  | succ i ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · have : β = 0 := LinearMap.ext fun t ↦ by rw [h, sub_self, LinearMap.zero_apply]
      rw [this]
      exact zero_mem _
    · have hle : a ≤ i.castSucc := Fin.le_castSucc_iff.2 hlt
      have hβ : β = (β - neighbourRoot i) + neighbourRoot i := by rw [sub_add_cancel]
      rw [hβ]
      refine add_mem (ih hle fun t ↦ ?_) (AddSubmonoid.subset_closure ⟨i, rfl⟩)
      rw [LinearMap.sub_apply, h, neighbourRoot_apply]
      ring

/-- Every root of the diagonal subalgebra is a sum of differences of neighbouring entries or the
negative of one. -/
theorem mem_or_neg_mem_closure_neighbourRoot
    {β : Module.Dual K (diagonalSubalgebra K (Fin (m + 1)))}
    {y : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hy : y ≠ 0)
    (h : ∀ t : diagonalSubalgebra K (Fin (m + 1)), ⁅t.1, y⁆ = β t • y) :
    β ∈ AddSubmonoid.closure (Set.range (neighbourRoot (K := K) : Fin m → _)) ∨
      -β ∈ AddSubmonoid.closure (Set.range (neighbourRoot (K := K) : Fin m → _)) := by
  obtain ⟨a, b, hab⟩ := exists_eq_sub_of_lie_eq_smul hy h
  rcases le_total a b with hle | hle
  · exact Or.inl (mem_closure_neighbourRoot hle hab)
  · exact Or.inr (mem_closure_neighbourRoot hle fun t ↦ by
      rw [LinearMap.neg_apply, hab, neg_sub])

end Simple

end ComplementaryLemmas
