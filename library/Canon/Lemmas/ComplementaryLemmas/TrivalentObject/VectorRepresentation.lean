/-
The vector representation of `SO(3)` over a field.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The vector representation of `SO(3)`

The group `SO(3)` over a field `k` of characteristic other than two acts on `k³`, and keeps the dot
product and the cross product.

* `ComplementaryLemmas.vectorRep k`: the representation.
* `ComplementaryLemmas.VectorRep.exists_smul_cross`: an equivariant bilinear map to `k³` is a multiple of
  the cross product.
-/

noncomputable section

namespace ComplementaryLemmas

open Matrix TensorProduct

universe u

variable (k : Type u) [Field k]

/-- The representation of `SO(3)` on `k³`. -/
def vectorRep : Representation k (specialOrthogonalGroup (Fin 3) k) (Fin 3 → k) :=
  (toLinAlgEquiv' (R := k) (n := Fin 3)).toAlgHom.toMonoidHom.comp (Submonoid.subtype _)

namespace VectorRep

variable {k}

/-- A matrix acts by multiplication. -/
theorem apply (A : specialOrthogonalGroup (Fin 3) k) (v : Fin 3 → k) :
    vectorRep k A v = A.1 *ᵥ v := rfl

/-- The transpose of a matrix of `SO(3)` is its inverse. -/
theorem transpose_mul (A : specialOrthogonalGroup (Fin 3) k) : A.1ᵀ * A.1 = 1 :=
  (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 A.2).1

/-- The transpose of a matrix of `SO(3)` is its inverse. -/
theorem mul_transpose (A : specialOrthogonalGroup (Fin 3) k) : A.1 * A.1ᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).1 (mem_specialOrthogonalGroup_iff.1 A.2).1

/-- The action keeps the dot product. -/
theorem dotProduct_apply (A : specialOrthogonalGroup (Fin 3) k) (v w : Fin 3 → k) :
    vectorRep k A v ⬝ᵥ vectorRep k A w = v ⬝ᵥ w := by
  rw [apply, apply, dotProduct_mulVec, vecMul_mulVec, transpose_mul, vecMul_one]

/-- The action keeps the cross product. -/
theorem cross_apply (A : specialOrthogonalGroup (Fin 3) k) (v w : Fin 3 → k) :
    vectorRep k A v ⨯₃ vectorRep k A w = vectorRep k A (v ⨯₃ w) := by
  have h (u : Fin 3 → k) : vectorRep k A u ⬝ᵥ vectorRep k A v ⨯₃ vectorRep k A w =
      u ⬝ᵥ v ⨯₃ w := by
    have e : ![vectorRep k A u, vectorRep k A v, vectorRep k A w] =
        Matrix.of ![u, v, w] * A.1ᵀ := by
      ext i j
      fin_cases i <;> simp [apply, mulVec, mul_apply, dotProduct, mul_comm]
    rw [triple_product_eq_det, triple_product_eq_det, e, det_mul, det_transpose,
      (mem_specialOrthogonalGroup_iff.1 A.2).2, mul_one]
    rfl
  refine dotProduct_eq _ _ fun x => ?_
  have hx : vectorRep k A (A.1ᵀ *ᵥ x) = x := by
    rw [apply, mulVec_mulVec, mul_transpose, one_mulVec]
  rw [dotProduct_comm, ← hx, h, ← dotProduct_apply A, dotProduct_comm]

variable (k) in
/-- The half turn about the axis `i`. -/
def halfTurn (i : Fin 3) : specialOrthogonalGroup (Fin 3) k :=
  ⟨diagonal fun j => if j = i then 1 else -1, mem_specialOrthogonalGroup_iff.2
    ⟨(mem_orthogonalGroup_iff _ _).2 (by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      ext a b
      by_cases h : a = i <;> simp [diagonal_apply, one_apply, h]),
    by fin_cases i <;> simp [det_diagonal, Fin.prod_univ_three]⟩⟩

variable (k) in
/-- The third of a turn that permutes the three axes. -/
def thirdTurn : specialOrthogonalGroup (Fin 3) k :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], mem_specialOrthogonalGroup_iff.2
    ⟨(mem_orthogonalGroup_iff _ _).2 (by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_three]),
    by simp [det_fin_three]⟩⟩

variable (k) in
/-- The quarter turn about the last axis. -/
def quarterTurn : specialOrthogonalGroup (Fin 3) k :=
  ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], mem_specialOrthogonalGroup_iff.2
    ⟨(mem_orthogonalGroup_iff _ _).2 (by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_three]),
    by simp [det_fin_three]⟩⟩

/-- The coordinates of a vector after a half turn. -/
theorem halfTurn_apply (i j : Fin 3) (v : Fin 3 → k) :
    vectorRep k (halfTurn k i) v j = if j = i then v j else - v j := by
  rw [apply, halfTurn, mulVec_diagonal]
  split_ifs <;> simp

/-- The third of a turn permutes the coordinates. -/
theorem thirdTurn_apply (v : Fin 3 → k) : vectorRep k (thirdTurn k) v = ![v 2, v 0, v 1] := by
  ext i
  fin_cases i <;> simp [apply, thirdTurn, mulVec, dotProduct, Fin.sum_univ_three]

/-- The coordinates of a vector after the quarter turn. -/
theorem quarterTurn_apply (v : Fin 3 → k) :
    vectorRep k (quarterTurn k) v = ![- v 1, v 0, v 2] := by
  ext i
  fin_cases i <;> simp [apply, quarterTurn, mulVec, dotProduct, Fin.sum_univ_three]

/-- A half turn multiplies each vector of the standard basis by a sign. -/
theorem halfTurn_single (l i : Fin 3) : vectorRep k (halfTurn k l) (Pi.single i 1) =
    (if i = l then 1 else -1 : k) • Pi.single i 1 := by
  ext j
  rw [halfTurn_apply, Pi.smul_apply, Pi.single_apply]
  by_cases hj : j = i <;> by_cases hl : j = l <;> simp_all

/-- The third of a turn permutes the standard basis. -/
theorem thirdTurn_single (i : Fin 3) :
    vectorRep k (thirdTurn k) (Pi.single i 1) = Pi.single (i + 1) 1 := by
  rw [thirdTurn_apply]
  ext l
  fin_cases i <;> fin_cases l <;> simp

section Irreducible

variable [NeZero (2 : k)]

/-- An element that is its own negative is zero. -/
theorem eq_zero_of_neg_eq {a : k} (h : -a = a) : a = 0 := by
  have h2 : (2 : k) * a = 0 := by linear_combination - h
  exact (mul_eq_zero.1 h2).resolve_left (NeZero.ne _)

/-- Only the zero vector is fixed by `SO(3)`. -/
theorem eq_zero_of_fixed {v : Fin 3 → k} (h : ∀ A, vectorRep k A v = v) : v = 0 := by
  ext j
  obtain ⟨i, hi⟩ := exists_ne j
  have := congrFun (h (halfTurn k i)) j
  rw [halfTurn_apply, if_neg hi.symm] at this
  exact eq_zero_of_neg_eq this

/-- A nonzero invariant subspace of `k³` is everything. -/
theorem eq_top_of_invariant {W : Submodule k (Fin 3 → k)}
    (hW : ∀ A, ∀ v ∈ W, vectorRep k A v ∈ W) (h : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  have h2 : (2 : k) * v i ≠ 0 := mul_ne_zero (NeZero.ne _) hi
  have hs : Pi.single i (1 : k) ∈ W := by
    have := W.smul_mem (2 * v i)⁻¹ (W.add_mem hv (hW (halfTurn k i) v hv))
    convert this using 1
    ext j
    rw [Pi.smul_apply, Pi.add_apply, halfTurn_apply, Pi.single_apply]
    split_ifs with hj
    · subst hj
      rw [smul_eq_mul, ← two_mul, inv_mul_cancel₀ h2]
    · simp
  have hn (j : Fin 3) (hj : Pi.single j (1 : k) ∈ W) : Pi.single (j + 1) (1 : k) ∈ W := by
    convert hW (thirdTurn k) _ hj using 1
    rw [thirdTurn_apply]
    ext l
    fin_cases j <;> fin_cases l <;> simp
  have hall (j : Fin 3) : Pi.single j (1 : k) ∈ W := by
    have h1 := hn _ hs
    have h3 := hn _ h1
    have key : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
    rcases key i j with rfl | rfl | rfl
    exacts [hs, h1, h3]
  refine (Submodule.eq_top_iff').2 fun w => ?_
  rw [← Finset.univ_sum_single w]
  refine W.sum_mem fun j _ => ?_
  have : Pi.single j (w j) = w j • (Pi.single j (1 : k) : Fin 3 → k) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this]
  exact W.smul_mem _ (hall j)

/-- An equivariant bilinear map from `k³` to itself is a multiple of the cross product. -/
theorem exists_smul_cross (B : (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₗ[k] Fin 3 → k)
    (hB : ∀ A v w, B (vectorRep k A v) (vectorRep k A w) = vectorRep k A (B v w)) :
    ∃ a : k, ∀ v w, B v w = a • v ⨯₃ w := by
  have h0 (i j m : Fin 3) (h : i = j ∨ m = i ∨ m = j) :
      B (Pi.single i 1) (Pi.single j 1) m = 0 := by
    have key : ∀ i j m : Fin 3, (i = j ∨ m = i ∨ m = j) → ∃ l : Fin 3,
        ((if i = l then (1 : ℤ) else -1) * (if j = l then 1 else -1)) *
          (if m = l then 1 else -1) = -1 := by decide
    obtain ⟨l, hl⟩ := key i j m h
    have h1 := congrFun (hB (halfTurn k l) (Pi.single i 1) (Pi.single j 1)) m
    rw [halfTurn_single, halfTurn_single, halfTurn_apply, map_smul, map_smul, LinearMap.smul_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h1
    refine eq_zero_of_neg_eq ?_
    split_ifs at h1 hl <;>
      first
      | linear_combination h1
      | linear_combination - h1
      | norm_num at hl
  have h3 (i j m : Fin 3) : B (Pi.single (i + 1) 1) (Pi.single (j + 1) 1) (m + 1) =
      B (Pi.single i 1) (Pi.single j 1) m := by
    rw [← thirdTurn_single, ← thirdTurn_single, hB, thirdTurn_apply]
    fin_cases m <;> simp
  have h4 : B (Pi.single 1 1) (Pi.single 0 1) 2 = - B (Pi.single 0 1) (Pi.single 1 1) 2 := by
    have h1 := congrFun (hB (quarterTurn k) (Pi.single 0 1) (Pi.single 1 1)) 2
    have e0 : vectorRep k (quarterTurn k) (Pi.single 0 1) = Pi.single 1 1 := by
      rw [quarterTurn_apply]
      ext l
      fin_cases l <;> simp
    have e1 : vectorRep k (quarterTurn k) (Pi.single 1 1) = - Pi.single 0 1 := by
      rw [quarterTurn_apply]
      ext l
      fin_cases l <;> simp
    rw [e0, e1, quarterTurn_apply, map_neg, Pi.neg_apply] at h1
    exact neg_eq_iff_eq_neg.1 h1
  refine ⟨B (Pi.single 0 1) (Pi.single 1 1) 2, fun v w => ?_⟩
  have hv (v : Fin 3 → k) : v = ∑ i, v i • Pi.single i (1 : k) := by
    ext l
    fin_cases l <;> simp [Fin.sum_univ_three]
  have h120 := h3 0 1 2
  have h201 := h3 1 2 0
  have h210 := h3 1 0 2
  have h021 := h3 2 1 0
  simp only [Fin.reduceAdd, zero_add] at h120 h201 h210 h021
  conv_lhs => rw [hv v, hv w]
  simp only [Fin.sum_univ_three]
  ext m
  fin_cases m <;> simp [h0, h120, h201, h210, h021, h4, _root_.cross_apply] <;> ring

end Irreducible

end VectorRep

end ComplementaryLemmas

end
