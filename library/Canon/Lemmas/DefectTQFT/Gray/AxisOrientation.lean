import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Moves along an axis keep orientations

A map that is affine on the hull of a tuple and increases along an axis changes the determinant
of the frame of the tuple, when it replaces this coordinate, by a positive factor: the slope along
the axis.  So homeomorphisms of space which move one coordinate monotonically at a time keep the
orientation tests of bulk regions, of surfaces read in a plane and of lines read on an axis.

## Main results

* `DefectTQFT.sum_mul_pos_of_strictMono`: the slope along a direction inside the hull is positive.
* `DefectTQFT.det_updateCol_pos`: the determinant keeps its sign.
-/

open Matrix Finset

namespace DefectTQFT

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A function affine on the hull of a tuple which increases along the line spanned by a
combination with total weight zero is positive on that combination. -/
theorem sum_mul_pos_of_strictMono {k : ℕ} (hk : 0 < k) {q : Fin k → E} {f : E → ℝ}
    (haff : ∀ w ∈ stdSimplex ℝ (Fin k), f (∑ a, w a • q a) = ∑ a, w a * f (q a)) (d : E)
    (hmono : ∀ p : E, StrictMono fun t : ℝ => f (p + t • d)) {b : Fin k → ℝ} (hb : ∑ a, b a = 0)
    (hd : ∑ a, b a • q a = d) : 0 < ∑ a, b a * f (q a) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set e : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  set t : ℝ := (k : ℝ)⁻¹ / (∑ a, |b a| + 1)
  have hS : (0 : ℝ) < ∑ a, |b a| + 1 :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun a _ => abs_nonneg (b a)) one_pos
  have ht : 0 < t := div_pos (inv_pos.2 hk') hS
  have he : e ∈ stdSimplex ℝ (Fin k) := ⟨fun _ => (inv_pos.2 hk').le, by simp [e, hk'.ne']⟩
  have he' : e + t • b ∈ stdSimplex ℝ (Fin k) := by
    refine ⟨fun i => ?_, by simp [sum_add_distrib, ← mul_sum, hb, hk'.ne', e]⟩
    have h1 : |b i| ≤ ∑ a, |b a| + 1 :=
      (single_le_sum (fun j _ => abs_nonneg (b j)) (mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
    have h2 : t * |b i| ≤ (k : ℝ)⁻¹ := by
      calc t * |b i| ≤ t * (∑ a, |b a| + 1) := mul_le_mul_of_nonneg_left h1 ht.le
        _ = _ := div_mul_cancel₀ _ hS.ne'
    have h3 := neg_abs_le (b i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    nlinarith
  have h := hmono (∑ a, e a • q a) ht
  simp only [zero_smul, add_zero] at h
  rw [← hd, smul_sum, ← sum_add_distrib,
    show (∑ a, (e a • q a + t • b a • q a)) = ∑ a, (e + t • b) a • q a from
      sum_congr rfl fun a _ => by simp [add_smul, smul_smul], haff e he, haff _ he'] at h
  have h' : ∑ a, (e + t • b) a * f (q a) = ∑ a, e a * f (q a) + t * ∑ a, b a * f (q a) := by
    simp [mul_sum, ← sum_add_distrib, add_mul, mul_assoc]
  rw [h'] at h
  exact pos_of_mul_pos_right (by linarith : 0 < t * _) ht.le

/-- Replacing one coordinate of a tuple by a function that is affine on its hull and increases
along that axis multiplies the determinant of the frame by a positive number. -/
theorem det_updateCol_pos {n : ℕ} (q : Fin (n + 1) → Fin n → ℝ) (i : Fin n)
    {f : (Fin n → ℝ) → ℝ}
    (haff : ∀ w ∈ stdSimplex ℝ (Fin (n + 1)), f (∑ a, w a • q a) = ∑ a, w a * f (q a))
    (hmono : ∀ p, StrictMono fun t : ℝ => f (p + t • Pi.single i 1))
    (h : (Matrix.of fun a : Fin n => q a.succ - q 0).det ≠ 0) :
    0 < (Matrix.of fun a : Fin n => q a.succ - q 0).det *
      ((Matrix.of fun a : Fin n => q a.succ - q 0).updateCol i
        fun a => f (q a.succ) - f (q 0)).det := by
  set A := Matrix.of fun a : Fin n => q a.succ - q 0 with hA
  set ℓ : Fin n → ℝ := fun a => f (q a.succ) - f (q 0)
  have hu : IsUnit A.det := h.isUnit
  set x := A⁻¹ *ᵥ ℓ with hx
  have hℓ : ℓ = A *ᵥ x := by rw [hx, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hdet : (A.updateCol i ℓ).det = x i * A.det := by
    rw [hℓ]
    calc (A.updateCol i (A *ᵥ x)).det = (A.updateCol i fun a => ∑ j, x j • A a j).det := by
          congr 2
          funext a
          simp [mulVec, dotProduct, mul_comm]
      _ = _ := by rw [det_updateCol_sum]; rfl
  set β : Fin n → ℝ := fun a => A⁻¹ i a
  have hβ : ∀ j, ∑ a, β a * A a j = (Pi.single i 1 : Fin n → ℝ) j := fun j => by
    have := congrFun (congrFun (nonsing_inv_mul A hu) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hxi : 0 < x i := by
    have := sum_mul_pos_of_strictMono (k := n + 1) (Nat.succ_pos n) haff (Pi.single i 1) hmono
      (b := Fin.cons (-∑ a, β a) β) (by simp [Fin.sum_univ_succ]) (by
        funext j
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, neg_mul, Finset.sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
        rw [← hβ j]
        exact sum_congr rfl fun a _ => by simp [hA]; ring)
    refine this.trans_eq ?_
    rw [Fin.sum_univ_succ, hx]
    simp only [Fin.cons_zero, Fin.cons_succ, mulVec, dotProduct, neg_mul, Finset.sum_mul,
      ← sum_neg_distrib, ← sum_add_distrib, ℓ, β]
    exact sum_congr rfl fun a _ => by ring
  rw [hdet, mul_left_comm]
  exact mul_pos hxi (mul_self_pos.2 h)

end DefectTQFT
