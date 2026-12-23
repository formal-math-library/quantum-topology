/-
The linear bracket of a weighted algebra makes an elliptic complex.
-/
import Canon.Lemmas.FieldTheory.BV.ConstantElliptic
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Signs

/-!
# Ellipticity of the linear bracket of a weighted algebra

The elements `e_i` have degree one, so multiplications with them anticommute.

## Main results

* `BVTheory.WeightedAlgebra.isEllipticComplex_bracket`
-/

open scoped Manifold ContDiff
open FurtherNotions.PolyDifferential FurtherTheory.BVExamples

noncomputable section

namespace BVTheory.WeightedAlgebra

section

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The coefficients of the multiplication with `e_j` and then with `e_i`. -/
theorem sum_linearConst_mul (i j : Fin n) (b a : Fin A.size) :
    ∑ c, A.linearConst i c a * A.linearConst j b c =
      ∑ g, ∑ h, A.gen i g * A.gen j h * ∑ e, A.mul g h e * A.mul e b a := by
  simp only [linearConst, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun h _ => ?_)
  rw [A.mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- Multiplications with `e_i` and `e_j` anticommute. -/
theorem sum_linearConst_add (i j : Fin n) (b a : Fin A.size) :
    ∑ c, A.linearConst i c a * A.linearConst j b c +
      ∑ c, A.linearConst j c a * A.linearConst i b c = 0 := by
  rw [sum_linearConst_mul, sum_linearConst_mul, Finset.sum_comm (γ := Fin A.size)
    (f := fun g h => A.gen j g * A.gen i h * _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun h _ => ?_
  by_cases hg : A.gen i g = 0
  · simp [hg]
  by_cases hh : A.gen j h = 0
  · simp [hh]
  have e : ∀ e, A.mul h g e = -A.mul g h e := fun e => by
    rw [A.mul_swap g h e, A.degree_gen i g hg, A.degree_gen j h hh]
    norm_num
  simp only [e, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The multiplication with `e_i`. -/
def genMul (i : Fin n) : (Fin A.size → ℝ) →L[ℝ] Fin A.size → ℝ :=
  (Matrix.mulVecLin (Matrix.of fun a b => A.linearConst i b a)).toContinuousLinearMap

theorem genMul_apply (i : Fin n) (v : Fin A.size → ℝ) (a : Fin A.size) :
    A.genMul i v a = ∑ b, A.linearConst i b a * v b := rfl

theorem genMul_anticomm (i j : Fin n) (v : Fin A.size → ℝ) :
    A.genMul i (A.genMul j v) + A.genMul j (A.genMul i v) = 0 := by
  funext a
  simp only [Pi.add_apply, genMul_apply, Finset.mul_sum, Pi.zero_apply]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b c => A.linearConst j b a * _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp only [← _root_.mul_assoc, ← Finset.sum_mul, ← add_mul, sum_linearConst_add, zero_mul]

end

variable {n : ℕ} (A : WeightedAlgebra (n + 1))

/-- The linear bracket as an operator with constant coefficients. -/
theorem toFieldOp_bracket : (A.bracket 1).toFieldOp =
    firstOrder A.genMul (ContinuousLinearMap.id ℝ (Fin A.size → ℝ)) := by
  funext u x a
  have e : ∀ i b, slotDeriv (E := A.fields) 0 (EuclideanSpace.single i 1)
      (fun y α => u (y 0) (α 0)) (fun _ => x) (fun _ => b) = partialDeriv i u x b := fun i b => by
    let P : (Fin 1 → Rn (n + 1)) ≃L[ℝ] Rn (n + 1) :=
      ContinuousLinearEquiv.funUnique (Fin 1) ℝ (Rn (n + 1))
    let Q : (Fin A.size → ℝ) ≃L[ℝ] ((Fin 1 → Fin A.size) → ℝ) :=
      (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.funUnique (Fin 1) (Fin A.size))).toContinuousLinearEquiv
    have h : fderiv ℝ (Q ∘ (u ∘ P)) (fun _ => x) = (Q : _ →L[ℝ] _).comp
        ((fderiv ℝ u x).comp (P : _ →L[ℝ] _)) := by
      rw [Q.comp_fderiv, P.comp_right_fderiv]
      rfl
    exact congrFun (congrArg (fun T : (Fin 1 → Rn (n + 1)) →L[ℝ] (Fin 1 → Fin A.size) → ℝ =>
      T (Pi.single 0 (EuclideanSpace.single i 1))) h) fun _ => b
  show ∑ i, ∑ b, A.linearConst i b a * slotDeriv (E := A.fields) 0 (EuclideanSpace.single i 1)
    (fun y α => u (y 0) (α 0)) (fun _ => x) (fun _ => b) = (∑ i, A.genMul i
      (partialDeriv i u x)) a
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun b _ => by rw [e]).trans
    (A.genMul_apply _ _ _).symm

/-- **The linear bracket makes an elliptic complex.** -/
theorem isEllipticComplex_bracket : IsEllipticComplex (A.bracket 1).toFieldOp := by
  rw [toFieldOp_bracket]
  refine isEllipticComplex_firstOrder (E := A.fields) (fun _ => rfl) (fun i v a h => ?_)
    A.genMul_anticomm fun ξ hξ => ?_
  · rw [genMul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : A.linearConst i b a = 0
    · rw [hb, zero_mul]
    · have h1 := A.degree_of_linearConst hb
      rw [h b (by show A.degree b - 1 + 1 = A.degree a - 1; omega), mul_zero]
  · obtain ⟨K, hK⟩ := A.exists_contraction ξ hξ
    refine ⟨K, map_zero K, fun v => funext fun a => ?_⟩
    refine Eq.trans ?_ (hK v a)
    have e : ∀ w, ∑ i, ξ i • A.genMul i w = fun c => ∑ i, ξ i * ∑ b, A.linearConst i b c * w b :=
      fun w => funext fun c => by simp [genMul_apply]
    rw [e, e]
    rfl

end BVTheory.WeightedAlgebra
