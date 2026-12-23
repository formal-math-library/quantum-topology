/-
The local L∞ algebra with invariant pairing of a weighted algebra.
-/
import Canon.Lemmas.FieldTheory.BV.Koszul
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Invariance
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Relations

/-!
# The theory of a weighted algebra

## Main definitions

* `BVTheory.WeightedAlgebra.theory`: the fields, brackets and pairing make a local L∞ algebra with
  invariant pairing.

## Main results

* `BVTheory.WeightedAlgebra.bracket_reindex`: the brackets are graded symmetric.
* `BVTheory.WeightedAlgebra.bracket_eq_zero`: they have degree one.
* `BVTheory.WeightedAlgebra.hasFiniteOrder_bracket`
-/

open scoped Manifold ContDiff
open FurtherNotions.PolyDifferential FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

/-- The projection of arrays to a trivial bundle is the identity. -/
theorem projectKernel_euclideanBundle {n k N : ℕ} (deg : Fin N → ℤ)
    (s : Kernel (euclideanBundle n deg) k) : (euclideanBundle n deg).projectKernel s = s := by
  funext x α
  show ∑ β : Fin k → Fin N, (∏ i, (1 : Matrix (Fin N) (Fin N) ℝ) (α i) (β i)) * s x β = s x α
  refine (Finset.sum_eq_single α (fun β _ hβ => ?_) (by simp)).trans (by simp)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.symm]), zero_mul]

namespace WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra (n + 1))

/-- The brackets are polydifferential operators of order at most one. -/
theorem hasFiniteOrder_bracket (k : ℕ) : HasFiniteOrder (A.bracket k) := by
  have zero (k : ℕ) : HasFiniteOrder (0 : MultiOp A.fields k) := by
    simpa using! HasFiniteOrder.sum (E := A.fields) (k := k) (ι := Empty) ∅ (B := 0) (by simp)
  match k with
  | 0 => exact zero 0
  | 1 =>
    convert HasFiniteOrder.sum (E := A.fields) Finset.univ fun i _ => hasFiniteOrder_of_linear
      (isDiffOpOfOrder_slotDeriv (E := A.fields) (k := 1) 0 (EuclideanSpace.single i 1))
      (LinearMap.pi fun a => ∑ b, A.linearConst i b a • LinearMap.proj fun _ => b) using 1
    funext s x a
    simp [bracket]
  | 2 =>
    convert HasFiniteOrder.add (hasFiniteOrder_of_linear
      (isDiffOpOfOrder_slotDeriv (E := A.fields) (k := 2) 0 (firstVector n))
      (LinearMap.pi fun a => ∑ b, ∑ c, (A.parity b * A.mul b c a * A.weight c) •
        LinearMap.proj ![b, c])) (hasFiniteOrder_of_linear
      (isDiffOpOfOrder_slotDeriv (E := A.fields) (k := 2) 1 (firstVector n))
      (LinearMap.pi fun a => ∑ b, ∑ c, (-(A.parity b * A.mul b c a * A.weight b)) •
        LinearMap.proj ![b, c])) using 1
    funext s x a
    simp [bracket, Finset.sum_add_distrib, mul_add, _root_.mul_assoc, sub_eq_add_neg]
  | k + 3 => exact zero (k + 3)

/-- The brackets are graded symmetric. -/
theorem bracket_reindex (k : ℕ) (π : Equiv.Perm (Fin k)) {s : Kernel A.fields k}
    (hs : IsSmoothKernel s) : A.bracket k (reindex π s) = A.bracket k s := by
  have hs' := isSmoothKernel_iff_contDiff.1 hs
  rcases k with _ | _ | _ | k
  · rfl
  · rw [show π = 1 from Subsingleton.elim (α := Equiv.Perm (Fin 1)) π 1, reindex_one]
  · rcases perm_two_eq π with rfl | rfl
    · rw [reindex_one]
    have hd : ∀ (i : Fin 2) (x : Rn (n + 1)) (b c : Fin A.size), slotDeriv (E := A.fields) i
        (firstVector n) (reindex (Equiv.swap 0 1) s) (fun _ => x) ![c, b] = A.passSign b c *
            slotDeriv (E := A.fields) (Equiv.swap 0 1 i) (firstVector n) s (fun _ => x) ![b, c] :=
      fun i x b c => by
        rw [slotDeriv_reindex i _ _ hs', reindex_swap_apply]
        exact congrArg₂ _ (by simp [passSign, mul_comm])
          (congrArg₂ _ (funext fun j => by fin_cases j <;> rfl) rfl)
    funext x a
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_)
    have h : A.passSign b c * A.parity c * A.mul c b a = -(A.parity b * A.mul b c a) := by
      rw [A.mul_swap b c, ← _root_.mul_assoc, A.passSign_mul_parity, neg_mul]
    rw [hd, hd, Equiv.swap_apply_left, Equiv.swap_apply_right]
    linear_combination
      (A.weight b * slotDeriv (E := A.fields) 1 (firstVector n) s (fun _ => x) ![b, c] -
        A.weight c * slotDeriv (E := A.fields) 0 (firstVector n) s (fun _ => x) ![b, c]) * h
  · rfl

/-- The brackets have degree one. -/
theorem bracket_eq_zero (k : ℕ) {s : Kernel A.fields k} (hs : IsSmoothKernel s) (x : Rn (n + 1))
    (a : Fin A.size) (h : ∀ y α, A.fields.wordDegree α + 1 = A.fields.degree a → s y α = 0) :
    A.bracket k s x a = 0 := by
  have hd : ∀ i v (α : Fin k → Fin A.size), A.fields.wordDegree α + 1 = A.fields.degree a →
      slotDeriv (E := A.fields) i v s (fun _ => x) α = 0 := fun i v α hα => by
    rw [slotDeriv_apply i v (isSmoothKernel_iff_contDiff.1 hs),
      show (fun z => s z α) = fun _ => 0 from funext fun z => h z α hα]
    simp
  rcases k with _ | _ | _ | k
  · rfl
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h0 : A.linearConst i b a = 0
    · simp [h0]
    · rw [hd _ _ _ (by
        show (∑ _ : Fin 1, (A.degree b - 1)) + 1 = A.degree a - 1
        rw [Fin.sum_univ_one, ← A.degree_of_linearConst h0]
        ring), mul_zero]
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases h0 : A.mul b c a = 0
    · simp [h0]
    · have h1 : A.fields.wordDegree ![b, c] + 1 = A.fields.degree a := by
        show (∑ i : Fin 2, (A.degree (![b, c] i) - 1)) + 1 = A.degree a - 1
        rw [Fin.sum_univ_two, ← A.degree_mul b c a h0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hd _ _ _ h1, hd _ _ _ h1]
      simp
  · rfl

/-- The fields, the brackets and the counit of the product make a local L∞ algebra with invariant
pairing. -/
abbrev theory : LInfinityTheory (n + 1) (Rn (n + 1)) where
  toPairedBundle := A.pairedFields
  bracket := A.bracket
  bracket_zero := rfl
  isPolyDifferentialOperator k := (A.hasFiniteOrder_bracket k).isPolyDifferentialOperator
  bracket_projectKernel k s _ := by rw [projectKernel_euclideanBundle]
  projectField_bracket k s _ := projectField_euclideanBundle _ _
  bracket_eq_zero k s hs x a h := A.bracket_eq_zero k hs x a h
  bracket_reindex k π s hs := A.bracket_reindex k π hs
  coderivationSquare_eq_zero m s hs := A.coderivationSquare_bracket m hs
  isEllipticComplex := A.isEllipticComplex_bracket
  isSymmetric_pairing := A.isSymmetric_pairing

instance : A.theory.HasFiniteOrder := ⟨A.hasFiniteOrder_bracket⟩

end WeightedAlgebra

end BVTheory
