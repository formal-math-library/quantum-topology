/-
Combinations of products of functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Wick
import Canon.Lemmas.FieldTheory.BVBFV.UnipotentChange
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# Combinations of products

`∑ M a b F a · G b` for a real matrix `M`: linear substitutions of the factors multiply the matrix,
and a derivation acts by the Leibniz rule.

## Main results

* `BVBFV.bilinearSum_comb_left`, `BVBFV.bilinearSum_comb_right`, `BVBFV.derivation_bilinearSum`.
-/

open Matrix

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{0}} {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ']

/-- The combination `∑ M a b F a · G b`. -/
def bilinearSum (M : Matrix ι κ ℝ) (F : ι → List W.Point → ℂ) (G : κ → List W.Point → ℂ) :
    List W.Point → ℂ :=
  ∑ a, ∑ b, (M a b : ℂ) • mul (F a) (G b)

variable (M : Matrix ι κ ℝ) (F : ι → List W.Point → ℂ) (G : κ → List W.Point → ℂ)

/-- Sums in the first factors. -/
theorem bilinearSum_add_left (F' : ι → List W.Point → ℂ) :
    bilinearSum M (F + F') G = bilinearSum M F G + bilinearSum M F' G := by
  simp only [bilinearSum, Pi.add_apply, add_mul', smul_add, Finset.sum_add_distrib]

/-- Sums in the second factors. -/
theorem bilinearSum_add_right (G' : κ → List W.Point → ℂ) :
    bilinearSum M F (G + G') = bilinearSum M F G + bilinearSum M F G' := by
  simp only [bilinearSum, Pi.add_apply, mul_add', smul_add, Finset.sum_add_distrib]

/-- A scalar in the first factors. -/
theorem bilinearSum_smul_left (c : ℂ) : bilinearSum M (c • F) G = c • bilinearSum M F G := by
  simp only [bilinearSum, Pi.smul_apply, smul_mul', Finset.smul_sum, smul_comm c]

/-- A scalar in the second factors. -/
theorem bilinearSum_smul_right (c : ℂ) : bilinearSum M F (c • G) = c • bilinearSum M F G := by
  simp only [bilinearSum, Pi.smul_apply, mul_smul', Finset.smul_sum, smul_comm c]

/-- Combinations in the first factors multiply the matrix. -/
theorem bilinearSum_comb_left (A : Matrix ι' ι ℝ) (F' : ι' → List W.Point → ℂ) :
    bilinearSum M (fun r => ∑ a, (A a r : ℂ) • F' a) G = bilinearSum (A * M) F' G := by
  simp only [bilinearSum, finset_sum_mul', smul_mul', Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  exact (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => by rw [mul_comm])))

/-- Combinations in the second factors multiply the matrix by the transpose. -/
theorem bilinearSum_comb_right (A : Matrix κ' κ ℝ) (G' : κ' → List W.Point → ℂ) :
    bilinearSum M F (fun s => ∑ a, (A a s : ℂ) • G' a) = bilinearSum (M * Aᵀ) F G' := by
  simp only [bilinearSum, mul_finset_sum', mul_smul', Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A derivation of a combination. -/
theorem derivation_bilinearSum {s : ℤ} (D : GradedMap W W s) :
    derivation D (bilinearSum M F G) = bilinearSum M (fun a => derivation D (F a)) G +
      bilinearSum M (fun a => twist s (F a)) (fun b => derivation D (G b)) := by
  show derivationHom D (∑ a, ∑ b, _) = _
  simp only [map_sum, map_smul, bilinearSum, ← Finset.sum_add_distrib, ← smul_add]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg _ (derivation_mul D (F a) (G b))

variable {F G}

/-- A combination of formal functionals is a formal functional. -/
theorem bilinearSum_mem (hF : ∀ a, F a ∈ formalFunctionals W ℂ)
    (hG : ∀ b, G b ∈ formalFunctionals W ℂ) : bilinearSum M F G ∈ formalFunctionals W ℂ :=
  Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (mul_mem (hF a) (hG b))

end BVBFV
