/-
Complex valued forms on the coordinate space of hyperbolic 3-space as triples of components.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Forms on `ℂ × ℝ` as triples of components

On `ℂ × ℝ` with the coordinates `(x, y, t)` of `(x + i y, t)` a complex 1-form is the triple of
its values at the three axes and a 2-form is the triple of its coefficients at `dy dt`, `dt dx`,
`dx dy`. The wedge of two 1-forms is then the cross product, that of a 1-form and a 2-form the
dot product, and the exterior derivatives are gradient, curl and divergence.

## Main definitions and results

* `FiniteTypeFoundations.gradient`, `curl`, `divergence`: the three exterior derivatives.
* `FiniteTypeFoundations.divergence_cross`, `divergence_smul`, `curl_smul`: the Leibniz rules.
* `FiniteTypeFoundations.curl_gradient`: the second derivative vanishes.
-/

noncomputable section

open Matrix ComplexConjugate
open scoped ContDiff

namespace FiniteTypeFoundations

/-- The three axes of the coordinates `(x, y, t)`. -/
def coordAxis : Fin 3 → ℂ × ℝ := ![(1, 0), (Complex.I, 0), (0, 1)]

/-- The components of a linear form. -/
def covector (L : (ℂ × ℝ) →L[ℝ] ℂ) : Fin 3 → ℂ := fun i => L (coordAxis i)

/-- The components of the differential of a function. -/
def gradient (f : ℂ × ℝ → ℂ) (x : ℂ × ℝ) : Fin 3 → ℂ := covector (fderiv ℝ f x)

/-- The exterior derivative of a 2-form. -/
def divergence (V : ℂ × ℝ → Fin 3 → ℂ) (x : ℂ × ℝ) : ℂ :=
  ∑ i, gradient (fun y => V y i) x i

/-- The exterior derivative of a 1-form. -/
def curl (α : ℂ × ℝ → Fin 3 → ℂ) (x : ℂ × ℝ) : Fin 3 → ℂ :=
  ![gradient (fun y => α y 2) x 1 - gradient (fun y => α y 1) x 2,
    gradient (fun y => α y 0) x 2 - gradient (fun y => α y 2) x 0,
    gradient (fun y => α y 1) x 0 - gradient (fun y => α y 0) x 1]

variable {f g : ℂ × ℝ → ℂ} {α β V W : ℂ × ℝ → Fin 3 → ℂ} {x : ℂ × ℝ}

/-- The gradient of a sum. -/
theorem gradient_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  funext i
  simp [gradient, covector, fderiv_fun_add hf hg]

/-- The gradient of a difference. -/
theorem gradient_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  funext i
  simp [gradient, covector, fderiv_fun_sub hf hg]

/-- The gradient of a product. -/
theorem gradient_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  funext i
  simp [gradient, covector, fderiv_fun_mul hf hg]

/-- The gradient of a constant. -/
theorem gradient_const (c : ℂ) : gradient (fun _ => c) x = 0 := by
  funext i
  simp [gradient, covector]

/-- The gradient of the conjugate. -/
theorem gradient_conj (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => conj (f y)) x = fun i => conj (gradient f x i) := by
  funext i
  have h := (Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  simp only [gradient, covector]
  exact congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ => L (coordAxis i)) h

/-- The gradient of the inverse. -/
theorem gradient_inv (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0) :
    gradient (fun y => (f y)⁻¹) x = -((f x ^ 2)⁻¹ • gradient f x) := by
  have h := gradient_mul (g := fun y => (f y)⁻¹) hf (hf.inv h0) (x := x)
  have e : gradient (fun y => f y * (f y)⁻¹) x = 0 := by
    rw [← gradient_const (x := x) 1]
    have : (fun y => f y * (f y)⁻¹) =ᶠ[nhds x] fun _ => 1 :=
      (hf.continuousAt.eventually_ne h0).mono fun y hy => mul_inv_cancel₀ hy
    simp only [gradient, this.fderiv_eq]
  funext i
  have hi := congrFun (h.symm.trans e) i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  field_simp at hi ⊢
  linear_combination hi

/-- **The Leibniz rule for a function and a 2-form.** -/
theorem divergence_smul (hf : DifferentiableAt ℝ f x) (hV : DifferentiableAt ℝ V x) :
    divergence (fun y => f y • V y) x = gradient f x ⬝ᵥ V x + f x * divergence V x := by
  have h := fun i => congrFun (gradient_mul hf (differentiableAt_pi.1 hV i)) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [divergence, Pi.smul_apply, smul_eq_mul, h, dotProduct, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- The divergence of a sum. -/
theorem divergence_add (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    divergence (fun y => V y + W y) x = divergence V x + divergence W x := by
  simp only [divergence, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun
    (gradient_add (differentiableAt_pi.1 hV i) (differentiableAt_pi.1 hW i)) i

/-- The divergence of a finite sum. -/
theorem divergence_sum {ι : Type*} (s : Finset ι) {U : ι → ℂ × ℝ → Fin 3 → ℂ}
    (hU : ∀ k ∈ s, DifferentiableAt ℝ (U k) x) :
    divergence (fun y => ∑ k ∈ s, U k y) x = ∑ k ∈ s, divergence (U k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divergence, gradient_const]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [divergence_add (hU k (Finset.mem_insert_self _ _))
      (DifferentiableAt.fun_sum fun j hj => hU j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hU j (Finset.mem_insert_of_mem hj)]

/-- **The Leibniz rule for two 1-forms.** -/
theorem divergence_cross (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    divergence (fun y => α y ⨯₃ β y) x = curl α x ⬝ᵥ β x - α x ⬝ᵥ curl β x := by
  have a := differentiableAt_pi.1 hα
  have b := differentiableAt_pi.1 hβ
  simp only [divergence, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [gradient_sub ((a 1).fun_mul (b 2)) ((a 2).fun_mul (b 1)), gradient_sub ((a 2).fun_mul (b 0))
    ((a 0).fun_mul (b 2)), gradient_sub ((a 0).fun_mul (b 1)) ((a 1).fun_mul (b 0))]
  rw [gradient_mul (a 1) (b 2), gradient_mul (a 2) (b 1), gradient_mul (a 2) (b 0),
    gradient_mul (a 0) (b 2), gradient_mul (a 0) (b 1), gradient_mul (a 1) (b 0)]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Fin.sum_univ_three, curl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The curl of a sum. -/
theorem curl_add (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    curl (fun y => α y + β y) x = curl α x + curl β x := by
  have a := differentiableAt_pi.1 hα
  have b := differentiableAt_pi.1 hβ
  funext i
  fin_cases i <;>
    simp [curl, gradient_add (a 0) (b 0), gradient_add (a 1) (b 1), gradient_add (a 2) (b 2)] <;>
    ring

/-- The curl of a difference. -/
theorem curl_sub (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    curl (fun y => α y - β y) x = curl α x - curl β x := by
  have a := differentiableAt_pi.1 hα
  have b := differentiableAt_pi.1 hβ
  funext i
  fin_cases i <;>
    simp [curl, gradient_sub (a 0) (b 0), gradient_sub (a 1) (b 1), gradient_sub (a 2) (b 2)] <;>
    ring

/-- **The Leibniz rule for a function and a 1-form.** -/
theorem curl_smul (hf : DifferentiableAt ℝ f x) (hα : DifferentiableAt ℝ α x) :
    curl (fun y => f y • α y) x = gradient f x ⨯₃ α x + f x • curl α x := by
  have a := differentiableAt_pi.1 hα
  funext i
  fin_cases i <;>
    simp [curl, gradient_mul hf (a 0), gradient_mul hf (a 1), gradient_mul hf (a 2),
      cross_apply] <;>
    ring

/-- The curl of the conjugate. -/
theorem curl_conj (hα : DifferentiableAt ℝ α x) :
    curl (fun y i => conj (α y i)) x = fun i => conj (curl α x i) := by
  have a := differentiableAt_pi.1 hα
  funext i
  fin_cases i <;>
    simp [curl, gradient_conj (a 0), gradient_conj (a 1), gradient_conj (a 2)]

/-- **The second derivative vanishes.** -/
theorem curl_gradient (hf : ContDiffAt ℝ 2 f x) : curl (gradient f) x = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ i j, gradient (fun y => gradient f y j) x i =
      fderiv ℝ (fderiv ℝ f) x (coordAxis i) (coordAxis j) := fun i j => by
    simp only [gradient, covector]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hs := (hf.isSymmSndFDerivAt (by simp))
  funext i
  fin_cases i <;> simp only [curl, key] <;>
    simp [hs.eq (coordAxis 0) (coordAxis 1), hs.eq (coordAxis 0) (coordAxis 2),
      hs.eq (coordAxis 1) (coordAxis 2)]

end FiniteTypeFoundations

end
