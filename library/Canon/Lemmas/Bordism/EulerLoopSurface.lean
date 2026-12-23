/-
The rank-one theory of the Euler characteristic on the connected surfaces and on pure tensors.
-/
import Canon.Lemmas.Bordism.EulerSurfaceTheory
import Canon.Lemmas.Bordism.LoopSurface
import Canon.Lemmas.Bordism.SurfaceWeightHandle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The rank-one theory on the connected surfaces

In the rank-one theory with parameter `κ` every space is the complex line, a pure tensor is the
product of its factors, and the partition function of the connected surfaces of genus `g` with
`n` boundary circles is the number `exp (κ * (2 - 2 * g - n))`.
-/

open scoped ComplexConjugate

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The class of the connected surfaces of genus `g` with `n` boundary circles has weight
`exp (κ * (2 - 2 * g - n))`: their Euler characteristic is `2 - 2 * g - n`. -/
theorem eulerWeight_loopSurface {κ : ℂ} (g : ℕ) : ∀ n : ℕ,
    Hom.eulerWeight κ (1 / 2) (loopSurface g n) = Complex.exp (κ * (2 - 2 * g - n))
  | 0 => (eulerWeight_closedSurface g).trans (by simp)
  | n + 1 => (eulerWeight_hspider g n).trans (by push_cast; rfl)

/-- The complex exponential is injective on the real numbers. -/
theorem exp_ofReal_ne_exp_ofReal {x y : ℝ} (h : x ≠ y) :
    Complex.exp (x : ℂ) ≠ Complex.exp (y : ℂ) := fun e =>
  h (Real.exp_injective (Complex.ofReal_injective (by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, e])))

/-- The orthonormal basis of the complex line whose vector is the imaginary unit. -/
def imaginaryBasis : OrthonormalBasis Unit ℂ ℂ :=
  ((Module.Basis.singleton Unit ℂ).unitsSMul fun _ =>
    Units.mk0 Complex.I Complex.I_ne_zero).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]
      intro i j
      simp [Module.Basis.unitsSMul_apply])

/-- The vector of the basis `imaginaryBasis` is the imaginary unit. -/
theorem imaginaryBasis_apply (u : Unit) : imaginaryBasis u = Complex.I := by
  simp [imaginaryBasis, Module.Basis.unitsSMul_apply]

namespace UnitarySurfaceTheory

/-- In the rank-one theory a pure tensor is the product of its factors. -/
theorem euler_pureTensor (κ : ℝ) : ∀ {n : ℕ} (x : Fin n → ℂ),
    (euler κ).pureTensor (show Fin n → (euler κ).H circle from x) = ∏ i, x i
  | 0, x => by
    change (1 : ℂ) = _
    simp
  | n + 1, x => by
    change x 0 • (euler κ).pureTensor (Fin.tail x) = _
    rw [euler_pureTensor κ (Fin.tail x), Fin.prod_univ_succ]
    rfl

/-- The partition function of the connected surfaces of genus `g` with `n` boundary circles in
the rank-one theory is `exp (κ * (2 - 2 * g - n))`. -/
theorem euler_Z_loopSurface (κ : ℝ) (g n : ℕ) :
    (euler κ).Z (loopSurface g n) = Complex.exp (κ * (2 - 2 * g - n)) :=
  eulerWeight_loopSurface g n

/-- In the rank-one theory the inner product of a pure tensor with the partition function of
the connected surfaces of genus `g` is the partition function times the conjugate of the product
of the factors. -/
theorem euler_inner_pureTensor_Z (κ : ℝ) (g : ℕ) {n : ℕ} (x : Fin n → ℂ) :
    inner ℂ ((euler κ).pureTensor (show Fin n → (euler κ).H circle from x))
        ((euler κ).Z (loopSurface g n)) =
      Complex.exp (κ * (2 - 2 * g - n)) * conj (∏ i, x i) :=
  (congrArg₂ (fun a b : (euler κ).H (BraidRep.tensorPow circle n) => inner ℂ a b)
    (euler_pureTensor κ x) (euler_Z_loopSurface κ g n)).trans (RCLike.inner_apply _ _)

end UnitarySurfaceTheory

end BordismB
