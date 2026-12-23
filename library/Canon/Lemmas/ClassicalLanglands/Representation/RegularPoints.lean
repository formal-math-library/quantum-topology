import Canon.ClassicalLanglands.Representation.Regular
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The regular representation and matrix coefficients on points

Let `G = Spec H` be an affine group scheme over a field `k`.  Its points with values in a
commutative algebra `R` are the maps of algebras from `H` to `R`, a group under convolution.

## Main results

* `HopfAlgebra.biregular_apply_points`: the action of `G × G` on the functions of `G`.
* `FDComod.matrixCoefficientHom_apply_points`: the values of a matrix coefficient.
-/

universe u v

open scoped TensorProduct
open CategoryTheory Coalgebra WithConv Algebra.TensorProduct

variable {k : Type u} [Field k] {R : Type*} [CommRing R] [Algebra k R]

/-- **The regular representation on points**: `(g₁, g₂)` takes a function `f` on `G` to the function
`x ↦ f(g₁⁻¹ x g₂)`.  Here `h` is the inverse of `g₁`. -/
theorem HopfAlgebra.biregular_apply_points {H : Type v} [CommRing H] [HopfAlgebra k H]
    {g₁ g₂ x h : WithConv (H →ₐ[k] R)} (hg : h * g₁ = 1) (f : H) :
    productMap x.ofConv (productMap g₁.ofConv g₂.ofConv) ((biregular k H).coact f) =
      (h * x * g₂) f := by
  have hS : g₁ * toConv (g₁.ofConv.comp (antipodeAlgHom k H)) = 1 := by
    refine WithConv.ofConv_injective (AlgHom.ext fun a => ?_)
    have ha := congrArg g₁.ofConv (HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) a)
    refine Eq.trans ?_ (ha.trans (g₁.ofConv.commutes _))
    refine (AlgHom.convMul_apply _ _ a).trans ?_
    induction comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp
  obtain rfl : h = toConv (g₁.ofConv.comp (antipodeAlgHom k H)) := by
    rw [← mul_one h, ← hS, ← mul_assoc, hg, one_mul]
  -- the first factor
  have h₁ (t : H ⊗[k] H) : productMap x.ofConv g₁.ofConv ((antipode k (A := H)).lTensor H
      (TensorProduct.comm k H H t)) =
        productMap (g₁.ofConv.comp (antipodeAlgHom k H)) x.ofConv t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp [mul_comm]
  -- the second factor
  have h₂ (s : H ⊗[k] H) (b : H) : productMap x.ofConv (productMap g₁.ofConv g₂.ofConv)
      (TensorProduct.assoc k H H H (s ⊗ₜ b)) = productMap x.ofConv g₁.ofConv s * g₂ b := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, add_mul, hp, hq]
    | tmul p q => simp [mul_assoc]
  change productMap x.ofConv (productMap g₁.ofConv g₂.ofConv) (TensorProduct.assoc k H H H
    ((leftTranslationCoact k H).rTensor H (comul f))) = _
  rw [AlgHom.convMul_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul a b =>
    exact (h₂ _ b).trans ((congrArg (· * g₂ b) (h₁ (comul a))).trans
      (congrArg (· * g₂ b) (AlgHom.convMul_apply _ _ a).symm))

/-- **A matrix coefficient on points**: the coefficient of `φ ⊗ v` has the value `φ(x v)` at `x`. -/
theorem FDComod.matrixCoefficientHom_apply_points {H : Type u} [CommRing H] [HopfAlgebra k H]
    (M : FDComod k H) (x : H →ₐ[k] R) (φ : Module.Dual k M) (v : M) :
    x (Comod.Hom.toLinearMap (matrixCoefficientHom M) (φ ⊗ₜ v)) =
      TensorProduct.lid k R (φ.rTensor R (x.toLinearMap.lTensor M (M.coact v))) := by
  change x (TensorProduct.lid k H (φ.rTensor H (M.coact v))) = _
  induction M.coact v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp
