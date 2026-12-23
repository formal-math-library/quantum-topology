/-
A bilinear form invariant under brackets and not under the group.
-/
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Canon.Lemmas.Goldman.Representation.ConePoint

/-!
# The motions of the plane and the law for brackets

The motions `z ↦ i ^ r z + b` of the complex plane form a Lie group with four components and an
abelian Lie algebra.  The real part of the product of the translation parts is a symmetric bilinear
form that satisfies the law `B [z, x] y + B x [z, y] = 0`, but a quarter turn changes its sign.

## Main results

* `Checks.productForm_lie_add_eq_zero`: the law for brackets.
* `Checks.productForm_adjoint_rot`: the change of sign.
-/

open Filter LieGroup
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks

open Goldman.ConePoint
open Goldman.FlipGroup (E₀)

/-- A motion acts on the translation part of an element of the Lie algebra by its rotation. -/
theorem part_adjoint (g : Motion) (X : lieAlgebra) :
    part (adjoint model Motion g X) = turn g.2 * part X := part_ad g X

/-- The Lie algebra of the motions of the plane is abelian. -/
theorem lie_motion_eq_zero (X Y : lieAlgebra) : ⁅X, Y⁆ = 0 := by
  have hev : (fun g : Motion => @id (ℂ × E₀) (adjoint model Motion g⁻¹ Y)) =ᶠ[𝓝 (1 : Motion)]
      fun _ => Y := by
    filter_upwards [continuous_rotationPart.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {(1 : Rot)}).mem_nhds rfl)] with g hg
    refine part_injective ((part_adjoint g⁻¹ Y).trans ?_)
    rw [show g⁻¹.2 = 1 from inv_eq_one.2 hg, map_one, one_mul]
  have h0 : (mfderiv model 𝓘(ℝ, ℂ × E₀) (fun _ : Motion => @id (ℂ × E₀) Y) 1 :
      ℂ × E₀ →L[ℝ] ℂ × E₀) = 0 := mfderiv_const
  exact neg_eq_zero.1 ((mfderiv_adjoint_inv_apply model X Y).symm.trans
    (congrArg (fun L : ℂ × E₀ →L[ℝ] ℂ × E₀ => L X) (hev.mfderiv_eq.trans h0)))

/-- The real part of the product of the translation parts. -/
def productForm : LinearMap.BilinForm ℝ (ℂ × E₀) :=
  ((LinearMap.mul ℝ ℂ).compr₂ Complex.reLm).compl₁₂ (LinearMap.fst ℝ ℂ _) (LinearMap.fst ℝ ℂ _)

/-- The value of the form is the real part of the product of the translation parts. -/
theorem productForm_apply (X Y : lieAlgebra) : productForm X Y = (part X * part Y).re := rfl

/-- The form is symmetric. -/
theorem productForm_comm (X Y : lieAlgebra) : productForm X Y = productForm Y X :=
  congrArg Complex.re (mul_comm (part X) (part Y))

/-- The form satisfies the law for brackets. -/
theorem productForm_lie_add_eq_zero (Z X Y : lieAlgebra) :
    productForm (⁅Z, X⁆ : lieAlgebra) Y + productForm X (⁅Z, Y⁆ : lieAlgebra) = 0 := by
  rw [lie_motion_eq_zero, lie_motion_eq_zero, productForm_apply, productForm_apply]
  have h0 : part (0 : lieAlgebra) = 0 := rfl
  rw [h0, zero_mul, mul_zero, Complex.zero_re, add_zero]

/-- A quarter turn changes the sign of the value of the form on a translation. -/
theorem productForm_adjoint_rot :
    productForm (adjoint model Motion (mk 0 rot) (vector 1))
        (adjoint model Motion (mk 0 rot) (vector 1)) = -1 ∧
      productForm (vector 1) (vector 1) = 1 := by
  rw [productForm_apply, productForm_apply, part_adjoint, mk_snd, turn_rot, part_vector]
  norm_num

end Checks

end
