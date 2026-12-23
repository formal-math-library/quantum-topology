/-
The bimodule of a simple reflection is free of rank two over the polynomials on either side.
-/
import Canon.Lemmas.Checks.Soergel.DoubledLetter

/-!
# Soergel's bimodule of a simple reflection

For a simple reflection `s` of a realization, Jensen takes the bimodule `B_s = R ⊗ R` over the
polynomials fixed by `s`, an object of his category of bimodules that are finitely generated on the
left and on the right.  The library builds it as `Soergel.fixedTensor` of the reflection.  Here it
is shown to be free of rank two on either side, on `1 ⊗ 1` and the root, if `2` is not zero in the
field.  The degree of `1 ⊗ 1` is `-1` and that of the root is `1`.

## Main results

* `existsUnique_left`, `existsUnique_right`: the two bases.
* `root_mem_piece`: the degree of the root in the bimodule.
-/

open MvPolynomial TensorProduct

noncomputable section

namespace Checks.ReflectionBimodule

open Soergel DoubledLetter

variable {k : Type} [Field k] {n : ℕ} {B : Type*} {W : CoxeterMatrix B}
  (P : W.Realization k (Fin n → k)) (s : B)

/-- In the bimodule of a simple reflection `1 ⊗ 1` has degree `-1` and the root has degree `1`. -/
theorem root_mem_piece :
    (1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k P s)]
        (1 : MvPolynomial (Fin n) k) ∈ (reflectionBimodule k P s).piece (-1) 0 ∧
      (1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k P s)] rootPoly k P s ∈
        (reflectionBimodule k P s).piece 1 0 :=
  ⟨pure_mem P s (one_mem_polyPiece k n) (one_mem_polyPiece k n) (by norm_num),
    pure_mem P s (one_mem_polyPiece k n) (rootPoly_mem_polyPiece k P s) (by norm_num)⟩

variable [NeZero (2 : k)]

/-- The map `f ⊗ g ↦ f ∂(e g) / 2` for the divided difference `∂` of the reflection. -/
def coefficient (e : MvPolynomial (Fin n) k) :
    (reflectionBimodule k P s).carrier →ₗ[k] MvPolynomial (Fin n) k :=
  DoubledLetter.lift P s ((LinearMap.mul k (MvPolynomial (Fin n) k)).compl₂
    (halfDifferenceₗ P s ∘ₗ LinearMap.mulLeft k e)) fun c hc f g => by
      change c * f * halfDifference P s (e * g) = f * halfDifference P s (e * (c * g))
      rw [mul_left_comm e c, halfDifference_mul P s hc, mul_left_comm, mul_assoc]

/-- The value of the map on a pure tensor. -/
theorem coefficient_pure (e f g : MvPolynomial (Fin n) k) :
    coefficient P s e (DoubledLetter.pure P s f g) = f * halfDifference P s (e * g) := rfl

/-- The bimodule of a simple reflection is free over the left polynomials, on `1 ⊗ 1` and
`1 ⊗ α`. -/
theorem existsUnique_left (t : MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k P s)]
    MvPolynomial (Fin n) k) :
    ∃! p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k,
      t = p.1 ⊗ₜ 1 + p.2 ⊗ₜ rootPoly k P s := by
  have h : (DoubledLetter.pure P s).flip 1 ∘ₗ coefficient P s (rootPoly k P s) +
      (DoubledLetter.pure P s).flip (rootPoly k P s) ∘ₗ coefficient P s 1 = LinearMap.id :=
    hom_ext P s fun f g => by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, coefficient_pure,
        coefficient_pure, LinearMap.flip_apply, LinearMap.flip_apply, mul_comm f, mul_comm f,
        pure_mul (halfDifference_mem P s _), pure_mul (halfDifference_mem P s _), ← map_add,
        mul_one, one_mul, mul_comm _ (rootPoly k P s), halfDifference_decomposition,
        LinearMap.id_apply]
  refine ⟨(coefficient P s (rootPoly k P s) t, coefficient P s 1 t),
    (LinearMap.congr_fun h t).symm, ?_⟩
  rintro ⟨p, q⟩ rfl
  have hv : ∀ e, coefficient P s e (DoubledLetter.pure P s p 1 +
      DoubledLetter.pure P s q (rootPoly k P s)) =
        p * halfDifference P s e + q * halfDifference P s (e * rootPoly k P s) := fun e => by
    rw [map_add, coefficient_pure, coefficient_pure, mul_one]
  refine Prod.ext ?_ ?_
  · refine ((hv _).trans ?_).symm
    rw [halfDifference_rootPoly, halfDifference_rootPoly_sq, mul_one, mul_zero, add_zero]
  · refine ((hv _).trans ?_).symm
    rw [one_mul, halfDifference_one, halfDifference_rootPoly, mul_zero, mul_one, zero_add]

/-- The bimodule of a simple reflection is free over the right polynomials, on `1 ⊗ 1` and
`α ⊗ 1`. -/
theorem existsUnique_right (t : MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k P s)]
    MvPolynomial (Fin n) k) :
    ∃! p : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k,
      t = 1 ⊗ₜ p.1 + rootPoly k P s ⊗ₜ p.2 := by
  refine (existsUnique_congr fun p => ?_).1
    (existsUnique_left P s (TensorProduct.comm (fixedPoly (rootReflection k P s)) _ _ t))
  rw [← LinearEquiv.eq_symm_apply]
  simp

end Checks.ReflectionBimodule
