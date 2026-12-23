import Canon.Lemmas.Hopf.TensorLegs
import Canon.Lemmas.Hopf.TensorSwap

/-!
# The double braiding from the two hexagon laws

For an algebra map `Δ : A → A ⊗ A`, an element `R` of `A ⊗ A` and a unit `Φ` of `(A ⊗ A) ⊗ A`,
the law for `(Δ ⊗ id)(R)` and the law for `(id ⊗ Δ)(R)`, with its legs renumbered, multiply to
the value of `Δ ⊗ id` on `R₂₁ R`. Neither invertibility of `R` nor any other law is used.

## Main results

* `Export.comul_doubleBraiding`: the value of `Δ ⊗ id` on `R₂₁ R`.
-/

open TensorProduct Hopf

namespace Export

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The cyclic renumbering of three legs moves `R₁₃` to `R₃₂`. -/
theorem swapLast_swapFirst_oneThree (R : A ⊗[k] A) :
    swapLast k A (swapFirst k A (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A) (Algebra.TensorProduct.comm k A A R) := by
  induction R with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The cyclic renumbering of three legs moves `R₁₂` to `R₃₁`. -/
theorem swapLast_swapFirst_oneTwo (R : A ⊗[k] A) :
    swapLast k A (swapFirst k A
        ((Algebra.TensorProduct.includeLeft : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A) R)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A) (Algebra.TensorProduct.comm k A A R) := by
  induction R with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The cyclic renumbering of three legs carries `(id ⊗ Δ)(R)` to `(Δ ⊗ id)(R₂₁)`. -/
theorem swapLast_swapFirst_comulLast (Δ : A →ₐ[k] A ⊗[k] A) (R : A ⊗[k] A) :
    swapLast k A (swapFirst k A (comulLast A Δ R)) =
      Algebra.TensorProduct.map Δ (AlgHom.id k A) (Algebra.TensorProduct.comm k A A R) := by
  induction R with
  | zero => simp
  | tmul a b =>
    rw [comulLast_tmul, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    generalize Δ b = x
    induction x with
    | zero => simp
    | tmul c d => simp
    | add x y hx hy => simp only [tmul_add, add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The two hexagon laws give
`(Δ ⊗ id)(R₂₁ R) = Φ⁻¹ R₃₂ Φ₁₃₂ R₃₁ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ`. -/
theorem comul_doubleBraiding (Δ : A →ₐ[k] A ⊗[k] A) (R : A ⊗[k] A)
    (Φ : ((A ⊗[k] A) ⊗[k] A)ˣ)
    (h₁ : Algebra.TensorProduct.map Δ (AlgHom.id k A) R =
      swapLast k A (swapFirst k A Φ.val) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R *
        swapLast k A Φ⁻¹.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R * Φ.val)
    (h₂ : comulLast A Δ R =
      swapFirst k A (swapLast k A Φ⁻¹.val) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R *
        swapFirst k A Φ.val *
        (Algebra.TensorProduct.includeLeft : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A) R * Φ⁻¹.val) :
    Algebra.TensorProduct.map Δ (AlgHom.id k A) (Algebra.TensorProduct.comm k A A R * R) =
      Φ⁻¹.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) (Algebra.TensorProduct.comm k A A R) *
        swapLast k A Φ.val *
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
            (AlgHom.id k A) (Algebra.TensorProduct.comm k A A R) *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
            (AlgHom.id k A) R) *
        swapLast k A Φ⁻¹.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) R * Φ.val := by
  have h₃ : Algebra.TensorProduct.map Δ (AlgHom.id k A) (Algebra.TensorProduct.comm k A A R) =
      Φ⁻¹.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) (Algebra.TensorProduct.comm k A A R) *
        swapLast k A Φ.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
          (AlgHom.id k A) (Algebra.TensorProduct.comm k A A R) *
        swapLast k A (swapFirst k A Φ⁻¹.val) := by
    rw [← swapLast_swapFirst_comulLast, h₂]
    simp only [map_mul, swapFirst_swapFirst, swapLast_swapLast, swapLast_swapFirst_oneThree,
      swapLast_swapFirst_oneTwo]
  have hc : swapLast k A (swapFirst k A Φ⁻¹.val) * swapLast k A (swapFirst k A Φ.val) = 1 := by
    rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  rw [map_mul, h₃, h₁]
  simp only [mul_assoc]
  rw [← mul_assoc (swapLast k A (swapFirst k A Φ⁻¹.val)), hc, one_mul]

end Export
