import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Pairing
import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Word

/-!
# Functionals on the tensor product of two nil affine Hecke algebras

Two nil affine Hecke algebras of ranks `m` and `n` act on polynomials.  The pairing of polynomials
in `i` variables turns the two actions into functionals on their tensor product over the algebra of
rank `i`.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke TwoKacMoody
open scoped TensorProduct

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

variable (k : Type u) [CommRing k] {m n i : ℕ}

/-- Every divided difference is its own adjoint, over any coefficients. -/
theorem extend_top_dd_mul (j : Fin (i - 1)) (f g : MvPolynomial (Fin i) k) :
    extend k (top i) (extend k (dd i j) f * g) = extend k (top i) (f * extend k (dd i j) g) := by
  have h₁ (f : MvPolynomial (Fin i) ℤ) :
      extend k (top i) ∘ₗ LinearMap.mulLeft k (extend k (dd i j) (map (algebraMap ℤ k) f)) =
        extend k (top i) ∘ₗ LinearMap.mulLeft k (map (algebraMap ℤ k) f) ∘ₗ extend k (dd i j) :=
    linearMap_ext_map fun g => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, extend_map, ← map_mul, top_dd_mul]
  have h₂ : extend k (top i) ∘ₗ LinearMap.mulRight k g ∘ₗ extend k (dd i j) =
      extend k (top i) ∘ₗ LinearMap.mulRight k (extend k (dd i j) g) :=
    linearMap_ext_map fun f => LinearMap.congr_fun (h₁ f) g
  exact LinearMap.congr_fun h₂ f

/-- The divided differences at the last variables, when the other variables are set to zero, over
any coefficients. -/
theorem last_extend_dd (hm : i ≤ m) (j : Fin (i - 1)) (f : MvPolynomial (Fin m) k) :
    last k i m (extend k (dd m (shiftCrossing hm j)) f) = extend k (dd i j) (last k i m f) := by
  have h : (last k i m).toLinearMap ∘ₗ extend k (dd m (shiftCrossing hm j)) =
      extend k (dd i j) ∘ₗ (last k i m).toLinearMap := linearMap_ext_map fun f => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, extend_map, last_map, last_dd]
  exact LinearMap.congr_fun h f

/-- The value of an element of the nil affine Hecke algebra, acting from the right, at a
polynomial. -/
def rightValue (i : ℕ) (f : MvPolynomial (Fin m) k) :
    NilAffineHecke k m →ₗ[k] MvPolynomial (Fin i) k :=
  (last k i m).toLinearMap ∘ₗ LinearMap.applyₗ f ∘ₗ
    (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (rightRep k m).toLinearMap

/-- The value of an element of the nil affine Hecke algebra, acting from the left, at a
polynomial. -/
def leftValue (i : ℕ) (g : MvPolynomial (Fin n) k) :
    NilAffineHecke k n →ₗ[k] MvPolynomial (Fin i) k :=
  (last k i n).toLinearMap ∘ₗ LinearMap.applyₗ g ∘ₗ (leftRep k n).toLinearMap

variable {k}

/-- The functional on the tensor product over `k` that belongs to two polynomials. -/
def preFunctional (i : ℕ) (f : MvPolynomial (Fin m) k) (g : MvPolynomial (Fin n) k) :
    NilAffineHecke k m ⊗[k] NilAffineHecke k n →ₗ[k] MvPolynomial (Fin i) k :=
  extend k (top i) ∘ₗ LinearMap.mul' k (MvPolynomial (Fin i) k) ∘ₗ
    TensorProduct.map (rightValue k i f) (leftValue k i g)

/-- The value of the functional at a tensor over `k`. -/
theorem preFunctional_tmul (f : MvPolynomial (Fin m) k) (g : MvPolynomial (Fin n) k)
    (x : NilAffineHecke k m) (y : NilAffineHecke k n) :
    preFunctional i f g (x ⊗ₜ y) = extend k (top i)
      (last k i m ((rightRep k m x).unop f) * last k i n (leftRep k n y g)) := rfl

/-- The functional is balanced over the nil affine Hecke algebra of the last `i` strands. -/
theorem preFunctional_balanced (hm : i ≤ m) (hn : i ≤ n) (f : MvPolynomial (Fin m) k)
    (g : MvPolynomial (Fin n) k) {p : NilAffineHecke k m × NilAffineHecke k n}
    (hp : p ∈ shiftPairs k m n i hm hn) (x : NilAffineHecke k m) (y : NilAffineHecke k n) :
    preFunctional i f g ((x * p.1) ⊗ₜ y) = preFunctional i f g (x ⊗ₜ (p.2 * y)) := by
  rw [preFunctional_tmul, preFunctional_tmul, map_mul (rightRep k m), map_mul (leftRep k n),
    MulOpposite.unop_mul, Module.End.mul_apply, Module.End.mul_apply]
  rcases hp with ⟨r, rfl⟩ | ⟨j, hj, rfl⟩
  · have h₁ := last_X k hm r
    have h₂ := last_X k hn r
    simp only [shift] at h₁ h₂
    rw [rightRep_poly_X, leftRep_poly, map_mul (last k i m), map_mul (last k i n), h₁, h₂]
    congr 1
    ring
  · have hj : j < i - 1 := hj
    have h₁ : atIndex (dd m) (j + (m - i)) = dd m (shiftCrossing hm ⟨j, hj⟩) :=
      dif_pos (by omega)
    have h₂ : atIndex (dd n) (j + (n - i)) = dd n (shiftCrossing hn ⟨j, hj⟩) :=
      dif_pos (by omega)
    rw [rightRep_T, leftRep_T, h₁, h₂, last_extend_dd, last_extend_dd, extend_top_dd_mul]

/-- The functional on the tensor product that belongs to two polynomials. -/
def functional (hm : i ≤ m) (hn : i ≤ n) (f : MvPolynomial (Fin m) k) (g : MvPolynomial (Fin n) k) :
    BalancedTensor k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn) →ₗ[k]
      MvPolynomial (Fin i) k :=
  (balancedRel k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn)).liftQ
    (preFunctional i f g) (Submodule.span_le.2 (by
      rintro _ ⟨p, hp, x, y, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact preFunctional_balanced hm hn f g hp x y))

/-- The value of the functional at a tensor. -/
theorem functional_tmul (hm : i ≤ m) (hn : i ≤ n) (f : MvPolynomial (Fin m) k)
    (g : MvPolynomial (Fin n) k) (x : NilAffineHecke k m) (y : NilAffineHecke k n) :
    functional hm hn f g (BalancedTensor.tmul k _ x y) = extend k (top i)
      (last k i m ((rightRep k m x).unop f) * last k i n (leftRep k n y g)) := rfl

end ComplementaryLemmas.SlTwoMultiplicity
