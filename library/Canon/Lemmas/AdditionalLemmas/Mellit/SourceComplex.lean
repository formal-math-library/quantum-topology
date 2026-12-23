import Canon.Lemmas.Supplements.Mellit.NotExact
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Mellit's complex over the symmetric polynomials

Let `A = R ⊗ R` be the tensor product over `k[x_1 + … + x_n]`, and let `R^S` be the symmetric
polynomials. Tensored over `A` with `R ⊗_{R^S} R`, the resolution of `R` with terms `Λ^p V ⊗ A`
becomes the complex with terms `Λ^p V ⊗ R ⊗_{R^S} R`. For two or more variables this complex is not
exact in degree one: there `x_i - x'_i` kills the product of the `x_i - x'_j` with `j ≠ i`.

## Main results

* `AdditionalLemmas.Mellit.not_exact_baseChange`: the complex over `R ⊗_{R^S} R` is no resolution.
-/

open TensorProduct Soergel Supplements.Mellit MvPolynomial

noncomputable section

namespace AdditionalLemmas.Mellit

variable {k : Type} [CommRing k] {n : ℕ}

variable (k) in
/-- The linear form on `V` that sends the class of `c` to `c_i - c_j`. -/
def coordinateDifference (i j : Fin n) : mellitSpace k n →ₗ[k] k :=
  Submodule.liftQ _ ((LinearMap.proj i : (Fin n → k) →ₗ[k] k) - LinearMap.proj j) <| by
    rw [Submodule.span_le]
    rintro _ rfl
    simp

/-- The polynomial ring as an algebra over `A`. -/
abbrev polynomialAlgebra : Algebra (MellitRing k n) (MvPolynomial (Fin n) k) :=
  (multiplication k n).toRingHom.toAlgebra

/-- The polynomial ring as an algebra over `R ⊗_{R^S} R`. -/
abbrev bimoduleRingAlgebra : Algebra (BimoduleRing k n) (MvPolynomial (Fin n) k) :=
  (Algebra.TensorProduct.lmul' (symmetricSubalgebra (Fin n) k)).toRingHom.toAlgebra

attribute [local instance] polynomialAlgebra bimoduleRingAlgebra

/-- The constants act on the polynomial ring in the same way through `A`. -/
theorem isScalarTower_polynomialAlgebra :
    IsScalarTower k (MellitRing k n) (MvPolynomial (Fin n) k) :=
  .of_algebraMap_eq fun c => ((multiplication k n).commutes c).symm

/-- The ring `A` acts on the polynomial ring in the same way through `R ⊗_{R^S} R`. -/
theorem isScalarTower_bimoduleRingAlgebra :
    IsScalarTower (MellitRing k n) (BimoduleRing k n) (MvPolynomial (Fin n) k) :=
  .of_algebraMap_eq fun a => by
    induction a using MellitRing.induction_on with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | tmul f g => exact (Algebra.TensorProduct.lmul'_apply_tmul f g).symm

attribute [local instance] isScalarTower_polynomialAlgebra isScalarTower_bimoduleRingAlgebra

variable (k) in
/-- The linear map from `V ⊗ A` to `R` given by the multiplication and the linear form
`c ↦ c_i - c_j` on `V`. -/
def evalDifference (i j : Fin n) : Koszul k n 1 →ₗ[MellitRing k n] MvPolynomial (Fin n) k :=
  LinearMap.liftBaseChange _ <|
    exteriorPower.alternatingMapLinearEquiv (AlternatingMap.ofSubsingleton k _ _ (0 : Fin 1)
      (Algebra.linearMap k _ ∘ₗ coordinateDifference k i j))

/-- The value at the multiple of a vector. -/
theorem evalDifference_tmul_ιMulti (i j : Fin n) (a : MellitRing k n)
    (v : Fin 1 → mellitSpace k n) :
    evalDifference k i j (a ⊗ₜ exteriorPower.ιMulti k 1 v) =
      multiplication k n a * C (coordinateDifference k i j (v 0)) := by
  rw [evalDifference, LinearMap.liftBaseChange_tmul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- This map vanishes on the boundaries. -/
theorem evalDifference_koszulD (i j : Fin n) (t : Koszul k n 2) :
    evalDifference k i j (koszulD k n 1 t) = 0 := by
  suffices h : evalDifference k i j ∘ₗ koszulD k n 1 = 0 from LinearMap.congr_fun h t
  refine koszul_ext fun v => ?_
  rw [LinearMap.comp_apply, koszulD_tmul_ιMulti, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_zsmul, evalDifference_tmul_ιMulti, map_mul, multiplication_difference, mul_zero,
    zero_mul, smul_zero]

variable (k n) in
/-- For two or more variables the complex with terms `Λ^p V ⊗ R ⊗_{R^S} R` is not exact in degree
one. -/
theorem not_exact_baseChange [Nontrivial k] (hn : 2 ≤ n) :
    ¬ Function.Exact ((koszulD k n 1).baseChange (BimoduleRing k n))
      ((koszulD k n 0).baseChange (BimoduleRing k n)) := by
  intro h
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  obtain ⟨s, hs, hs'⟩ := exists_mul_difference_eq_zero (k := k) i
  obtain ⟨w, hw⟩ := (h (1 ⊗ₜ (s ⊗ₜ exteriorPower.ιMulti k 1 fun _ => vectorClass k i))).1 (by
    have h0 (a : MellitRing k n) (ω : ⋀[k]^0 (mellitSpace k n)) :
        (1 : BimoduleRing k n) ⊗ₜ[MellitRing k n] (a ⊗ₜ[k] ω) =
          toBimoduleRing k n a ⊗ₜ (1 ⊗ₜ ω) := by
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
      rfl
    rw [LinearMap.baseChange_tmul, koszulD_tmul_ιMulti, Fin.sum_univ_one, difference_vectorClass,
      TensorProduct.tmul_smul, h0, hs, TensorProduct.zero_tmul, smul_zero])
  obtain ⟨u, rfl⟩ := TensorProduct.mk_surjective _ _ _ (toBimoduleRing_surjective k n) w
  have hv : coordinateDifference k i j (vectorClass k i) = 1 := by
    change Pi.single (M := fun _ => k) i 1 i - Pi.single (M := fun _ => k) i 1 j = 1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by simp [i, j, Fin.ext_iff]), sub_zero]
  have := congrArg (LinearMap.liftBaseChange (BimoduleRing k n) (evalDifference k i j)) hw
  rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
    LinearMap.liftBaseChange_tmul, evalDifference_koszulD, evalDifference_tmul_ιMulti, hv, map_one,
    mul_one, one_smul, one_smul] at this
  exact hs' this.symm

end AdditionalLemmas.Mellit
