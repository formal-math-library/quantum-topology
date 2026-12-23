import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# A weighted matrix coalgebra with one-sided adjunction identities

The two adjunction identities `(Δa, b ⊗ c) = (a ⊗ c̄, Δb)` and `(Δa, b ⊗ c) = (b̄ ⊗ a, Δc)` of a
coalgebra with inner product and antiinvolution are independent.  For a cocommutative coalgebra
each follows from the other, so a witness cannot be cocommutative: this file builds the smallest
one, on the `2 × 2` complex matrices with the Euclidean inner product of the entries.

With weights `s₀ = 1`, `s₁ = 2`, the coproduct is `Δ e_{ij} = Σ_k s_k e_{ik} ⊗ e_{kj}` and the
counit is `ε e_{ij} = δ_{ij} / s_i`.  For real non-zero `u₀`, `u₁` the conjugate-linear map
`e_{ij} ↦ (u_j / u_i) e_{ji}` is an involution that reverses the coproduct.  The product adjoint
to `Δ` has the matrix units `e_{ij} / s_j`; for `u = s` the map is the conjugate transpose in
these units and left multiplication by `b` has adjoint left multiplication by `b̄`, which is the
second identity, while for `u = s⁻¹` right multiplication by `c` has adjoint right multiplication
by `c̄`, which is the first.  Neither map satisfies the other identity.

## Main definitions

* `WeightedMatrix`: the carrier, a copy of `EuclideanSpace ℂ (Fin 2 × Fin 2)`, with its
  coalgebra structure `WeightedMatrix.instCoalgebra`.
* `WeightedMatrix.twist u`: the conjugate-linear map `e_{ij} ↦ (u_j / u_i) e_{ji}`.

## Main results

* `WeightedMatrix.twist_twist`, `WeightedMatrix.comul_twist`: `twist u` is an involution, for
  real `u`, that reverses the coproduct.
* `WeightedMatrix.inner_comul_right`: `(Δa, b ⊗ c) = (b̄ ⊗ a, Δc)` for `twist weight`.
* `WeightedMatrix.inner_comul_left`: `(Δa, b ⊗ c) = (a ⊗ c̄, Δb)` for `twist weight⁻¹`.
* `WeightedMatrix.inner_comul_unit`, `WeightedMatrix.inner_tmul_twist_comul_unit`,
  `WeightedMatrix.inner_twist_tmul_comul_unit`: at `a = e₀₀`, `b = e₀₁`, `c = e₁₀` the left side
  of both identities is `2`, while the right side of the first for `twist weight` and that of
  the second for `twist weight⁻¹` are `1 / 2`.
-/

open scoped TensorProduct

noncomputable section

/-- The `2 × 2` complex matrices as a Euclidean space: the entries are the coordinates, so the
matrix units are orthonormal.  A copy of `EuclideanSpace ℂ (Fin 2 × Fin 2)`, so that it can carry
its own coalgebra structure. -/
def WeightedMatrix : Type := EuclideanSpace ℂ (Fin 2 × Fin 2)

namespace WeightedMatrix

/-- The norm of `WeightedMatrix` is the Euclidean norm of the four entries. -/
instance instNormedAddCommGroup : NormedAddCommGroup WeightedMatrix :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 2 × Fin 2)))

/-- The inner product of `WeightedMatrix` is `(a, b) = Σ conj(a_{ij}) b_{ij}`. -/
instance instInnerProductSpace : InnerProductSpace ℂ WeightedMatrix :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 2 × Fin 2)))

/-- The weights `s₀ = 1`, `s₁ = 2`. -/
def weight (i : Fin 2) : ℂ := (i : ℕ) + 1

/-- The first weight is `1`. -/
theorem weight_zero : weight 0 = 1 := by simp [weight]

/-- The second weight is `2`. -/
theorem weight_one : weight 1 = 2 := by norm_num [weight]

/-- The weights do not vanish. -/
theorem weight_ne_zero (i : Fin 2) : weight i ≠ 0 := by
  fin_cases i
  · simp [weight]
  · norm_num [weight]

/-- The weights are real. -/
theorem star_weight (i : Fin 2) : star (weight i) = weight i := by
  simp [weight]

/-- The basis of matrix units of `WeightedMatrix`. -/
def basis : Module.Basis (Fin 2 × Fin 2) ℂ WeightedMatrix :=
  PiLp.basisFun 2 ℂ (Fin 2 × Fin 2)

/-- The matrix unit `e_{ij}`. -/
def unit (i j : Fin 2) : WeightedMatrix := basis (i, j)

/-- The `(i, j)` entry, as a linear functional. -/
def entry (i j : Fin 2) : WeightedMatrix →ₗ[ℂ] ℂ := basis.coord (i, j)

/-- The `(i, j)` entry of `e_{kl}` is `1` if `(k, l) = (i, j)` and `0` otherwise. -/
theorem entry_unit (i j k l : Fin 2) :
    entry i j (unit k l) = if k = i ∧ l = j then 1 else 0 := by
  rw [entry, unit, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [Prod.ext_iff]

/-- Two elements of `WeightedMatrix` with the same entries are equal. -/
theorem ext {a b : WeightedMatrix} (h : ∀ i j, entry i j a = entry i j b) : a = b :=
  basis.repr.injective (Finsupp.ext fun ⟨i, j⟩ => h i j)

/-- Linear maps out of `WeightedMatrix` that agree on the matrix units are equal. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : WeightedMatrix →ₗ[ℂ] M}
    (h : ∀ i j, f (unit i j) = g (unit i j)) : f = g :=
  basis.ext fun ⟨i, j⟩ => h i j

/-- The inner product with a matrix unit on the left is the entry. -/
theorem inner_unit_left (i j : Fin 2) (v : WeightedMatrix) :
    inner ℂ (unit i j) v = entry i j v := by
  have h := EuclideanSpace.inner_single_left (𝕜 := ℂ) (i, j) (1 : ℂ)
    (show EuclideanSpace ℂ (Fin 2 × Fin 2) from v)
  rw [map_one, one_mul] at h
  have h1 : unit i j = (EuclideanSpace.single (i, j) (1 : ℂ) : EuclideanSpace ℂ (Fin 2 × Fin 2)) :=
    PiLp.basisFun_apply 2 ℂ (Fin 2 × Fin 2) (i, j)
  rw [h1]
  exact h

/-- The inner product with a matrix unit on the right is the conjugate of the entry. -/
theorem inner_unit_right (v : WeightedMatrix) (i j : Fin 2) :
    inner ℂ v (unit i j) = star (entry i j v) := by
  rw [← inner_conj_symm, inner_unit_left]
  rfl

/-- The basis `e_{ij} ⊗ e_{kl}` of the tensor square of `WeightedMatrix`. -/
def tensorBasis :
    Module.Basis ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ (WeightedMatrix ⊗[ℂ] WeightedMatrix) :=
  basis.tensorProduct basis

/-- The coefficient of `e_{ij} ⊗ e_{kl}`, as a linear functional on the tensor square. -/
def coeff (i j k l : Fin 2) : WeightedMatrix ⊗[ℂ] WeightedMatrix →ₗ[ℂ] ℂ :=
  tensorBasis.coord ((i, j), (k, l))

/-- The coefficient of `e_{ij} ⊗ e_{kl}` in `u ⊗ v` is `u_{ij} v_{kl}`. -/
theorem coeff_tmul (i j k l : Fin 2) (u v : WeightedMatrix) :
    coeff i j k l (u ⊗ₜ[ℂ] v) = entry i j u * entry k l v := by
  simp only [coeff, tensorBasis, entry, Module.Basis.coord_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- Two elements of the tensor square with the same coefficients are equal. -/
theorem tensor_ext {u v : WeightedMatrix ⊗[ℂ] WeightedMatrix}
    (h : ∀ i j k l, coeff i j k l u = coeff i j k l v) : u = v :=
  tensorBasis.repr.injective (Finsupp.ext fun ⟨⟨i, j⟩, ⟨k, l⟩⟩ => h i j k l)

/-- The inner product of the tensor square is additive in the first variable. -/
theorem inner_add_tensor_left (x y z : WeightedMatrix ⊗[ℂ] WeightedMatrix) :
    inner ℂ (x + y) z = inner ℂ x z + inner ℂ y z :=
  inner_add_left x y z

/-- The inner product of the tensor square is additive in the second variable. -/
theorem inner_add_tensor_right (x y z : WeightedMatrix ⊗[ℂ] WeightedMatrix) :
    inner ℂ x (y + z) = inner ℂ x y + inner ℂ x z :=
  inner_add_right x y z

/-- The inner product of the tensor square is conjugate-linear in the first variable. -/
theorem inner_smul_tensor_left (r : ℂ) (x y : WeightedMatrix ⊗[ℂ] WeightedMatrix) :
    inner ℂ (r • x) y = star r * inner ℂ x y :=
  inner_smul_left x y r

/-- The inner product of the tensor square is linear in the second variable. -/
theorem inner_smul_tensor_right (r : ℂ) (x y : WeightedMatrix ⊗[ℂ] WeightedMatrix) :
    inner ℂ x (r • y) = r * inner ℂ x y :=
  inner_smul_right x y r

/-- The inner product of two pure tensors is the product of the inner products. -/
theorem inner_tmul (u v u' v' : WeightedMatrix) :
    inner ℂ (u ⊗ₜ[ℂ] v) (u' ⊗ₜ[ℂ] v') = inner ℂ u u' * inner ℂ v v' :=
  TensorProduct.inner_tmul ℂ u u' v v'

/-- The weighted coproduct `a ↦ Σ_{i,j,k} s_k a_{ij} e_{ik} ⊗ e_{kj}`. -/
def comulMap : WeightedMatrix →ₗ[ℂ] WeightedMatrix ⊗[ℂ] WeightedMatrix :=
  ∑ i, ∑ j, ∑ k, (weight k • entry i j).smulRight (unit i k ⊗ₜ[ℂ] unit k j)

/-- The weighted coproduct of `a` is `Σ_{i,j,k} s_k a_{ij} e_{ik} ⊗ e_{kj}`. -/
theorem comulMap_apply (a : WeightedMatrix) :
    comulMap a = ∑ i, ∑ j, ∑ k, (weight k * entry i j a) • (unit i k ⊗ₜ[ℂ] unit k j) := by
  simp only [comulMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    smul_eq_mul]

/-- The weighted coproduct of a matrix unit: `Δ e_{ij} = Σ_k s_k e_{ik} ⊗ e_{kj}`. -/
theorem comulMap_unit (i j : Fin 2) :
    comulMap (unit i j) = ∑ k, weight k • (unit i k ⊗ₜ[ℂ] unit k j) := by
  rw [comulMap_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, entry_unit]

/-- The coefficient of `e_{pq} ⊗ e_{rt}` in `Δa` is `s_q a_{pt}` if `q = r` and `0` otherwise. -/
theorem coeff_comulMap (a : WeightedMatrix) (p q r t : Fin 2) :
    coeff p q r t (comulMap a) = if q = r then weight q * entry p t a else 0 := by
  rw [comulMap_apply]
  simp only [map_sum, map_smul, coeff_tmul, entry_unit, smul_eq_mul]
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases t <;> simp [Fin.sum_univ_two]

/-- The weighted counit `a ↦ Σ_i a_{ii} / s_i`. -/
def counitMap : WeightedMatrix →ₗ[ℂ] ℂ := ∑ i, (weight i)⁻¹ • entry i i

/-- The weighted counit of a matrix unit: `ε e_{ij} = δ_{ij} / s_i`. -/
theorem counitMap_unit (i j : Fin 2) :
    counitMap (unit i j) = if i = j then (weight i)⁻¹ else 0 := by
  simp only [counitMap, LinearMap.sum_apply, LinearMap.smul_apply, entry_unit, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- The weighted matrix coalgebra: `Δ e_{ij} = Σ_k s_k e_{ik} ⊗ e_{kj}`, `ε e_{ij} = δ_{ij} / s_i`.
It is not cocommutative. -/
instance instCoalgebra : Coalgebra ℂ WeightedMatrix where
  comul := comulMap
  counit := counitMap
  coassoc := by
    refine linearMap_ext fun i j => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comulMap_unit, map_sum, map_smul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.assoc_tmul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  rTensor_counit_comp_comul := by
    refine linearMap_ext fun i j => ?_
    simp only [LinearMap.comp_apply, comulMap_unit, map_sum, map_smul, LinearMap.rTensor_tmul,
      counitMap_unit, TensorProduct.mk_apply]
    fin_cases i <;> simp [Fin.sum_univ_two, weight_ne_zero, TensorProduct.smul_tmul']
  lTensor_counit_comp_comul := by
    refine linearMap_ext fun i j => ?_
    simp only [LinearMap.comp_apply, comulMap_unit, map_sum, map_smul, LinearMap.lTensor_tmul,
      counitMap_unit, LinearMap.flip_apply, TensorProduct.mk_apply]
    fin_cases j <;> simp [Fin.sum_univ_two] <;>
      rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_inv_cancel₀ (weight_ne_zero _)]

/-- The coproduct of `WeightedMatrix` is the weighted coproduct. -/
theorem comul_eq : (Coalgebra.comul (R := ℂ) (A := WeightedMatrix)) = comulMap := rfl

/-- The conjugate-linear map `e_{ij} ↦ (u_j / u_i) e_{ji}`, a conjugate transpose rescaled by the
diagonal matrix `u`. -/
def twist (u : Fin 2 → ℂ) : WeightedMatrix →ₗ⋆[ℂ] WeightedMatrix where
  toFun a := ∑ i, ∑ j, (u j / u i * star (entry i j a)) • unit j i
  map_add' a b := by
    simp only [map_add, star_add, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [map_smul, smul_eq_mul, star_mul', Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      congr 1
      simp only [Complex.star_def]
      ring

/-- The map `twist u` sends `a` to `Σ_{i,j} (u_j / u_i) conj(a_{ij}) e_{ji}`. -/
theorem twist_apply (u : Fin 2 → ℂ) (a : WeightedMatrix) :
    twist u a = ∑ i, ∑ j, (u j / u i * star (entry i j a)) • unit j i := rfl

/-- The `(i, j)` entry of `twist u a` is `(u_i / u_j) conj(a_{ji})`. -/
theorem entry_twist (u : Fin 2 → ℂ) (a : WeightedMatrix) (i j : Fin 2) :
    entry i j (twist u a) = u i / u j * star (entry j i a) := by
  rw [twist_apply]
  simp only [map_sum, map_smul, entry_unit, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- On matrix units, `twist u e_{ij} = (u_j / u_i) e_{ji}`. -/
theorem twist_unit (u : Fin 2 → ℂ) (i j : Fin 2) :
    twist u (unit i j) = (u j / u i) • unit j i := by
  refine ext fun k l => ?_
  rw [entry_twist, map_smul, entry_unit, entry_unit, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

/-- For real non-zero `u₀`, `u₁` the map `twist u` is an involution. -/
theorem twist_twist {u : Fin 2 → ℂ} (hu : ∀ i, u i ≠ 0) (hr : ∀ i, star (u i) = u i)
    (a : WeightedMatrix) : twist u (twist u a) = a := by
  refine ext fun i j => ?_
  rw [entry_twist, entry_twist, star_mul', star_star, star_div₀, hr, hr]
  have hi := hu i
  have hj := hu j
  field_simp

/-- For non-zero `u₀`, `u₁` the map `twist u` reverses the coproduct: if `Δa = Σ xᵢ ⊗ yᵢ` then
`Δ(twist u a) = Σ twist u yᵢ ⊗ twist u xᵢ`. -/
theorem comul_twist {u : Fin 2 → ℂ} (hu : ∀ i, u i ≠ 0) (a : WeightedMatrix) (n : ℕ)
    (x y : Fin n → WeightedMatrix)
    (h : Coalgebra.comul (R := ℂ) a = ∑ i, x i ⊗ₜ[ℂ] y i) :
    Coalgebra.comul (R := ℂ) (twist u a) = ∑ i, twist u (y i) ⊗ₜ[ℂ] twist u (x i) := by
  rw [comul_eq] at h ⊢
  refine tensor_ext fun p q r t => ?_
  have hc := congrArg (coeff t r q p) h
  rw [coeff_comulMap, map_sum] at hc
  simp only [coeff_tmul] at hc
  rw [coeff_comulMap, map_sum]
  simp only [coeff_tmul, entry_twist]
  have key : ∑ i, u p / u q * star (entry q p (y i)) * (u r / u t * star (entry t r (x i))) =
      u p / u q * (u r / u t) * star (∑ i, entry t r (x i) * entry q p (y i)) := by
    rw [star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul']; ring
  rw [key, ← hc]
  have hq := hu q
  have ht := hu t
  by_cases hqr : q = r
  · subst hqr
    rw [if_pos rfl, if_pos rfl, star_mul', star_weight]
    field_simp
  · rw [if_neg hqr, if_neg (Ne.symm hqr), star_zero, mul_zero]

/-- The inverse weights do not vanish. -/
theorem inv_weight_ne_zero (i : Fin 2) : weight⁻¹ i ≠ 0 :=
  inv_ne_zero (weight_ne_zero i)

/-- The inverse weights are real. -/
theorem star_inv_weight (i : Fin 2) : star (weight⁻¹ i) = weight⁻¹ i := by
  rw [Pi.inv_apply, star_inv₀, star_weight]

/-- The second adjunction identity `(Δa, b ⊗ c) = (b̄ ⊗ a, Δc)` holds in `WeightedMatrix` for
`twist weight`: both sides are `Σ_{i,j,k} s_k conj(a_{ij}) b_{ik} c_{kj}`. -/
theorem inner_comul_right (a b c : WeightedMatrix) :
    inner ℂ (Coalgebra.comul (R := ℂ) a) (b ⊗ₜ[ℂ] c) =
      inner ℂ (twist weight b ⊗ₜ[ℂ] a) (Coalgebra.comul (R := ℂ) c) := by
  rw [comul_eq, comulMap_apply, comulMap_apply]
  simp only [Fin.sum_univ_two, inner_add_tensor_left, inner_add_tensor_right,
    inner_smul_tensor_left, inner_smul_tensor_right, inner_tmul, inner_unit_left,
    inner_unit_right, entry_twist, weight_zero, weight_one, star_mul', star_star, star_div₀,
    star_one, star_ofNat]
  ring

/-- The first adjunction identity `(Δa, b ⊗ c) = (a ⊗ c̄, Δb)` holds in `WeightedMatrix` for
`twist weight⁻¹`: both sides are `Σ_{i,j,k} s_k conj(a_{ij}) b_{ik} c_{kj}`. -/
theorem inner_comul_left (a b c : WeightedMatrix) :
    inner ℂ (Coalgebra.comul (R := ℂ) a) (b ⊗ₜ[ℂ] c) =
      inner ℂ (a ⊗ₜ[ℂ] twist weight⁻¹ c) (Coalgebra.comul (R := ℂ) b) := by
  rw [comul_eq, comulMap_apply, comulMap_apply]
  simp only [Fin.sum_univ_two, inner_add_tensor_left, inner_add_tensor_right,
    inner_smul_tensor_left, inner_smul_tensor_right, inner_tmul, inner_unit_left,
    inner_unit_right, entry_twist, Pi.inv_apply, weight_zero, weight_one, star_mul', star_star,
    star_div₀, star_one, star_inv₀, star_ofNat]
  ring

/-- The left side of both adjunction identities at `a = e₀₀`, `b = e₀₁`, `c = e₁₀`:
`(Δe₀₀, e₀₁ ⊗ e₁₀) = s₁ = 2`. -/
theorem inner_comul_unit :
    inner ℂ (Coalgebra.comul (R := ℂ) (unit 0 0)) (unit 0 1 ⊗ₜ[ℂ] unit 1 0) = 2 := by
  rw [comul_eq, comulMap_unit]
  simp only [Fin.sum_univ_two, inner_add_tensor_left, inner_smul_tensor_left, inner_tmul,
    inner_unit_left, entry_unit, weight_zero, weight_one]
  simp

/-- The right side of the first adjunction identity for `twist weight` at `a = e₀₀`, `b = e₀₁`,
`c = e₁₀`: `(e₀₀ ⊗ ē₁₀, Δe₀₁) = s₀² / s₁ = 1 / 2`. -/
theorem inner_tmul_twist_comul_unit :
    inner ℂ (unit 0 0 ⊗ₜ[ℂ] twist weight (unit 1 0)) (Coalgebra.comul (R := ℂ) (unit 0 1)) =
      1 / 2 := by
  rw [comul_eq, comulMap_unit, twist_unit, TensorProduct.tmul_smul]
  simp only [Fin.sum_univ_two, inner_add_tensor_right, inner_smul_tensor_left,
    inner_smul_tensor_right, inner_tmul, inner_unit_left, entry_unit, weight_zero, weight_one]
  simp

/-- The right side of the second adjunction identity for `twist weight⁻¹` at `a = e₀₀`,
`b = e₀₁`, `c = e₁₀`: `(ē₀₁ ⊗ e₀₀, Δe₁₀) = s₀² / s₁ = 1 / 2`. -/
theorem inner_twist_tmul_comul_unit :
    inner ℂ (twist weight⁻¹ (unit 0 1) ⊗ₜ[ℂ] unit 0 0) (Coalgebra.comul (R := ℂ) (unit 1 0)) =
      1 / 2 := by
  rw [comul_eq, comulMap_unit, twist_unit, ← TensorProduct.smul_tmul']
  simp only [Fin.sum_univ_two, inner_add_tensor_right, inner_smul_tensor_left,
    inner_smul_tensor_right, inner_tmul, inner_unit_left, entry_unit, Pi.inv_apply, weight_zero,
    weight_one]
  simp

end WeightedMatrix
