/-
The principal homomorphism is the symmetric power of the standard representation.
-/
import Canon.FockGoncharov.HigherTeichmuller.PrincipalHom
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.Logic.Equiv.Fintype

/-!
# The principal homomorphism and symmetric powers

Webb constructs the symmetric power `Sⁿ(V)` as the quotient of the tensor power of `V` by the span
of the differences of two tensors of vectors of which one arises from the other by an interchange of
two places, and identifies it with the homogeneous polynomials of degree `n`. A group that acts on
`V` acts on it factor by factor.

* `Checks.SymmetricPower.interchange`: the submodule by which the tensor power is divided.
* `Checks.SymmetricPower.ker_mk`: the quotient is Mathlib's symmetric power.
* `Checks.SymmetricPower.exists_linearEquiv`: the principal homomorphism `GL₂(R) → GL_{n+1}(R)` is
  the action on the symmetric power `Sⁿ(R²)`, written in the basis `u₀ⁿ⁻ⁱ u₁ⁱ`.
-/

namespace Checks.SymmetricPower

open TensorProduct MvPolynomial FockGoncharov

section Definition

variable (R : Type*) [CommRing R] (n : ℕ) (V : Type*) [AddCommGroup V] [Module R V]

/-- The span of the differences of two tensors `v₁ ⊗ ⋯ ⊗ vₙ` of which one arises from the other by
an interchange of two places. The symmetric power is the quotient of the tensor power by it. -/
def interchange : Submodule R (⨂[R] _ : Fin n, V) :=
  Submodule.span R {t | ∃ (v : Fin n → V) (i j : Fin n),
    t = PiTensorProduct.tprod R v - PiTensorProduct.tprod R (v ∘ Equiv.swap i j)}

variable {n V}

/-- The product `v₁ ⋯ vₙ` of vectors in the symmetric power. -/
def product (v : Fin n → V) : (⨂[R] _ : Fin n, V) ⧸ interchange R n V :=
  Submodule.Quotient.mk (PiTensorProduct.tprod R v)

/-- A product in the symmetric power does not depend on the order of its factors. -/
theorem product_comp_perm (v : Fin n → V) (σ : Equiv.Perm (Fin n)) :
    product R (v ∘ σ) = product R v := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ i j _ h =>
    rw [← h, eq_comm, ← sub_eq_zero, product, product, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨v ∘ σ, i, j, rfl⟩

end Definition

/-- The submodule by which the tensor power is divided is the kernel of the map from the tensor
power to Mathlib's symmetric power.  Mathlib takes the ring and the index set from one universe. -/
theorem ker_mk (R : Type) [CommRing R] (n : ℕ) (V : Type*) [AddCommGroup V] [Module R V] :
    LinearMap.ker (_root_.SymmetricPower.mk R (Fin n) V) = interchange R n V := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
  · have h : addConGen (_root_.SymmetricPower.Rel R (Fin n) V) ≤
        AddCon.ker (interchange R n V).mkQ.toAddMonoidHom := by
      refine AddCon.addConGen_le.2 ?_
      rintro _ _ ⟨σ, v⟩
      exact (product_comp_perm R v σ).symm
    have h' := h (x := x) (y := 0) (Quotient.exact hx)
    exact (Submodule.Quotient.mk_eq_zero _).1 (h'.trans (map_zero _))
  · rintro _ ⟨v, i, j, rfl⟩
    exact sub_eq_zero.2 (_root_.SymmetricPower.tprod_equiv (R := R) (Equiv.swap i j) v).symm

section Pattern

variable {n : ℕ}

/-- The `i`-th choice of factors `u₀` and `u₁`: first `n - i` times `0`, then `i` times `1`. -/
def pattern (i : Fin (n + 1)) (j : Fin n) : Fin 2 :=
  if (j : ℕ) < n - i then 0 else 1

/-- In a choice of `n` factors the factors `u₀` and the factors `u₁` together are `n`. -/
theorem card_eq_zero_add (a : Fin n → Fin 2) :
    (Finset.univ.filter fun j ↦ a j = 0).card + (Finset.univ.filter fun j ↦ a j = 1).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    fun j ↦ a j = 0
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine Eq.trans (congrArg _ (congrArg _ (Finset.filter_congr fun j _ ↦ ?_))) h
  omega

/-- The `i`-th choice has `n - i` factors `u₀` and `i` factors `u₁`. -/
theorem card_pattern (i : Fin (n + 1)) :
    (Finset.univ.filter fun j : Fin n ↦ pattern i j = 0).card = n - i ∧
      (Finset.univ.filter fun j : Fin n ↦ pattern i j = 1).card = i := by
  have h : (Finset.univ.filter fun j : Fin n ↦ pattern i j = 0).card = n - i := by
    have := Fin.card_filter_val_lt (n := n) (m := n - i)
    rw [min_eq_right (Nat.sub_le _ _)] at this
    rw [← this]
    congr 1
    exact Finset.filter_congr fun j _ ↦ by unfold pattern; split_ifs with h <;> simp [h]
  have h' := card_eq_zero_add (pattern i)
  omega

/-- Every choice of factors is one of the patterns up to the order. -/
theorem exists_pattern (a : Fin n → Fin 2) :
    ∃ (i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)), pattern i ∘ σ = a := by
  have h := card_eq_zero_add a
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), (i : ℕ) = (Finset.univ.filter fun j ↦ a j = 1).card :=
    ⟨⟨(Finset.univ.filter fun j ↦ a j = 1).card, by omega⟩, rfl⟩
  obtain ⟨h₀, h₁⟩ := card_pattern i
  have hc : ∀ c : Fin 2, Fintype.card {j // a j = c} = Fintype.card {j // pattern i j = c} := by
    simp only [Fintype.card_subtype, Fin.forall_fin_two]
    omega
  exact ⟨i, Equiv.ofFiberEquiv fun c ↦ Fintype.equivOfCardEq (hc c),
    funext fun j ↦ Equiv.ofFiberEquiv_map _ j⟩

end Pattern

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The linear form in two variables with given coefficients. -/
noncomputable def linearForm : (Fin 2 → R) →ₗ[R] MvPolynomial (Fin 2) R :=
  Fintype.linearCombination R X

/-- The coefficients of a form of degree `n`. -/
noncomputable def coefficients : MvPolynomial (Fin 2) R →ₗ[R] Fin (n + 1) → R :=
  LinearMap.pi fun i ↦ lcoeff R (formExponent i)

/-- The product of `n` linear forms, as a function of their coefficients. -/
noncomputable def productForm :
    MultilinearMap R (fun _ : Fin n ↦ Fin 2 → R) (MvPolynomial (Fin 2) R) :=
  (MultilinearMap.mkPiAlgebra R (Fin n) (MvPolynomial (Fin 2) R)).compLinearMap
    fun _ ↦ linearForm R

/-- This multilinear map takes vectors to the product of the linear forms that have them as
coefficients. -/
theorem productForm_apply (v : Fin n → Fin 2 → R) :
    productForm R n v = ∏ j, linearForm R (v j) := by
  simp [productForm]

/-- An interchange of two factors does not change the coefficients of a product of linear forms. -/
theorem interchange_le : interchange R n (Fin 2 → R) ≤
    LinearMap.ker (coefficients R n ∘ₗ PiTensorProduct.lift (productForm R n)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, i, j, rfl⟩
  simp [productForm_apply, Equiv.prod_comp (Equiv.swap i j) fun k ↦ linearForm R (v k)]

/-- The vector of coefficients of a product of vectors of `R²`. -/
noncomputable def toVector :
    ((⨂[R] _ : Fin n, (Fin 2 → R)) ⧸ interchange R n (Fin 2 → R)) →ₗ[R] Fin (n + 1) → R :=
  (interchange R n (Fin 2 → R)).liftQ _ (interchange_le R n)

/-- A product of vectors goes to the coefficients of the product of their linear forms. -/
theorem toVector_product (v : Fin n → Fin 2 → R) :
    toVector R n (product R v) = coefficients R n (∏ j, linearForm R (v j)) := by
  simp [toVector, product, productForm_apply]

/-- The product `u₀ⁿ⁻ⁱ u₁ⁱ` goes to the `i`-th vector of the standard basis. -/
theorem toVector_pattern (i : Fin (n + 1)) :
    toVector R n (product R fun j ↦ Pi.single (pattern i j) 1) = Pi.single i 1 := by
  have h : ∏ j, linearForm R (Pi.single (pattern i j) 1) =
      monomial (formExponent i) (1 : R) := by
    have hX (c : Fin 2) : ∏ j with pattern i j = c, linearForm R (Pi.single (pattern i j) 1) =
        X c ^ (Finset.univ.filter fun j : Fin n ↦ pattern i j = c).card := by
      refine Finset.prod_eq_pow_card fun j hj ↦ ?_
      rw [(Finset.mem_filter.1 hj).2, linearForm, Fintype.linearCombination_apply_single, one_smul]
    rw [← Finset.prod_fiberwise Finset.univ (pattern i), Fin.prod_univ_two, hX, hX,
      (card_pattern i).1, (card_pattern i).2, formExponent, monomial_eq]
    simp [Finsupp.prod_fintype]
  rw [toVector_product, h]
  ext k
  simp [coefficients, coeff_monomial, formExponent_injective.eq_iff, Pi.single_apply, eq_comm]

/-- The symmetric power of `R²` is free on the products `u₀ⁿ⁻ⁱ u₁ⁱ`. -/
noncomputable def equiv :
    ((⨂[R] _ : Fin n, (Fin 2 → R)) ⧸ interchange R n (Fin 2 → R)) ≃ₗ[R] Fin (n + 1) → R :=
  LinearEquiv.ofLinearMap (toVector R n)
    (Fintype.linearCombination R fun i ↦ product R fun j ↦ Pi.single (pattern i j) 1)
    (by
      refine LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_
      simp [toVector_pattern])
    (by
      refine Submodule.linearMap_qext _ (PiTensorProduct.ext ?_)
      refine Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun R (Fin 2)) fun a ↦ ?_
      obtain ⟨i, σ, rfl⟩ := exists_pattern a
      have h := product_comp_perm R (fun j ↦ (Pi.single (pattern i j) 1 : Fin 2 → R)) σ
      have h' : product R (fun j ↦ (Pi.single ((pattern i ∘ σ) j) 1 : Fin 2 → R)) =
          product R fun j ↦ Pi.single (pattern i j) 1 := h
      change Fintype.linearCombination R _ (toVector R n (product R _)) = product R _
      simp only [Pi.basisFun_apply]
      rw [h', toVector_pattern, Fintype.linearCombination_apply_single, one_smul])

/-- The action of a matrix on forms takes the linear form of a vector to the linear form of its
image. -/
theorem linearSubst_linearForm (g : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) :
    linearSubst g (linearForm R v) = linearForm R (g.mulVec v) := by
  simp [linearSubst, linearForm, Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.mulVec,
    dotProduct, smul_eq_C_mul]
  ring

/-- A product of `n` linear forms is homogeneous of degree `n`. -/
theorem isHomogeneous_prod_linearForm (v : Fin n → Fin 2 → R) :
    (∏ j, linearForm R (v j)).IsHomogeneous n := by
  have h := IsHomogeneous.prod Finset.univ (fun j ↦ linearForm R (v j)) (fun _ ↦ 1) fun j _ ↦ by
    rw [linearForm, Fintype.linearCombination_apply]
    exact IsHomogeneous.sum _ _ 1 fun i _ ↦ by
      simpa [smul_eq_C_mul] using (isHomogeneous_X R i).C_mul (v j i)
  simpa using h

/-- A matrix acts on the symmetric power of `R²`, factor by factor, as its action on binary forms
does on their coefficients. -/
theorem equiv_mulVec (g : Matrix (Fin 2) (Fin 2) R) (v : Fin n → Fin 2 → R) :
    equiv R n (product R fun j ↦ g.mulVec (v j)) =
      (formMatrix (n + 1) g).mulVec (equiv R n (product R v)) := by
  change toVector R n _ = (formMatrix (n + 1) g).mulVec (toVector R n _)
  rw [toVector_product, toVector_product]
  simp only [← linearSubst_linearForm, ← map_prod]
  have h := eq_sum_formExponent (m := n + 1) n.succ_pos (isHomogeneous_prod_linearForm R n v)
  ext i
  conv_lhs => rw [h]
  simp only [coefficients, LinearMap.pi_apply, lcoeff_apply, map_sum, Matrix.mulVec,
    dotProduct, formMatrix, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_one (coeff (formExponent k) _), ← smul_eq_mul, ← smul_monomial, map_smul, coeff_smul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- The principal homomorphism `GL₂(R) → GL_{n+1}(R)` is the representation of `GL₂(R)` on the
symmetric power `Sⁿ(R²)`, the quotient of the tensor power, written in the basis of the products
`u₀ⁿ⁻ⁱ u₁ⁱ`. -/
theorem exists_linearEquiv :
    ∃ e : ((⨂[R] _ : Fin n, (Fin 2 → R)) ⧸ interchange R n (Fin 2 → R)) ≃ₗ[R] Fin (n + 1) → R,
      (∀ i : Fin (n + 1), e (product R fun j ↦
        if (j : ℕ) < n - i then Pi.single 0 1 else Pi.single 1 1) = Pi.single i 1) ∧
      ∀ (g : GL (Fin 2) R) (v : Fin n → Fin 2 → R),
        e (product R fun j ↦ (g : Matrix (Fin 2) (Fin 2) R).mulVec (v j)) =
          (principalHom (n + 1) g : Matrix (Fin (n + 1)) (Fin (n + 1)) R).mulVec
            (e (product R v)) := by
  refine ⟨equiv R n, fun i ↦ ?_, fun g v ↦ equiv_mulVec R n g v⟩
  rw [← toVector_pattern R n i]
  refine congrArg (fun w ↦ toVector R n (product R w)) (funext fun j ↦ ?_)
  unfold pattern
  split_ifs <;> rfl

end Checks.SymmetricPower
