import Canon.AlgebraicGeometry.DModule.Transfer
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Derivation.Lie

/-!
# Differential operators in coordinates

Let `A` be an algebra over a field of characteristic zero with coordinates: functions `x_i` and
derivations `∂_i` such that `∂_i x_j` is the Kronecker symbol and a derivation which kills all
`x_i` is zero. This holds for polynomial rings in finitely many variables and for étale algebras
over them.

* `mem_diffOp_iff`, `symOp_injective`: every differential operator is `Σ c_α ∂^α` in one way.
* `coordTranspose`: the transpose `Σ c_α ∂^α ↦ Σ (-∂)^α c_α` is an involutive anti-automorphism of
  the differential operators which fixes functions.
* `coordTranspose_derEnd`, `lieDerivative_det`: it belongs to the volume form
  `dx_1 ∧ … ∧ dx_n`, because the transpose of a derivation `θ` is `-θ - div θ`, where `div θ` times
  the form is the Lie derivative of the form along `θ`.
-/

namespace ComplementaryLemmas.DirectImage

open MvPolynomial MulOpposite
open scoped IsMulCommutative

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A derivation as an endomorphism of the underlying vector space. -/
def derEnd (θ : Derivation k A A) : Module.End k A := θ.toLinearMap

@[simp]
theorem derEnd_apply (θ : Derivation k A A) (a : A) : derEnd θ a = θ a := rfl

theorem derEnd_mul_lmul (θ : Derivation k A A) (a : A) :
    derEnd θ * Algebra.lmul k A a = Algebra.lmul k A a * derEnd θ + Algebra.lmul k A (θ a) :=
  LinearMap.ext fun c => by simp [mul_comm]

/-- `p ↦ p(∂)` for commuting derivations `∂_i`. -/
noncomputable def polyOp (d : ι → Derivation k A A)
    (h : ∀ i j, derEnd (d i) * derEnd (d j) = derEnd (d j) * derEnd (d i)) :
    MvPolynomial ι k →ₐ[k] Module.End k A :=
  haveI := Algebra.isMulCommutative_adjoin k (s := Set.range fun i => derEnd (d i))
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  (Algebra.adjoin k (Set.range fun i => derEnd (d i))).val.comp
    (aeval fun i => ⟨derEnd (d i), Algebra.subset_adjoin ⟨i, rfl⟩⟩)

variable {d : ι → Derivation k A A}
  {h : ∀ i j, derEnd (d i) * derEnd (d j) = derEnd (d j) * derEnd (d i)}

@[simp]
theorem polyOp_X (i : ι) : polyOp d h (X i) = derEnd (d i) := by
  simp [polyOp]

/-- `Σ c_α ξ^α ↦ Σ c_α ∂^α`. -/
noncomputable def symOp (d : ι → Derivation k A A)
    (h : ∀ i j, derEnd (d i) * derEnd (d j) = derEnd (d j) * derEnd (d i)) :
    MvPolynomial ι A →+ Module.End k A :=
  AddMonoidAlgebra.liftNC (Algebra.lmul k A).toLinearMap.toAddMonoidHom
    fun α => polyOp d h (monomial α.toAdd 1)

/-- `Σ c_α ξ^α ↦ Σ (-∂)^α c_α`, in the opposite ring. -/
noncomputable def symOpRev (d : ι → Derivation k A A)
    (h : ∀ i j, derEnd (d i) * derEnd (d j) = derEnd (d j) * derEnd (d i)) :
    MvPolynomial ι A →+ (Module.End k A)ᵐᵒᵖ :=
  AddMonoidAlgebra.liftNC
    (opAddEquiv.toAddMonoidHom.comp (Algebra.lmul k A).toLinearMap.toAddMonoidHom)
    fun α => op (polyOp d h (aeval (fun i => -X i) (monomial α.toAdd (1 : k))))

theorem symOp_monomial (α : ι →₀ ℕ) (c : A) :
    symOp d h (monomial α c) = Algebra.lmul k A c * polyOp d h (monomial α 1) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

theorem symOpRev_monomial (α : ι →₀ ℕ) (c : A) :
    symOpRev d h (monomial α c) =
      op (polyOp d h (aeval (fun i => -X i) (monomial α (1 : k))) * Algebra.lmul k A c) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

/-- `a (Σ c_α ∂^α) = Σ a c_α ∂^α`. -/
theorem symOp_C_mul (a : A) (p : MvPolynomial ι A) :
    symOp d h (C a * p) = Algebra.lmul k A a * symOp d h p := by
  induction p using MvPolynomial.monomial_add_induction_on with
  | C c => rw [← C_mul, C_apply, C_apply, symOp_monomial, symOp_monomial, map_mul, mul_assoc]
  | monomial_add α c p _ _ hp =>
    rw [mul_add, map_add, map_add, mul_add, hp, C_mul_monomial, symOp_monomial, symOp_monomial,
      map_mul, mul_assoc]

theorem symOpRev_C_mul (a : A) (p : MvPolynomial ι A) :
    symOpRev d h (C a * p) = op (Algebra.lmul k A a) * symOpRev d h p := by
  induction p using MvPolynomial.monomial_add_induction_on with
  | C c =>
    rw [← C_mul, C_apply, C_apply, symOpRev_monomial, symOpRev_monomial, mul_comm a c, map_mul,
      ← op_mul, mul_assoc]
  | monomial_add α c p _ _ hp =>
    rw [mul_add, map_add, map_add, mul_add, hp, C_mul_monomial, symOpRev_monomial,
      symOpRev_monomial, mul_comm a c, map_mul, ← op_mul, mul_assoc]

/-- `∂_i (Σ c_α ∂^α) = Σ (c_α ∂_i + ∂_i c_α) ∂^α`, and the reversed sum goes to its product with
`-∂_i` on the right. -/
theorem exists_derEnd_mul_symOp (i : ι) (p : MvPolynomial ι A) :
    ∃ q : MvPolynomial ι A, symOp d h q = derEnd (d i) * symOp d h p ∧
      symOpRev d h q = op (-derEnd (d i)) * symOpRev d h p := by
  have key (α : ι →₀ ℕ) (c : A) : ∃ q : MvPolynomial ι A,
      symOp d h q = derEnd (d i) * symOp d h (monomial α c) ∧
        symOpRev d h q = op (-derEnd (d i)) * symOpRev d h (monomial α c) := by
    refine ⟨monomial (α + Finsupp.single i 1) c + monomial α (d i c), ?_, ?_⟩
    · rw [map_add, symOp_monomial, symOp_monomial, symOp_monomial, ← mul_assoc,
        derEnd_mul_lmul, add_mul, monomial_add_single, pow_one, mul_comm, map_mul, polyOp_X,
        mul_assoc]
    · rw [map_add, symOpRev_monomial, symOpRev_monomial, symOpRev_monomial, ← op_mul, ← op_add,
        monomial_add_single, pow_one, map_mul, map_mul, aeval_X, map_neg, polyOp_X, mul_assoc,
        mul_assoc, ← mul_add]
      congr 2
      refine LinearMap.ext fun b => ?_
      simp [mul_comm]
  induction p using MvPolynomial.monomial_add_induction_on with
  | C c => exact key 0 c
  | monomial_add α c p _ _ hp =>
    obtain ⟨q, hq, hq'⟩ := hp
    obtain ⟨r, hr, hr'⟩ := key α c
    exact ⟨r + q, by rw [map_add, map_add, mul_add, hq, hr],
      by rw [map_add, map_add, mul_add, hq', hr']⟩

section coordinates

variable [DecidableEq ι] {x : ι → A} (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)

include hx

/-- `p(∂) x_i = x_i p(∂) + (∂p/∂ξ_i)(∂)`. -/
theorem polyOp_mul_lmul (p : MvPolynomial ι k) (i : ι) :
    polyOp d h p * Algebra.lmul k A (x i) =
      Algebra.lmul k A (x i) * polyOp d h p + polyOp d h (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, add_zero]
    have : polyOp d h (C a) = algebraMap k _ a := (polyOp d h).commutes a
    rw [this]
    exact Algebra.commutes a _
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, map_add, hp, hq]; abel
  | mul_X p j hp =>
    rw [map_mul, polyOp_X, mul_assoc, derEnd_mul_lmul, mul_add, ← mul_assoc, hp, pderiv_mul,
      map_add, map_mul, polyOp_X, hx, pderiv_X]
    by_cases hij : j = i
    · subst hij
      simp only [if_true, Pi.single_eq_same, mul_one, add_mul, mul_assoc, map_one]
      abel
    · simp only [if_neg hij, Pi.single_eq_of_ne hij, mul_zero, map_zero, add_mul, mul_assoc,
        add_zero]

end coordinates

/-- A closed family of polynomials is a gradient, in characteristic zero. -/
theorem exists_pderiv_eq [CharZero k] [Fintype ι] (q : ι → MvPolynomial ι A)
    (hq : ∀ i j, pderiv j (q i) = pderiv i (q j)) :
    ∃ p : MvPolynomial ι A, ∀ i, pderiv i p = q i := by
  classical
  set r : MvPolynomial ι A := ∑ i, X i * q i with hr
  refine ⟨∑ α ∈ r.support, monomial α ((α.degree : k)⁻¹ • coeff α r), fun j => ?_⟩
  have hp (α : ι →₀ ℕ) : coeff α (∑ α ∈ r.support, monomial α ((α.degree : k)⁻¹ • coeff α r)) =
      (α.degree : k)⁻¹ • coeff α r := by
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, smul_zero]
  refine MvPolynomial.ext _ _ fun γ => ?_
  have key (i : ι) : coeff (γ + Finsupp.single j 1) (X i * q i) * (γ j + 1 : A) =
      (if i = j then coeff γ (q j) else 0) + γ i * coeff γ (q j) := by
    rw [coeff_X_mul']
    by_cases hij : i = j
    · subst hij
      simp [mul_comm, mul_add, add_comm]
    · rw [if_neg hij, zero_add]
      by_cases hi : γ i = 0
      · rw [if_neg, zero_mul, hi, Nat.cast_zero, zero_mul]
        simp [hi, hij]
      · rw [if_pos (by simp [hi, hij])]
        have h1 := congrArg (coeff (γ - Finsupp.single i 1)) (hq i j)
        rw [coeff_pderiv, coeff_pderiv, Finsupp.sub_add_single_one_cancel hi] at h1
        have h2 : γ + Finsupp.single j 1 - Finsupp.single i 1 =
            γ - Finsupp.single i 1 + Finsupp.single j 1 := by
          ext l
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          split_ifs with h1 h2 h2 <;> grind
        rw [h2]
        have h3 : (γ - Finsupp.single i 1 : ι →₀ ℕ) j = γ j := by simp [hij]
        have h4 : (((γ - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : A) + 1 = γ i := by
          have : (γ - Finsupp.single i 1 : ι →₀ ℕ) i + 1 = γ i := by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          rw [← Nat.cast_add_one, this]
        rw [h3, h4] at h1
        rw [h1, mul_comm]
  rw [coeff_pderiv, hp, hr, coeff_sum, smul_mul_assoc, Finset.sum_mul]
  simp only [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ j), ← Finset.sum_mul]
  have h5 : (γ + Finsupp.single j 1).degree = ∑ i, γ i + 1 := by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_eq_sum]
  have h6 : (1 : A) + ∑ i, (γ i : A) = algebraMap k A ((∑ i, γ i + 1 : ℕ) : k) := by
    simp [add_comm]
  have h7 : ((∑ i, γ i + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  rw [h5, ← one_add_mul, h6, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ h7, one_smul]

/-- `p(∂) 1` is the constant term of `p`. -/
theorem polyOp_monomial_apply_one [DecidableEq ι] (α : ι →₀ ℕ) :
    polyOp d h (monomial α 1) 1 = if α = 0 then 1 else 0 := by
  split_ifs with hα
  · subst hα
    have : monomial (0 : ι →₀ ℕ) (1 : k) = 1 := rfl
    rw [this, map_one (polyOp d h), Module.End.one_apply]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hα
    rw [← Finsupp.sub_add_single_one_cancel hi, monomial_add_single, pow_one, map_mul, polyOp_X,
      Module.End.mul_apply, derEnd_apply, Derivation.map_one_eq_zero, map_zero]

theorem symOp_apply_one (p : MvPolynomial ι A) : symOp d h p 1 = coeff 0 p := by
  classical
  have key (α : ι →₀ ℕ) (c : A) : symOp d h (monomial α c) 1 = coeff 0 (monomial α c) := by
    rw [symOp_monomial, Module.End.mul_apply, polyOp_monomial_apply_one, coeff_monomial]
    split_ifs <;> simp
  induction p using MvPolynomial.monomial_add_induction_on with
  | C c => exact key 0 c
  | monomial_add α c p _ _ hp => rw [map_add, LinearMap.add_apply, coeff_add, hp, key]

section coordinates

variable [DecidableEq ι] {x : ι → A} (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)

include hx

/-- `(Σ c_α ∂^α) x_i = x_i (Σ c_α ∂^α) + Σ α_i c_α ∂^(α-e_i)`. -/
theorem symOp_mul_lmul (p : MvPolynomial ι A) (i : ι) :
    symOp d h p * Algebra.lmul k A (x i) =
      Algebra.lmul k A (x i) * symOp d h p + symOp d h (pderiv i p) := by
  have key (α : ι →₀ ℕ) (c : A) : symOp d h (monomial α c) * Algebra.lmul k A (x i) =
      Algebra.lmul k A (x i) * symOp d h (monomial α c) +
        symOp d h (pderiv i (monomial α c)) := by
    have hc : Algebra.lmul k A c * Algebra.lmul k A (x i) =
        Algebra.lmul k A (x i) * Algebra.lmul k A c := by rw [← map_mul, ← map_mul, mul_comm]
    have h1 : (1 : k) * (α i : k) = α i • (1 : k) := by simp
    have h2 : c * (α i : A) = α i • c := by simp [mul_comm]
    rw [symOp_monomial, mul_assoc, polyOp_mul_lmul hx, mul_add, ← mul_assoc, hc, mul_assoc,
      pderiv_monomial, pderiv_monomial, symOp_monomial, h1, h2, map_nsmul, map_nsmul, map_nsmul,
      mul_smul_comm, smul_mul_assoc]
  induction p using MvPolynomial.monomial_add_induction_on with
  | C c => exact key 0 c
  | monomial_add α c p _ _ hp =>
    rw [map_add, map_add, map_add, add_mul, mul_add, hp, key]; abel

/-- The products `∂^α` are free over the functions, in characteristic zero. -/
theorem symOp_injective [CharZero k] : Function.Injective (symOp d h) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have key (n : ℕ) : ∀ (p : MvPolynomial ι A), symOp d h p = 0 → ∀ α : ι →₀ ℕ, α.degree = n →
      coeff α p = 0 := by
    induction n with
    | zero =>
      intro p hp α hα
      rw [Finsupp.degree_eq_zero_iff] at hα
      rw [hα, ← symOp_apply_one (h := h), hp, LinearMap.zero_apply]
    | succ n ih =>
      intro p hp α hα
      have hα0 : α ≠ 0 := by rintro rfl; simp at hα
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hα0
      have h1 : symOp d h (pderiv i p) = 0 := by
        have := symOp_mul_lmul (h := h) hx p i
        rwa [hp, zero_mul, mul_zero, zero_add, eq_comm] at this
      have h2 := ih _ h1 (α - Finsupp.single i 1) (by
        have := congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel hi)
        rw [map_add, Finsupp.degree_single, hα] at this
        omega)
      rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi] at h2
      have h3 : (((α - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : A) + 1 =
          algebraMap k A (((α - Finsupp.single i 1 : ι →₀ ℕ) i + 1 : ℕ) : k) := by simp
      have h4 : ((((α - Finsupp.single i 1 : ι →₀ ℕ) i + 1 : ℕ) : k)) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      rw [h3, mul_comm, ← Algebra.smul_def] at h2
      exact (smul_eq_zero_iff_right h4).1 h2
  exact MvPolynomial.ext _ _ fun α => by rw [key _ p hp α rfl, coeff_zero]

end coordinates

theorem lmul_mem_diffOp (a : A) : Algebra.lmul k A a ∈ Algebra.diffOp k A :=
  Submodule.mem_iSup_of_mem 1 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun c => ?_
    simp [Algebra.diffOpCommutator]; ring

theorem derEnd_mem_diffOp (θ : Derivation k A A) : derEnd θ ∈ Algebra.diffOp k A :=
  Submodule.mem_iSup_of_mem 2 <| (Algebra.mem_diffOpOrderLT_succ _ 1 _).2 fun b =>
    (Algebra.mem_diffOpOrderLT_succ _ 0 _).2 fun c => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun e => ?_
      simp [Algebra.diffOpCommutator]; ring

theorem polyOp_mem_diffOp (p : MvPolynomial ι k) : polyOp d h p ∈ Algebra.diffOp k A := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : polyOp d h (C a) = algebraMap k _ a := (polyOp d h).commutes a
    rw [this]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, polyOp_X]; exact mul_mem hp (derEnd_mem_diffOp _)

theorem symOp_mem_diffOp (p : MvPolynomial ι A) : symOp d h p ∈ Algebra.diffOp k A := by
  have key (α : ι →₀ ℕ) (c : A) : symOp d h (monomial α c) ∈ Algebra.diffOp k A := by
    rw [symOp_monomial]
    exact mul_mem (lmul_mem_diffOp c) (polyOp_mem_diffOp _)
  induction p using MvPolynomial.monomial_add_induction_on with
  | C c => exact key 0 c
  | monomial_add α c p _ _ hp => rw [map_add]; exact add_mem (key α c) hp

theorem diffOpOrderLT_mono : Monotone (Algebra.diffOpOrderLT (AlgHom.id k A)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero =>
    rw [Algebra.diffOpOrderLT_zero]
    exact bot_le
  | succ n ih => exact fun P hP b => ih (hP b)

theorem exists_mem_diffOpOrderLT {P : Module.End k A} (hP : P ∈ Algebra.diffOp k A) :
    ∃ n, P ∈ Algebra.diffOpOrderLT (AlgHom.id k A) n :=
  (Submodule.mem_iSup_of_directed _ diffOpOrderLT_mono.directed_le).1 hP

/-- `[P, b]` as an endomorphism. -/
theorem diffOpCommutator_id (P : Module.End k A) (b : A) :
    Algebra.diffOpCommutator (AlgHom.id k A) P b =
      P * Algebra.lmul k A b - Algebra.lmul k A b * P := rfl

section coordinates

variable [DecidableEq ι] {x : ι → A} (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
  (hgen : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0)

include hgen

omit [DecidableEq ι] in
/-- An operator of finite order which commutes with the coordinates is a function. -/
theorem eq_lmul_of_commute (n : ℕ) : ∀ R ∈ Algebra.diffOpOrderLT (AlgHom.id k A) n,
    (∀ i, R * Algebra.lmul k A (x i) = Algebra.lmul k A (x i) * R) →
      R = Algebra.lmul k A (R 1) := by
  induction n with
  | zero =>
    intro R hR _
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hR
    subst hR
    exact (map_zero (Algebra.lmul k A)).symm
  | succ n ih =>
    intro R hR hRx
    have h1 (b : A) : R * Algebra.lmul k A b - Algebra.lmul k A b * R =
        Algebra.lmul k A (R b - b * R 1) := by
      have h2 := ih _ ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hR b) fun i => by
        rw [diffOpCommutator_id, sub_mul, mul_sub, mul_assoc, ← map_mul, mul_comm b, map_mul,
          ← mul_assoc, hRx, mul_assoc, mul_assoc, hRx, ← mul_assoc (Algebra.lmul k A b),
          ← map_mul, mul_comm b, map_mul, mul_assoc]
      rw [diffOpCommutator_id] at h2
      refine h2.trans (congrArg _ ?_)
      simp
    let D : Derivation k A A := Derivation.mk' (R - LinearMap.mulRight k (R 1)) fun a b => by
      have h3 := LinearMap.congr_fun (h1 a) b
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply_apply, LinearMap.mulRight_apply, smul_eq_mul] at h3 ⊢
      linear_combination h3
    have hD : D = 0 := hgen D fun i => by
      have h3 := LinearMap.congr_fun (hRx i) 1
      simp only [Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply_apply,
        mul_one] at h3
      change R (x i) - x i * R 1 = 0
      rw [h3, sub_self]
    refine LinearMap.ext fun b => ?_
    have h3 : D b = 0 := by rw [hD]; rfl
    have h4 : R b - b * R 1 = 0 := h3
    rw [sub_eq_zero.1 h4, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply_apply, mul_comm]

include hx

/-- In coordinates the differential operators are the sums `Σ c_α ∂^α`, in characteristic
zero. -/
theorem exists_symOp_eq [CharZero k] [Fintype ι] (n : ℕ) :
    ∀ P ∈ Algebra.diffOpOrderLT (AlgHom.id k A) n, ∃ p, symOp d h p = P := by
  induction n with
  | zero =>
    intro P hP
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP
    exact ⟨0, by rw [map_zero, hP]⟩
  | succ n ih =>
    intro P hP
    choose q hq using fun i => ih _ ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hP (x i))
    obtain ⟨p, hp⟩ := exists_pderiv_eq (k := k) q fun i j => by
      refine symOp_injective (h := h) hx ?_
      have h1 := symOp_mul_lmul (h := h) hx (q i) j
      have h2 := symOp_mul_lmul (h := h) hx (q j) i
      rw [hq, diffOpCommutator_id] at h1 h2
      have hc : Algebra.lmul k A (x i) * Algebra.lmul k A (x j) =
        Algebra.lmul k A (x j) * Algebra.lmul k A (x i) := by rw [← map_mul, ← map_mul, mul_comm]
      rw [← sub_eq_iff_eq_add'] at h1 h2
      rw [← h1, ← h2]
      simp only [sub_mul, mul_sub, mul_assoc, hc]
      simp only [← mul_assoc, hc]
      abel
    have hP' : P ∈ Algebra.diffOp k A := Submodule.mem_iSup_of_mem (n + 1) hP
    obtain ⟨m, hm⟩ := exists_mem_diffOpOrderLT (k := k) (sub_mem hP' (symOp_mem_diffOp (h := h) p))
    have hR := eq_lmul_of_commute hgen m _ hm fun i => by
      have h1 := symOp_mul_lmul (h := h) hx p i
      rw [hp, hq, diffOpCommutator_id] at h1
      rw [sub_mul, mul_sub, h1]
      abel
    refine ⟨p + C ((P - symOp d h p) 1), ?_⟩
    rw [map_add, C_apply, symOp_monomial]
    have : monomial (0 : ι →₀ ℕ) (1 : k) = 1 := rfl
    rw [this, map_one (polyOp d h), mul_one, ← hR, add_sub_cancel]

/-- In coordinates the differential operators are exactly the sums `Σ c_α ∂^α`. -/
theorem mem_diffOp_iff [CharZero k] [Fintype ι] (P : Module.End k A) :
    P ∈ Algebra.diffOp k A ↔ ∃ p, symOp d h p = P := by
  refine ⟨fun hP => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_mem_diffOpOrderLT hP
    exact exists_symOp_eq hx hgen n P hn
  · rintro ⟨p, rfl⟩
    exact symOp_mem_diffOp p

end coordinates

section adjoint

/-- The pairs of an operator and its transpose: the algebra generated by `(a, a)` for functions and
`(∂_i, -∂_i)`. -/
def adjointGraph (d : ι → Derivation k A A) :
    Subalgebra k (Module.End k A × (Module.End k A)ᵐᵒᵖ) :=
  Algebra.adjoin k ((Set.range fun a => (Algebra.lmul k A a, op (Algebra.lmul k A a))) ∪
    Set.range fun i => (derEnd (d i), op (-derEnd (d i))))

theorem lmul_mem_adjointGraph (a : A) :
    (Algebra.lmul k A a, op (Algebra.lmul k A a)) ∈ adjointGraph d :=
  Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)

theorem derEnd_mem_adjointGraph (i : ι) :
    (derEnd (d i), op (-derEnd (d i))) ∈ adjointGraph d :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

/-- The transpose is an involution. -/
theorem swap_mem_adjointGraph {z : Module.End k A × (Module.End k A)ᵐᵒᵖ}
    (hz : z ∈ adjointGraph d) : (z.2.unop, op z.1) ∈ adjointGraph d := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · exact lmul_mem_adjointGraph a
    · have h1 := neg_mem (derEnd_mem_adjointGraph (d := d) i)
      rwa [Prod.neg_mk, ← op_neg, neg_neg] at h1
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add z w _ _ hz hw => exact add_mem hz hw
  | mul z w _ _ hz hw => exact mul_mem hw hz

/-- Every pair is given by a total symbol. -/
theorem exists_symOp_of_mem_adjointGraph {z : Module.End k A × (Module.End k A)ᵐᵒᵖ}
    (hz : z ∈ adjointGraph d) :
    ∃ p, symOp d h p = z.1 ∧ symOpRev d h p = z.2 := by
  suffices H : ∀ w : Module.End k A × (Module.End k A)ᵐᵒᵖ,
      (∃ p, symOp d h p = w.1 ∧ symOpRev d h p = w.2) →
        ∃ p, symOp d h p = (z * w).1 ∧ symOpRev d h p = (z * w).2 by
    have h1 : monomial (0 : ι →₀ ℕ) (1 : k) = 1 := rfl
    have := H 1 ⟨C 1, by rw [C_apply, symOp_monomial, h1, map_one, map_one, mul_one]; rfl, by
      rw [C_apply, symOpRev_monomial, h1, map_one, map_one, map_one, mul_one]; rfl⟩
    rwa [mul_one] at this
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rintro w ⟨p, hp, hp'⟩
    rcases hz with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨C a * p, by rw [symOp_C_mul, hp]; rfl, by rw [symOpRev_C_mul, hp']; rfl⟩
    · obtain ⟨q, hq, hq'⟩ := exists_derEnd_mul_symOp (h := h) i p
      exact ⟨q, by rw [hq, hp]; rfl, by rw [hq', hp']; rfl⟩
  | algebraMap r =>
    rintro w ⟨p, hp, hp'⟩
    refine ⟨C (algebraMap k A r) * p, ?_, ?_⟩
    · rw [symOp_C_mul, hp, AlgHom.commutes]; rfl
    · rw [symOpRev_C_mul, hp', AlgHom.commutes]; rfl
  | add z z' _ _ hz hz' =>
    intro w hw
    obtain ⟨p, hp, hp'⟩ := hz w hw
    obtain ⟨q, hq, hq'⟩ := hz' w hw
    exact ⟨p + q, by rw [map_add, hp, hq, add_mul]; rfl, by rw [map_add, hp', hq', add_mul]; rfl⟩
  | mul z z' _ _ hz hz' =>
    intro w hw
    rw [mul_assoc]
    exact hz _ (hz' _ hw)

theorem exists_mem_adjointGraph (p : MvPolynomial ι A) :
    ∃ Q, (symOp d h p, Q) ∈ adjointGraph d := by
  have key₁ (p : MvPolynomial ι k) : ∃ Q, (polyOp d h p, Q) ∈ adjointGraph d := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : polyOp d h (C a) = algebraMap k _ a := (polyOp d h).commutes a
      exact ⟨_, by rw [this]; exact Subalgebra.algebraMap_mem _ a⟩
    | add p q hp hq =>
      obtain ⟨P, hP⟩ := hp
      obtain ⟨Q, hQ⟩ := hq
      exact ⟨P + Q, by rw [map_add]; exact add_mem hP hQ⟩
    | mul_X p i hp =>
      obtain ⟨P, hP⟩ := hp
      exact ⟨_, by rw [map_mul, polyOp_X]; exact mul_mem hP (derEnd_mem_adjointGraph i)⟩
  have key (α : ι →₀ ℕ) (c : A) : ∃ Q, (symOp d h (monomial α c), Q) ∈ adjointGraph d := by
    obtain ⟨Q, hQ⟩ := key₁ (monomial α 1)
    exact ⟨_, by rw [symOp_monomial]; exact mul_mem (lmul_mem_adjointGraph c) hQ⟩
  induction p using MvPolynomial.monomial_add_induction_on with
  | C c => exact key 0 c
  | monomial_add α c p _ _ hp =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := key α c
    exact ⟨Q + P, by rw [map_add]; exact add_mem hQ hP⟩

/-- On the algebra generated by functions and commuting derivations `∂_i` with `∂_i x_j` the
Kronecker symbol, the transpose is well defined, in characteristic zero. -/
theorem adjointGraph_ext_of_comm [CharZero k] [DecidableEq ι] {x : ι → A}
    (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
    (h : ∀ i j, derEnd (d i) * derEnd (d j) = derEnd (d j) * derEnd (d i))
    {P : Module.End k A} {Q Q' : (Module.End k A)ᵐᵒᵖ}
    (hQ : (P, Q) ∈ adjointGraph d) (hQ' : (P, Q') ∈ adjointGraph d) : Q = Q' := by
  obtain ⟨p, hp, hp'⟩ := exists_symOp_of_mem_adjointGraph (h := h) hQ
  obtain ⟨q, hq, hq'⟩ := exists_symOp_of_mem_adjointGraph (h := h) hQ'
  have h1 : p = q := symOp_injective hx (hp.trans hq.symm)
  subst h1
  exact hp'.symm.trans hq'

end adjoint

section coordinates

variable [CharZero k] [Fintype ι] [DecidableEq ι] {x : ι → A}
  (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
  (hgen : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0)

include hx hgen

omit [CharZero k] [Fintype ι] in
/-- The derivations dual to coordinates commute. -/
theorem derEnd_comm (i j : ι) : derEnd (d i) * derEnd (d j) = derEnd (d j) * derEnd (d i) := by
  have h1 := hgen ⁅d i, d j⁆ fun l => by
    rw [Derivation.commutator_apply, hx, hx]
    split_ifs <;> simp
  refine LinearMap.ext fun a => ?_
  have h2 := DFunLike.congr_fun h1 a
  rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at h2
  exact h2

omit [Fintype ι] in
theorem adjointGraph_ext {P : Module.End k A} {Q Q' : (Module.End k A)ᵐᵒᵖ}
    (hQ : (P, Q) ∈ adjointGraph d) (hQ' : (P, Q') ∈ adjointGraph d) : Q = Q' :=
  adjointGraph_ext_of_comm hx (derEnd_comm hx hgen) hQ hQ'

theorem mem_diffOp_iff_exists_adjoint (P : Module.End k A) :
    P ∈ Algebra.diffOp k A ↔ ∃ Q, (P, Q) ∈ adjointGraph d := by
  rw [mem_diffOp_iff (h := derEnd_comm hx hgen) hx hgen]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact exists_mem_adjointGraph p
  · rintro ⟨Q, hQ⟩
    obtain ⟨p, hp, _⟩ := exists_symOp_of_mem_adjointGraph (h := derEnd_comm hx hgen) hQ
    exact ⟨p, hp⟩

/-- The transpose `Σ c_α ∂^α ↦ Σ (-∂)^α c_α` of the differential operators in coordinates, in
characteristic zero. -/
noncomputable def coordTranspose :
    (Algebra.diffOp k A)ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k A :=
  let t (P : Algebra.diffOp k A) : (Module.End k A)ᵐᵒᵖ :=
    ((mem_diffOp_iff_exists_adjoint hx hgen P.1).1 P.2).choose
  have ht (P : Algebra.diffOp k A) : (P.1, t P) ∈ adjointGraph d :=
    ((mem_diffOp_iff_exists_adjoint hx hgen P.1).1 P.2).choose_spec
  have hmem (P : Algebra.diffOp k A) : (t P).unop ∈ Algebra.diffOp k A :=
    (mem_diffOp_iff_exists_adjoint hx hgen _).2 ⟨_, swap_mem_adjointGraph (ht P)⟩
  have htt (P : Algebra.diffOp k A) : (t ⟨(t P).unop, hmem P⟩).unop = P.1 :=
    congrArg unop (adjointGraph_ext hx hgen (ht ⟨(t P).unop, hmem P⟩)
      (swap_mem_adjointGraph (ht P)))
  { toFun := fun P => ⟨(t P.unop).unop, hmem P.unop⟩
    invFun := fun P => op ⟨(t P).unop, hmem P⟩
    left_inv := fun P => unop_injective (Subtype.ext (htt P.unop))
    right_inv := fun P => Subtype.ext (htt P)
    map_mul' := fun P Q => Subtype.ext (congrArg unop
      (adjointGraph_ext hx hgen (ht (P * Q).unop) (mul_mem (ht Q.unop) (ht P.unop))))
    map_add' := fun P Q => Subtype.ext (congrArg unop
      (adjointGraph_ext hx hgen (ht (P + Q).unop) (add_mem (ht P.unop) (ht Q.unop))))
    commutes' := fun r => Subtype.ext (congrArg unop
      (adjointGraph_ext hx hgen (ht (algebraMap k (Algebra.diffOp k A)ᵐᵒᵖ r).unop)
        (Subalgebra.algebraMap_mem _ r))) }

theorem coordTranspose_mem (P : Algebra.diffOp k A) :
    (P.1, op (coordTranspose hx hgen (op P)).1) ∈ adjointGraph d :=
  ((mem_diffOp_iff_exists_adjoint hx hgen P.1).1 P.2).choose_spec

theorem coordTranspose_eq {P Q : Algebra.diffOp k A}
    (hQ : (P.1, op Q.1) ∈ adjointGraph d) : coordTranspose hx hgen (op P) = Q :=
  Subtype.ext (congrArg unop (adjointGraph_ext hx hgen (coordTranspose_mem hx hgen P) hQ))

/-- The transpose is an involution. -/
theorem coordTranspose_coordTranspose (P : Algebra.diffOp k A) :
    coordTranspose hx hgen (op (coordTranspose hx hgen (op P))) = P :=
  coordTranspose_eq hx hgen (swap_mem_adjointGraph (coordTranspose_mem hx hgen P))

/-- The transpose of a function is itself. -/
theorem coordTranspose_lmul (a : A) :
    coordTranspose hx hgen (op ⟨Algebra.lmul k A a, lmul_mem_diffOp a⟩) =
      ⟨Algebra.lmul k A a, lmul_mem_diffOp a⟩ :=
  coordTranspose_eq hx hgen (lmul_mem_adjointGraph a)

omit [CharZero k] in
/-- A derivation is `Σ θ(x_i) ∂_i`. -/
theorem derivation_eq_sum (θ : Derivation k A A) : θ = ∑ i, θ (x i) • d i := by
  refine sub_eq_zero.1 (hgen _ fun j => ?_)
  have : (∑ i, θ (x i) • d i) (x j) = ∑ i, θ (x i) * d i (x j) := by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  rw [Derivation.sub_apply, this]
  simp [hx]

/-- The transpose of a derivation `θ` is `-θ - Σ ∂_i (θ x_i)`. -/
theorem coordTranspose_derEnd (θ : Derivation k A A) :
    (coordTranspose hx hgen (op ⟨derEnd θ, derEnd_mem_diffOp θ⟩)).1 =
      -derEnd θ - Algebra.lmul k A (∑ i, d i (θ (x i))) := by
  have h1 : derEnd θ = ∑ i, Algebra.lmul k A (θ (x i)) * derEnd (d i) := by
    refine LinearMap.ext fun a => ?_
    rw [derEnd_apply, LinearMap.sum_apply]
    conv_lhs => rw [derivation_eq_sum hx hgen θ]
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have h2 : (derEnd θ, op (-derEnd θ - Algebra.lmul k A (∑ i, d i (θ (x i))))) ∈
      adjointGraph d := by
    have h3 := sum_mem (S := adjointGraph d) (t := Finset.univ) fun i _ =>
      mul_mem (lmul_mem_adjointGraph (d := d) (θ (x i))) (derEnd_mem_adjointGraph (d := d) i)
    convert h3 using 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; exact h1
    · rw [Prod.snd_sum]
      refine unop_injective ?_
      rw [unop_op, Finset.unop_sum]
      conv_lhs => rw [h1]
      rw [map_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = -derEnd (d i) * Algebra.lmul k A (θ (x i))
      refine LinearMap.ext fun a => ?_
      simp [mul_comm]
      ring
  exact congrArg unop (adjointGraph_ext hx hgen (coordTranspose_mem hx hgen ⟨_, _⟩) h2)

end coordinates

section form

theorem derivation_prod [DecidableEq ι] (θ : Derivation k A A) (s : Finset ι) (f : ι → A) :
    θ (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then θ (f i) else f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.prod_insert ha, if_pos rfl, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm,
      mul_comm]
    congr 1
    · congr 1
      exact Finset.prod_congr rfl fun i hi => (if_neg (ne_of_mem_of_not_mem hi ha)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert ha, if_neg (ne_of_mem_of_not_mem hj ha).symm]

/-- The derivative of a determinant is the sum over the columns. -/
theorem derivation_det [Fintype ι] [DecidableEq ι] (θ : Derivation k A A) (M : Matrix ι ι A) :
    θ M.det = ∑ j, (M.updateCol j fun i => θ (M i j)).det := by
  simp only [Matrix.det_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derivation_prod, ← Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.updateCol_apply]
  split_ifs with hij
  · rw [hij]
  · rfl

/-- `Σ_j det (M₁, …, J M_j, …, M_n) = tr J det M`. -/
theorem sum_det_updateCol_mulVec [Fintype ι] [DecidableEq ι] (J M : Matrix ι ι A) :
    ∑ j, (M.updateCol j fun i => (J * M) i j).det = J.trace * M.det := by
  have h1 (j : ι) : (M.updateCol j fun i => (J * M) i j).det = (M.adjugate * (J * M)) j j := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  simp only [h1]
  change (M.adjugate * (J * M)).trace = _
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

variable [Fintype ι] [DecidableEq ι] {x : ι → A}
  (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
  (hgen : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0)

/-- The derivations dual to coordinates are a basis. -/
noncomputable def derivationBasis : Module.Basis ι A (Derivation k A A) :=
  .ofEquivFun
    { toFun := fun θ i => θ (x i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => ∑ i, a i • d i
      left_inv := fun θ => (derivation_eq_sum hx hgen θ).symm
      right_inv := fun a => funext fun j => by
        have : (∑ i, a i • d i) (x j) = ∑ i, a i * d i (x j) := by
          rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
          rfl
        change (∑ i, a i • d i) (x j) = a j
        rw [this]
        simp [hx] }

theorem derivationBasis_apply (i : ι) : derivationBasis hx hgen i = d i := by
  simp [derivationBasis, Module.Basis.coe_ofEquivFun]

theorem derivationBasis_det_apply (v : ι → Derivation k A A) :
    (derivationBasis hx hgen).det v = Matrix.det (.of fun i j => v j (x i)) := rfl

/-- The volume form `dx_1 ∧ … ∧ dx_n` freely generates the alternating forms of degree `n`. -/
theorem bijective_smul_det :
    Function.Bijective fun a : A => a • (derivationBasis hx hgen).det := by
  refine ⟨fun a b hab => ?_, fun η => ⟨η ⇑(derivationBasis hx hgen), ?_⟩⟩
  · have h1 := DFunLike.congr_fun hab ⇑(derivationBasis hx hgen)
    rwa [AlternatingMap.smul_apply, AlternatingMap.smul_apply, Module.Basis.det_self, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one] at h1
  · exact (AlternatingMap.eq_smul_basis_det _ η).symm

/-- The Lie derivative of `dx_1 ∧ … ∧ dx_n` along `θ` is `(Σ ∂_i (θ x_i)) dx_1 ∧ … ∧ dx_n`. -/
theorem lieDerivative_det (θ : Derivation k A A) (v : ι → Derivation k A A) :
    θ ((derivationBasis hx hgen).det v) -
        ∑ j, (derivationBasis hx hgen).det (Function.update v j ⁅θ, v j⁆) =
      (∑ i, d i (θ (x i))) * (derivationBasis hx hgen).det v := by
  set M : Matrix ι ι A := .of fun i j => v j (x i) with hM
  set J : Matrix ι ι A := .of fun i l => d l (θ (x i)) with hJ
  have h1 (j : ι) (i : ι) : (J * M) i j = v j (θ (x i)) := by
    rw [Matrix.mul_apply]
    conv_rhs => rw [derivation_eq_sum hx hgen (v j), ← Derivation.coeFnAddMonoidHom_apply,
      map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 (j : ι) : (derivationBasis hx hgen).det (Function.update v j ⁅θ, v j⁆) =
      (M.updateCol j fun i => θ (M i j)).det - (M.updateCol j fun i => (J * M) i j).det := by
    have h3 : (M.updateCol j fun i => θ (M i j)).det = (M.updateCol j
        ((fun i => ⁅θ, v j⁆ (x i)) + fun i => (J * M) i j)).det := by
      congr 2
      funext i
      rw [Pi.add_apply, h1, Derivation.commutator_apply, sub_add_cancel]
      rfl
    rw [h3, Matrix.det_updateCol_add, add_sub_cancel_right, derivationBasis_det_apply]
    congr 1
    ext i l
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  have h4 : (∑ i, d i (θ (x i))) = J.trace := rfl
  simp only [h2]
  rw [Finset.sum_sub_distrib, ← derivation_det, sum_det_updateCol_mulVec, h4,
    derivationBasis_det_apply, sub_sub_cancel]

end form

end ComplementaryLemmas.DirectImage
