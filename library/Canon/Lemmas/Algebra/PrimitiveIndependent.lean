/-
Primitive elements of a commutative bialgebra in characteristic zero.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Primitive elements are algebraically independent

In a commutative bialgebra over a field of characteristic zero, primitive elements that are linearly
independent are algebraically independent.  So the symmetric algebra of a space of primitive
elements is a subalgebra.

The coproduct carries a polynomial relation to one in twice as many variables.  When the second half
of these is read by a linear form that is `1` on one of the elements and `0` on the others and on
`1`, what remains is a relation of smaller degree, which in its highest degree is a partial
derivative of the first one.

## Main results

* `Bialgebra.algebraicIndependent_of_comul_eq`: linearly independent primitive elements are
  algebraically independent.
* `Bialgebra.injective_lift_of_comul_eq`: the map from the symmetric algebra of a space of primitive
  elements is injective.
-/

open TensorProduct Coalgebra MvPolynomial

noncomputable section

namespace Bialgebra

variable {k σ : Type*} [Field k] {n : ℕ} {p q : MvPolynomial σ k}

namespace PrimitiveIndependent

variable (k σ) in
/-- The polynomials of degree less than `n`. -/
def low (n : ℕ) : Submodule k (MvPolynomial σ k) := restrictSupport k {s | s.degree < n}

theorem mem_low : p ∈ low k σ n ↔ ∀ s, coeff s p ≠ 0 → s.degree < n := by
  simp [low, mem_restrictSupport_iff, Set.subset_def]

theorem low_mono {m n : ℕ} (h : m ≤ n) : low k σ m ≤ low k σ n := fun _ hp =>
  mem_low.2 fun s hs => (mem_low.1 hp s hs).trans_le h

theorem eq_zero_of_mem_low (hp : p ∈ low k σ 0) : p = 0 := by
  ext s
  by_contra h
  exact Nat.not_lt_zero _ (mem_low.1 hp s h)

/-- The polynomials of degree at most `n` are spanned by `1` and the products of a variable and one
of smaller degree. -/
theorem low_succ_le {N : Submodule k (MvPolynomial σ k)} (h1 : 1 ∈ N)
    (h : ∀ i, ∀ p ∈ low k σ n, X i * p ∈ N) : low k σ (n + 1) ≤ N := by
  classical
  rw [low, restrictSupport_eq_span, Submodule.span_le]
  rintro _ ⟨s, hs, rfl⟩
  by_cases h0 : s = 0
  · exact h0 ▸ h1
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h0
  obtain ⟨t, rfl⟩ := exists_add_of_le
    (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi) : Finsupp.single i 1 ≤ s)
  have ht : (Finsupp.single i 1 + t).degree < n + 1 := hs
  rw [map_add, Finsupp.degree_single] at ht
  have := h i (monomial t 1) (mem_low.2 fun u hu => by
    obtain rfl : t = u := by
      by_contra hne
      exact hu (by rw [coeff_monomial, if_neg hne])
    omega)
  rwa [X, monomial_mul, one_mul] at this

theorem X_mul_mem (i : σ) (hp : p ∈ low k σ n) : X i * p ∈ low k σ (n + 1) := by
  classical
  refine mem_low.2 fun s hs => ?_
  rw [coeff_X_mul'] at hs
  split_ifs at hs with h
  · obtain ⟨t, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2
      (Finsupp.mem_support_iff.1 h)) : Finsupp.single i 1 ≤ s)
    rw [add_tsub_cancel_left] at hs
    have := mem_low.1 hp _ hs
    rw [map_add, Finsupp.degree_single]
    omega
  · exact absurd rfl hs

variable (k σ) in
/-- The coproduct of polynomials for which the variables are primitive. -/
def shift : MvPolynomial σ k →ₐ[k] MvPolynomial σ k ⊗[k] MvPolynomial σ k :=
  aeval fun i => X i ⊗ₜ 1 + 1 ⊗ₜ X i

/-- The coproduct of a polynomial, with its second factor read by a linear form. -/
def read (ψ : MvPolynomial σ k →ₗ[k] k) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  (TensorProduct.rid k _).toLinearMap ∘ₗ ψ.lTensor _ ∘ₗ (shift k σ).toLinearMap

variable (ψ : MvPolynomial σ k →ₗ[k] k)

theorem read_one : read ψ 1 = ψ 1 • 1 := by
  simp [read, Algebra.TensorProduct.one_def]

theorem read_X_mul (i : σ) (p : MvPolynomial σ k) :
    read ψ (X i * p) = X i * read ψ p + read (ψ ∘ₗ LinearMap.mulLeft k (X i)) p := by
  have h : ∀ t : MvPolynomial σ k ⊗[k] MvPolynomial σ k,
      TensorProduct.rid k _ (ψ.lTensor _ ((X i ⊗ₜ 1 + 1 ⊗ₜ X i) * t)) =
        X i * TensorProduct.rid k _ (ψ.lTensor _ t) +
          TensorProduct.rid k _ ((ψ ∘ₗ LinearMap.mulLeft k (X i)).lTensor _ t) := fun t => by
    induction t with
    | zero => simp
    | tmul a b => simp [add_mul]
    | add a b ha hb =>
      rw [mul_add, map_add, map_add, ha, hb]
      simp only [map_add]
      ring
  show TensorProduct.rid k _ (ψ.lTensor _ (shift k σ (X i * p))) = _
  rw [map_mul, show shift k σ (X i) = X i ⊗ₜ 1 + 1 ⊗ₜ X i from aeval_X _ _, h]
  rfl

/-- In the highest degree only `1` is read. -/
theorem read_sub_mem (hp : p ∈ low k σ (n + 1)) : read ψ p - ψ 1 • p ∈ low k σ n := by
  induction n generalizing p ψ with
  | zero =>
    have h : low k σ (0 + 1) ≤ (low k σ 0).comap (read ψ - ψ 1 • LinearMap.id) := by
      refine low_succ_le (by simp [read_one]) fun i q hq => ?_
      rw [eq_zero_of_mem_low hq, mul_zero]
      exact zero_mem _
    exact h hp
  | succ n ih =>
    have h : low k σ (n + 1 + 1) ≤ (low k σ (n + 1)).comap (read ψ - ψ 1 • LinearMap.id) := by
      refine low_succ_le (by simp [read_one]) fun i q hq => ?_
      rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        show read ψ (X i * q) - ψ 1 • (X i * q) = X i * (read ψ q - ψ 1 • q) +
          (read (ψ ∘ₗ LinearMap.mulLeft k (X i)) q - ψ (X i) • q) + ψ (X i) • q by
            rw [read_X_mul, mul_sub, mul_smul_comm]
            abel]
      refine add_mem (add_mem (X_mul_mem i (ih ψ hq)) (low_mono n.le_succ ?_))
        (Submodule.smul_mem _ _ hq)
      have h1 := ih (ψ ∘ₗ LinearMap.mulLeft k (X i)) hq
      rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at h1
    exact h hp

/-- The derivation whose values on the variables are those of a linear form. -/
def der : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) := mkDerivation k fun i => C (ψ (X i))

/-- What is read apart from `1` and the variables. -/
def rest : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  read ψ - ψ 1 • LinearMap.id - (der ψ : MvPolynomial σ k →ₗ[k] MvPolynomial σ k)

theorem rest_apply (p : MvPolynomial σ k) : rest ψ p = read ψ p - ψ 1 • p - der ψ p := rfl

theorem rest_X_mul (i : σ) (p : MvPolynomial σ k) : rest ψ (X i * p) = X i * rest ψ p +
    (read (ψ ∘ₗ LinearMap.mulLeft k (X i)) p - ψ (X i) • p) := by
  have e : der ψ (X i * p) = X i * der ψ p + ψ (X i) • p := by
    rw [(der ψ).leibniz, der, mkDerivation_X, smul_eq_mul, smul_eq_mul, mul_comm p,
      ← smul_eq_C_mul]
  rw [rest_apply, rest_apply, e, read_X_mul, mul_sub, mul_sub, mul_smul_comm]
  abel

/-- In the two highest degrees only `1` and the variables are read. -/
theorem rest_mem (hp : p ∈ low k σ (n + 1)) : rest ψ p ∈ low k σ (n - 1) := by
  have h1 : rest ψ 1 = 0 := by simp [rest_apply, read_one]
  induction n generalizing p with
  | zero =>
    have h : low k σ (0 + 1) ≤ (low k σ 0).comap (rest ψ) := by
      refine low_succ_le (by simp [h1]) fun i q hq => ?_
      rw [eq_zero_of_mem_low hq, mul_zero]
      exact zero_mem _
    exact h hp
  | succ n ih =>
    have h : low k σ (n + 1 + 1) ≤ (low k σ n).comap (rest ψ) := by
      refine low_succ_le (by simp [h1]) fun i q hq => ?_
      rw [Submodule.mem_comap, rest_X_mul]
      refine add_mem ?_ ?_
      · have h2 := ih hq
        cases n with
        | zero => rw [eq_zero_of_mem_low h2, mul_zero]; exact zero_mem _
        | succ n => exact X_mul_mem i h2
      · have h2 := read_sub_mem (ψ ∘ₗ LinearMap.mulLeft k (X i)) hq
        rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at h2
    exact h hp

end PrimitiveIndependent

open PrimitiveIndependent

variable {H : Type*} [CommRing H] [Bialgebra k H]

/-- The counit of a primitive element is zero. -/
theorem counit_eq_zero_of_comul_eq {x : H} (hx : comul (R := k) x = x ⊗ₜ 1 + 1 ⊗ₜ x) :
    counit (R := k) x = 0 := by
  have h := congrArg (TensorProduct.lid k H) (rTensor_counit_comul (R := k) x)
  rw [hx, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add] at h
  simp only [TensorProduct.lid_tmul, Bialgebra.counit_one, one_smul, add_eq_right] at h
  simpa using congrArg (counit (R := k)) h

variable [CharZero k]

/-- **Primitive elements are algebraically independent** if they are linearly independent. -/
theorem algebraicIndependent_of_comul_eq {x : σ → H}
    (hx : ∀ i, comul (R := k) (x i) = x i ⊗ₜ 1 + 1 ⊗ₜ x i) (hl : LinearIndependent k x) :
    AlgebraicIndependent k x := by
  classical
  rw [algebraicIndependent_iff]
  suffices h : ∀ n, ∀ p ∈ low k σ n, aeval x p = 0 → p = 0 from fun p hp =>
    h (p.totalDegree + 1) p (mem_low.2 fun s hs =>
      Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.2 hs))) hp
  -- a linear form that is `1` on one of the elements and `0` on the others and on `1`
  have hφ : ∀ i, ∃ φ : H →ₗ[k] k, φ 1 = 0 ∧ ∀ j, φ (x j) = if j = i then 1 else 0 := fun i => by
    obtain ⟨f, hf⟩ := LinearMap.exists_extend (Finsupp.lapply i ∘ₗ hl.repr)
    refine ⟨f - f 1 • counit, by simp, fun j => ?_⟩
    have h := LinearMap.congr_fun hf ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      hl.repr_eq_single j ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ rfl] at h
    simpa [counit_eq_zero_of_comul_eq (hx j), Finsupp.single_apply] using h
  -- relations are read as relations
  have hread : ∀ (φ : H →ₗ[k] k) p, aeval x p = 0 →
      aeval x (read (φ ∘ₗ (aeval x).toLinearMap) p) = 0 := fun φ p hp => by
    have h1 : (Algebra.TensorProduct.map (aeval x) (aeval x)).comp (shift k σ) =
        (Bialgebra.comulAlgHom k H).comp (aeval x) := by
      ext i
      simp [shift, hx]
    have h2 : ∀ t : MvPolynomial σ k ⊗[k] MvPolynomial σ k, aeval x (TensorProduct.rid k _
        ((φ ∘ₗ (aeval x).toLinearMap).lTensor _ t)) = TensorProduct.rid k _ (φ.lTensor _
          (Algebra.TensorProduct.map (aeval x) (aeval x) t)) := fun t => by
      induction t with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    have h3 := AlgHom.congr_fun h1 p
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hp, map_zero] at h3
    exact (h2 (shift k σ p)).trans (by rw [h3, map_zero, map_zero])
  intro n
  induction n with
  | zero => exact fun p hp _ => eq_zero_of_mem_low hp
  | succ n ih =>
    intro p hp h0
    refine ih p (mem_low.2 fun s hs => ?_) h0
    refine (Nat.lt_succ_iff.1 (mem_low.1 hp s hs)).lt_of_ne fun hn => hs ?_
    by_cases hs0 : s = 0
    · -- a constant
      obtain rfl : n = 0 := by rw [← hn, hs0, map_zero]
      have hpc : p = C (coeff 0 p) := by
        ext t
        rw [coeff_C]
        split_ifs with ht
        · rw [← ht]
        · by_contra h
          exact ht ((Finsupp.degree_eq_zero_iff t).1 (Nat.lt_one_iff.1 (mem_low.1 hp t h))).symm
      rw [hpc, aeval_C] at h0
      simpa [hs0] using congrArg (counit (R := k)) h0
    -- the partial derivative with respect to a variable of the monomial
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hs0
    obtain ⟨t, rfl⟩ := exists_add_of_le
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi) : Finsupp.single i 1 ≤ s)
    obtain ⟨φ, h1, hφ⟩ := hφ i
    let ψ := φ ∘ₗ (aeval x).toLinearMap
    have hψ1 : ψ 1 = 0 := by simp [ψ, h1]
    have hd : der ψ = pderiv i := by
      rw [der, pderiv_def]
      congr 1
      funext j
      simp [ψ, hφ, Pi.single_apply, apply_ite C]
    have h2 := read_sub_mem ψ hp
    rw [hψ1, zero_smul, sub_zero] at h2
    have h3 := rest_mem ψ hp
    rw [rest_apply, hψ1, zero_smul, sub_zero, ih _ h2 (hread φ p h0), zero_sub, neg_mem_iff,
      hd] at h3
    by_contra hc
    have h4 := mem_low.1 h3 t (by
      rw [coeff_pderiv, add_comm t]
      exact mul_ne_zero hc (by exact_mod_cast (t i).succ_ne_zero))
    rw [map_add, Finsupp.degree_single] at hn
    omega

/-- **The symmetric algebra of a space of primitive elements** is mapped injectively to the
bialgebra. -/
theorem injective_lift_of_comul_eq {P : Submodule k H}
    (hP : ∀ x ∈ P, comul (R := k) x = x ⊗ₜ 1 + 1 ⊗ₜ x) :
    Function.Injective (SymmetricAlgebra.lift P.subtype : SymmetricAlgebra k P →ₐ[k] H) := by
  let b := Module.Basis.ofVectorSpace k P
  have h := algebraicIndependent_of_comul_eq (x := fun i => (b i : H)) (fun i => hP _ (b i).2)
    (b.linearIndependent.map' P.subtype P.ker_subtype)
  have e : (SymmetricAlgebra.lift P.subtype : SymmetricAlgebra k P →ₐ[k] H) =
      (aeval fun i => (b i : H)).comp (SymmetricAlgebra.equivMvPolynomial b).toAlgHom := by
    refine SymmetricAlgebra.algHom_ext (b.ext fun i => ?_)
    simp
  rw [e, AlgHom.coe_comp]
  exact Function.Injective.comp (algebraicIndependent_iff_injective_aeval.1 h)
    (SymmetricAlgebra.equivMvPolynomial b).injective

end Bialgebra

end
