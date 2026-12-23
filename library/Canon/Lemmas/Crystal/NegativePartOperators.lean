/-
Kashiwara's operators on the negative part of the quantum group itself.
-/
import Canon.QuantumGroup.IntegralForm
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.Lemmas.Crystal.UqCommutatorDer
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Canon.Lemmas.StandardForms.CanonicalBasis.CrystalPresentation.NegPart

/-!
# Kashiwara's operators on `U_q^-(𝔤)`

Let `U⁻` be the subalgebra of the quantum group over `ℚ(q)` that the `F_j` generate, and let
`φ : f ≃ U⁻` be the isomorphism with `φ θ_j = F_j`.  For every `P` in `U⁻` there is exactly one
pair `(A, B)` of elements of `U⁻` with

`E_i P - P E_i = (K_i A - K_i⁻¹ B) / (q_i - q_i⁻¹)`,

and `P ↦ B` is the endomorphism `e'_i` of `U⁻`.  It corresponds to `LusztigAlgebraB.der C i` under
`φ`, and so Kashiwara's operators of `f` are those of `U⁻`.

## Main results

* `QuantumGroup.Uq.exists_commutator_E_iff`: there is exactly one pair, and `B` is the value of
  `LusztigAlgebraB.der C i`.
* `QuantumGroup.Uq.eq_conj_kashiwaraF_iff`, `QuantumGroup.Uq.eq_conj_kashiwaraE_iff`: `f̃_i` and
  `ẽ_i` are the only endomorphisms of `U⁻` that move the elements `F_i^(n) u` with `e'_i (u) = 0`
  one step up and one step down.
-/

noncomputable section

namespace QuantumGroup

open scoped TensorProduct

namespace Uq

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]

section Torus

variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}

/-- For two elements of the lattice there is a linear form on the quantum group that separates
their torus elements. -/
theorem exists_apply_K_eq_ite (R : LatticeDatum C Λ) (μ : Λ) [DecidableEq Λ] :
    ∃ f : Uq k q R →ₗ[k] k, ∀ ν, f (K k q R ν) = if ν = μ then 1 else 0 := by
  have hli := linearIndependent_K k q R
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    ((Finsupp.lapply μ : (Λ →₀ k) →ₗ[k] k) ∘ₗ hli.repr)
  refine ⟨f, fun ν => ?_⟩
  have h := LinearMap.congr_fun hf ⟨K k q R ν, Submodule.subset_span ⟨ν, rfl⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hli.repr_eq_single ν _ rfl] at h
  exact h.trans (Finsupp.single_apply ..)

/-- If `a K_μ = b K_ν` for `a`, `b` in the negative part and `μ ≠ ν`, then `a = 0`. -/
theorem eq_zero_of_mul_K_eq_mul_K {μ ν : Λ} (h : μ ≠ ν) {a b : Uq k q R} (ha : a ∈ negPart k q R)
    (hb : b ∈ negPart k q R) (hab : a * K k q R μ = b * K k q R ν) : a = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_triangular_equiv k q R
  obtain ⟨f, hf⟩ := exists_apply_K_eq_ite (k := k) (q := q) R μ
  obtain ⟨g, hg⟩ := exists_apply_K_eq_ite (k := k) (q := q) R 0
  have hK : ∀ μ, K k q R μ ∈ Algebra.adjoin k (Set.range (K k q R)) := fun μ =>
    Algebra.subset_adjoin ⟨μ, rfl⟩
  have h1 := φ.injective (a₁ := ((⟨a, ha⟩ : Algebra.adjoin k (Set.range (F k q R))) ⊗ₜ[k]
      (⟨_, hK μ⟩ : Algebra.adjoin k (Set.range (K k q R)))) ⊗ₜ[k] 1)
    (a₂ := ((⟨b, hb⟩ : Algebra.adjoin k (Set.range (F k q R))) ⊗ₜ[k]
      (⟨_, hK ν⟩ : Algebra.adjoin k (Set.range (K k q R)))) ⊗ₜ[k] 1)
    (by rw [hφ, hφ]; simpa using hab)
  have h2 := congrArg ((TensorProduct.rid k _).toLinearMap ∘ₗ
    TensorProduct.map ((TensorProduct.rid k _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id
      (f ∘ₗ (Algebra.adjoin k (Set.range (K k q R))).val.toLinearMap))
      (g ∘ₗ (Algebra.adjoin k (Set.range (E k q R))).val.toLinearMap)) h1
  have hg1 : g 1 = 1 := by rw [← K_zero, hg, if_pos rfl]
  simpa [hf, hg1, h.symm] using congrArg Subtype.val h2

/-- Conjugation by `K_μ` maps the negative part into itself. -/
theorem K_mul_mul_K_neg_mem (μ : Λ) {a : Uq k q R} (ha : a ∈ negPart k q R) :
    K k q R μ * a * K k q R (-μ) ∈ negPart k q R := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K_neg, mul_one]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
  | algebraMap r =>
    rw [← Algebra.commutes, mul_assoc, K_mul_K_neg, mul_one]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    have h : K k q R μ * (x * y) * K k q R (-μ) =
        K k q R μ * x * K k q R (-μ) * (K k q R μ * y * K k q R (-μ)) := by
      simp only [mul_assoc]
      rw [← mul_assoc (K k q R (-μ)), K_neg_mul_K, one_mul]
    exact h ▸ mul_mem hx hy

/-- If `K_μ a = K_ν b` for `a`, `b` in the negative part and `μ ≠ ν`, then `a = 0`. -/
theorem eq_zero_of_K_mul_eq_K_mul {μ ν : Λ} (h : μ ≠ ν) {a b : Uq k q R} (ha : a ∈ negPart k q R)
    (hb : b ∈ negPart k q R) (hab : K k q R μ * a = K k q R ν * b) : a = 0 := by
  have h1 := eq_zero_of_mul_K_eq_mul_K h (K_mul_mul_K_neg_mem μ ha) (K_mul_mul_K_neg_mem ν hb)
    (by simp only [mul_assoc, K_neg_mul_K, mul_one, hab])
  have h2 : K k q R (-μ) * (K k q R μ * a * K k q R (-μ)) * K k q R μ = a := by
    rw [mul_assoc, mul_assoc (K k q R μ * a), K_neg_mul_K, mul_one, ← mul_assoc, K_neg_mul_K,
      one_mul]
  rw [← h2, h1, mul_zero, zero_mul]

end Torus

open LusztigAlgebraB StandardForms.CanonicalBasis.CrystalPresentation

variable (R : LatticeDatum C Λ) (i : I)
  (φ : LusztigAlgebraB C ≃ₐ[RatFunc ℚ] negPart (RatFunc ℚ) (genericParameter ℚ) R)
  (hφ : ∀ j, (φ (theta C j) : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
    F (RatFunc ℚ) (genericParameter ℚ) R j)

include hφ in
/-- For `P` in the negative part there is exactly one pair `(A, B)` of elements of the negative part
with `E_i P - P E_i = (K_i A - K_i⁻¹ B) / (q_i - q_i⁻¹)`, and `B` is the value at `P` of the twisted
derivation of `f`. -/
theorem exists_commutator_E_iff (P B : negPart (RatFunc ℚ) (genericParameter ℚ) R) :
    (∃ A : negPart (RatFunc ℚ) (genericParameter ℚ) R,
      E (RatFunc ℚ) (genericParameter ℚ) R i * P - P * E (RatFunc ℚ) (genericParameter ℚ) R i =
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
          (K (RatFunc ℚ) (genericParameter ℚ) R (R.root i) * A -
            K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i) * B)) ↔
      B = φ (der C i (φ.symm P)) := by
  obtain ⟨x, rfl⟩ := φ.surjective P
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective C x
  have hmk : ∀ b, (φ (LusztigAlgebraB.mk C b) : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      FreeAlgebra.lift (RatFunc ℚ) (F (RatFunc ℚ) (genericParameter ℚ) R) b := fun b =>
    coe_algEquiv_eq_toNeg R φ hφ (LusztigAlgebraB.mk C b)
  have h0 := E_mul_lift_F_sub R i a
  rw [← hmk, ← hmk, ← hmk, ← der_mk] at h0
  rw [AlgEquiv.symm_apply_apply]
  refine ⟨fun ⟨A, hA⟩ => ?_, fun h => ⟨_, h ▸ h0⟩⟩
  have hc : ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ ≠ 0 := by
    refine inv_ne_zero fun h1 => LusztigFree.one_sub_sq_ne_zero C i ?_
    have h2 : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    have h3 := sub_eq_zero.mp h1
    rw [sq]
    nth_rewrite 2 [h3]
    rw [mul_inv_cancel₀ h2, sub_self]
  have hroot : -R.root i ≠ R.root i := fun h2 => by
    have h3 := congrArg (R.pairing i) h2
    rw [map_neg, R.pairing_root, C.cartan_diag] at h3
    have := C.d_pos i
    omega
  have h1 := sub_eq_sub_iff_sub_eq_sub.mp (smul_right_injective _ hc (hA.symm.trans h0))
  rw [← mul_sub, ← mul_sub] at h1
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_K_mul_eq_K_mul hroot
    (sub_mem B.2 (φ (der C i (LusztigAlgebraB.mk C a))).2) (sub_mem A.2 (φ _).2) h1.symm))

variable (D : Module.End (RatFunc ℚ) (negPart (RatFunc ℚ) (genericParameter ℚ) R))
  (hD : ∀ P, ∃ A : negPart (RatFunc ℚ) (genericParameter ℚ) R,
    E (RatFunc ℚ) (genericParameter ℚ) R i * P - P * E (RatFunc ℚ) (genericParameter ℚ) R i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (K (RatFunc ℚ) (genericParameter ℚ) R (R.root i) * A -
          K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i) * D P))

include hφ hD in
/-- The endomorphism `e'_i` of the negative part vanishes where that of `f` does. -/
theorem map_eq_zero_iff_der (x : LusztigAlgebraB C) : D (φ x) = 0 ↔ der C i x = 0 := by
  rw [(exists_commutator_E_iff R i φ hφ (φ x) _).1 (hD (φ x)), φ.symm_apply_apply,
    EmbeddingLike.map_eq_zero_iff]

include hφ hD in
/-- **Kashiwara's operator `f̃_i` on the negative part.**  With the endomorphism `e'_i = D` of the
negative part, `f̃_i` is the only endomorphism with `f̃_i (F_i^(n) u) = F_i^(n+1) u` for
`e'_i (u) = 0`. -/
theorem eq_conj_kashiwaraF_iff (T : Module.End (RatFunc ℚ)
    (negPart (RatFunc ℚ) (genericParameter ℚ) R)) :
    T = φ.toLinearEquiv.conj (kashiwaraF C i) ↔ ∀ (n : ℕ) (u), D u = 0 →
      T (dividedPowerB (genericParameter ℚ ^ C.d i) (φ (theta C i)) n * u) =
        dividedPowerB (genericParameter ℚ ^ C.d i) (φ (theta C i)) (n + 1) * u := by
  have hD' := map_eq_zero_iff_der R i φ hφ D hD
  have hn : ∀ n x, φ (dividedPowerB (genericParameter ℚ ^ C.d i) (theta C i) n * x) =
      dividedPowerB (genericParameter ℚ ^ C.d i) (φ (theta C i)) n * φ x := fun n x => by
    rw [map_mul, dividedPowerB, map_smul, map_pow, dividedPowerB]
  constructor
  · rintro rfl n u hu
    obtain ⟨x, rfl⟩ := φ.surjective u
    rw [← hn, ← hn, ← kashiwaraF_dividedPower_mul C i n ((hD' x).1 hu)]
    exact congrArg (fun y => φ (kashiwaraF C i y)) (φ.symm_apply_apply _)
  · intro hT
    refine φ.toLinearEquiv.conj.symm_apply_eq.1 (eq_kashiwaraF C i _ fun n u hu => φ.injective ?_)
    refine (φ.apply_symm_apply _).trans ?_
    exact (congrArg T (hn n u)).trans ((hT n _ ((hD' u).2 hu)).trans (hn (n + 1) u).symm)

include hφ hD in
/-- **Kashiwara's operator `ẽ_i` on the negative part.**  With the endomorphism `e'_i = D` of the
negative part, `ẽ_i` is the only endomorphism with `ẽ_i (u) = 0` and
`ẽ_i (F_i^(n+1) u) = F_i^(n) u` for `e'_i (u) = 0`. -/
theorem eq_conj_kashiwaraE_iff (T : Module.End (RatFunc ℚ)
    (negPart (RatFunc ℚ) (genericParameter ℚ) R)) :
    T = φ.toLinearEquiv.conj (kashiwaraE C i) ↔ ∀ u, D u = 0 → T u = 0 ∧ ∀ n : ℕ,
      T (dividedPowerB (genericParameter ℚ ^ C.d i) (φ (theta C i)) (n + 1) * u) =
        dividedPowerB (genericParameter ℚ ^ C.d i) (φ (theta C i)) n * u := by
  have hD' := map_eq_zero_iff_der R i φ hφ D hD
  have hn : ∀ n x, φ (dividedPowerB (genericParameter ℚ ^ C.d i) (theta C i) n * x) =
      dividedPowerB (genericParameter ℚ ^ C.d i) (φ (theta C i)) n * φ x := fun n x => by
    rw [map_mul, dividedPowerB, map_smul, map_pow, dividedPowerB]
  constructor
  · rintro rfl u hu
    obtain ⟨x, rfl⟩ := φ.surjective u
    refine ⟨?_, fun n => ?_⟩
    · refine (congrArg (fun y => φ (kashiwaraE C i y)) (φ.symm_apply_apply x)).trans ?_
      rw [kashiwaraE_apply_of_der_eq_zero C i ((hD' x).1 hu), map_zero]
    · rw [← hn, ← hn, ← kashiwaraE_dividedPower_succ_mul C i n ((hD' x).1 hu)]
      exact congrArg (fun y => φ (kashiwaraE C i y)) (φ.symm_apply_apply _)
  · intro hT
    refine φ.toLinearEquiv.conj.symm_apply_eq.1 (eq_kashiwaraE C i _
      (fun u hu => φ.injective ?_) fun n u hu => φ.injective ?_)
    · exact (φ.apply_symm_apply _).trans ((hT _ ((hD' u).2 hu)).1.trans (map_zero φ).symm)
    · refine (φ.apply_symm_apply _).trans ?_
      exact (congrArg T (hn (n + 1) u)).trans (((hT _ ((hD' u).2 hu)).2 n).trans (hn n u).symm)

end Uq

end QuantumGroup

end
