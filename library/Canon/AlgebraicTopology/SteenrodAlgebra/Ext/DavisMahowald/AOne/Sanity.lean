import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.AOne
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MvPolynomial TensorProduct

noncomputable section

namespace SteenrodAlgebra.DavisMahowald.AOne.Sanity

open SteenrodAlgebra DavisMahowald.AOne

variable {B : Type} [CommRing B] [Algebra (ZMod 2) B]

/-- `ξ₁ ↦ c`, `ξ_{m+2} ↦ 0` on `A_*`. -/
def evalXiOne (c : B) : DualTwo →ₐ[ZMod 2] B := aeval fun m => if m = 0 then c else 0

theorem evalXiOne_xi_one (c : B) : evalXiOne c (DualTwo.xi 1) = c := by
  simp only [evalXiOne, DualTwo.xi, milnorXi, id_eq, aeval_X, ↓reduceIte]

theorem evalXiOne_xi_add_two (c : B) (m : ℕ) : evalXiOne c (DualTwo.xi (m + 2)) = 0 := by
  simp only [evalXiOne, DualTwo.xi, milnorXi, id_eq, aeval_X, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]

theorem xiBar_one : DualTwo.xiBar 1 = -DualTwo.xi 1 := by
  rw [DualTwo.xiBar.eq_2]; simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, zero_add, Fin.val_eq_zero, tsub_zero, pow_zero, pow_one, DualTwo.xiBar.eq_1,
      mul_one, Finset.sum_const, Finset.card_singleton, one_smul]

theorem evalXiOne_xiBar_add_two (c : B) (hc : c ^ 2 = 0) (k : ℕ) :
    evalXiOne c (DualTwo.xiBar (k + 1 + 1)) = 0 := by
  rw [DualTwo.xiBar.eq_2, map_neg, map_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul, map_pow]
  rcases Nat.lt_or_ge (j : ℕ) (k + 1) with hj | hj
  · obtain ⟨m, hm⟩ : ∃ m, k + 1 + 1 - (j : ℕ) = m + 2 := ⟨k - j, by omega⟩
    rw [hm, evalXiOne_xi_add_two, zero_pow (by positivity), zero_mul]
  · rw [show k + 1 + 1 - (j : ℕ) = 1 by omega, evalXiOne_xi_one, show (j : ℕ) = k + 1 by omega,
      pow_succ, pow_mul', hc, zero_pow (by positivity), zero_mul]

/-- The evaluation `evalXiOne c` on `A(n)_*`. -/
def liftDual (n : ℕ) (c : B) (hc : c ^ 2 = 0) : DualTwo.FiniteDual n →ₐ[ZMod 2] B :=
  Ideal.Quotient.liftₐ _ (evalXiOne c) fun a ha => by
    have hle : DualTwo.finiteDualIdeal n ≤ RingHom.ker (evalXiOne c) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨⟨_ | _ | k, hi⟩, rfl⟩
      · exact absurd hi (lt_irrefl 0)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_pow, PNat.mk_coe, zero_add, xiBar_one,
          map_neg, evalXiOne_xi_one]
        rw [show n + 2 - 1 = n + 1 by omega, pow_succ, pow_mul', neg_sq, hc,
          zero_pow (by positivity)]
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_pow, PNat.mk_coe,
          evalXiOne_xiBar_add_two c hc, zero_pow (by positivity : 2 ^ (n + 2 - (k + 1 + 1)) ≠ 0)]
    exact (RingHom.mem_ker).mp (hle ha)

theorem liftDual_mk (n : ℕ) (c : B) (hc : c ^ 2 = 0) (x : DualTwo) :
    liftDual n c hc (Ideal.Quotient.mk _ x) = evalXiOne c x := rfl

theorem eps_sq : (DualNumber.eps : DualNumber (ZMod 2)) ^ 2 = 0 := by
  rw [pow_two, DualNumber.eps_mul_eps]

theorem eps_ne_zero : (DualNumber.eps : DualNumber (ZMod 2)) ≠ 0 := fun h => by
  have := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at this
  exact one_ne_zero this

theorem mk_xi_one_ne_zero : Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1) ≠ 0 :=
  fun h => eps_ne_zero (by
    simpa only [liftDual_mk, evalXiOne_xi_one, map_zero] using congrArg (liftDual 1 _ eps_sq) h)

/-- `ξ₁ ∉ (A(1)//A(0))_*`: the two evaluations `ξ₁ ↦ ε` and `ξ₁ ↦ 0` agree on `ξ₁²` and `ξ̄₂`. -/
theorem xi_one_not_mem_aOneModAZero :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1) ∉ DualTwo.aOneModAZero := by
  intro h
  have hle : DualTwo.aOneModAZero ≤ AlgHom.equalizer (liftDual 1 _ eps_sq)
      (liftDual 1 (0 : DualNumber (ZMod 2)) (by simp only [ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow])) := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl)
    · simp only [AlgHom.coe_equalizer, map_pow, Set.mem_ofPred_eq, liftDual_mk, evalXiOne_xi_one,
        DualNumber.eps_pow_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    · rw [SetLike.mem_coe, AlgHom.mem_equalizer, liftDual_mk, liftDual_mk,
        evalXiOne_xiBar_add_two _ eps_sq 0, evalXiOne_xiBar_add_two _ (by simp only [ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]) 0]
  have := (AlgHom.mem_equalizer _ _ _).mp (hle h)
  rw [liftDual_mk, liftDual_mk, evalXiOne_xi_one, evalXiOne_xi_one] at this
  exact eps_ne_zero this

/-- `ξ₁²` and `ξ̄₂` lie in `(A(1)//A(0))_*`. -/
theorem generators_mem_aOneModAZero :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1 ^ 2) ∈ DualTwo.aOneModAZero ∧
      Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xiBar 2) ∈ DualTwo.aOneModAZero :=
  ⟨Algebra.subset_adjoin (by simp only [map_pow, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or]), Algebra.subset_adjoin (by simp only [map_pow, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true])⟩

/-- `x₃² = 0` in `R̄_*`. -/
theorem xThree_sq_mem_reducedIdeal : (X 1 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 ∈ reducedIdeal :=
  Ideal.subset_span rfl

/-- `x₃ ≠ 0` in `R̄_*` (seen by `x₂ ↦ 0`, `x₃ ↦ ε`). -/
theorem xThree_not_mem_reducedIdeal : (X 1 : MvPolynomial (Fin 2) (ZMod 2)) ∉ reducedIdeal :=
  fun h => by
    have hle : reducedIdeal ≤ RingHom.ker (aeval ![(0 : DualNumber (ZMod 2)), DualNumber.eps]) :=
      Ideal.span_le.mpr (by simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
          Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_pow, aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, DualNumber.eps_pow_two])
    exact eps_ne_zero (by simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] using RingHom.mem_ker.mp (hle h))

/-- `x₂^σ ≠ 0` in `R̄_*`, so `R̄^σ ≠ 0` for every `σ` (seen by `x₂ ↦ 1`, `x₃ ↦ 0`). -/
theorem xTwo_pow_not_mem_reducedIdeal (σ : ℕ) :
    (X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ σ ∉ reducedIdeal := fun h => by
  have hle : reducedIdeal ≤ RingHom.ker (aeval ![(1 : ZMod 2), 0]) :=
    Ideal.span_le.mpr (by simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
        Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, aeval_eq_eval, map_pow, eval_X,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow])
  simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, aeval_eq_eval, map_pow, eval_X,
      Matrix.cons_val_zero, one_pow, one_ne_zero] using RingHom.mem_ker.mp (hle h)

/-- `ξ₁ ↦ ε` on `A(1)_*`. -/
abbrev ψ1 : DualTwo.FiniteDual 1 →ₐ[ZMod 2] DualNumber (ZMod 2) := liftDual 1 _ eps_sq

/-- `ν(x₂) = 1 ⊗ x₂` and `ν(x₃) = 1 ⊗ x₃ + ξ₁ ⊗ x₂`. -/
theorem coaction_generators :
    coaction (X 0) = 1 ⊗ₜ X 0 ∧
      coaction (X 1) =
        1 ⊗ₜ X 1 + Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1) ⊗ₜ X 0 := by
  constructor <;> simp only [coaction, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- `x₂^σ` is primitive. -/
theorem coaction_xTwo_pow (σ : ℕ) : coaction (X 0 ^ σ) = 1 ⊗ₜ (X 0 ^ σ) := by
  rw [show coaction (X 0 ^ σ) = coaction.toRingHom (X 0 ^ σ) from rfl, map_pow,
    show coaction.toRingHom (X 0) = coaction (X 0) from rfl, coaction_generators.1,
    Algebra.TensorProduct.tmul_pow, one_pow]

/-- `x₃` is not primitive: `ν(x₃) ≠ 1 ⊗ x₃` (seen by `ξ₁ ↦ ε`, `xᵢ ↦ 1`). -/
theorem coaction_xThree_ne : coaction (X 1) ≠ 1 ⊗ₜ X 1 := by
  intro h
  have := congrArg (Algebra.TensorProduct.productMap ψ1
    (aeval fun _ => (1 : DualNumber (ZMod 2)))) h
  simp only [coaction, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, aeval_X,
    Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_add, Algebra.TensorProduct.productMap_apply_tmul, map_one,
      mul_one, liftDual_mk, evalXiOne_xi_one, add_eq_left] at this
  exact eps_ne_zero this

/-- Counitality: `(ε ⊗ 1) ∘ ν = id`, `ε` the augmentation `ξ₁ ↦ 0` of `A(1)_*`. -/
theorem coaction_counit :
    (Algebra.TensorProduct.productMap
      ((Algebra.ofId (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))).comp
        ((TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).comp ψ1))
      (AlgHom.id (ZMod 2) _)).comp coaction = AlgHom.id (ZMod 2) _ := by
  ext i
  fin_cases i <;> simp only [coaction, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Fin.zero_eta,
      AlgHom.coe_comp, Function.comp_apply, aeval_X, Matrix.cons_val_zero,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, TrivSqZeroExt.fstHom_apply,
      Algebra.ofId_apply, algebraMap_eq, AlgHom.coe_id, id_eq, one_mul, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, liftDual_mk, evalXiOne_xi_one,
      DualNumber.fst_eps, C_0, zero_mul, add_zero]

/-- A linear map sends a weighted-homogeneous polynomial into `N` once it sends every
monomial of that weight there. -/
theorem map_mem_of_monomials {τ M : Type} [AddCommGroup M] [Module (ZMod 2) M] {w : τ → ℕ}
    {m : ℕ} (f : MvPolynomial τ (ZMod 2) →ₗ[ZMod 2] M) (N : Submodule (ZMod 2) M)
    (h : ∀ d : τ →₀ ℕ, Finsupp.weight w d = m → f (monomial d 1) ∈ N)
    {p : MvPolynomial τ (ZMod 2)} (hp : IsWeightedHomogeneous w p m) : f p ∈ N := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [show monomial d (coeff d p) = coeff d p • monomial d 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact N.smul_mem _ (h d (hp (mem_support_iff.mp hd)))

theorem weight_one_fin_two (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, implies_true,
      Finsupp.sum_fintype, Fin.sum_univ_two, Fin.isValue]

/-- `(1 ⊗ a)^σ (1 ⊗ b + c ⊗ a) = 1 ⊗ a^σ b + c ⊗ a^{σ+1}`. -/
theorem tmul_identity {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod 2) A]
    [Algebra (ZMod 2) B] (σ : ℕ) (a b : B) (c : A) :
    ((1 : A) ⊗ₜ[ZMod 2] a) ^ σ * (1 ⊗ₜ b + c ⊗ₜ a) = 1 ⊗ₜ (a ^ σ * b) + c ⊗ₜ (a ^ (σ + 1)) := by
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, pow_succ]

theorem tmul_identity_pow {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod 2) A]
    [Algebra (ZMod 2) B] (σ : ℕ) (a : B) :
    ((1 : A) ⊗ₜ[ZMod 2] a) ^ σ = 1 ⊗ₜ (a ^ σ) := by
  rw [Algebra.TensorProduct.tmul_pow, one_pow]

/-- The class of a polynomial in `R̄_*`. -/
abbrev mkR (p : MvPolynomial (Fin 2) (ZMod 2)) : ReducedAlgebra := Ideal.Quotient.mk _ p

/-- `R̄^σ`, the image of `R^σ`. -/
abbrev reducedDegree (σ : ℕ) : Submodule (ZMod 2) ReducedAlgebra :=
  (homogeneousSubmodule (Fin 2) (ZMod 2) σ).map
    (Ideal.Quotient.mkₐ (ZMod 2) reducedIdeal).toLinearMap

/-- `ν(x̄₂) = 1 ⊗ x̄₂` and `ν(x̄₃) = 1 ⊗ x̄₃ + ξ₁ ⊗ x̄₂` in `A(0)_* ⊗ R̄_*`. -/
theorem reducedCoaction_generators :
    reducedCoaction (mkR (X 0)) = 1 ⊗ₜ mkR (X 0) ∧
      reducedCoaction (mkR (X 1)) = 1 ⊗ₜ mkR (X 1) +
        Ideal.Quotient.mk (DualTwo.finiteDualIdeal 0) (DualTwo.xi 1) ⊗ₜ mkR (X 0) := by
  constructor
  · change (Algebra.TensorProduct.map _ (Ideal.Quotient.mkₐ (ZMod 2) reducedIdeal))
      (coaction (X 0)) = _
    rw [coaction_generators.1, Algebra.TensorProduct.map_tmul, map_one]
    try rfl
  · change (Algebra.TensorProduct.map _ (Ideal.Quotient.mkₐ (ZMod 2) reducedIdeal))
      (coaction (X 1)) = _
    rw [coaction_generators.2, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one]
    try rfl

/-- `ξ₁ ≠ 0` in `A(0)_*`. -/
theorem mk_xi_one_ne_zero_zero :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 0) (DualTwo.xi 1) ≠ 0 :=
  fun h => eps_ne_zero (by
    simpa only [liftDual_mk, evalXiOne_xi_one, map_zero] using congrArg (liftDual 0 _ eps_sq) h)

/-- In coaction form: `ν(x̄₂^σ x̄₃) = 1 ⊗ x̄₂^σ x̄₃ + ξ₁ ⊗ x̄₂^{σ+1}` and
`ν(x̄₂^{σ+1}) = 1 ⊗ x̄₂^{σ+1}`, so `R̄^{σ+1} = 𝔽₂{x̄₂^{σ+1}, x̄₂^σ x̄₃} ≅ Σ^{2σ+2} A(0)_*`. -/
theorem reducedCoaction_test (σ : ℕ) :
    reducedCoaction (mkR (X 0) ^ σ * mkR (X 1)) = 1 ⊗ₜ (mkR (X 0) ^ σ * mkR (X 1)) +
        Ideal.Quotient.mk (DualTwo.finiteDualIdeal 0) (DualTwo.xi 1) ⊗ₜ (mkR (X 0) ^ (σ + 1)) ∧
      reducedCoaction (mkR (X 0) ^ (σ + 1)) = 1 ⊗ₜ (mkR (X 0) ^ (σ + 1)) := by
  have h0 := reducedCoaction_generators.1
  have h1 := reducedCoaction_generators.2
  constructor
  · rw [show reducedCoaction (mkR (X 0) ^ σ * mkR (X 1)) =
        reducedCoaction.toRingHom (mkR (X 0) ^ σ * mkR (X 1)) from rfl, map_mul, map_pow,
      show reducedCoaction.toRingHom (mkR (X 0)) = reducedCoaction (mkR (X 0)) from rfl,
      show reducedCoaction.toRingHom (mkR (X 1)) = reducedCoaction (mkR (X 1)) from rfl, h0, h1]
    exact tmul_identity σ _ _ _
  · rw [show reducedCoaction (mkR (X 0) ^ (σ + 1)) =
        reducedCoaction.toRingHom (mkR (X 0) ^ (σ + 1)) from rfl, map_pow,
      show reducedCoaction.toRingHom (mkR (X 0)) = reducedCoaction (mkR (X 0)) from rfl, h0]
    exact tmul_identity_pow (σ + 1) _

/-- The monomials of `R_*` in `R̄_*`: `x₂^a x₃^b` is `0` for `b ≥ 2`. -/
theorem mkR_monomial (d : Fin 2 →₀ ℕ) :
    mkR (monomial d 1) = mkR (X 0) ^ d 0 * mkR (X 1) ^ d 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, C_1,
    one_mul]
  show Ideal.Quotient.mk reducedIdeal (X 0 ^ d 0 * X 1 ^ d 1) = _
  rw [map_mul, map_pow, map_pow]

theorem mkR_X_one_sq : mkR (X 1) ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

/-- `R̄^{σ+1} = 𝔽₂{x̄₂^{σ+1}, x̄₂^σ x̄₃}`. -/
theorem reducedDegree_succ (σ : ℕ) :
    reducedDegree (σ + 1) =
      Submodule.span (ZMod 2) {mkR (X 0) ^ (σ + 1), mkR (X 0) ^ σ * mkR (X 1)} := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    refine map_mem_of_monomials _ _ (fun d hd => ?_) ((mem_homogeneousSubmodule _ _).1 hp)
    change mkR (monomial d 1) ∈ _
    rw [mkR_monomial]
    have hd' : d 0 + d 1 = σ + 1 := (weight_one_fin_two d).symm.trans hd
    rcases Nat.lt_or_ge (d 1) 2 with h | h
    · interval_cases h1 : d 1
      · rw [show d 0 = σ + 1 by omega, pow_zero, mul_one]
        exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [show d 0 = σ by omega, pow_one]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    · rw [show d 1 = 2 + (d 1 - 2) by omega, pow_add (mkR (X 1)), mkR_X_one_sq, zero_mul, mul_zero]
      exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.mem_map.2 ⟨X 0 ^ (σ + 1), (mem_homogeneousSubmodule _ _).2
        (by simpa only [Fin.isValue,
            one_mul] using (isHomogeneous_X (ZMod 2) (0 : Fin 2)).pow (σ + 1)),
            by simp only [Fin.isValue, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, map_pow]⟩
    · refine Submodule.mem_map.2 ⟨X 0 ^ σ * X 1, (mem_homogeneousSubmodule _ _).2 ?_, ?_⟩
      · simpa only [Fin.isValue, one_mul] using ((isHomogeneous_X (ZMod 2) (0 : Fin 2)).pow σ).mul
          (isHomogeneous_X (ZMod 2) (1 : Fin 2))
      · simp only [Fin.isValue, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, map_mul,
          map_pow]

/-- The degenerate case: `R̄^0 = 𝔽₂`. -/
theorem reducedDegree_zero : reducedDegree 0 = Submodule.span (ZMod 2) {1} := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    refine map_mem_of_monomials _ _ (fun d hd => ?_) ((mem_homogeneousSubmodule _ _).1 hp)
    change mkR (monomial d 1) ∈ _
    have hd' : d 0 + d 1 = 0 := (weight_one_fin_two d).symm.trans hd
    rw [mkR_monomial, show d 0 = 0 by omega, show d 1 = 0 by omega, pow_zero, pow_zero, mul_one]
    exact Submodule.subset_span rfl
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_map.2 ⟨1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_one _ _),
        by simp only [AlgHom.toLinearMap_apply, map_one]⟩

/-- The class of a variable in `K(n)`. -/
abbrev g (n : ℕ) (v : Fin 2 ⊕ Fin 2) : KoszulAlgebra n := Ideal.Quotient.mk _ (X v)

/-- The derivation `eᵢ ↦ yᵢ` on `𝔽₂[e₀, e₁, y₀, y₁]`. -/
abbrev D : Derivation (ZMod 2) (MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2))
    (MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) :=
  mkDerivation (ZMod 2) (Sum.elim (fun i => X (Sum.inr i)) 0)

theorem koszulDifferential_mk (n : ℕ) (p : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) :
    koszulDifferential n (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (D p) := rfl

/-- `e ↦ 0`, `y ↦ 1` on `K(n)`, `n ≥ 1`. -/
def evalY (n : ℕ) (hn : n ≠ 0) : KoszulAlgebra n →ₐ[ZMod 2] ZMod 2 :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim 0 1)) fun a ha => by
    induction ha using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> simp only [Fin.isValue, aeval_eq_eval, map_pow, eval_X,
          Sum.elim_inl, Pi.zero_apply, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, hn, or_self,
          not_false_eq_true, zero_pow]
    | zero => simp only [map_zero]
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]

/-- The relations `e₀^{2n} = 0 = e₁²` hold in `K(n)`. -/
theorem koszul_relations (n : ℕ) : g n (Sum.inl 0) ^ (2 * n) = 0 ∧ g n (Sum.inl 1) ^ 2 = 0 := by
  constructor <;> rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] <;>
    exact Ideal.subset_span (by simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_or, or_true])

/-- The polynomial part is free: `y₀^k ≠ 0` in `K(n)`, `n ≥ 1`. -/
theorem koszul_y_pow_ne_zero (n : ℕ) (hn : n ≠ 0) (k : ℕ) : g n (Sum.inr 0) ^ k ≠ 0 := fun h => by
  have := congrArg (evalY n hn) h
  simp only [evalY, Fin.isValue, Ideal.Quotient.liftₐ_apply, coe_aeval_eq_eval, map_pow,
      Ideal.Quotient.lift_mk, eval_X, Sum.elim_inr, Pi.one_apply, one_pow, map_zero,
      one_ne_zero] at this

/-- `δ` on generators: `δ(e₀) = y₀`, `δ(e₁) = y₁`, `δ(y₀) = 0`. -/
theorem koszulDifferential_generators (n : ℕ) :
    koszulDifferential n (g n (Sum.inl 0)) = g n (Sum.inr 0) ∧
      koszulDifferential n (g n (Sum.inl 1)) = g n (Sum.inr 1) ∧
        koszulDifferential n (g n (Sum.inr 0)) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [koszulDifferential_mk] <;> simp only [Fin.isValue, mkDerivation_X,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero]

theorem D_D (p : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) : D (D p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [← algebraMap_eq, MvPolynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, derivation_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p v hp =>
    have hv : D (D (X v)) = 0 := by rcases v with v | v <;> simp only [mkDerivation_X, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, map_zero]
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, Derivation.leibniz,
      Derivation.leibniz, hp, hv, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (D p * D (X v)) * (CharTwo.two_eq_zero :
      (2 : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) = 0)

/-- `δ ∘ δ = 0`. -/
theorem koszulDifferential_comp_self (n : ℕ) :
    koszulDifferential n ∘ₗ koszulDifferential n = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.comp_apply, koszulDifferential_mk, koszulDifferential_mk, D_D, map_zero,
    LinearMap.zero_apply]

/-- The class of a polynomial in `K(n)`. -/
abbrev mkK (n : ℕ) (p : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) : KoszulAlgebra n :=
  Ideal.Quotient.mk _ p

/-- The `y`-weights. -/
abbrev wy : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => 0) fun _ => 1

/-- The Leibniz rule: `δ(xy) = x δy + y δx`. -/
theorem koszulDifferential_mul (n : ℕ) (x y : KoszulAlgebra n) :
    koszulDifferential n (x * y) = x * koszulDifferential n y + y * koszulDifferential n x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, koszulDifferential_mk, koszulDifferential_mk, koszulDifferential_mk,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem D_monomial_mem (d : Fin 2 ⊕ Fin 2 →₀ ℕ) (σ : ℕ) (hd : Finsupp.weight wy d = σ) :
    D (monomial d 1) ∈ weightedHomogeneousSubmodule (ZMod 2) wy (σ + 1) := by
  rw [D, mkDerivation_monomial, one_smul, Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rcases i with j | j
  · rw [Sum.elim_inl, smul_eq_mul, mem_weightedHomogeneousSubmodule]
    have hle : Finsupp.single (Sum.inl j) 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have hw : Finsupp.weight wy (d - Finsupp.single (Sum.inl j) 1) = σ := by
      have := congrArg (Finsupp.weight wy) (tsub_add_cancel_of_le hle)
      rw [map_add] at this
      simpa only [Finsupp.weight_apply, smul_eq_mul, Sum.elim_inl, mul_zero,
          Finsupp.sum_single_index, add_zero, hd] using this
    have hX : IsWeightedHomogeneous wy (X (Sum.inr j) : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) 1 :=
      isWeightedHomogeneous_X _ _ _
    exact (isWeightedHomogeneous_monomial _ _ _ hw).mul hX
  · rw [Sum.elim_inr, Pi.zero_apply, smul_zero]
    exact zero_mem _

/-- `δ` raises the `y`-degree by one: `δ(K^σ) ≤ K^{σ+1}`. -/
theorem koszulDifferential_degree (n σ : ℕ) :
    (koszulDegree n σ).map (koszulDifferential n) ≤ koszulDegree n (σ + 1) := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have := map_mem_of_monomials D.toLinearMap (weightedHomogeneousSubmodule (ZMod 2) wy (σ + 1))
    (fun d hd => D_monomial_mem d σ hd) ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hp)
  exact ⟨D p, this, rfl⟩

theorem koszulLift_mk (n : ℕ) {B : Type} [CommRing B] [Algebra (ZMod 2) B] (a b : B)
    (ha : a ^ (2 * n) = 0) (hb : b ^ 2 = 0) (p : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2)) :
    koszulLift n a b ha hb (mkK n p) =
      aeval (Sum.elim ![a ⊗ₜ[ZMod 2] (1 : MvPolynomial (Fin 2) (ZMod 2)), b ⊗ₜ[ZMod 2] 1]
        fun i => (1 : B) ⊗ₜ[ZMod 2] X i) p := rfl

/-- `koszulLift` on the classes of `e₀, e₁, y₀, y₁`. -/
theorem koszulLift_generators (n : ℕ) {B : Type} [CommRing B] [Algebra (ZMod 2) B] (a b : B)
    (ha : a ^ (2 * n) = 0) (hb : b ^ 2 = 0) (i : Fin 2) :
    koszulLift n a b ha hb (g n (Sum.inl 0)) = a ⊗ₜ 1 ∧
      koszulLift n a b ha hb (g n (Sum.inl 1)) = b ⊗ₜ 1 ∧
        koszulLift n a b ha hb (g n (Sum.inr i)) = 1 ⊗ₜ X i := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Fin.isValue, koszulLift_mk, Nat.succ_eq_add_one, Nat.reduceAdd,
      aeval_X, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Sum.elim_inr]

/-- `dmResolutionToDual` on generators: `e₀ ↦ ξ₁²`, `e₁ ↦ ξ̄₂`, `yᵢ ↦ xᵢ`. -/
theorem dmResolutionToDual_generators (i : Fin 2) :
    dmResolutionToDual (g 1 (Sum.inl 0)) =
        Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1 ^ 2) ⊗ₜ 1 ∧
      dmResolutionToDual (g 1 (Sum.inl 1)) =
        Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xiBar 2) ⊗ₜ 1 ∧
      dmResolutionToDual (g 1 (Sum.inr i)) = 1 ⊗ₜ X i := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dmResolutionToDual, map_pow, Fin.isValue, koszulLift_mk,
      Nat.succ_eq_add_one, Nat.reduceAdd, aeval_X, Sum.elim_inl, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inr]

/-- `eOneResolutionToDual` on generators: `e₀ ↦ ξ₁`, `e₁ ↦ ξ̄₂`, `yᵢ ↦ vᵢ`. -/
theorem eOneResolutionToDual_generators (i : Fin 2) :
    eOneResolutionToDual (g 1 (Sum.inl 0)) = Ideal.Quotient.mk _ (DualTwo.xi 1) ⊗ₜ 1 ∧
      eOneResolutionToDual (g 1 (Sum.inl 1)) = Ideal.Quotient.mk _ (DualTwo.xiBar 2) ⊗ₜ 1 ∧
      eOneResolutionToDual (g 1 (Sum.inr i)) = 1 ⊗ₜ X i := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [eOneResolutionToDual, Fin.isValue, koszulLift_mk,
      Nat.succ_eq_add_one, Nat.reduceAdd, aeval_X, Sum.elim_inl, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inr]

/-- `aOneResolutionToDual` on generators: `e₀ ↦ ξ₁`, `e₁ ↦ ξ̄₂`, `yᵢ ↦ vᵢ`. -/
theorem aOneResolutionToDual_generators (i : Fin 2) :
    aOneResolutionToDual (g 2 (Sum.inl 0)) =
        Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1) ⊗ₜ 1 ∧
      aOneResolutionToDual (g 2 (Sum.inl 1)) =
        Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xiBar 2) ⊗ₜ 1 ∧
      aOneResolutionToDual (g 2 (Sum.inr i)) = 1 ⊗ₜ X i := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [aOneResolutionToDual, Fin.isValue, koszulLift_mk,
      Nat.succ_eq_add_one, Nat.reduceAdd, aeval_X, Sum.elim_inl, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inr]

theorem D_X_inl (i : Fin 2) : D (X (Sum.inl i)) = X (Sum.inr i) := by simp only [mkDerivation_X,
    Sum.elim_inl]

theorem D_X_inr (i : Fin 2) : D (X (Sum.inr i)) = 0 := by simp only [mkDerivation_X, Sum.elim_inr,
    Pi.zero_apply]

/-- Membership in `koszulDegree n σ ⊓ ker δ` from a representative. -/
theorem mem_degree_ker (n σ : ℕ) (p : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2))
    (hp : IsWeightedHomogeneous wy p σ) (hD : D p = 0) :
    mkK n p ∈ koszulDegree n σ ⊓ LinearMap.ker (koszulDifferential n) :=
  Submodule.mem_inf.2 ⟨⟨p, (mem_weightedHomogeneousSubmodule _ _ _ _).2 hp, rfl⟩, by
    rw [LinearMap.mem_ker, koszulDifferential_mk, hD]; exact map_zero (Ideal.Quotient.mk _)⟩

theorem koszulDifferential_one (n : ℕ) : koszulDifferential n 1 = 0 := by
  rw [show (1 : KoszulAlgebra n) = mkK n 1 from (map_one _).symm, koszulDifferential_mk,
    Derivation.map_one_eq_zero, map_zero]

theorem koszulDifferential_g_inl (n : ℕ) (i : Fin 2) :
    koszulDifferential n (g n (Sum.inl i)) = g n (Sum.inr i) := by
  rw [koszulDifferential_mk, D_X_inl]

theorem koszulDifferential_g_inr (n : ℕ) (i : Fin 2) :
    koszulDifferential n (g n (Sum.inr i)) = 0 := by
  rw [koszulDifferential_mk, D_X_inr, map_zero]

/-- The degree restriction: `1 ∉ Ω^1_{E(1)_*}(𝔽₂)`. -/
theorem one_not_mem_eOneSyzygy_one : (1 : KoszulAlgebra 1) ∉ eOneSyzygy 1 := by
  intro h
  obtain ⟨⟨p, hp, hpeq⟩, -⟩ := Submodule.mem_inf.1 h
  replace hp := (mem_weightedHomogeneousSubmodule _ _ _ _).1 hp
  have hle : koszulIdeal 1 ≤ RingHom.ker (constantCoeff :
      MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2) →+* ZMod 2) := by
    rw [koszulIdeal, Ideal.span_le]
    rintro _ (rfl | rfl) <;> simp only [Fin.isValue, mul_one, SetLike.mem_coe, RingHom.mem_ker,
        map_pow, constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have h1 : Ideal.Quotient.mk (koszulIdeal 1) p = 1 := hpeq
  have h2 : p - 1 ∈ koszulIdeal 1 := Ideal.Quotient.eq.1 (h1.trans (map_one _).symm)
  have hc0 : constantCoeff p = 0 :=
    (congrFun constantCoeff_eq p).trans (hp.coeff_eq_zero 0 (by simp only [map_zero, ne_eq,
        zero_ne_one, not_false_eq_true]))
  have h3 := hle h2
  rw [RingHom.mem_ker, map_sub, map_one, hc0] at h3
  exact absurd h3 (by decide)

/-- `1 ∈ Ω^0_{E(1)_*}(𝔽₂)` and `v₀^σ ∈ Ω^σ_{E(1)_*}(𝔽₂)`. -/
theorem eOneSyzygy_mem (σ : ℕ) :
    (1 : KoszulAlgebra 1) ∈ eOneSyzygy 0 ∧ g 1 (Sum.inr 0) ^ σ ∈ eOneSyzygy σ := by
  refine ⟨mem_degree_ker 1 0 1 (isWeightedHomogeneous_one _ _) (Derivation.map_one_eq_zero _),
    ?_⟩
  rw [← map_pow]
  refine mem_degree_ker 1 σ _ ?_ ?_
  · simpa only [Fin.isValue, Sum.elim_inr, smul_eq_mul,
      mul_one] using (isWeightedHomogeneous_X (ZMod 2) wy (Sum.inr 0)).pow σ
  · rw [Derivation.leibniz_pow, D_X_inr, smul_zero, smul_zero]

theorem D_e0_sq : D (X (Sum.inl 0) ^ 2) = 0 := by
  rw [Derivation.leibniz_pow, two_nsmul, CharTwo.add_self_eq_zero]

theorem koszulDifferential_g_sq (n : ℕ) : koszulDifferential n (g n (Sum.inl 0) ^ 2) = 0 := by
  rw [← map_pow, koszulDifferential_mk, D_e0_sq, map_zero]

/-- `e₀ ∉ ker δ` and `e₁ ∉ ker δ` in `K(n)`, `n ≠ 0`. -/
theorem e_not_mem_ker (n : ℕ) (hn : n ≠ 0) (i : Fin 2) :
    g n (Sum.inl i) ∉ LinearMap.ker (koszulDifferential n) := by
  rw [LinearMap.mem_ker, koszulDifferential_mk, D_X_inl]
  intro h
  have := congrArg (evalY n hn) h
  simp only [evalY, Ideal.Quotient.liftₐ_apply, coe_aeval_eq_eval, Ideal.Quotient.lift_mk, eval_X,
      Sum.elim_inr, Pi.one_apply, map_zero, one_ne_zero] at this

/-- `1, ξ₁² ∈ Ω^0_{A(1)_*}(E(ξ₁²))`, and `ξ₁, ξ̄₂ ∉ Ω^0_{A(1)_*}(E(ξ₁²))`. -/
theorem aOneSyzygy_zero_mem :
    (1 : KoszulAlgebra 2) ∈ aOneSyzygy 0 ∧ mkK 2 (X (Sum.inl 0) ^ 2) ∈ aOneSyzygy 0 ∧
      ∀ i : Fin 2, g 2 (Sum.inl i) ∉ aOneSyzygy 0 := by
  refine ⟨mem_degree_ker 2 0 1 (isWeightedHomogeneous_one _ _) (Derivation.map_one_eq_zero _),
    mem_degree_ker 2 0 _ ?_ D_e0_sq,
    fun i h => e_not_mem_ker 2 two_ne_zero i (Submodule.mem_inf.1 h).2⟩
  simpa only [Fin.isValue, Sum.elim_inl,
      nsmul_zero] using (isWeightedHomogeneous_X (ZMod 2) wy (Sum.inl 0)).pow 2

/-- `e₀ ↦ a`, `e₁ ↦ b`, `y₀ ↦ c`, `y₁ ↦ d` on `K(1)`, for `a² = 0 = b²`. -/
def evalK (a b c d : DualNumber (ZMod 2)) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) :
    KoszulAlgebra 1 →ₐ[ZMod 2] DualNumber (ZMod 2) :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim ![a, b] ![c, d])) fun x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> simp only [Fin.isValue, mul_one, map_pow, aeval_X, Sum.elim_inl,
          Matrix.cons_val_zero, ha, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb]
    | zero => simp only [map_zero]
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]

theorem evalK_g (a b c d : DualNumber (ZMod 2)) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0)
    (v : Fin 2 ⊕ Fin 2) : evalK a b c d ha hb (g 1 v) = Sum.elim ![a, b] ![c, d] v := by
  show aeval (Sum.elim ![a, b] ![c, d]) (X v) = _
  rw [aeval_X]

theorem g_sq_eq_zero (i : Fin 2) : g 1 (Sum.inl i) ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  fin_cases i
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

theorem g_pow_mem (i : Fin 2) (a : ℕ) :
    g 1 (Sum.inl i) ^ a = 1 ∨ g 1 (Sum.inl i) ^ a = g 1 (Sum.inl i) ∨
      g 1 (Sum.inl i) ^ a = 0 := by
  rcases Nat.lt_or_ge a 2 with h | h
  · interval_cases a
    · exact Or.inl (pow_zero _)
    · exact Or.inr (Or.inl (pow_one _))
  · right; right
    rw [show a = 2 + (a - 2) by omega, pow_add, g_sq_eq_zero, zero_mul]

/-- The weight-`0` part of `K(1)` is spanned by `1, e₀, e₁, e₀e₁`. -/
theorem koszulDegree_one_zero_le :
    koszulDegree 1 0 ≤ Submodule.span (ZMod 2)
      {1, g 1 (Sum.inl 0), g 1 (Sum.inl 1), g 1 (Sum.inl 0) * g 1 (Sum.inl 1)} := by
  rintro _ ⟨p, hp, rfl⟩
  refine map_mem_of_monomials _ _ (fun d hd => ?_) ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hp)
  have h0 : d (Sum.inr 0) = 0 ∧ d (Sum.inr 1) = 0 := by
    have : d (Sum.inr 0) + d (Sum.inr 1) = 0 := by
      rw [← hd]; simp only [Fin.isValue, Finsupp.weight_apply, smul_eq_mul, zero_mul, implies_true,
          Finsupp.sum_fintype, Fintype.sum_sum_type, Sum.elim_inl, mul_zero, Finset.sum_const_zero,
          Sum.elim_inr, mul_one, Fin.sum_univ_two, zero_add]
    omega
  change mkK 1 (monomial d 1) ∈ _
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two, h0.1, h0.2, pow_zero, pow_zero,
    mul_one, mul_one]
  show Ideal.Quotient.mk (koszulIdeal 1) (X (Sum.inl 0) ^ _ * X (Sum.inl 1) ^ _) ∈ _
  rw [map_mul, map_pow, map_pow]
  rcases g_pow_mem 0 (d (Sum.inl 0)) with h | h | h <;>
    rcases g_pow_mem 1 (d (Sum.inl 1)) with h' | h' | h' <;>
    · simp only [g] at h h'
      rw [h, h']
      first
        | (simp only [zero_mul, mul_zero]; exact zero_mem _)
        | exact Submodule.subset_span (by simp only [Fin.isValue, mul_one, Set.mem_insert_iff,
            Set.mem_singleton_iff, true_or, one_mul, or_true])

/-- `δ` of the four-term combination spanning `K(1)^0`. -/
theorem koszulDifferential_four_term (c1 c2 c3 c4 : ZMod 2) :
    koszulDifferential 1 (c1 • 1 + (c2 • g 1 (Sum.inl 0) + (c3 • g 1 (Sum.inl 1) +
      c4 • (g 1 (Sum.inl 0) * g 1 (Sum.inl 1))))) =
      c2 • g 1 (Sum.inr 0) + c3 • g 1 (Sum.inr 1) +
        c4 • (g 1 (Sum.inl 0) * g 1 (Sum.inr 1) + g 1 (Sum.inl 1) * g 1 (Sum.inr 0)) := by
  simp only [map_add, map_smul, koszulDifferential_one, koszulDifferential_g_inl,
    koszulDifferential_mul, smul_zero, zero_add, add_assoc]

/-- The image of `δ` of the four-term combination under `evalK a b c d`. -/
theorem evalK_four_term (a b c d : DualNumber (ZMod 2)) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0)
    (c2 c3 c4 : ZMod 2) :
    evalK a b c d ha hb (c2 • g 1 (Sum.inr 0) + c3 • g 1 (Sum.inr 1) +
        c4 • (g 1 (Sum.inl 0) * g 1 (Sum.inr 1) + g 1 (Sum.inl 1) * g 1 (Sum.inr 0))) =
      c2 • c + c3 • d + c4 • (a * d + b * c) := by
  simp only [map_add, map_smul, map_mul, evalK_g, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The evaluation `e₁ ↦ ε`, `y₀ ↦ 1` of the four-term image reads `c₂` and `c₄`. -/
theorem evalK_four_term_eps (c2 c3 c4 : ZMod 2) :
    evalK 0 DualNumber.eps 1 0 (zero_pow two_ne_zero) eps_sq (c2 • g 1 (Sum.inr 0) +
        c3 • g 1 (Sum.inr 1) +
          c4 • (g 1 (Sum.inl 0) * g 1 (Sum.inr 1) + g 1 (Sum.inl 1) * g 1 (Sum.inr 0))) =
      c2 • 1 + c4 • DualNumber.eps := by
  rw [evalK_four_term, zero_mul, mul_one, zero_add, smul_zero, add_zero]

/-- The evaluation `e ↦ 0`, `y₁ ↦ 1` of the four-term image reads `c₃`. -/
theorem evalK_four_term_y1 (c2 c3 c4 : ZMod 2) :
    evalK 0 0 0 1 (zero_pow two_ne_zero) (zero_pow two_ne_zero) (c2 • g 1 (Sum.inr 0) +
        c3 • g 1 (Sum.inr 1) +
          c4 • (g 1 (Sum.inl 0) * g 1 (Sum.inr 1) + g 1 (Sum.inl 1) * g 1 (Sum.inr 0))) =
      c3 • 1 := by
  simp only [evalK_four_term, zero_mul, mul_zero, add_zero, smul_zero, zero_add]

/-- `Ω^0_{E(1)_*}(𝔽₂) = 𝔽₂{1}`. -/
theorem eOneSyzygy_zero : eOneSyzygy 0 = Submodule.span (ZMod 2) {1} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hx0, hxk⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c1, z1, hz1, rfl⟩ := Submodule.mem_span_insert.1 (koszulDegree_one_zero_le hx0)
    obtain ⟨c2, z2, hz2, rfl⟩ := Submodule.mem_span_insert.1 hz1
    obtain ⟨c3, z3, hz3, rfl⟩ := Submodule.mem_span_insert.1 hz2
    obtain ⟨c4, rfl⟩ := Submodule.mem_span_singleton.1 hz3
    rw [LinearMap.mem_ker, koszulDifferential_four_term] at hxk
    have e1 := congrArg (evalK 0 DualNumber.eps 1 0 (zero_pow two_ne_zero) eps_sq) hxk
    have e2 := congrArg (evalK 0 0 0 1 (zero_pow two_ne_zero) (zero_pow two_ne_zero)) hxk
    rw [evalK_four_term_eps, map_zero] at e1
    rw [evalK_four_term_y1, map_zero] at e2
    have h2 : c2 = 0 := by
      simpa only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_one,
        DualNumber.fst_eps, smul_eq_mul, mul_one, mul_zero, add_zero, TrivSqZeroExt.fst_zero]
        using congrArg TrivSqZeroExt.fst e1
    have h4 : c4 = 0 := by
      simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one,
        DualNumber.snd_eps, smul_eq_mul, mul_one, mul_zero, zero_add, TrivSqZeroExt.snd_zero]
        using congrArg TrivSqZeroExt.snd e1
    have h3 : c3 = 0 := by
      simpa only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_one, smul_eq_mul, mul_one,
        TrivSqZeroExt.fst_zero] using congrArg TrivSqZeroExt.fst e2
    subst h2 h3 h4
    rw [zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]
    exact Submodule.mem_span_singleton.2 ⟨c1, rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact (eOneSyzygy_mem 0).1

/-- Exactness of the Davis–Mahowald resolution at `σ = 0`: `ker δ ⊓ K^0 = η(𝔽₂)`. -/
theorem koszul_exact_zero :
    LinearMap.ker (koszulDifferential 1) ⊓ koszulDegree 1 0 =
      LinearMap.range (Algebra.linearMap (ZMod 2) (KoszulAlgebra 1)) := by
  rw [inf_comm]
  change eOneSyzygy 0 = _
  rw [eOneSyzygy_zero]
  ext x
  simp only [Submodule.mem_span_singleton, LinearMap.mem_range, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one]

/-- The weight-`1` part of `K(1)` is spanned by `yᵢ, e₀yᵢ, e₁yᵢ, e₀e₁yᵢ`. -/
theorem koszulDegree_one_one_le :
    koszulDegree 1 1 ≤ Submodule.span (ZMod 2)
      {g 1 (Sum.inr 0), g 1 (Sum.inr 1), g 1 (Sum.inl 0) * g 1 (Sum.inr 0),
        g 1 (Sum.inl 0) * g 1 (Sum.inr 1), g 1 (Sum.inl 1) * g 1 (Sum.inr 0),
        g 1 (Sum.inl 1) * g 1 (Sum.inr 1), g 1 (Sum.inl 0) * g 1 (Sum.inl 1) * g 1 (Sum.inr 0),
        g 1 (Sum.inl 0) * g 1 (Sum.inl 1) * g 1 (Sum.inr 1)} := by
  rintro _ ⟨p, hp, rfl⟩
  refine map_mem_of_monomials _ _ (fun d hd => ?_) ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hp)
  have hw : Finsupp.weight wy d = d (Sum.inr 0) + d (Sum.inr 1) := by
    simp only [Finsupp.weight_apply, smul_eq_mul, zero_mul, implies_true, Finsupp.sum_fintype,
      Fintype.sum_sum_type, Sum.elim_inl, mul_zero, Finset.sum_const_zero, Sum.elim_inr, mul_one,
      Fin.sum_univ_two, Fin.isValue, zero_add]
  have hy : d (Sum.inr 0) + d (Sum.inr 1) = 1 := hw.symm.trans hd
  change mkK 1 (monomial d 1) ∈ _
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
  show Ideal.Quotient.mk (koszulIdeal 1) (X (Sum.inl 0) ^ _ * X (Sum.inl 1) ^ _ *
    (X (Sum.inr 0) ^ _ * X (Sum.inr 1) ^ _)) ∈ _
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  have hy' : (d (Sum.inr 0) = 1 ∧ d (Sum.inr 1) = 0) ∨ (d (Sum.inr 0) = 0 ∧ d (Sum.inr 1) = 1) :=
    by omega
  rcases hy' with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩ <;> rw [hy0, hy1] <;>
  rcases g_pow_mem 0 (d (Sum.inl 0)) with h | h | h <;>
    rcases g_pow_mem 1 (d (Sum.inl 1)) with h' | h' | h' <;>
    · simp only [g] at h h'
      rw [h, h']
      first
        | (simp only [zero_mul, mul_zero]; exact zero_mem _)
        | (simp only [one_mul, mul_one, pow_one, pow_zero]
           exact Submodule.subset_span (by simp only [Fin.isValue, Set.mem_insert_iff,
             Set.mem_singleton_iff, true_or, or_true]))

/-- `δ` of the eight-term combination spanning `K(1)^1`. -/
theorem koszulDifferential_one_eight_term (c0 c1 c2 c3 c4 c5 c6 c7 : ZMod 2) :
    koszulDifferential 1 (c0 • g 1 (Sum.inr 0) + (c1 • g 1 (Sum.inr 1) +
      (c2 • (g 1 (Sum.inl 0) * g 1 (Sum.inr 0)) + (c3 • (g 1 (Sum.inl 0) * g 1 (Sum.inr 1)) +
        (c4 • (g 1 (Sum.inl 1) * g 1 (Sum.inr 0)) + (c5 • (g 1 (Sum.inl 1) * g 1 (Sum.inr 1)) +
          (c6 • (g 1 (Sum.inl 0) * g 1 (Sum.inl 1) * g 1 (Sum.inr 0)) +
            c7 • (g 1 (Sum.inl 0) * g 1 (Sum.inl 1) * g 1 (Sum.inr 1))))))))) =
      c2 • (g 1 (Sum.inr 0) * g 1 (Sum.inr 0)) + c3 • (g 1 (Sum.inr 1) * g 1 (Sum.inr 0)) +
        c4 • (g 1 (Sum.inr 0) * g 1 (Sum.inr 1)) + c5 • (g 1 (Sum.inr 1) * g 1 (Sum.inr 1)) +
        c6 • (g 1 (Sum.inr 0) * (g 1 (Sum.inl 0) * g 1 (Sum.inr 1) +
          g 1 (Sum.inl 1) * g 1 (Sum.inr 0))) +
        c7 • (g 1 (Sum.inr 1) * (g 1 (Sum.inl 0) * g 1 (Sum.inr 1) +
          g 1 (Sum.inl 1) * g 1 (Sum.inr 0))) := by
  simp only [map_add, map_smul, koszulDifferential_g_inl, koszulDifferential_g_inr,
    koszulDifferential_mul, mul_zero, zero_add, smul_zero, add_assoc]

/-- The image of `δ` of the `K(1)^1` combination under `evalK a b c d`. -/
theorem evalK_one_eight_term (a b c d : DualNumber (ZMod 2)) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0)
    (c2 c3 c4 c5 c6 c7 : ZMod 2) :
    evalK a b c d ha hb (c2 • (g 1 (Sum.inr 0) * g 1 (Sum.inr 0)) +
        c3 • (g 1 (Sum.inr 1) * g 1 (Sum.inr 0)) + c4 • (g 1 (Sum.inr 0) * g 1 (Sum.inr 1)) +
        c5 • (g 1 (Sum.inr 1) * g 1 (Sum.inr 1)) +
        c6 • (g 1 (Sum.inr 0) * (g 1 (Sum.inl 0) * g 1 (Sum.inr 1) +
          g 1 (Sum.inl 1) * g 1 (Sum.inr 0))) +
        c7 • (g 1 (Sum.inr 1) * (g 1 (Sum.inl 0) * g 1 (Sum.inr 1) +
          g 1 (Sum.inl 1) * g 1 (Sum.inr 0)))) =
      c2 • (c * c) + c3 • (d * c) + c4 • (c * d) + c5 • (d * d) + c6 • (c * (a * d + b * c)) +
        c7 • (d * (a * d + b * c)) := by
  simp only [map_add, map_smul, map_mul, evalK_g, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- `g 1 (Sum.inl i) ∈ K(1)^0`. -/
theorem g_inl_mem_koszulDegree (i : Fin 2) : g 1 (Sum.inl i) ∈ koszulDegree 1 0 :=
  ⟨X (Sum.inl i), (mem_weightedHomogeneousSubmodule _ _ _ _).2
    (isWeightedHomogeneous_X (ZMod 2) wy (Sum.inl i)), rfl⟩

/-- Exactness of the Davis–Mahowald resolution at `σ = 1`: `ker δ ⊓ K^1 = δ(K^0)`. -/
theorem koszul_exact_one :
    LinearMap.ker (koszulDifferential 1) ⊓ koszulDegree 1 1 =
      (koszulDegree 1 0).map (koszulDifferential 1) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hxk, hx1⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c0, z1, hz1, rfl⟩ := Submodule.mem_span_insert.1 (koszulDegree_one_one_le hx1)
    obtain ⟨c1, z2, hz2, rfl⟩ := Submodule.mem_span_insert.1 hz1
    obtain ⟨c2, z3, hz3, rfl⟩ := Submodule.mem_span_insert.1 hz2
    obtain ⟨c3, z4, hz4, rfl⟩ := Submodule.mem_span_insert.1 hz3
    obtain ⟨c4, z5, hz5, rfl⟩ := Submodule.mem_span_insert.1 hz4
    obtain ⟨c5, z6, hz6, rfl⟩ := Submodule.mem_span_insert.1 hz5
    obtain ⟨c6, z7, hz7, rfl⟩ := Submodule.mem_span_insert.1 hz6
    obtain ⟨c7, rfl⟩ := Submodule.mem_span_singleton.1 hz7
    rw [LinearMap.mem_ker, koszulDifferential_one_eight_term] at hxk
    have ev := fun (a b c d : DualNumber (ZMod 2)) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) => by
      have := congrArg (evalK a b c d ha hb) hxk
      rw [evalK_one_eight_term, map_zero] at this
      exact this
    have z2 : (0 : DualNumber (ZMod 2)) ^ 2 = 0 := zero_pow two_ne_zero
    have e1 := congrArg TrivSqZeroExt.fst (ev 0 0 1 0 z2 z2)
    have e2 := congrArg TrivSqZeroExt.fst (ev 0 0 0 1 z2 z2)
    have e3 := congrArg TrivSqZeroExt.fst (ev 0 0 1 1 z2 z2)
    have e4 := congrArg TrivSqZeroExt.snd (ev DualNumber.eps 0 0 1 eps_sq z2)
    have e5 := congrArg TrivSqZeroExt.snd (ev 0 DualNumber.eps 1 0 z2 eps_sq)
    simp only [mul_one, mul_zero, smul_zero, add_zero, TrivSqZeroExt.fst_smul,
      TrivSqZeroExt.fst_one, smul_eq_mul, TrivSqZeroExt.fst_zero, zero_add, TrivSqZeroExt.fst_add,
      zero_mul, one_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one,
      DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at e1 e2 e3 e4 e5
    subst e1 e2 e4 e5
    have key : ∀ a b : ZMod 2, 0 + a + b + 0 = 0 → b = a := by decide
    have h43 : c4 = c3 := key c3 c4 e3
    subst h43
    have hm : g 1 (Sum.inl 0) * g 1 (Sum.inl 1) ∈ koszulDegree 1 0 :=
      ⟨X (Sum.inl 0) * X (Sum.inl 1), (mem_weightedHomogeneousSubmodule _ _ _ _).2
        ((isWeightedHomogeneous_X (ZMod 2) wy (Sum.inl 0)).mul
          (isWeightedHomogeneous_X (ZMod 2) wy (Sum.inl 1))),
        map_mul (Ideal.Quotient.mk (koszulIdeal 1)) _ _⟩
    refine ⟨c0 • g 1 (Sum.inl 0) + (c1 • g 1 (Sum.inl 1) + c4 • (g 1 (Sum.inl 0) *
      g 1 (Sum.inl 1))), add_mem (Submodule.smul_mem _ _ (g_inl_mem_koszulDegree 0))
        (add_mem (Submodule.smul_mem _ _ (g_inl_mem_koszulDegree 1))
          (Submodule.smul_mem _ _ hm)), ?_⟩
    simp only [map_add, map_smul, koszulDifferential_g_inl, koszulDifferential_mul, zero_smul,
      add_zero, zero_add, smul_add]
  · rintro _ ⟨y, hy, rfl⟩
    refine Submodule.mem_inf.2 ⟨?_, koszulDifferential_degree 1 0 ⟨y, hy, rfl⟩⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, koszulDifferential_comp_self,
      LinearMap.zero_apply]

/-- Minimality of the `E(1)_*`-resolution: `δ` vanishes on the primitives `1 ⊗ 𝔽₂[v₀, v₁]`. -/
theorem koszulDifferential_primitive (n : ℕ) (q : MvPolynomial (Fin 2) (ZMod 2)) :
    koszulDifferential n (mkK n (rename Sum.inr q)) = 0 := by
  rw [koszulDifferential_mk]
  suffices h : D (rename Sum.inr q) = 0 by rw [h, map_zero]
  induction q using MvPolynomial.induction_on with
  | C a => rw [rename_C, derivation_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, rename_X, Derivation.leibniz, hp, D_X_inr, smul_zero, smul_zero, add_zero]

/-- The weight-`0` part of `K(2)` is spanned by `e₀^a e₁^b`, `a < 4`, `b < 2`. -/
theorem koszulDegree_two_zero_le :
    koszulDegree 2 0 ≤ Submodule.span (ZMod 2)
      {1, g 2 (Sum.inl 0), g 2 (Sum.inl 0) ^ 2, g 2 (Sum.inl 0) ^ 3, g 2 (Sum.inl 1),
        g 2 (Sum.inl 0) * g 2 (Sum.inl 1), g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inl 1),
        g 2 (Sum.inl 0) ^ 3 * g 2 (Sum.inl 1)} := by
  have h4 : Ideal.Quotient.mk (koszulIdeal 2) (X (Sum.inl 0) ^ 4) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert _ _))
  have h2 : Ideal.Quotient.mk (koszulIdeal 2) (X (Sum.inl 1) ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have he0 : ∀ a ≥ 4, g 2 (Sum.inl 0) ^ a = 0 := fun a ha => by
    rw [show a = 4 + (a - 4) by omega, pow_add, ← map_pow, h4, zero_mul]
  have he1 : ∀ b ≥ 2, g 2 (Sum.inl 1) ^ b = 0 := fun b hb => by
    rw [show b = 2 + (b - 2) by omega, pow_add, ← map_pow, h2, zero_mul]
  rintro _ ⟨p, hp, rfl⟩
  refine map_mem_of_monomials _ _ (fun d hd => ?_) ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hp)
  have h0 : d (Sum.inr 0) = 0 ∧ d (Sum.inr 1) = 0 := by
    have : d (Sum.inr 0) + d (Sum.inr 1) = 0 := by
      rw [← hd]; simp only [Fin.isValue, Finsupp.weight_apply, smul_eq_mul, zero_mul, implies_true,
          Finsupp.sum_fintype, Fintype.sum_sum_type, Sum.elim_inl, mul_zero, Finset.sum_const_zero,
          Sum.elim_inr, mul_one, Fin.sum_univ_two, zero_add]
    omega
  change mkK 2 (monomial d 1) ∈ _
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two, h0.1, h0.2, pow_zero, pow_zero,
    mul_one, mul_one]
  show Ideal.Quotient.mk (koszulIdeal 2) (X (Sum.inl 0) ^ _ * X (Sum.inl 1) ^ _) ∈ _
  rw [map_mul, map_pow, map_pow]
  change g 2 (Sum.inl 0) ^ d (Sum.inl 0) * g 2 (Sum.inl 1) ^ d (Sum.inl 1) ∈ _
  rcases Nat.lt_or_ge (d (Sum.inl 1)) 2 with hb | hb
  · rcases Nat.lt_or_ge (d (Sum.inl 0)) 4 with ha | ha
    · interval_cases d (Sum.inl 1) <;> interval_cases d (Sum.inl 0) <;>
        exact Submodule.subset_span (by simp only [Fin.isValue, pow_zero, mul_one,
            Set.mem_insert_iff, Set.mem_singleton_iff, true_or, pow_one, or_true, one_mul])
    · rw [he0 _ ha, zero_mul]; exact zero_mem _
  · rw [he1 _ hb, mul_zero]; exact zero_mem _

/-- `𝔽₂[t]/(t⁴)`. -/
abbrev T4 : Type := Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 4}

/-- The coefficient of `tᵈ`, `d < 4`, on `𝔽₂[t]/(t⁴)`. -/
def coeffT (d : ℕ) (hd : d < 4) : T4 →ₗ[ZMod 2] ZMod 2 :=
  ((Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 4}).restrictScalars (ZMod 2)).liftQ
    (Polynomial.lcoeff (ZMod 2) d) (fun p hp => by
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hp
      exact LinearMap.mem_ker.mpr ((Polynomial.X_pow_dvd_iff.mp hp) d hd)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv (ZMod 2) _).symm.toLinearMap

theorem coeffT_mk (d : ℕ) (hd : d < 4) (p : Polynomial (ZMod 2)) :
    coeffT d hd (Ideal.Quotient.mk _ p) = p.coeff d := rfl

/-- The class of `t` in `𝔽₂[t]/(t⁴)`. -/
abbrev tT : T4 := Ideal.Quotient.mk _ Polynomial.X

theorem tT_pow_four : tT ^ 4 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

theorem coeffT_tT_pow (d : ℕ) (hd : d < 4) (k : ℕ) :
    coeffT d hd (tT ^ k) = if d = k then 1 else 0 := by
  rw [← map_pow, coeffT_mk, Polynomial.coeff_X_pow]

/-- `e₀ ↦ f e₀`, … on `K(n)`, for `f(e₀)^{2n} = 0 = f(e₁)²`. -/
def evalKoszul (n : ℕ) (f : Fin 2 ⊕ Fin 2 → B) (h0 : f (Sum.inl 0) ^ (2 * n) = 0)
    (h1 : f (Sum.inl 1) ^ 2 = 0) : KoszulAlgebra n →ₐ[ZMod 2] B :=
  Ideal.Quotient.liftₐ _ (aeval f) fun x hx => by
    refine (RingHom.mem_ker).mp ((Ideal.span_le.mpr ?_ :
      koszulIdeal n ≤ RingHom.ker (aeval f).toRingHom) hx)
    rintro _ (rfl | rfl) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_pow, aeval_X, h0, h1]

theorem evalKoszul_g (n : ℕ) (f : Fin 2 ⊕ Fin 2 → B) (h0 : f (Sum.inl 0) ^ (2 * n) = 0)
    (h1 : f (Sum.inl 1) ^ 2 = 0) (v : Fin 2 ⊕ Fin 2) : evalKoszul n f h0 h1 (g n v) = f v :=
  aeval_X _ v

/-- `δ` of the eight-term combination spanning `K(2)^0`. -/
theorem koszulDifferential_eight_term (c0 c1 c2 c3 c4 c5 c6 c7 : ZMod 2) :
    koszulDifferential 2 (c0 • 1 + (c1 • g 2 (Sum.inl 0) + (c2 • g 2 (Sum.inl 0) ^ 2 +
      (c3 • g 2 (Sum.inl 0) ^ 3 + (c4 • g 2 (Sum.inl 1) + (c5 • (g 2 (Sum.inl 0) *
        g 2 (Sum.inl 1)) + (c6 • (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inl 1)) +
          c7 • (g 2 (Sum.inl 0) ^ 3 * g 2 (Sum.inl 1))))))))) =
      c1 • g 2 (Sum.inr 0) + c3 • (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 0)) +
        c4 • g 2 (Sum.inr 1) + c5 • (g 2 (Sum.inl 0) * g 2 (Sum.inr 1) +
          g 2 (Sum.inl 1) * g 2 (Sum.inr 0)) + c6 • (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 1)) +
        c7 • (g 2 (Sum.inl 0) ^ 3 * g 2 (Sum.inr 1) +
          g 2 (Sum.inl 1) * (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 0))) := by
  have hd3 : koszulDifferential 2 (g 2 (Sum.inl 0) ^ 3) =
      g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 0) := by
    rw [pow_succ, koszulDifferential_mul, koszulDifferential_g_inl, koszulDifferential_g_sq,
      mul_zero, add_zero]
  simp only [map_add, map_smul, koszulDifferential_one, koszulDifferential_g_inl,
    koszulDifferential_g_sq, hd3, koszulDifferential_mul, smul_zero, zero_add, mul_zero, add_zero]
  ring

/-- `e₀ ↦ t`, `e₁ ↦ 0`, `y₀ ↦ c`, `y₁ ↦ d` on `K(2)`, into `𝔽₂[t]/(t⁴)`. -/
abbrev evalT (c d : T4) : KoszulAlgebra 2 →ₐ[ZMod 2] T4 :=
  evalKoszul 2 (Sum.elim ![tT, 0] ![c, d])
    (by rw [Sum.elim_inl, Matrix.cons_val_zero]; exact tT_pow_four)
    (by rw [Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact zero_pow two_ne_zero)

/-- `δ` of the eight-term combination under `y₀ ↦ 1`, `y₁ ↦ 0`. -/
theorem evalT_eight_term_y0 (c1 c3 c4 c5 c6 c7 : ZMod 2) :
    evalT 1 0 (c1 • g 2 (Sum.inr 0) + c3 • (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 0)) +
        c4 • g 2 (Sum.inr 1) + c5 • (g 2 (Sum.inl 0) * g 2 (Sum.inr 1) +
          g 2 (Sum.inl 1) * g 2 (Sum.inr 0)) + c6 • (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 1)) +
        c7 • (g 2 (Sum.inl 0) ^ 3 * g 2 (Sum.inr 1) +
          g 2 (Sum.inl 1) * (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 0)))) =
      c1 • tT ^ 0 + c3 • tT ^ 2 := by
  simp only [evalT, Fin.isValue, smul_add, map_add, map_smul, evalKoszul_g, Sum.elim_inr,
    Matrix.cons_val_zero, map_mul, map_pow, Sum.elim_inl, mul_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_zero, add_zero, mul_zero, zero_mul, pow_zero]

/-- `δ` of the eight-term combination under `y₀ ↦ 0`, `y₁ ↦ 1`. -/
theorem evalT_eight_term_y1 (c1 c3 c4 c5 c6 c7 : ZMod 2) :
    evalT 0 1 (c1 • g 2 (Sum.inr 0) + c3 • (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 0)) +
        c4 • g 2 (Sum.inr 1) + c5 • (g 2 (Sum.inl 0) * g 2 (Sum.inr 1) +
          g 2 (Sum.inl 1) * g 2 (Sum.inr 0)) + c6 • (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 1)) +
        c7 • (g 2 (Sum.inl 0) ^ 3 * g 2 (Sum.inr 1) +
          g 2 (Sum.inl 1) * (g 2 (Sum.inl 0) ^ 2 * g 2 (Sum.inr 0)))) =
      c4 • tT ^ 0 + c5 • tT ^ 1 + c6 • tT ^ 2 + c7 • tT ^ 3 := by
  simp only [evalT, Fin.isValue, smul_add, map_add, map_smul, evalKoszul_g, Sum.elim_inr,
    Matrix.cons_val_zero, smul_zero, map_mul, map_pow, Sum.elim_inl, mul_zero, add_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, mul_one, pow_zero, pow_one]

/-- Example for `ht-def-the-a-1-comodule-syzygy-omega-sigma-a-1-e-xi1-2`:
`Ω^0_{A(1)_*}(E(ξ₁²)) = E(ξ₁²) = 𝔽₂{1, ξ₁²}`. -/
theorem aOneSyzygy_zero :
    aOneSyzygy 0 = Submodule.span (ZMod 2) {1, mkK 2 (X (Sum.inl 0) ^ 2)} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hx0, hxk⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c0, z1, hz1, rfl⟩ := Submodule.mem_span_insert.1 (koszulDegree_two_zero_le hx0)
    obtain ⟨c1, z2, hz2, rfl⟩ := Submodule.mem_span_insert.1 hz1
    obtain ⟨c2, z3, hz3, rfl⟩ := Submodule.mem_span_insert.1 hz2
    obtain ⟨c3, z4, hz4, rfl⟩ := Submodule.mem_span_insert.1 hz3
    obtain ⟨c4, z5, hz5, rfl⟩ := Submodule.mem_span_insert.1 hz4
    obtain ⟨c5, z6, hz6, rfl⟩ := Submodule.mem_span_insert.1 hz5
    obtain ⟨c6, z7, hz7, rfl⟩ := Submodule.mem_span_insert.1 hz6
    obtain ⟨c7, rfl⟩ := Submodule.mem_span_singleton.1 hz7
    rw [LinearMap.mem_ker, koszulDifferential_eight_term] at hxk
    have e0 := congrArg (evalT 1 0) hxk
    have e1 := congrArg (evalT 0 1) hxk
    rw [evalT_eight_term_y0, map_zero] at e0
    rw [evalT_eight_term_y1, map_zero] at e1
    have k := fun (d : ℕ) (hd : d < 4) => congrArg (coeffT d hd) e0
    have l := fun (d : ℕ) (hd : d < 4) => congrArg (coeffT d hd) e1
    simp only [map_add, map_smul, coeffT_tT_pow, map_zero, smul_eq_mul] at k l
    have h1 : c1 = 0 := by
      simpa only [↓reduceIte, mul_one, OfNat.zero_ne_ofNat, mul_zero, add_zero]
        using k 0 (by norm_num)
    have h3 : c3 = 0 := by
      simpa only [OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, mul_one, zero_add]
        using k 2 (by norm_num)
    have h4 : c4 = 0 := by
      simpa only [↓reduceIte, mul_one, zero_ne_one, mul_zero, add_zero, OfNat.zero_ne_ofNat]
        using l 0 (by norm_num)
    have h5 : c5 = 0 := by
      simpa only [one_ne_zero, ↓reduceIte, mul_zero, mul_one, zero_add, OfNat.one_ne_ofNat,
        add_zero]
        using l 1 (by norm_num)
    have h6 : c6 = 0 := by
      simpa only [OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, OfNat.ofNat_ne_one, add_zero, mul_one,
        zero_add, Nat.reduceEqDiff]
        using l 2 (by norm_num)
    have h7 : c7 = 0 := by
      simpa only [OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, OfNat.ofNat_ne_one, add_zero,
        Nat.succ_ne_self, mul_one, zero_add]
        using l 3 (by norm_num)
    subst h1 h3 h4 h5 h6 h7
    simp only [zero_smul, add_zero, zero_add]
    rw [show mkK 2 (X (Sum.inl 0) ^ 2) = g 2 (Sum.inl 0) ^ 2 from map_pow _ _ _]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact aOneSyzygy_zero_mem.1
    · exact aOneSyzygy_zero_mem.2.1

/-- `ξ₁ ↦ a`, `ξ₂ ↦ b`, `ξ_{m ≥ 3} ↦ 0` on `A_*`. -/
def evalXiTwo (a b : B) : DualTwo →ₐ[ZMod 2] B :=
  aeval fun m => if m = 0 then a else if m = 1 then b else 0

theorem evalXiTwo_xi (a b : B) (m : ℕ) :
    evalXiTwo a b (DualTwo.xi (m + 1)) = if m = 0 then a else if m = 1 then b else 0 := by
  simp only [evalXiTwo, DualTwo.xi, milnorXi, aeval_X, id]

theorem evalXiTwo_xi_one (a b : B) : evalXiTwo a b (DualTwo.xi 1) = a := by
  simp only [evalXiTwo, DualTwo.xi, milnorXi, id_eq, aeval_X, ↓reduceIte]

theorem evalXiTwo_xi_two (a b : B) : evalXiTwo a b (DualTwo.xi 2) = b := by
  simp only [evalXiTwo, DualTwo.xi, milnorXi, id_eq, aeval_X, one_ne_zero, ↓reduceIte]

theorem evalXiTwo_xiBar_of_three_le (a b : B) (ha : a ^ 4 = 0) (hb : b ^ 2 = 0) (k : ℕ)
    (hk : 3 ≤ k) : evalXiTwo a b (DualTwo.xiBar k) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [DualTwo.xiBar.eq_2, map_neg, map_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul, map_pow]
  by_cases hj : 3 ≤ (j : ℕ)
  · rw [ih j (by omega) hj, mul_zero]
  · obtain ⟨m, hm⟩ : ∃ m, k + 1 - (j : ℕ) = m + 1 := ⟨k - j, by omega⟩
    rw [hm, evalXiTwo_xi]
    rcases m with _ | _ | m
    · rw [if_pos rfl, pow_eq_zero_of_le (show 4 ≤ 2 ^ (j : ℕ) from
        (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ 2 ≤ 2 ^ (j : ℕ))) ha, zero_mul]
    · rw [if_neg (show 0 + 1 ≠ 0 by omega), if_pos (show 0 + 1 = 1 from rfl),
        pow_eq_zero_of_le (show 2 ≤ 2 ^ (j : ℕ) from
        (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ 1 ≤ 2 ^ (j : ℕ))) hb, zero_mul]
    · rw [if_neg (by omega), if_neg (by omega), zero_pow (by positivity), zero_mul]

theorem two_eq_zero_of_algebra : (2 : B) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) B) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

theorem evalXiTwo_xiBar_two (a b : B) :
    evalXiTwo a b (DualTwo.xiBar 2) = -b + a ^ 3 := by
  rw [DualTwo.xiBar.eq_2]
  simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    tsub_zero, pow_zero, pow_one, DualTwo.xiBar, mul_one, Nat.mod_succ, Nat.add_one_sub_one,
    Finset.univ_unique, Fin.default_eq_zero, zero_add, Fin.val_eq_zero, Finset.sum_const,
    Finset.card_singleton, one_smul, mul_neg, neg_add_rev, neg_neg, map_neg, map_add, map_mul,
    map_pow]
  rw [evalXiTwo_xi_one, evalXiTwo_xi_two]
  ring

/-- The evaluation `evalXiTwo a b` on `A(1)_*`, for `a⁴ = 0 = b²`. -/
def liftDualTwo (a b : B) (ha : a ^ 4 = 0) (hb : b ^ 2 = 0) : DualTwo.FiniteDual 1 →ₐ[ZMod 2] B :=
  Ideal.Quotient.liftₐ _ (evalXiTwo a b) fun x hx => by
    refine (RingHom.mem_ker).mp ((Ideal.span_le.mpr ?_ :
      DualTwo.finiteDualIdeal 1 ≤ RingHom.ker (evalXiTwo a b).toRingHom) hx)
    rintro _ ⟨⟨_ | _ | _ | k, hi⟩, rfl⟩
    · exact absurd hi (lt_irrefl 0)
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        PNat.mk_coe, zero_add, xiBar_one, map_neg, evalXiTwo_xi_one, neg_pow,
        show 1 + 2 - 1 = 2 from rfl]
      simp only [Nat.reducePow, ha, mul_zero]
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        PNat.mk_coe, evalXiTwo_xiBar_two, show 1 + 2 - (0 + 1 + 1) = 1 from rfl, pow_one]
      linear_combination hb + (a ^ 2 * ha) - (a ^ 3 * b) * two_eq_zero_of_algebra (B := B)
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        PNat.mk_coe, evalXiTwo_xiBar_of_three_le a b ha hb _ (by omega), zero_pow (by positivity)]

theorem liftDualTwo_mk (a b : B) (ha : a ^ 4 = 0) (hb : b ^ 2 = 0) (x : DualTwo) :
    liftDualTwo a b ha hb (Ideal.Quotient.mk _ x) = evalXiTwo a b x := rfl

/-- `t ∈ 𝔽₂[t]/(t⁴)[ε]`. -/
abbrev tD : DualNumber T4 := algebraMap T4 _ tT

theorem tD_pow_four : tD ^ 4 = 0 := by rw [← map_pow, tT_pow_four, map_zero]

theorem eps_sq' : (DualNumber.eps : DualNumber T4) ^ 2 = 0 := by
  rw [pow_two, DualNumber.eps_mul_eps]

theorem coeffT_tT_sq_mul_neg_one : coeffT 2 (by norm_num) (tT ^ 2 * -1) ≠ 0 := by
  rw [show tT ^ 2 * -1 = -(tT ^ 2) by ring, map_neg, coeffT_tT_pow, if_pos rfl, neg_ne_zero]
  exact one_ne_zero

/-- `ξ₁ ↦ t`, `ξ₂ ↦ ε` on `A(1)_*`, into `𝔽₂[t]/(t⁴)[ε]`. -/
abbrev ψ2 : DualTwo.FiniteDual 1 →ₐ[ZMod 2] DualNumber T4 :=
  liftDualTwo tD DualNumber.eps tD_pow_four eps_sq'

/-- `ξ₁² ξ̄₂ ≠ 0` in `A(1)_*` (its image under `ξ₁ ↦ t`, `ξ₂ ↦ ε` is `t²ε`). -/
theorem mk_xi_one_sq_mul_xiBar_two_ne_zero :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 1 ^ 2 * DualTwo.xiBar 2) ≠ 0 :=
  fun h => by
    have := congrArg (fun x => coeffT 2 (by norm_num) (TrivSqZeroExt.snd (ψ2 x))) h
    simp only [map_mul, map_pow, liftDualTwo_mk, tD, TrivSqZeroExt.algebraMap_eq_inl,
      evalXiTwo_xi_one, TrivSqZeroExt.inl_pow, evalXiTwo_xiBar_two, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_neg, DualNumber.snd_eps,
      TrivSqZeroExt.snd_inl, add_zero, smul_eq_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_neg,
      DualNumber.fst_eps, neg_zero, zero_add, MulOpposite.op_pow, smul_zero, map_zero,
      TrivSqZeroExt.snd_zero] at this
    exact coeffT_tT_sq_mul_neg_one this

/-- `E(1)_* = A_*/(ξ₁², ξ₂², ξ₃, …)`. -/
abbrev EOne : Type := DualTwo.ProfileQuotient (fun i => if (i : ℕ) ≤ 2 then 1 else 0)

/-- `ξ₁ ↦ t²`, `ξ₂ ↦ ε` on `E(1)_*`, into `𝔽₂[t]/(t⁴)[ε]`. -/
def ψE : EOne →ₐ[ZMod 2] DualNumber T4 :=
  Ideal.Quotient.liftₐ _ (evalXiTwo (tD ^ 2) DualNumber.eps) fun x hx => by
    refine (RingHom.mem_ker).mp ((Ideal.span_le.mpr ?_ :
      DualTwo.profileIdeal _ ≤ RingHom.ker (evalXiTwo (tD ^ 2) DualNumber.eps).toRingHom) hx)
    rintro _ ⟨i, e, he, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by have := i.pos; omega⟩
    rw [hk] at he
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, hk,
      evalXiTwo_xi]
    rcases k with _ | _ | k
    · simp only [zero_add, Nat.one_le_ofNat, ↓reduceIte] at he
      obtain rfl : e = 1 := by exact_mod_cast he.symm
      rw [if_pos rfl, pow_one, ← pow_mul]
      exact tD_pow_four
    · simp only [zero_add, Nat.reduceAdd, Std.le_refl, ↓reduceIte] at he
      obtain rfl : e = 1 := by exact_mod_cast he.symm
      rw [if_neg (show 0 + 1 ≠ 0 by omega), if_pos (show 0 + 1 = 1 from rfl), pow_one]
      exact eps_sq'
    · rw [if_neg (by omega), if_neg (by omega), zero_pow (by positivity)]

theorem ψE_mk (x : DualTwo) : ψE (Ideal.Quotient.mk _ x) = evalXiTwo (tD ^ 2) DualNumber.eps x :=
  rfl

/-- `ξ₁ ξ̄₂ ≠ 0` in `E(1)_*` (its image under `ξ₁ ↦ t²`, `ξ₂ ↦ ε` is `t²ε`). -/
theorem mk_xi_one_mul_xiBar_two_ne_zero_eOne :
    (Ideal.Quotient.mk _ (DualTwo.xi 1 * DualTwo.xiBar 2) : EOne) ≠ 0 := fun h => by
  have := congrArg (fun x => coeffT 2 (by norm_num) (TrivSqZeroExt.snd (ψE x))) h
  simp only [map_mul, ψE_mk, tD, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_pow,
    evalXiTwo_xi_one, evalXiTwo_xiBar_two, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_neg, DualNumber.snd_eps, TrivSqZeroExt.snd_inl,
    add_zero, smul_eq_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_neg, DualNumber.fst_eps,
    neg_zero, zero_add, MulOpposite.op_pow, smul_zero, map_zero, TrivSqZeroExt.snd_zero] at this
  exact coeffT_tT_sq_mul_neg_one this

/-- `dmResolutionToDual(e₀e₁) = ξ₁²ξ̄₂ ⊗ 1 ≠ 0`: the realisation in `A(1)_* ⊗ R_*` is not
collapsed. -/
theorem dmResolutionToDual_e_mul_ne_zero :
    dmResolutionToDual (g 1 (Sum.inl 0) * g 1 (Sum.inl 1)) ≠ 0 := fun h => by
  rw [map_mul, (dmResolutionToDual_generators 0).1, (dmResolutionToDual_generators 0).2.1,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul] at h
  have := congrArg (Algebra.TensorProduct.productMap (AlgHom.id (ZMod 2) _)
    (aeval fun _ => (1 : DualTwo.FiniteDual 1))) h
  rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, mul_one,
    map_zero] at this
  exact mk_xi_one_sq_mul_xiBar_two_ne_zero this

/-- `eOneResolutionToDual(e₀e₁) = ξ₁ξ̄₂ ⊗ 1 ≠ 0` in `E(1)_* ⊗ 𝔽₂[v₀, v₁]`. -/
theorem eOneResolutionToDual_e_mul_ne_zero :
    eOneResolutionToDual (g 1 (Sum.inl 0) * g 1 (Sum.inl 1)) ≠ 0 := fun h => by
  rw [map_mul, (eOneResolutionToDual_generators 0).1, (eOneResolutionToDual_generators 0).2.1,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul] at h
  have := congrArg (Algebra.TensorProduct.productMap (AlgHom.id (ZMod 2) _)
    (aeval fun _ => (1 : EOne))) h
  rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, mul_one,
    map_zero] at this
  exact mk_xi_one_mul_xiBar_two_ne_zero_eOne this

/-- `1 ⊗ δ` is a derivation of `C ⊗ K(n)`. -/
theorem lTensor_koszulDifferential_mul (n : ℕ) {C : Type} [CommRing C] [Algebra (ZMod 2) C]
    (s t : C ⊗[ZMod 2] KoszulAlgebra n) :
    (koszulDifferential n).lTensor C (s * t) =
      s * (koszulDifferential n).lTensor C t + t * (koszulDifferential n).lTensor C s := by
  induction s using TensorProduct.induction_on with
  | zero => rw [show (0 : C ⊗[ZMod 2] KoszulAlgebra n) * t = 0 by ring, map_zero]; ring
  | tmul a x =>
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [show a ⊗ₜ[ZMod 2] x * (0 : C ⊗[ZMod 2] KoszulAlgebra n) = 0 by ring, map_zero]; ring
    | tmul b y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, koszulDifferential_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, tmul_add, mul_comm b a]
    | add t t' ht ht' =>
      rw [show a ⊗ₜ[ZMod 2] x * (t + t') = a ⊗ₜ[ZMod 2] x * t + a ⊗ₜ[ZMod 2] x * t' by ring,
        map_add, ht, ht', map_add]
      ring
  | add s s' hs hs' =>
    rw [show (s + s') * t = s * t + s' * t by ring, map_add, hs, hs', map_add]; ring

/-- An algebra map `φ : K(n) → C ⊗ K(n)` intertwines `δ` and `1 ⊗ δ` once it does so on
the classes of `e₀, e₁, y₀, y₁`. -/
theorem comp_koszulDifferential_of_generators (n : ℕ) {C : Type} [CommRing C] [Algebra (ZMod 2) C]
    (φ : KoszulAlgebra n →ₐ[ZMod 2] C ⊗[ZMod 2] KoszulAlgebra n)
    (h : ∀ v, φ (koszulDifferential n (g n v)) = (koszulDifferential n).lTensor C (φ (g n v))) :
    φ.toLinearMap ∘ₗ koszulDifferential n =
      (koszulDifferential n).lTensor C ∘ₗ φ.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [koszulDifferential_mk, derivation_C, map_zero, map_zero, ← MvPolynomial.algebraMap_eq,
      Ideal.Quotient.mk_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, koszulDifferential_one, tmul_zero,
      smul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    rw [map_mul, koszulDifferential_mul, map_add, map_mul, map_mul, map_mul,
      lTensor_koszulDifferential_mul, hp, h v]

theorem dmCoaction_g (v : Fin 2 ⊕ Fin 2) :
    dmCoaction (g 1 v) = Sum.elim
      ![Ideal.Quotient.mk _ (DualTwo.xi 1 ^ 2) ⊗ₜ 1 + 1 ⊗ₜ g 1 (Sum.inl 0),
        Ideal.Quotient.mk _ (DualTwo.xiBar 2) ⊗ₜ 1 +
          Ideal.Quotient.mk _ (DualTwo.xi 1) ⊗ₜ g 1 (Sum.inl 0) + 1 ⊗ₜ g 1 (Sum.inl 1)]
      ![1 ⊗ₜ g 1 (Sum.inr 0),
        1 ⊗ₜ g 1 (Sum.inr 1) + Ideal.Quotient.mk _ (DualTwo.xi 1) ⊗ₜ g 1 (Sum.inr 0)] v :=
  aeval_X _ v

theorem eOneCoaction_g (v : Fin 2 ⊕ Fin 2) :
    eOneCoaction (g 1 v) = Sum.elim
      ![Ideal.Quotient.mk _ (DualTwo.xi 1) ⊗ₜ 1 + 1 ⊗ₜ g 1 (Sum.inl 0),
        Ideal.Quotient.mk _ (DualTwo.xiBar 2) ⊗ₜ 1 + 1 ⊗ₜ g 1 (Sum.inl 1)]
      (fun i => 1 ⊗ₜ g 1 (Sum.inr i)) v :=
  aeval_X _ v

theorem aOneCoaction_g (v : Fin 2 ⊕ Fin 2) :
    aOneCoaction (g 2 v) = Sum.elim
      ![Ideal.Quotient.mk _ (DualTwo.xi 1) ⊗ₜ 1 + 1 ⊗ₜ g 2 (Sum.inl 0),
        Ideal.Quotient.mk _ (DualTwo.xiBar 2) ⊗ₜ 1 +
          Ideal.Quotient.mk _ (DualTwo.xi 1) ⊗ₜ (g 2 (Sum.inl 0) ^ 2) + 1 ⊗ₜ g 2 (Sum.inl 1)]
      (fun i => 1 ⊗ₜ g 2 (Sum.inr i)) v :=
  aeval_X _ v

/-- `δ` is a map of `A(1)_*`-comodules for the diagonal coaction on `(A(1)//A(0))_* ⊗ R_*`. -/
theorem dmCoaction_comp_koszulDifferential :
    dmCoaction.toLinearMap ∘ₗ koszulDifferential 1 =
      (koszulDifferential 1).lTensor (DualTwo.FiniteDual 1) ∘ₗ dmCoaction.toLinearMap := by
  refine comp_koszulDifferential_of_generators 1 _ fun v => ?_
  rcases v with i | i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, koszulDifferential_g_inl,
      koszulDifferential_g_inr, dmCoaction_g, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_zero, LinearMap.lTensor_tmul,
      koszulDifferential_one, tmul_zero, zero_add, add_zero]
  exact add_comm _ _

/-- `δ` is a map of `E(1)_*`-comodules. -/
theorem eOneCoaction_comp_koszulDifferential :
    eOneCoaction.toLinearMap ∘ₗ koszulDifferential 1 =
      (koszulDifferential 1).lTensor _ ∘ₗ eOneCoaction.toLinearMap := by
  refine comp_koszulDifferential_of_generators 1 _ fun v => ?_
  rcases v with i | i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, koszulDifferential_g_inl,
      koszulDifferential_g_inr, eOneCoaction_g, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_zero, LinearMap.lTensor_tmul,
      koszulDifferential_one, tmul_zero, zero_add]

/-- `δ` is a map of `A(1)_*`-comodules on `A(1)_* ⊗ 𝔽₂[v₀, v₁]`. -/
theorem aOneCoaction_comp_koszulDifferential :
    aOneCoaction.toLinearMap ∘ₗ koszulDifferential 2 =
      (koszulDifferential 2).lTensor (DualTwo.FiniteDual 1) ∘ₗ aOneCoaction.toLinearMap := by
  refine comp_koszulDifferential_of_generators 2 _ fun v => ?_
  rcases v with i | i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, koszulDifferential_g_inl,
      koszulDifferential_g_inr, koszulDifferential_g_sq, aOneCoaction_g, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
      map_zero, LinearMap.lTensor_tmul, koszulDifferential_one, tmul_zero, zero_add, add_zero]

/-- The augmentation `ξᵢ ↦ 0` of `A(1)_*`. -/
abbrev counitA : DualTwo.FiniteDual 1 →ₐ[ZMod 2] ZMod 2 :=
  liftDual 1 (0 : ZMod 2) (zero_pow two_ne_zero)

/-- The augmentation `ξᵢ ↦ 0` of `E(1)_*`. -/
def counitE : DualTwo.ProfileQuotient (fun i => if (i : ℕ) ≤ 2 then 1 else 0) →ₐ[ZMod 2] ZMod 2 :=
  Ideal.Quotient.liftₐ _ (evalXiOne (0 : ZMod 2)) fun a ha => by
    refine (RingHom.mem_ker).mp ((Ideal.span_le.mpr ?_ :
      DualTwo.profileIdeal _ ≤ RingHom.ker (evalXiOne (0 : ZMod 2)).toRingHom) ha)
    rintro _ ⟨i, e, -, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by have := i.pos; omega⟩
    rcases k with _ | k
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        hk, evalXiOne_xi_one, zero_pow (by positivity)]
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        hk, evalXiOne_xi_add_two, zero_pow (by positivity)]

theorem counitE_mk (x : DualTwo) : counitE (Ideal.Quotient.mk _ x) = evalXiOne (0 : ZMod 2) x :=
  rfl

/-- Counitality of the diagonal coaction: `(ε ⊗ 1) ∘ dmCoaction = id`. -/
theorem dmCoaction_counit :
    (Algebra.TensorProduct.productMap ((Algebra.ofId (ZMod 2) (KoszulAlgebra 1)).comp counitA)
      (AlgHom.id (ZMod 2) _)).comp dmCoaction = AlgHom.id (ZMod 2) _ := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun v => ?_)
  rcases v with i | i <;> fin_cases i <;>
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, dmCoaction_g,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, AlgHom.id_apply,
      liftDual_mk, map_pow, evalXiOne_xi_one, evalXiOne_xiBar_add_two (0 : ZMod 2)
        (zero_pow two_ne_zero) 0, zero_pow two_ne_zero, map_zero, zero_mul, one_mul, zero_add,
      add_zero]

/-- Counitality of the `E(1)_*`-coaction. -/
theorem eOneCoaction_counit :
    (Algebra.TensorProduct.productMap ((Algebra.ofId (ZMod 2) (KoszulAlgebra 1)).comp counitE)
      (AlgHom.id (ZMod 2) _)).comp eOneCoaction = AlgHom.id (ZMod 2) _ := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun v => ?_)
  rcases v with i | i <;> fin_cases i <;>
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, eOneCoaction_g,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, AlgHom.id_apply,
      counitE_mk, evalXiOne_xi_one, evalXiOne_xiBar_add_two (0 : ZMod 2)
        (zero_pow two_ne_zero) 0, map_zero, zero_mul, one_mul, zero_add]

/-- Counitality of the `A(1)_*`-coaction on `K(2)`. -/
theorem aOneCoaction_counit :
    (Algebra.TensorProduct.productMap ((Algebra.ofId (ZMod 2) (KoszulAlgebra 2)).comp counitA)
      (AlgHom.id (ZMod 2) _)).comp aOneCoaction = AlgHom.id (ZMod 2) _ := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun v => ?_)
  rcases v with i | i <;> fin_cases i <;>
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, aOneCoaction_g,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, AlgHom.id_apply,
      liftDual_mk, evalXiOne_xi_one, evalXiOne_xiBar_add_two (0 : ZMod 2)
        (zero_pow two_ne_zero) 0, map_zero, zero_mul, one_mul, zero_add]

/-- `R_* = 𝔽₂[x₂, x₃] → K(1)`, `xᵢ ↦ yᵢ`, the inclusion `1 ⊗ R_*`. -/
abbrev yInclusion : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] KoszulAlgebra 1 :=
  aeval fun i => g 1 (Sum.inr i)

/-- On `1 ⊗ R_*` the diagonal coaction is `ν`: `dmCoaction(y₀) = 1 ⊗ y₀` and
`dmCoaction(y₁) = 1 ⊗ y₁ + ξ₁ ⊗ y₀` match `ν(x₂)` and `ν(x₃)`; so on `y`-degree `1` it is `ν` on
`R^1`. -/
theorem dmCoaction_comp_yInclusion :
    dmCoaction.comp yInclusion =
      (Algebra.TensorProduct.map (AlgHom.id (ZMod 2) _) yInclusion).comp coaction := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;>
    simp only [AlgHom.comp_apply, aeval_X, dmCoaction_g, coaction, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

end SteenrodAlgebra.DavisMahowald.AOne.Sanity
