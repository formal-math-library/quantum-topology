import Canon.Algebra.Lie.Duflo
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith


namespace DufloWideningDK

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

theorem not_metrized_of_affine {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    (b : Basis (Fin 2) K L) (h : ⁅b 0, b 1⁆ = b 1) :
    ¬ ∃ B : LinearMap.BilinForm K L, B.Nondegenerate ∧ B.IsSymm ∧ B.lieInvariant L := by
  rintro ⟨B, hnd, hsym, hinv⟩
  have h10 : ⁅b 1, b 0⁆ = -b 1 := by rw [← lie_skew, h]
  have h11 : B (b 1) (b 1) = 0 := by
    have h1 : B ⁅b 0, b 1⁆ (b 1) = -B (b 1) ⁅b 0, b 1⁆ := hinv (b 0) (b 1) (b 1)
    rw [h] at h1
    have h2 : (2 : K) * B (b 1) (b 1) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have h10' : B (b 1) (b 0) = 0 := by
    have h1 : B ⁅b 1, b 0⁆ (b 0) = -B (b 0) ⁅b 1, b 0⁆ := hinv (b 1) (b 0) (b 0)
    rw [h10] at h1
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at h1
    rw [hsym.eq (b 0) (b 1)] at h1
    have h2 : (2 : K) * B (b 1) (b 0) = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hz : B (b 1) = 0 := b.ext fun i => by
    fin_cases i
    · simpa using h10'
    · simpa using h11
  exact b.ne_zero 1 ((Submodule.eq_bot_iff _).1 hnd.ker_eq_bot _ (LinearMap.mem_ker.2 hz))

theorem mkDerivationEquiv_apply_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) :
    SymmetricAlgebra.mkDerivationEquiv f (SymmetricAlgebra.ι R M m) = f m :=
  LinearMap.congr_fun (SymmetricAlgebra.mkDerivationEquiv.symm_apply_apply f) m

theorem diffOp_ι_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (ξ : Dual R M)
    (a : SymmetricAlgebra R M) :
    SymmetricAlgebra.diffOp (SymmetricAlgebra.ι R (Dual R M) ξ) a =
      SymmetricAlgebra.mkDerivationEquiv (Algebra.linearMap R _ ∘ₗ ξ) a := by
  show (RingCon.liftₐ _ (TensorAlgebra.lift R _) _ :
      SymmetricAlgebra R (Dual R M) →ₐ[R] Module.End R (SymmetricAlgebra R M))
    ((TensorAlgebra.ι R ξ : TensorAlgebra R (Dual R M)) : SymmetricAlgebra R (Dual R M)) a = _
  simp only [RingCon.liftₐ_mk, TensorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Derivation.coeFn_coe]

theorem diffOp_ι_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (ξ : Dual R M)
    (m : M) :
    SymmetricAlgebra.diffOp (SymmetricAlgebra.ι R (Dual R M) ξ) (SymmetricAlgebra.ι R M m) =
      algebraMap R (SymmetricAlgebra R M) (ξ m) := by
  rw [diffOp_ι_apply, mkDerivationEquiv_apply_ι]
  rfl

theorem basis_symmetricAlgebra_zero {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Basis ι R V) : b.symmetricAlgebra 0 = 1 := by
  simp [Module.Basis.symmetricAlgebra, ← MvPolynomial.C_apply]

theorem basis_symmetricAlgebra_apply {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Basis ι R V) (β : ι →₀ ℕ) :
    b.symmetricAlgebra β = β.prod fun j n => SymmetricAlgebra.ι R V (b j) ^ n := by
  simp only [Module.Basis.symmetricAlgebra, SymmetricAlgebra.equivMvPolynomial,
    MvPolynomial.basisMonomials, Basis.map_apply, AlgEquiv.toLinearEquiv_apply]
  show MvPolynomial.aeval _ (MvPolynomial.monomial _ 1) = _
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul]

theorem jSeries_constantCoeff {K L ι : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [Fintype ι] [DecidableEq ι] (b : Basis ι K L) :
    MvPowerSeries.constantCoeff (LieAlgebra.jSeries b) = 1 := by
  dsimp only [LieAlgebra.jSeries]
  set A : Matrix ι ι (MvPolynomial ι K) := Matrix.of fun k l =>
    ∑ i, MvPolynomial.X i * MvPolynomial.C (LieAlgebra.structureConstants b i l k) with hAdef
  set E : Matrix ι ι (MvPowerSeries ι K) := Matrix.of fun k l α =>
    (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
      MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
      (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
        MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
  rw [RingHom.map_det, show MvPowerSeries.constantCoeff.mapMatrix E = 1 from ?_, Matrix.det_one]
  ext k l
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    hE]
  by_cases hkl : k = l <;> simp [Matrix.one_apply, hkl]

theorem jSeries_coeff_affine {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    (b : Basis (Fin 2) K L) (h : ⁅b 0, b 1⁆ = b 1) :
    MvPowerSeries.coeff (Finsupp.single 0 2) (LieAlgebra.jSeries b) = 1 / 24 := by
  have h10 : ⁅b 1, b 0⁆ = -b 1 := by rw [← lie_skew, h]
  have hc : ∀ i l : Fin 2, LieAlgebra.structureConstants b i l 0 = 0 ∧
      LieAlgebra.structureConstants b i 1 1 = if i = 0 then 1 else 0 := by
    intro i l
    fin_cases i <;> fin_cases l <;> simp [LieAlgebra.structureConstants, h, h10]
  dsimp only [LieAlgebra.jSeries]
  set A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) := Matrix.of fun k l =>
    ∑ i, MvPolynomial.X i * MvPolynomial.C (LieAlgebra.structureConstants b i l k) with hAdef
  set E : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 2) K) := Matrix.of fun k l α =>
    (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
      MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
      (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
        MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
  have hA0 : ∀ l, A 0 l = 0 := fun l => by simp [hAdef, (hc _ l).1]
  have hA11 : A 1 1 = MvPolynomial.X 0 := by simp [hAdef, Fin.sum_univ_two, (hc _ 0).2]
  have hrow : ∀ m l, (A ^ (m + 1)) 0 l = 0 := fun m l => by
    simp [pow_succ', Matrix.mul_apply, hA0]
  have hA2 : (A ^ 2) 1 1 = MvPolynomial.X 0 ^ 2 := by
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA11, mul_zero, zero_add, ← pow_two]
  have hE0 : ∀ l, E 0 l = (1 : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 2) K)) 0 l := by
    intro l
    ext α
    rw [hE]
    by_cases hα : α = 0
    · subst hα
      by_cases hl : (0 : Fin 2) = l <;> simp [Matrix.one_apply, hl]
    · have hd : α.degree ≠ 0 := fun h => hα ((Finsupp.degree_eq_zero_iff α).1 h)
      obtain ⟨m, hm⟩ : ∃ m, α.degree = m + 1 := ⟨α.degree - 1, by omega⟩
      rw [hm, hrow]
      by_cases hl : (0 : Fin 2) = l <;> simp [Matrix.one_apply, hl, MvPowerSeries.coeff_one, hα]
  rw [Matrix.det_fin_two, hE0 0, hE0 1, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_mul, zero_mul, sub_zero, hE,
    Finsupp.degree_single, hA2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    if_pos rfl, mul_one]
  norm_num [Nat.factorial]

theorem borel_not_metrized :
    let B : LieSubalgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
      { carrier := {A | (A : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0}
        add_mem' := fun ha hc => by simp_all
        zero_mem' := rfl
        smul_mem' := fun _ _ ha => by simp_all
        lie_mem' := fun ha hc => by
          simp_all [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two] }
    ¬ ∃ Φ : LinearMap.BilinForm ℚ B, Φ.Nondegenerate ∧ Φ.IsSymm ∧ Φ.lieInvariant B := by
  intro B
  let v : Fin 2 → B :=
    ![⟨LieAlgebra.SpecialLinear.singleSubSingle 0 1 (1 / 2), by show _ = (0 : ℚ); simp⟩,
      ⟨LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1, by show _ = (0 : ℚ); simp⟩]
  let b : Module.Basis (Fin 2) ℚ B := Module.Basis.mk (v := v)
    (LinearIndependent.pair_iff.2 fun s t h => by
      have h0 := congrArg (fun x : B =>
        ((x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
      have h1 := congrArg (fun x : B =>
        ((x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
      simp at h0 h1
      exact ⟨h0, h1⟩)
    (by
      rintro x -
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union, Submodule.mem_span_pair]
      have hx : ((x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 =
        0 := x.2
      have htr : Matrix.trace ((x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) = 0 := (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).2
      rw [Matrix.trace_fin_two] at htr
      refine ⟨2 * ((x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) 0 0,
        ((x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx] <;> linarith)
  have hbr : ⁅b 0, b 1⁆ = b 1 := by
    simp only [b, Basis.mk_apply]
    apply Subtype.ext; apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single_apply] <;>
      norm_num
  exact not_metrized_of_affine b hbr

end DufloWideningDK
