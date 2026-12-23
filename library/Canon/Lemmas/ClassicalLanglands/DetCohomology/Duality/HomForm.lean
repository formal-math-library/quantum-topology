import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Duality

/-!
# The residue form on homomorphisms into Laurent polynomials

For an overlap module `M` with automorphism `t` the dual module consists of the linear maps
`M → R[T;T⁻¹]` turning `t` into `T`, and the form is the coefficient of `T⁻¹`. A chart `M₀`
has `Hom(M₀, R[X])`, extended, as orthogonal, and this is again a chart for multiplication by
`T`. Inversion of the variable followed by multiplication by `T⁻²` preserves residues.

## Main statements

* `ClassicalLanglands.DetCohomology.Lattice.residueForm_perp_iff`: the orthogonal of a chart.
* `ClassicalLanglands.DetCohomology.Lattice.isChart_dualExtend`.
* `ClassicalLanglands.DetCohomology.Lattice.residueForm_invertShift`.
-/

open Polynomial
open scoped LaurentPolynomial

universe u

namespace ClassicalLanglands.DetCohomology.Lattice

variable {R : Type u} [CommRing R] {M M₀ M₁ : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup M₀] [Module R M₀] [Module R[X] M₀] [IsScalarTower R R[X] M₀] [AddCommGroup M₁]
  [Module R M₁] [Module R[X] M₁] [IsScalarTower R R[X] M₁]
  {t : M ≃ₗ[R] M} {ι : M₀ →ₗ[R] M} {ι' : M₁ →ₗ[R] M}

/-- The linear maps to Laurent polynomials that turn `t` into multiplication by `T`. -/
def laurentDual (t : M ≃ₗ[R] M) : Submodule R (M →ₗ[R] R[T;T⁻¹]) where
  carrier := {ψ | ∀ m, ψ (t m) = LaurentPolynomial.T 1 * ψ m}
  add_mem' {ψ χ} hψ hχ m := by simp [hψ m, hχ m, mul_add]
  zero_mem' m := by simp
  smul_mem' c ψ hψ m := by simp [hψ m]

/-- Powers of `t` become powers of `T`. -/
theorem laurentDual_zpow (ψ : laurentDual t) (z : ℤ) (m : M) :
    ψ.1 ((t ^ z) m) = LaurentPolynomial.T z * ψ.1 m := by
  induction z using Int.induction_on generalizing m with
  | zero => simp
  | succ z ih => rw [zpow_add, zpow_one, LinearEquiv.mul_apply, ih, ψ.2, ← mul_assoc,
      ← LaurentPolynomial.T_add]
  | pred z ih =>
    have h := ψ.2 (t.symm m)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [zpow_sub, zpow_one, LinearEquiv.mul_apply, ih, h, ← mul_assoc, ← LaurentPolynomial.T_add,
      sub_add_cancel]
    rfl

/-- The residue form: the coefficient of `T⁻¹` of the value. -/
noncomputable def residueForm (t : M ≃ₗ[R] M) : M →ₗ[R] laurentDual t →ₗ[R] R :=
  ((((Finsupp.lapply (-1 : ℤ)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap).compRight R).comp
      (laurentDual t).subtype).flip

/-- The residue form is the coefficient of `T⁻¹`. -/
theorem residueForm_apply (m : M) (ψ : laurentDual t) :
    residueForm t m ψ = (ψ.1 m).coeff (-1) :=
  rfl

/-- All coefficients of a value are residues. -/
theorem residueForm_zpow (ψ : laurentDual t) (z : ℤ) (m : M) :
    residueForm t ((t ^ z) m) ψ = (ψ.1 m).coeff (-1 - z) := by
  rw [residueForm_apply, laurentDual_zpow, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1
  ring

/-- The residue form is bounded in the second variable. -/
theorem isBounded_residueForm (ψ : laurentDual t) : IsBounded t ((residueForm t).flip ψ) := by
  intro m
  obtain ⟨B, hB⟩ := ((ψ.1 m).coeff.support.image fun n : ℤ => |n|).bddAbove
  refine ⟨(B + 2).toNat, fun i hi => ?_⟩
  rw [LinearMap.flip_apply, residueForm_zpow]
  by_contra hne
  have := hB (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hne))
  rcases abs_cases (-1 - i) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases abs_cases i with ⟨e', _⟩ | ⟨e', _⟩ <;> omega

/-- An element of the dual module is determined by its residues. -/
theorem laurentDual_ext {ψ χ : laurentDual t}
    (h : ∀ m, residueForm t m ψ = residueForm t m χ) : ψ = χ :=
  Subtype.ext (LinearMap.ext fun m => LaurentPolynomial.ext fun n => by
    have := h ((t ^ (-n - 1)) m)
    rwa [residueForm_zpow, residueForm_zpow, show -1 - (-n - 1) = n by ring] at this)

/-- Every bounded functional is the residue of a unique element of the dual module. -/
theorem exists_residueForm_eq {f : M →ₗ[R] R} (hf : IsBounded t f) :
    ∃ ψ : laurentDual t, ∀ m, f m = residueForm t m ψ := by
  have hfin : ∀ m, (Function.support fun n : ℤ => f ((t ^ (-n - 1)) m)).Finite := fun m => by
    obtain ⟨N, hN⟩ := hf m
    refine (Set.finite_Icc (-(N : ℤ) - 1) N).subset fun n hn => ?_
    by_contra hout
    refine hn (hN _ ?_)
    rw [Set.mem_Icc] at hout
    rcases abs_cases (-n - 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  let g : M →ₗ[R] ℤ →₀ R :=
    { toFun := fun m => Finsupp.ofSupportFinite _ (hfin m)
      map_add' := fun a b => Finsupp.ext fun n => by
        show f _ = f _ + f _
        rw [map_add, map_add]
      map_smul' := fun c a => Finsupp.ext fun n => by
        show f ((t ^ (-n - 1)) (c • a)) = c • f ((t ^ (-n - 1)) a)
        rw [map_smul, map_smul] }
  let ψ : M →ₗ[R] R[T;T⁻¹] := (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap.comp g
  have hψ : ∀ m n, (ψ m).coeff n = f ((t ^ (-n - 1)) m) := fun m n => rfl
  refine ⟨⟨ψ, fun m => LaurentPolynomial.ext fun n => ?_⟩, fun m => ?_⟩
  · rw [hψ, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, hψ,
      show -(-1 + n) - 1 = -n - 1 + 1 by ring, zpow_add, zpow_one, LinearEquiv.mul_apply]
  · rw [residueForm_apply, hψ]
    simp

omit [IsScalarTower R R[X] M₀] in
/-- Elements of the dual module agreeing on a chart are equal. -/
theorem IsChart.laurentDual_ext (h : IsChart t ι) {ψ χ : laurentDual t}
    (hp : ∀ p, ψ.1 (ι p) = χ.1 (ι p)) : ψ = χ := by
  refine Subtype.ext (LinearMap.ext fun m => ?_)
  obtain ⟨n, p, hnp⟩ := h.exists_pow_mem m
  have := hp p
  rw [hnp, laurentDual_zpow, laurentDual_zpow] at this
  exact (LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_cancel this

/-- A polynomial form on a chart has an extension in the dual module. -/
theorem IsChart.exists_laurentDual (h : IsChart t ι) (φ : M₀ →ₗ[R[X]] R[X]) :
    ∃ ψ : laurentDual t, ∀ p, ψ.1 (ι p) = (φ p).toLaurent := by
  obtain ⟨ψ, hψι, hψt⟩ := h.exists_extend φ
  refine ⟨⟨ψ, fun m => ?_⟩, hψι⟩
  have := hψt (t m)
  rw [LinearEquiv.symm_apply_apply] at this
  rw [this, ← mul_assoc, ← LaurentPolynomial.T_add]
  simp

/-- The extension of polynomial forms on a chart. -/
noncomputable def dualExtend (h : IsChart t ι) :
    (M₀ →ₗ[R[X]] R[X]) →ₗ[R] laurentDual t where
  toFun φ := (h.exists_laurentDual φ).choose
  map_add' φ χ := h.laurentDual_ext fun p => by
    rw [(h.exists_laurentDual (φ + χ)).choose_spec, LinearMap.add_apply, map_add]
    exact congrArg₂ (· + ·) ((h.exists_laurentDual φ).choose_spec p).symm
      ((h.exists_laurentDual χ).choose_spec p).symm
  map_smul' c φ := h.laurentDual_ext fun p => by
    rw [(h.exists_laurentDual (c • φ)).choose_spec]
    refine Eq.trans ?_ (congrArg (c • ·) ((h.exists_laurentDual φ).choose_spec p).symm)
    rw [LinearMap.smul_apply, ← IsScalarTower.algebraMap_smul R[X] c (φ p), smul_eq_mul, map_mul,
      Polynomial.algebraMap_eq, Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap,
      ← Algebra.smul_def]

/-- The extension restricts to the polynomial form. -/
theorem dualExtend_apply (h : IsChart t ι) (φ : M₀ →ₗ[R[X]] R[X]) (p : M₀) :
    (dualExtend h φ).1 (ι p) = (φ p).toLaurent :=
  (h.exists_laurentDual φ).choose_spec p

/-- The extension is injective. -/
theorem injective_dualExtend (h : IsChart t ι) : Function.Injective (dualExtend h) :=
  fun φ χ e => LinearMap.ext fun p => Polynomial.toLaurent_injective <| by
    rw [← dualExtend_apply h, ← dualExtend_apply h, e]

/-- A Laurent polynomial without negative coefficients is a polynomial. -/
theorem exists_toLaurent_eq {f : R[T;T⁻¹]} (hf : ∀ n, n < 0 → f.coeff n = 0) :
    ∃ q : R[X], q.toLaurent = f := by
  rw [← AddMonoidAlgebra.sum_coeff_single f]
  refine ⟨f.coeff.sum fun n a => Polynomial.C a * X ^ n.toNat, ?_⟩
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun n hn => ?_
  have h0 : 0 ≤ n := by
    by_contra hlt
    exact Finsupp.mem_support_iff.1 hn (hf n (not_le.1 hlt))
  rw [Polynomial.toLaurent_C_mul_X_pow, LaurentPolynomial.single_eq_C_mul_T, Int.toNat_of_nonneg h0]

/-- The orthogonal of a chart consists of the extended polynomial forms. -/
theorem residueForm_perp_iff (h : IsChart t ι) (ψ : laurentDual t) :
    (∀ p, residueForm t (ι p) ψ = 0) ↔ ψ ∈ LinearMap.range (dualExtend h) := by
  constructor
  · intro hψ
    have hq : ∀ p, ∃ q : R[X], q.toLaurent = ψ.1 (ι p) := fun p => exists_toLaurent_eq fun n hn => by
      have := hψ ((X : R[X]) ^ (-n - 1).toNat • p)
      rwa [h.map_X_pow, residueForm_zpow, Int.toNat_of_nonneg (by omega),
        show -1 - (-n - 1) = n by ring] at this
    choose q hq using hq
    have hmap : ∀ (f : R[X]) p, q (f • p) = f * q p := by
      intro f p
      refine Polynomial.toLaurent_injective ?_
      rw [map_mul, hq, hq]
      induction f using Polynomial.induction_on' with
      | add f g hf hg => rw [add_smul, map_add, map_add, hf, hg, map_add, add_mul]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
          IsScalarTower.algebraMap_smul, map_smul, map_smul, h.map_X_pow, laurentDual_zpow,
          Polynomial.algebraMap_eq, Polynomial.toLaurent_C_mul_X_pow,
          LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, smul_mul_assoc]
    refine ⟨{ toFun := q, map_add' := fun a b => Polynomial.toLaurent_injective ?_,
              map_smul' := hmap }, h.laurentDual_ext fun p => (dualExtend_apply h _ p).trans (hq p)⟩
    simp [hq]
  · rintro ⟨φ, rfl⟩ p
    rw [residueForm_apply, dualExtend_apply]
    by_contra hne
    have hmem := Finsupp.mem_support_iff.2 hne
    rw [LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map] at hmem
    obtain ⟨l, -, hl⟩ := hmem
    change (l : ℤ) = -1 at hl
    omega

variable (t) in
/-- Inversion of the variable and multiplication by `T⁻²`, between the dual modules of `t⁻¹` and
of `t`: it preserves residues. -/
noncomputable def invertShift : laurentDual t.symm →ₗ[R] laurentDual t where
  toFun ψ := ⟨(LinearMap.mulLeft R (LaurentPolynomial.T (-2))).comp
    (LaurentPolynomial.invert.toLinearMap.comp ψ.1), fun m => by
      have := ψ.2 (t m)
      rw [LinearEquiv.symm_apply_apply] at this
      show _ * LaurentPolynomial.invert (ψ.1 (t m)) =
        _ * (_ * LaurentPolynomial.invert (ψ.1 m))
      rw [this, map_mul, LaurentPolynomial.invert_T, ← mul_assoc, ← mul_assoc,
        ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      norm_num⟩
  map_add' ψ χ := Subtype.ext (LinearMap.ext fun m => by simp [mul_add])
  map_smul' c ψ := Subtype.ext (LinearMap.ext fun m => by simp)

/-- Inverting and shifting preserves the residue. -/
theorem residueForm_invertShift (m : M) (ψ : laurentDual t.symm) :
    residueForm t m (invertShift t ψ) = residueForm t.symm m ψ := by
  show (LaurentPolynomial.T (-2) * LaurentPolynomial.invert (ψ.1 m)).coeff (-1) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    LaurentPolynomial.invert_apply]
  rfl

/-- Boundedness does not see the direction. -/
theorem IsBounded.symm {M : Type*} [AddCommGroup M] [Module R M] {t : M ≃ₗ[R] M} {f : M →ₗ[R] R}
    (hf : IsBounded t f) : IsBounded t.symm f := fun m => by
  obtain ⟨N, hN⟩ := hf m
  refine ⟨N, fun i hi => ?_⟩
  rw [show (t.symm ^ i : M ≃ₗ[R] M) = t ^ (-i) from by
    rw [show t.symm = t⁻¹ from rfl, inv_zpow']]
  exact hN _ (by rwa [abs_neg])

variable (t) in
/-- The automorphism of the dual module adjoint to `t`: multiplication by `T`. -/
noncomputable def dualShift : laurentDual t ≃ₗ[R] laurentDual t where
  toFun ψ := ⟨ψ.1.comp t.toLinearMap, fun m => ψ.2 (t m)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨ψ.1.comp t.symm.toLinearMap, fun m => by
    show ψ.1 (t.symm (t m)) = _ * ψ.1 (t.symm m)
    rw [← ψ.2, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]⟩
  left_inv ψ := Subtype.ext (LinearMap.ext fun m =>
    congrArg ψ.1 (LinearEquiv.apply_symm_apply t m))
  right_inv ψ := Subtype.ext (LinearMap.ext fun m =>
    congrArg ψ.1 (LinearEquiv.symm_apply_apply t m))

/-- The form turns powers of the shift into powers of `t`. -/
theorem residueForm_dualShift_zpow (z : ℤ) (m : M) (ψ : laurentDual t) :
    residueForm t m ((dualShift t ^ z) ψ) = residueForm t ((t ^ z) m) ψ := by
  induction z using Int.induction_on generalizing ψ m with
  | zero => simp
  | succ z ih =>
    rw [zpow_add, zpow_one, LinearEquiv.mul_apply, ih, add_comm, zpow_add, zpow_one,
      LinearEquiv.mul_apply]
    rfl
  | pred z ih =>
    rw [zpow_sub, zpow_one, LinearEquiv.mul_apply, ih,
      show -(z : ℤ) - 1 = -1 + -(z : ℤ) by ring, zpow_add, zpow_neg_one, LinearEquiv.mul_apply]
    rfl

/-- The extended forms of a finite chart form a chart of the dual module. -/
theorem isChart_dualExtend [Module.Finite R[X] M₀] (h : IsChart t ι) :
    IsChart (M := laurentDual t) (M₀ := M₀ →ₗ[R[X]] R[X]) (dualShift t) (dualExtend h) where
  map_X φ := h.laurentDual_ext fun p => by
    rw [dualExtend_apply]
    show _ = (dualExtend h φ).1 (t (ι p))
    rw [(dualExtend h φ).2, dualExtend_apply, LinearMap.smul_apply, smul_eq_mul, map_mul,
      Polynomial.toLaurent_X]
  injective := injective_dualExtend h
  exists_pow_mem ψ := by
    classical
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R[X]) (M := M₀)
    obtain ⟨B, hB⟩ := (S.biUnion fun p => (ψ.1 (ι p)).coeff.support.image fun n : ℤ => -n).bddAbove
    refine ⟨B.toNat, (residueForm_perp_iff h _).1 fun p => ?_⟩
    rw [residueForm_dualShift_zpow]
    have hp : p ∈ Submodule.span R[X] (S : Set M₀) := hS ▸ Submodule.mem_top
    suffices ∀ k : ℕ, residueForm t (ι ((X : R[X]) ^ k • p)) ((dualShift t ^ (B.toNat : ℤ)) ψ) = 0 by
      simpa [residueForm_dualShift_zpow] using this 0
    induction hp using Submodule.span_induction with
    | mem p hp =>
      intro k
      rw [residueForm_dualShift_zpow, h.map_X_pow, ← LinearEquiv.mul_apply, ← zpow_add,
        residueForm_zpow]
      by_contra hne
      have := hB (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image_of_mem _
        (Finsupp.mem_support_iff.2 hne)⟩)
      omega
    | zero => intro k; simp
    | add p q _ _ hp hq =>
      intro k
      rw [smul_add, map_add, map_add, LinearMap.add_apply, hp k, hq k, add_zero]
    | smul f p _ hp =>
      induction f using Polynomial.induction_on' with
      | add f g hf hg =>
        intro k
        rw [add_smul, smul_add, map_add, map_add, LinearMap.add_apply, hf k, hg k, add_zero]
      | monomial i a =>
        intro k
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
          IsScalarTower.algebraMap_smul, smul_comm, ← mul_smul, ← pow_add, map_smul, map_smul,
          LinearMap.smul_apply, hp, smul_zero]

end ClassicalLanglands.DetCohomology.Lattice
