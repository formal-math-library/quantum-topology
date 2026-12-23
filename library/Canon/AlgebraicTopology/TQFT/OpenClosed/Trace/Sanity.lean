import Canon.AlgebraicTopology.TQFT.OpenClosed.Trace

noncomputable section

universe u w

namespace OpenClosedTraceSanity

open TensorProduct

section Residue

open MvPolynomial

local notation "w₂" => (X () ^ 2 : MvPolynomial Unit ℚ)

local notation "S₀" => Submonoid.comap (constantCoeff : MvPolynomial Unit ℚ →+* ℚ)
  (IsUnit.submonoid ℚ)

/-- `∂(X²)/∂X = 2X`. -/
lemma pderiv_w₂ : pderiv () w₂ = C 2 * X () := by
  rw [pderiv_pow, pderiv_X_self, map_ofNat C 2]
  norm_num

/-- Renaming the variable of `2X`. -/
lemma rename_two_mul_X {τ : Type*} (f : Unit → τ) :
    rename f (C 2 * X () : MvPolynomial Unit ℚ) = C 2 * X (f ()) := by
  rw [map_mul, rename_C, rename_X]

/-- Evaluation at the origin on `𝒪₀`, `p/s ↦ p(0)/s(0)`. -/
def evalLoc : Localization S₀ →ₐ[ℚ] ℚ :=
  IsLocalization.liftAlgHom (M := S₀) (f := aeval (0 : Unit → ℚ)) fun y => by
    simpa using (IsUnit.mem_submonoid_iff _).mp (Submonoid.mem_comap.mp y.2)

/-- Evaluation at the origin kills the Jacobian ideal of `X²`. -/
lemma evalLoc_eq_zero :
    ∀ a ∈ (jacobianIdeal w₂).map (algebraMap (MvPolynomial Unit ℚ) (Localization S₀)),
      evalLoc a = 0 := fun a ha => RingHom.mem_ker.mp <|
  (Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr <| by
    rintro _ ⟨⟨⟩, rfl⟩
    simp [evalLoc]) ha

/-- Evaluation at the origin on the Milnor algebra of `X²` (which is `ℚ`). -/
def ε : MilnorAlgebra w₂ →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ _ evalLoc evalLoc_eq_zero

/-- `ε` on the class of a polynomial is its constant coefficient. -/
lemma ε_algebraMap (p : MvPolynomial Unit ℚ) :
    ε (algebraMap (MvPolynomial Unit ℚ) (MilnorAlgebra w₂) p) = constantCoeff p := by
  have h1 : ε (Ideal.Quotient.mkₐ ℚ ((jacobianIdeal w₂).map
      (algebraMap (MvPolynomial Unit ℚ) (Localization S₀)))
        (algebraMap (MvPolynomial Unit ℚ) (Localization S₀) p)) = evalLoc (algebraMap _ _ p) :=
    AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp ((jacobianIdeal w₂).map
      (algebraMap (MvPolynomial Unit ℚ) (Localization S₀))) evalLoc evalLoc_eq_zero) _
  refine h1.trans ?_
  simp [evalLoc]

/-- The class of `X` in the Milnor algebra of `X²` is zero (`X = ½ ∂(X²)/∂X`). -/
lemma algebraMap_X : algebraMap (MvPolynomial Unit ℚ) (MilnorAlgebra w₂) (X ()) = 0 := by
  show Ideal.Quotient.mk _ (algebraMap (MvPolynomial Unit ℚ) (Localization S₀) (X ())) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hX : (X () : MvPolynomial Unit ℚ) = C (1 / 2) * pderiv () (X () ^ 2) := by
    rw [pderiv_pow, pderiv_X_self, ← C_eq_coe_nat, ← mul_assoc, ← mul_assoc, ← C_mul]
    norm_num
  have hmem : C (1 / 2) * pderiv () (X () ^ 2) ∈ jacobianIdeal (X () ^ 2 : MvPolynomial Unit ℚ) :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(), rfl⟩)
  rw [← hX] at hmem
  exact Ideal.mem_map_of_mem _ hmem

/-- The Milnor algebra of `X²` is `ℚ · 1`, with coordinate `ε`. -/
lemma algebraMap_ε (a : MilnorAlgebra w₂) : algebraMap ℚ (MilnorAlgebra w₂) (ε a) = a := by
  have h : (Algebra.ofId ℚ (MilnorAlgebra w₂)).comp ε = AlgHom.id ℚ (MilnorAlgebra w₂) := by
    refine Ideal.Quotient.algHom_ext ℚ
      (Localization.algHom_ext S₀ (MvPolynomial.algHom_ext fun i => ?_))
    cases i
    change algebraMap ℚ (MilnorAlgebra w₂)
        (ε (algebraMap (MvPolynomial Unit ℚ) (MilnorAlgebra w₂) (X ()))) =
      algebraMap (MvPolynomial Unit ℚ) (MilnorAlgebra w₂) (X ())
    rw [ε_algebraMap, constantCoeff_X, map_zero, algebraMap_X]
  exact AlgHom.congr_fun h a

/-- A linear form on the Milnor algebra of `X²` is determined by its value at `1`. -/
lemma τ_eq (τ : MilnorAlgebra w₂ →ₗ[ℚ] ℚ) (a : MilnorAlgebra w₂) : τ a = ε a * τ 1 := by
  conv_lhs => rw [← algebraMap_ε a]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]

/-- `(τ ⊗ id)(q) = τ(1) · q(0, y)` on the Milnor algebra of `X²`. -/
lemma contraction_eq (τ : MilnorAlgebra w₂ →ₗ[ℚ] ℚ) (q : MvPolynomial Unit (MvPolynomial Unit ℚ)) :
    (AddMonoidAlgebra.coeff q).sum (fun m c =>
      τ (algebraMap (MvPolynomial Unit ℚ) (MilnorAlgebra w₂) (monomial m 1)) • c) =
      τ 1 • constantCoeff q := by
  have ht : ∀ m, τ (algebraMap (MvPolynomial Unit ℚ) (MilnorAlgebra w₂) (monomial m 1)) =
      if m = 0 then τ 1 else 0 := by
    intro m
    rw [τ_eq τ (algebraMap _ _ (monomial m 1)), ε_algebraMap, constantCoeff_monomial]
    split_ifs <;> simp
  rw [sum_def, Finset.sum_eq_single 0]
  · rw [ht 0, if_pos rfl, constantCoeff_eq]
  · intro m _ hm
    rw [ht m, if_neg hm, zero_smul]
  · intro h
    rw [mem_support_iff, not_not] at h
    rw [h, smul_zero]

/-- The double constant coefficient after `sumAlgEquiv` is the constant coefficient. -/
lemma constantCoeff_constantCoeff_sumAlgEquiv (p : MvPolynomial (Unit ⊕ Unit) ℚ) :
    constantCoeff (constantCoeff (sumAlgEquiv ℚ Unit Unit p)) = constantCoeff p := by
  have h : (constantCoeff : MvPolynomial Unit ℚ →+* ℚ).comp ((constantCoeff).comp
      (sumAlgEquiv ℚ Unit Unit : MvPolynomial (Unit ⊕ Unit) ℚ →+*
        MvPolynomial Unit (MvPolynomial Unit ℚ))) = constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [sumAlgEquiv_C_inl]
    · rcases i with i | i <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun h p

/-- A Bezoutian of `∂(X²) = 2X` has constant term `2`. -/
lemma constantCoeff_bezout (D : Matrix Unit Unit (MvPolynomial (Unit ⊕ Unit) ℚ))
    (hD : ∀ i, rename Sum.inl (pderiv i w₂) - rename Sum.inr (pderiv i w₂) =
      ∑ j, D i j * (X (Sum.inl j) - X (Sum.inr j))) :
    constantCoeff (D default default) = 2 := by
  have hne : (Sum.inr () : Unit ⊕ Unit) ≠ Sum.inl () := by simp
  have h3 : ∀ (j : Unit) (q : MvPolynomial (Unit ⊕ Unit) ℚ),
      constantCoeff (pderiv (Sum.inl ()) (q * (X (Sum.inl j) - X (Sum.inr j)))) =
        constantCoeff q := by
    rintro ⟨⟩ q
    rw [Derivation.leibniz, map_sub, pderiv_X_self, pderiv_X_of_ne hne]
    simp
  have e := congrArg (fun p => constantCoeff (pderiv (Sum.inl ()) p)) (hD ())
  rw [Finset.univ_unique, Finset.sum_singleton, h3, pderiv_w₂, map_sub, rename_two_mul_X,
    rename_two_mul_X, pderiv_C_mul, pderiv_C_mul, pderiv_X_self,
    pderiv_X_of_ne hne, mul_one, mul_zero, sub_zero, constantCoeff_C] at e
  exact e.symm

/-- Every Grothendieck residue form of `X²` takes the value `1/2` at `1`: the Morse formula
`φ(0) / det Hess w(0)` with `det Hess (X²) = 2` (Moore–Segal (5.3)), and `Res_{X=∞}(1/(2X))`. -/
theorem isGrothendieckResidue_X_sq_apply_one {τ : MilnorAlgebra w₂ →ₗ[ℚ] ℚ}
    (h : IsGrothendieckResidue w₂ τ) : τ 1 = 2⁻¹ := by
  obtain ⟨D, hD, h1⟩ := h
  have e := congrArg ε h1
  rw [ε_algebraMap, map_one, contraction_eq, constantCoeff_smul,
    constantCoeff_constantCoeff_sumAlgEquiv, RingHom.map_det, Matrix.det_unique,
    RingHom.mapMatrix_apply, Matrix.map_apply, constantCoeff_bezout D hD, smul_eq_mul] at e
  linarith

/-- The form `½ · ev₀` is a Grothendieck residue form of `X²`, with Bezoutian `D = (2)`. -/
theorem isGrothendieckResidue_X_sq_half_eval :
    IsGrothendieckResidue w₂ ((2⁻¹ : ℚ) • ε.toLinearMap) := by
  refine ⟨Matrix.of fun _ _ => C 2, fun i => ?_, ?_⟩
  · cases i
    rw [Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply, pderiv_w₂, rename_two_mul_X,
      rename_two_mul_X]
    show _ = C 2 * (X (Sum.inl ()) - X (Sum.inr ()))
    ring
  · rw [contraction_eq, Matrix.det_unique, Matrix.of_apply, sumAlgEquiv_C_inl, constantCoeff_C,
      LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one, smul_eq_mul, mul_one,
      smul_eq_C_mul, ← C_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0), C_1, map_one]

/-- The unnormalised evaluation `ev₀` (forgetting `1 / det Hess`) is not a residue form of `X²`. -/
theorem not_isGrothendieckResidue_X_sq_eval : ¬ IsGrothendieckResidue w₂ ε.toLinearMap := by
  intro h
  have := isGrothendieckResidue_X_sq_apply_one h
  rw [AlgHom.toLinearMap_apply, map_one] at this
  norm_num at this

/-- `X²` has exactly one Grothendieck residue form. -/
lemma existsUnique_X_sq : ∃! τ, IsGrothendieckResidue w₂ τ :=
  ⟨_, isGrothendieckResidue_X_sq_half_eval, fun τ h => LinearMap.ext fun a => by
    rw [τ_eq τ a, isGrothendieckResidue_X_sq_apply_one h, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, smul_eq_mul, mul_comm]⟩

/-- The residue trace of `X²` at `1` is `1/2` (`Res_0[dx / 2x] = 1/2`). -/
theorem grothendieckResidue_X_sq_one : grothendieckResidue w₂ 1 = 2⁻¹ := by
  unfold grothendieckResidue
  rw [dif_pos existsUnique_X_sq]
  exact isGrothendieckResidue_X_sq_apply_one existsUnique_X_sq.exists.choose_spec

/-- The residue trace of `X²` is a Grothendieck residue form. -/
theorem isGrothendieckResidue_grothendieckResidue_X_sq :
    IsGrothendieckResidue w₂ (grothendieckResidue w₂) := by
  unfold grothendieckResidue
  rw [dif_pos existsUnique_X_sq]
  exact existsUnique_X_sq.exists.choose_spec

end Residue

section ResidueDegenerate

open MvPolynomial

local notation "E₀" => Submonoid.comap (constantCoeff : MvPolynomial Empty ℚ →+* ℚ)
  (IsUnit.submonoid ℚ)

/-- The constant term on `𝒪₀` with no variables. -/
def evalLocEmpty : Localization E₀ →ₐ[ℚ] ℚ :=
  IsLocalization.liftAlgHom (M := E₀) (f := aeval (0 : Empty → ℚ)) fun y => by
    simpa using (IsUnit.mem_submonoid_iff _).mp (Submonoid.mem_comap.mp y.2)

/-- The constant term on the Milnor algebra of `0` in no variables (which is `ℚ`). -/
def εEmpty : MilnorAlgebra (0 : MvPolynomial Empty ℚ) →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ _ evalLocEmpty fun a ha => RingHom.mem_ker.mp <|
    (Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact i.elim) ha

/-- `εEmpty` on the class of a polynomial is its constant coefficient. -/
lemma εEmpty_algebraMap (p : MvPolynomial Empty ℚ) :
    εEmpty (algebraMap (MvPolynomial Empty ℚ) (MilnorAlgebra (0 : MvPolynomial Empty ℚ)) p) =
      constantCoeff p := by
  show evalLocEmpty (algebraMap _ _ p) = _
  simp [evalLocEmpty]

/-- The Milnor algebra of `0` in no variables is `ℚ · 1`, with coordinate `εEmpty`. -/
lemma algebraMap_εEmpty (a : MilnorAlgebra (0 : MvPolynomial Empty ℚ)) :
    algebraMap ℚ _ (εEmpty a) = a := by
  have h : (Algebra.ofId ℚ (MilnorAlgebra (0 : MvPolynomial Empty ℚ))).comp εEmpty =
      AlgHom.id ℚ _ :=
    Ideal.Quotient.algHom_ext ℚ
      (Localization.algHom_ext E₀ (MvPolynomial.algHom_ext fun i => i.elim))
  exact AlgHom.congr_fun h a

/-- With no variables the residue condition reads `τ 1 = 1`: the Bezoutian is the empty matrix,
with determinant `1`. -/
theorem isGrothendieckResidue_empty_iff (τ : MilnorAlgebra (0 : MvPolynomial Empty ℚ) →ₗ[ℚ] ℚ) :
    IsGrothendieckResidue (0 : MvPolynomial Empty ℚ) τ ↔ τ 1 = 1 := by
  have key : ∀ D : Matrix Empty Empty (MvPolynomial (Empty ⊕ Empty) ℚ),
      algebraMap (MvPolynomial Empty ℚ) (MilnorAlgebra (0 : MvPolynomial Empty ℚ))
        ((AddMonoidAlgebra.coeff (sumAlgEquiv ℚ Empty Empty D.det)).sum fun m c =>
          τ (algebraMap (MvPolynomial Empty ℚ) (MilnorAlgebra (0 : MvPolynomial Empty ℚ))
            (monomial m 1)) • c) = algebraMap ℚ _ (τ 1) := by
    intro D
    rw [Matrix.det_isEmpty, map_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by rw [smul_zero]), monomial_zero', C_1, map_one,
      Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]
  constructor
  · rintro ⟨D, -, h1⟩
    have e := congrArg εEmpty ((key D).symm.trans h1)
    rwa [AlgHom.commutes, map_one εEmpty, Algebra.algebraMap_self, RingHom.id_apply] at e
  · intro h
    exact ⟨0, fun i => i.elim, by rw [key, h, map_one]⟩

/-- With no variables the residue trace is the identity of `ℚ`: its value at `1` is `1`. -/
theorem grothendieckResidue_empty_one : grothendieckResidue (0 : MvPolynomial Empty ℚ) 1 = 1 := by
  have hu : ∃! τ, IsGrothendieckResidue (0 : MvPolynomial Empty ℚ) τ :=
    ⟨εEmpty.toLinearMap, (isGrothendieckResidue_empty_iff _).mpr (map_one εEmpty),
      fun τ h => LinearMap.ext fun a => by
        rw [← algebraMap_εEmpty a, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
          (isGrothendieckResidue_empty_iff τ).mp h, AlgHom.toLinearMap_apply, map_one]⟩
  unfold grothendieckResidue
  rw [dif_pos hu]
  exact (isGrothendieckResidue_empty_iff _).mp hu.exists.choose_spec

/-- Evaluation at the origin on the Milnor algebra of `0` in one variable (`𝒪₀` itself). -/
def εZero : MilnorAlgebra (0 : MvPolynomial Unit ℚ) →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ _ evalLoc fun a ha => RingHom.mem_ker.mp <|
    (Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr <| by
      rintro _ ⟨⟨⟩, rfl⟩
      simp) ha

/-- Non-isolated critical point: `w = 0` in one variable has no Grothendieck residue form. The
only Bezoutian of `(∂w) = (0)` is `D = 0`, so the condition reads `0 = 1` in the nonzero
algebra `𝒪₀`. -/
theorem not_isGrothendieckResidue_zero_unit
    (τ : MilnorAlgebra (0 : MvPolynomial Unit ℚ) →ₗ[ℚ] ℚ) :
    ¬ IsGrothendieckResidue (0 : MvPolynomial Unit ℚ) τ := by
  rintro ⟨D, hD, h1⟩
  have hne : (X (Sum.inl ()) - X (Sum.inr ()) : MvPolynomial (Unit ⊕ Unit) ℚ) ≠ 0 :=
    sub_ne_zero.2 ((X_injective (σ := Unit ⊕ Unit) (R := ℚ)).ne (by simp))
  have hD0 : D () () = 0 := by
    have h := hD ()
    rw [map_zero, map_zero, map_zero, sub_zero, Finset.univ_unique, Finset.sum_singleton] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hne
  rw [Matrix.det_unique, show (default : Unit) = () from rfl, hD0, map_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index, map_zero] at h1
  have e := congrArg εZero h1
  rw [map_zero, map_one] at e
  exact zero_ne_one e

/-- Non-isolated critical point: the residue trace of `w = 0` in one variable is the junk
value `0`. -/
theorem grothendieckResidue_zero_unit : grothendieckResidue (0 : MvPolynomial Unit ℚ) = 0 := by
  unfold grothendieckResidue
  rw [dif_neg fun h => not_isGrothendieckResidue_zero_unit _ h.exists.choose_spec]

end ResidueDegenerate

end OpenClosedTraceSanity
