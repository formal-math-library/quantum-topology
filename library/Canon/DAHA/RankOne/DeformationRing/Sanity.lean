import Canon.DAHA.RankOne.DeformationRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Cardinality

/-!
# Tests for the ring of the deformation parameter

* `t + t⁻¹` is invertible, `t - 1`, `t - 2` and `t - t⁻¹` are not, and `t ≠ 1`.
* The evaluation at `1` sends `t + t⁻¹` to `2`; evaluation is possible exactly at the values `z ≠ 0`
  with `z + z⁻¹ ≠ 0`.
* The denominator has value `z + z⁻¹` at `z`, is symmetric, and is neither zero nor a unit.
* The Laurent polynomials embed in the ring, and `t - 1` generates the kernel of the evaluation at
  `1`.
* The rings of one and two parameters have a unit that is no scalar.
-/

noncomputable section

namespace DeformationRingSanity

open DAHA.RankOne LaurentPolynomial

/-- The evaluation of the deformation parameter at `z`, for `z + z⁻¹ ≠ 0`. -/
def evalAt (z : ℂˣ) (hz : (z : ℂ) + ↑z⁻¹ ≠ 0) : DeformationRing →+* ℂ :=
  IsLocalization.Away.lift (T 1 + T (-1) : ℂ[T;T⁻¹])
    (g := LaurentPolynomial.eval₂ (RingHom.id ℂ) z)
    (by simpa [zpow_neg] using hz)

theorem evalAt_parameter (z : ℂˣ) (hz : (z : ℂ) + ↑z⁻¹ ≠ 0) :
    evalAt z hz (parameter : DeformationRing) = z := by
  rw [coe_parameter, evalAt, IsLocalization.Away.lift_eq]
  simp

theorem evalAt_inv (z : ℂˣ) (hz : (z : ℂ) + ↑z⁻¹ ≠ 0) :
    evalAt z hz ((parameter⁻¹ : DeformationRingˣ) : DeformationRing) = (z : ℂ)⁻¹ := by
  rw [coe_parameter_inv, evalAt, IsLocalization.Away.lift_eq]
  simp

theorem isUnit_add_inv : IsUnit ((parameter : DeformationRing) + ↑parameter⁻¹) :=
  isUnit_parameter_add_inv

/-- The value `2` of the parameter is allowed. -/
theorem not_isUnit_sub_two :
    ¬ IsUnit ((parameter : DeformationRing) - algebraMap ℂ DeformationRing 2) := by
  intro h
  have hz : ((Units.mk0 2 two_ne_zero : ℂˣ) : ℂ) + ↑(Units.mk0 2 two_ne_zero : ℂˣ)⁻¹ ≠ 0 := by
    norm_num
  have h2 := h.map (evalAt _ hz)
  rw [map_sub, evalAt_parameter, IsScalarTower.algebraMap_apply ℂ ℂ[T;T⁻¹] DeformationRing,
    evalAt, IsLocalization.Away.lift_eq] at h2
  simp at h2

/-- The value `1` of the parameter is allowed. -/
theorem not_isUnit_sub_one : ¬ IsUnit ((parameter : DeformationRing) - 1) := by
  intro h
  simpa [evalOne_parameter] using h.map evalOne

theorem parameter_ne_one : parameter ≠ 1 := by
  intro h
  have hz : ((Units.mk0 2 two_ne_zero : ℂˣ) : ℂ) + ↑(Units.mk0 2 two_ne_zero : ℂˣ)⁻¹ ≠ 0 := by
    norm_num
  have h2 := evalAt_parameter _ hz
  rw [h] at h2
  simp at h2

theorem not_isUnit_sub_inv : ¬ IsUnit ((parameter : DeformationRing) - ↑parameter⁻¹) := by
  intro h
  have h1 := h.map evalOne
  rw [map_sub, evalOne_parameter, coe_parameter_inv, evalOne,
    IsLocalization.Away.lift_eq] at h1
  simp at h1

theorem evalOne_add_inv :
    evalOne ((parameter : DeformationRing) + ↑parameter⁻¹) = 2 := by
  rw [map_add, evalOne_parameter, coe_parameter_inv, evalOne, IsLocalization.Away.lift_eq]
  simp [one_add_one_eq_two]

/-- Exactly the values `z` with `z + z⁻¹ ≠ 0` are possible for the parameter: nothing is inverted
beyond `t` and `t + t⁻¹`. -/
theorem exists_eval_iff (z : ℂ) :
    (∃ f : DeformationRing →ₐ[ℂ] ℂ, f (parameter : DeformationRing) = z) ↔
      z ≠ 0 ∧ z + z⁻¹ ≠ 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    have h := parameter.isUnit.map f
    refine ⟨h.ne_zero, ?_⟩
    have h' := (isUnit_parameter_add_inv.map f).ne_zero
    rw [map_add] at h'
    have e : f ((parameter⁻¹ : DeformationRingˣ) : DeformationRing) =
        (f (parameter : DeformationRing))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])
    rwa [e] at h'
  · rintro ⟨h0, hz⟩
    let g : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ :=
      { LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z h0) with
        commutes' := fun c => by
          change LaurentPolynomial.eval₂ (RingHom.id ℂ) _ (algebraMap ℂ ℂ[T;T⁻¹] c) = c
          rw [← LaurentPolynomial.C_eq_algebraMap]
          simp }
    have hg : IsUnit (g deformationDenominator) := by
      change IsUnit (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z h0) _)
      simpa [deformationDenominator] using hz
    refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers deformationDenominator) (f := g)
      fun y => ?_, ?_⟩
    · obtain ⟨_, n, rfl⟩ := y
      simpa using hg.pow n
    · rw [coe_parameter, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      change LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z h0) (T 1) = z
      simp

/-- The denominator takes the value `z + z⁻¹` at `z`: so `2` at `1`, and `0` exactly at `± i`. -/
theorem deformationDenominator_eval (z : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) z deformationDenominator = (z : ℂ) + (z : ℂ)⁻¹ := by
  simp [deformationDenominator]

theorem deformationDenominator_ne_zero : deformationDenominator ≠ 0 := by
  intro h
  have h2 := deformationDenominator_eval 1
  rw [h, map_zero] at h2
  norm_num at h2

theorem not_isUnit_deformationDenominator : ¬ IsUnit deformationDenominator := by
  intro h
  have h2 := h.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 Complex.I Complex.I_ne_zero))
  rw [deformationDenominator_eval] at h2
  simp [Complex.inv_I] at h2

/-- It is invariant under `t ↦ t⁻¹`. -/
theorem invert_deformationDenominator :
    LaurentPolynomial.invert deformationDenominator = deformationDenominator := by
  simp [deformationDenominator, add_comm]

/-- The Laurent polynomials embed: inverting `t + t⁻¹` identifies no two of them. -/
theorem injective_algebraMap : Function.Injective (algebraMap ℂ[T;T⁻¹] DeformationRing) :=
  IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors deformationDenominator_ne_zero)

/-- The kernel of the evaluation at `t = 1` is the ideal generated by `t - 1`. -/
theorem ker_evalOne : RingHom.ker evalOne = Ideal.span {(parameter : DeformationRing) - 1} := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers deformationDenominator) x
    obtain ⟨m, p, hp⟩ := exists_T_pow a
    rw [RingHom.mem_ker, evalOne, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec,
      mul_zero] at hx
    have h1 : Polynomial.IsRoot p 1 := by
      have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) hp
      rw [map_mul, hx, zero_mul, eval₂_toLaurent] at h
      simpa [Polynomial.IsRoot, Polynomial.eval₂_id] using h
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h1
    have ha : a = (T 1 - 1) * (q.toLaurent * T (-m)) := by
      calc a = a * T m * T (-m) := by rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
        _ = _ := by rw [← hp, map_mul, mul_assoc]; simp
    rw [Ideal.mem_span_singleton, IsLocalization.mk'_eq_mul_mk'_one, ha, map_mul, map_sub, map_one,
      ← coe_parameter, mul_assoc]
    exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, evalOne_parameter, map_one,
      sub_self]

theorem oneParameter_exists_unit_not_scalar :
    ∃ u : OneParameterRingˣ, (u : OneParameterRing) ∉
      Set.range (algebraMap ℂ[T;T⁻¹] OneParameterRing) := by
  refine ⟨(isUnit_T (R := ℂ[T;T⁻¹]) 1).unit, ?_⟩
  rintro ⟨c, hc⟩
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ[T;T⁻¹]) 1) hc
  have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ[T;T⁻¹]) (isUnit_T 1).unit) hc
  rw [← LaurentPolynomial.C_eq_algebraMap] at h1 h2
  simp at h1 h2
  have h3 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero))
    (h1.symm.trans h2)
  simp at h3

theorem twoParameter_exists_unit_not_scalar :
    ∃ u : TwoParameterRingˣ, (u : TwoParameterRing) ∉
      Set.range (algebraMap ℂ[T;T⁻¹] TwoParameterRing) := by
  refine ⟨⟨AddMonoidAlgebra.single (1, 0) 1, AddMonoidAlgebra.single (-1, 0) 1,
    by rw [AddMonoidAlgebra.single_mul_single]; simp [Prod.mk_zero_zero]; rfl,
    by rw [AddMonoidAlgebra.single_mul_single]; simp [Prod.mk_zero_zero]; rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h := congrArg (fun f : TwoParameterRing => f.coeff (1, 0)) hc
  simp [Prod.ext_iff] at h

/-- Both parameters are invertible. -/
theorem twoParameter_isUnit : IsUnit (AddMonoidAlgebra.single (1, 0) 1 : TwoParameterRing) ∧
    IsUnit (AddMonoidAlgebra.single (0, 1) 1 : TwoParameterRing) :=
  ⟨.of_mul_eq_one (AddMonoidAlgebra.single (-1, 0) 1)
      (by rw [AddMonoidAlgebra.single_mul_single]; simp [Prod.mk_zero_zero]; rfl),
    .of_mul_eq_one (AddMonoidAlgebra.single (0, -1) 1)
      (by rw [AddMonoidAlgebra.single_mul_single]; simp [Prod.mk_zero_zero]; rfl)⟩

/-- Evaluation of both variables: `q ↦ a` and `t ↦ b`, for any nonzero values. -/
theorem oneParameter_exists_eval (a b : ℂˣ) :
    ∃ f : OneParameterRing →+* ℂ, f (T 1) = b ∧ f (LaurentPolynomial.C (T 1)) = a ∧
      ∀ c : ℂ, f (LaurentPolynomial.C (LaurentPolynomial.C c)) = c :=
  ⟨LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) a) b, by simp, by simp, by simp⟩

/-- The monomials `q ^ i t ^ j` are distinct: their coefficients in `q` and `t`. -/
theorem oneParameter_monomial_coeff (i j i' j' : ℤ) :
    ((LaurentPolynomial.C (T i) * T j : OneParameterRing).coeff j').coeff i' =
      if i = i' ∧ j = j' then (1 : ℂ) else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  by_cases hj : j = j'
  · subst hj
    rw [Finsupp.single_eq_same, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    simp only [and_true]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hj), AddMonoidAlgebra.coeff_zero]
    simp [hj]

/-- The three variables are independent: the evaluations at all nonzero values, among them the
point `t₁ = t₂ = 1`. -/
theorem twoParameter_exists_eval (a b : (ℂ[T;T⁻¹])ˣ) :
    ∃ f : TwoParameterRing →ₐ[ℂ[T;T⁻¹]] ℂ[T;T⁻¹],
      f (AddMonoidAlgebra.single (1, 0) 1) = a ∧ f (AddMonoidAlgebra.single (0, 1) 1) = b :=
  ⟨AddMonoidAlgebra.lift ℂ[T;T⁻¹] ℂ[T;T⁻¹] (ℤ × ℤ)
    { toFun := fun v => ((a ^ v.toAdd.1 * b ^ v.toAdd.2 : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹])
      map_one' := by simp
      map_mul' := fun u v => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, ← Units.val_mul]
        exact congrArg Units.val (mul_mul_mul_comm _ _ _ _) }, by simp, by simp⟩

/-- The first parameter is not the second. -/
theorem twoParameter_ne : (AddMonoidAlgebra.single (1, 0) 1 : TwoParameterRing) ≠
    AddMonoidAlgebra.single (0, 1) 1 := by
  intro h
  simpa [Prod.ext_iff] using congrArg (fun f : TwoParameterRing => f.coeff (1, 0)) h

/-- The coefficients are complex numbers, not integers: the ring of one parameter is
uncountable. -/
theorem oneParameter_not_countable : ¬ Countable OneParameterRing := by
  intro h
  exact not_countable_complex (Set.countable_univ_iff.2 (Function.Injective.countable
    (f := fun c : ℂ => (LaurentPolynomial.C (LaurentPolynomial.C c) : OneParameterRing))
    fun a b hab => by
      simpa using congrArg (fun f : OneParameterRing => (f.coeff 0).coeff 0) hab))

/-- The coefficients are complex numbers, not integers: the ring of two parameters is
uncountable. -/
theorem twoParameter_not_countable : ¬ Countable TwoParameterRing := by
  intro h
  exact not_countable_complex (Set.countable_univ_iff.2 (Function.Injective.countable
    (f := fun c : ℂ => (AddMonoidAlgebra.single (0, 0) (LaurentPolynomial.C c) : TwoParameterRing))
    fun a b hab => by
      simpa using congrArg (fun f : TwoParameterRing => (f.coeff (0, 0)).coeff 0) hab))

end DeformationRingSanity

end
