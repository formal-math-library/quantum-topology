/-
Tests for the reduced Kirby colour at `r = 2`.
-/
import Canon.CGP.KirbyColor
import Canon.CGP.ReducedKirbyColor
import Canon.Lemmas.CGP.KirbyColor
import Canon.Lemmas.CGP.ReducedKirbyColor
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective

/-!
# Tests for `CGP.reducedKirbyColor`

* The coefficient of `V_{α + 1}` in `Ω̃_α` is `i / (i^α - i^{-α})`, which is
  `1 / (2 sin (πα / 2))`; every other module has the coefficient `0`.
* Values: `Ω̃_1 = (1 / 2) V_2`, `Ω̃_{-1} = -(1 / 2) V_0`, `Ω̃_{1/2} = (√2 / 2) V_{3/2}`.
* The Kirby colour: `Ω_α = d(α - 1) V_{α - 1} + 2 Ω̃_α`, and the coefficient of `V_{α - 1}` in
  `Ω_α` is minus twice the coefficient of `V_{α + 1}` in `Ω̃_α`; so neither `Ω̃_α` nor `2 Ω̃_α` is
  `Ω_α`, for `α` not an integer.
* For `α` not an even integer exactly the module `V_{α + 1}` occurs; every module that occurs
  has the degree of `α` and is projective; for an even integer `α` the combination is zero.
* Changing `α` by `2`: the coefficient of `V_{α + 3}` in `Ω̃_{α + 2}` is minus that of `V_{α + 1}`
  in `Ω̃_α`, and for `α` not an even integer the two combinations are different.
* A sum over `Ω̃_α` is the value at `V_{α + 1}` with the coefficient `i / (i^α - i^{-α})`.
-/

namespace CGP

open Complex Finset QuantumGroup UnrolledSl2 CategoryTheory

/-! ### The coefficient -/

/-- Value. The coefficient of `V_{α + 1}` in `Ω̃_α` is `i / (i^α - i^{-α})`, where
`i^x = e^{iπx/2}`. -/
theorem reducedKirbyColor_apply_typicalModule (α : ℂ) :
    reducedKirbyColor α (typicalModule 2 (α + 1)) = I / (qPow 2 α - qPow 2 (-α)) := by
  unfold reducedKirbyColor
  rw [Finsupp.single_eq_same, modifiedDim_two_add_one]
  ring

/-- Value. The coefficient of `V_{α + 1}` in `Ω̃_α` is `1 / (2 sin (πα / 2))`. -/
theorem reducedKirbyColor_apply_typicalModule_eq_sin (α : ℂ) :
    reducedKirbyColor α (typicalModule 2 (α + 1)) = 1 / (2 * Complex.sin (Real.pi * α / 2)) := by
  rw [reducedKirbyColor_apply_typicalModule]
  have h : qPow 2 α - qPow 2 (-α) = 2 * I * Complex.sin (Real.pi * α / 2) := by
    unfold qPow
    rw [Complex.sin]
    have e1 : (Real.pi : ℂ) * I * α / ((2 : ℕ) : ℂ) = Real.pi * α / 2 * I := by push_cast; ring
    have e2 : (Real.pi : ℂ) * I * -α / ((2 : ℕ) : ℂ) = -(Real.pi * α / 2) * I := by
      push_cast; ring
    rw [e1, e2]
    have hI : I * I = -1 := I_mul_I
    linear_combination (-(Complex.exp (-(Real.pi * α / 2) * I)) +
      Complex.exp (Real.pi * α / 2 * I)) * hI
  rw [h]
  by_cases hs : Complex.sin (Real.pi * α / 2) = 0
  · simp [hs]
  · field_simp

/-- Every module other than `V_{α + 1}` has the coefficient `0` in `Ω̃_α`. -/
theorem reducedKirbyColor_apply_of_ne (α : ℂ) {U : WeightModuleB 2}
    (hU : U ≠ typicalModule 2 (α + 1)) : reducedKirbyColor α U = 0 := by
  unfold reducedKirbyColor
  exact Finsupp.single_eq_of_ne hU

/-! ### Values -/

/-- Value, the example of the source. `Ω̃_1 = (1 / 2) V_2`. -/
theorem reducedKirbyColor_one :
    reducedKirbyColor 1 = Finsupp.single (typicalModule 2 2) (1 / 2) := by
  have h : reducedKirbyColor 1 (typicalModule 2 (1 + 1)) = 1 / 2 := by
    rw [reducedKirbyColor_apply_typicalModule, qPow_two_one_eq_I, qPow_two_neg_one_eq_neg_I]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    field_simp
    ring
  unfold reducedKirbyColor at h ⊢
  rw [Finsupp.single_eq_same] at h
  rw [h]
  norm_num

/-- Value. `Ω̃_{-1} = -(1 / 2) V_0`. -/
theorem reducedKirbyColor_neg_one :
    reducedKirbyColor (-1) = Finsupp.single (typicalModule 2 0) (-(1 / 2)) := by
  have h : reducedKirbyColor (-1) (typicalModule 2 (-1 + 1)) = -(1 / 2) := by
    rw [reducedKirbyColor_apply_typicalModule, neg_neg, qPow_two_one_eq_I,
      qPow_two_neg_one_eq_neg_I]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    field_simp
    ring
  unfold reducedKirbyColor at h ⊢
  rw [Finsupp.single_eq_same] at h
  rw [h]
  norm_num

/-- Value. `Ω̃_{1/2} = (√2 / 2) V_{3/2}`. -/
theorem reducedKirbyColor_one_half :
    reducedKirbyColor (1 / 2) =
      Finsupp.single (typicalModule 2 (3 / 2)) ((Real.sqrt 2 : ℂ) / 2) := by
  have h : reducedKirbyColor (1 / 2) (typicalModule 2 (1 / 2 + 1)) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [reducedKirbyColor_apply_typicalModule_eq_sin]
    have e : (Real.pi : ℂ) * (1 / 2) / 2 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_sin, Real.sin_pi_div_four]
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h3 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h2
      norm_num at h2
    push_cast
    field_simp
    linear_combination -h2
  unfold reducedKirbyColor at h ⊢
  rw [Finsupp.single_eq_same] at h
  rw [h]
  norm_num

/-! ### The Kirby colour -/

/-- Property. At `r = 2` the Kirby colour is `Ω_α = d(α - 1) V_{α - 1} + 2 Ω̃_α`: the reduced
Kirby colour is half of the summand of the Kirby colour over the positive element of
`H_2 = {-1, 1}`. -/
theorem kirbyColor_two_eq_single_add_reducedKirbyColor (α : ℂ) :
    kirbyColor 2 α =
      Finsupp.single (typicalModule 2 (α - 1)) (modifiedDim 2 (α - 1)) +
        (2 : ℂ) • reducedKirbyColor α := by
  have hw : weightSet 2 = {-1, 1} := by decide
  unfold kirbyColor reducedKirbyColor
  rw [hw, Finset.sum_pair (by norm_num), Finsupp.smul_single, smul_eq_mul]
  have e1 : α + ((-1 : ℤ) : ℂ) = α - 1 := by push_cast; ring
  have e2 : α + ((1 : ℤ) : ℂ) = α + 1 := by push_cast; ring
  rw [e1, e2]
  congr 2
  ring

/-- Property. The coefficient of `V_{α - 1}` in the Kirby colour `Ω_α` at `r = 2` is minus
twice the coefficient of `V_{α + 1}` in `Ω̃_α`: `d(α - 1) = -d(α + 1)`. -/
theorem kirbyColor_two_apply_eq_neg_two_mul_reducedKirbyColor (α : ℂ) :
    kirbyColor 2 α (typicalModule 2 (α - 1)) =
      -2 * reducedKirbyColor α (typicalModule 2 (α + 1)) := by
  have hne : typicalModule 2 (α + 1) ≠ typicalModule 2 (α - 1) := fun h => by
    have h1 := typicalModule_injective two_ne_zero h
    have h2 : (2 : ℂ) = 0 := by linear_combination h1
    norm_num at h2
  rw [kirbyColor_two_eq_single_add_reducedKirbyColor, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, reducedKirbyColor_apply_of_ne α hne.symm,
    reducedKirbyColor_apply_typicalModule, modifiedDim_two_sub_one]
  ring

/-- The coefficient of `V_{α + 1}` in `Ω̃_α` is not zero, for `α` not an even integer. -/
theorem reducedKirbyColor_apply_typicalModule_ne_zero {α : ℂ} (hα : ∀ k : ℤ, α ≠ 2 * k) :
    reducedKirbyColor α (typicalModule 2 (α + 1)) ≠ 0 := by
  rw [reducedKirbyColor_apply_typicalModule]
  refine div_ne_zero I_ne_zero fun h => ?_
  obtain ⟨k, hk⟩ := (qPow_two_sub_qPow_two_neg_eq_zero_iff α).1 h
  exact hα k hk

/-- Non-example. For `α` not an integer the reduced Kirby colour `Ω̃_α` is not the Kirby colour
`Ω_α`, in which `V_{α - 1}` occurs. -/
theorem reducedKirbyColor_ne_kirbyColor {α : ℂ} (hα : ∀ k : ℤ, α ≠ k) :
    reducedKirbyColor α ≠ kirbyColor 2 α := by
  intro h
  have hne : typicalModule 2 (α - 1) ≠ typicalModule 2 (α + 1) := fun h => by
    have h1 := typicalModule_injective two_ne_zero h
    have h2 : (2 : ℂ) = 0 := by linear_combination -h1
    norm_num at h2
  have h1 := DFunLike.congr_fun h (typicalModule 2 (α - 1))
  rw [reducedKirbyColor_apply_of_ne α hne,
    kirbyColor_two_apply_eq_neg_two_mul_reducedKirbyColor] at h1
  have h2 := reducedKirbyColor_apply_typicalModule_ne_zero (α := α)
    fun k hk => hα (2 * k) (by rw [hk]; push_cast; ring)
  exact h2 (by linear_combination (1 / 2 : ℂ) * h1)

/-- Non-example. For `α` not an integer the half Kirby colour `2 Ω̃_α` is not the Kirby colour
`Ω_α` either. -/
theorem two_smul_reducedKirbyColor_ne_kirbyColor {α : ℂ} (hα : ∀ k : ℤ, α ≠ k) :
    (2 : ℂ) • reducedKirbyColor α ≠ kirbyColor 2 α := by
  intro h
  have hne : typicalModule 2 (α - 1) ≠ typicalModule 2 (α + 1) := fun h => by
    have h1 := typicalModule_injective two_ne_zero h
    have h2 : (2 : ℂ) = 0 := by linear_combination -h1
    norm_num at h2
  have h1 := DFunLike.congr_fun h (typicalModule 2 (α - 1))
  rw [Finsupp.smul_apply, reducedKirbyColor_apply_of_ne α hne,
    kirbyColor_two_apply_eq_neg_two_mul_reducedKirbyColor, smul_zero] at h1
  have h2 := reducedKirbyColor_apply_typicalModule_ne_zero (α := α)
    fun k hk => hα (2 * k) (by rw [hk]; push_cast; ring)
  exact h2 (by linear_combination (1 / 2 : ℂ) * h1)

/-! ### The modules that occur -/

/-- For `α` not an even integer exactly one module occurs in `Ω̃_α`, the module `V_{α + 1}`. -/
theorem support_reducedKirbyColor {α : ℂ} (hα : ∀ k : ℤ, α ≠ 2 * k) :
    (reducedKirbyColor α).support = {typicalModule 2 (α + 1)} := by
  classical
  ext U
  rw [Finsupp.mem_support_iff, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hU
    exact h (reducedKirbyColor_apply_of_ne α hU)
  · rintro rfl
    exact reducedKirbyColor_apply_typicalModule_ne_zero hα

/-- Outside the source's range: for an even integer `α` the combination `Ω̃_α` is zero. -/
theorem reducedKirbyColor_two_mul_intCast (k : ℤ) : reducedKirbyColor (2 * k) = 0 := by
  classical
  ext U
  by_cases hU : U = typicalModule 2 (2 * (k : ℂ) + 1)
  · rw [hU, reducedKirbyColor_apply_typicalModule,
      (qPow_two_sub_qPow_two_neg_eq_zero_iff _).2 ⟨k, rfl⟩, div_zero]
    rfl
  · rw [reducedKirbyColor_apply_of_ne _ hU]
    rfl

/-- Property. Every module that occurs in `Ω̃_α` has the degree of `α` in `ℂ/2ℤ`. -/
theorem hasDegree_of_mem_support_reducedKirbyColor (α : ℂ) {U : WeightModuleB 2}
    (hU : U ∈ (reducedKirbyColor α).support) :
    WeightModuleB.hasDegree 2 (QuotientAddGroup.mk α) U := by
  rw [Finsupp.mem_support_iff] at hU
  have hU' : U = typicalModule 2 (α + 1) := by
    by_contra h
    exact hU (reducedKirbyColor_apply_of_ne α h)
  rw [hU', hasDegree_typicalModule_iff, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨1, ?_⟩
  rw [one_zsmul]
  push_cast
  ring

/-- Property. Every module that occurs in `Ω̃_α` is projective. -/
theorem projective_of_mem_support_reducedKirbyColor (α : ℂ) {U : WeightModuleB 2}
    (hU : U ∈ (reducedKirbyColor α).support) : Projective U := by
  rw [Finsupp.mem_support_iff] at hU
  have hU' : U = typicalModule 2 (α + 1) := by
    by_contra h
    exact hU (reducedKirbyColor_apply_of_ne α h)
  rw [hU']
  refine WeightModuleB.projective_typicalModule ?_
  by_cases hint : ∃ m : ℤ, α = m
  · obtain ⟨m, rfl⟩ := hint
    rcases Int.even_or_odd' m with ⟨c, hc | hc⟩
    · exfalso
      apply hU
      have e : ((m : ℤ) : ℂ) = 2 * (c : ℂ) := by rw [hc]; push_cast; ring
      rw [e, reducedKirbyColor_two_mul_intCast c]
      rfl
    · refine Or.inr ⟨c + 1, ?_⟩
      rw [hc]
      push_cast
      ring
  · refine Or.inl fun a ha => hint ⟨a - 1, ?_⟩
    push_cast
    linear_combination ha

/-! ### Changing `α` by `2` -/

/-- Property. The coefficient of `V_{α + 3}` in `Ω̃_{α + 2}` is minus the coefficient of
`V_{α + 1}` in `Ω̃_α`: `d(β + 2) = -d(β)`. -/
theorem reducedKirbyColor_add_two_apply (α : ℂ) :
    reducedKirbyColor (α + 2) (typicalModule 2 (α + 3)) =
      -reducedKirbyColor α (typicalModule 2 (α + 1)) := by
  have h := reducedKirbyColor_apply_typicalModule (α + 2)
  rw [show α + 2 + 1 = α + 3 by ring] at h
  rw [h, reducedKirbyColor_apply_typicalModule]
  have e1 : qPow 2 (α + 2) = -qPow 2 α := by
    have := qPow_add_cast_self (r := 2) α two_ne_zero
    rwa [Nat.cast_ofNat] at this
  have e2 : qPow 2 (-(α + 2)) = -qPow 2 (-α) := by
    have := qPow_add_cast_self (r := 2) (-(α + 2)) two_ne_zero
    rw [show -(α + 2) + ((2 : ℕ) : ℂ) = -α by push_cast; ring] at this
    rw [this, neg_neg]
  rw [e1, e2, ← neg_sub', div_neg]

/-- Non-example. For `α` not an even integer the reduced Kirby colours `Ω̃_{α + 2}` and `Ω̃_α`,
of the same degree, are different combinations. -/
theorem reducedKirbyColor_add_two_ne {α : ℂ} (hα : ∀ k : ℤ, α ≠ 2 * k) :
    reducedKirbyColor (α + 2) ≠ reducedKirbyColor α := by
  intro h
  have hne : typicalModule 2 (α + 1) ≠ typicalModule 2 (α + 2 + 1) := fun h => by
    have h1 := typicalModule_injective two_ne_zero h
    have h2 : (2 : ℂ) = 0 := by linear_combination -h1
    norm_num at h2
  have h1 := DFunLike.congr_fun h (typicalModule 2 (α + 1))
  rw [reducedKirbyColor_apply_of_ne (α + 2) hne] at h1
  exact reducedKirbyColor_apply_typicalModule_ne_zero hα h1.symm

/-! ### Sums -/

/-- Property, how the colour is used. A sum over `Ω̃_α` of a function that vanishes at the
coefficient `0` is its value at the module `V_{α + 1}` with the coefficient
`i / (i^α - i^{-α})`: colouring a component of a link by `Ω̃_α` multiplies the value for the
colour `V_{α + 1}` by this number. -/
theorem reducedKirbyColor_sum (α : ℂ) {N : Type*} [AddCommMonoid N]
    (h : WeightModuleB 2 → ℂ → N) (h0 : ∀ U, h U 0 = 0) :
    (reducedKirbyColor α).sum h =
      h (typicalModule 2 (α + 1)) (I / (qPow 2 α - qPow 2 (-α))) := by
  rw [← reducedKirbyColor_apply_typicalModule]
  unfold reducedKirbyColor
  rw [Finsupp.sum_single_index (h0 _), Finsupp.single_eq_same]

end CGP
