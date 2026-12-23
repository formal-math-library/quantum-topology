/-
Function fields of the character variety of the infinite cyclic group and of its curve of
diagonal representations.
-/
import Canon.Lemmas.AlgebraicSet.LineCurve
import Canon.Lemmas.CharacterVariety.CyclicDiagonal

/-!
# Function fields for the infinite cyclic group

For the infinite cyclic group `Multiplicative ℤ` with generator `t = Multiplicative.ofAdd 1`:

* the function field of the curve of all characters is the field of rational functions in the
  coordinate `x`, the trace function of `t` (`CharacterVariety.Cyclic.ratFuncEquivCurve`);
* the function field of the curve of diagonal representations is the field of rational
  functions in `u`, the upper left entry of the image of `t`
  (`CharacterVariety.Cyclic.ratFuncEquivDiag`); on this curve the image of `t ^ n` is the
  diagonal matrix with entries `u ^ n` and `u ^ (-n)`;
* the pull-back of `p(x)` along the character map is `p(u + u⁻¹)`
  (`CharacterVariety.Cyclic.algebraMap_pullback`).
-/

namespace CharacterVariety.Cyclic

open Polynomial AlgebraicSet Matrix

/-- A polynomial in the coordinate that vanishes at every character of the infinite cyclic
group is zero. -/
theorem eq_zero_of_polyHom_apply_eq_zero (p : ℂ[X])
    (h : ∀ χ ∈ curve.carrier, (polyHom p : characterSet (Multiplicative ℤ) → ℂ) χ = 0) :
    p = 0 :=
  Polynomial.funext fun c => by
    have h1 := h (evalT.symm c) trivial
    simpa [polyHom_apply, ← evalT_apply] using h1

/-- Every regular function on the set of characters of the infinite cyclic group is a
polynomial in the coordinate. -/
theorem exists_polyHom_mul_eq (f : characterCoordinateRing (Multiplicative ℤ)) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ χ ∈ curve.carrier,
      (polyHom q : characterSet (Multiplicative ℤ) → ℂ) χ *
          (f : characterSet (Multiplicative ℤ) → ℂ) χ =
        (polyHom p : characterSet (Multiplicative ℤ) → ℂ) χ := by
  obtain ⟨p, rfl⟩ := polyHom_surjective f
  exact ⟨p, 1, one_ne_zero, fun χ _ => by simp⟩

/-- The function field of the curve of all characters of the infinite cyclic group is the
field of rational functions in the coordinate. -/
noncomputable def ratFuncEquivCurve : RatFunc ℂ ≃ₐ[ℂ] curve.functionField :=
  curve.ratFuncEquiv polyHom eq_zero_of_polyHom_apply_eq_zero exists_polyHom_mul_eq

/-- On polynomials, the identification of the function field is restriction of the regular
function attached to the polynomial. -/
theorem ratFuncEquivCurve_algebraMap (p : ℂ[X]) :
    ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap (characterCoordinateRing (Multiplicative ℤ)) curve.functionField (polyHom p) :=
  curve.ratFuncEquiv_algebraMap polyHom eq_zero_of_polyHom_apply_eq_zero exists_polyHom_mul_eq p

/-- The variable corresponds to the coordinate function. -/
theorem ratFuncEquivCurve_X :
    ratFuncEquivCurve RatFunc.X =
      algebraMap (characterCoordinateRing (Multiplicative ℤ)) curve.functionField coordinate := by
  rw [← RatFunc.algebraMap_X, ratFuncEquivCurve_algebraMap]
  simp [polyHom]

/-- Two regular functions define the same rational function on the curve of diagonal
representations exactly when they agree at every `diag u`. -/
theorem algebraMap_diagCurve_eq_iff (f g : coordinateRing (Multiplicative ℤ)) :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField f =
        algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField g ↔
      ∀ u : ℂˣ, (f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) (diag u) =
        (g : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) (diag u) := by
  rw [← sub_eq_zero, ← map_sub, Curve.algebraMap_functionField_eq_zero_iff, diagCurve_carrier,
    diagSet, Set.forall_mem_range]
  simp [sub_eq_zero]

/-- The value at a representation of a polynomial in a regular function is the value of the
polynomial at the value of the function. -/
theorem aeval_coordinateRing_apply (f : coordinateRing (Multiplicative ℤ)) (p : ℂ[X])
    (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) :
    (aeval f p : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
      p.eval ((f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ) := by
  have h := aeval_algHom_apply
    ((Pi.evalAlgHom ℂ (fun _ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ => ℂ) ρ).comp
      (coordinateRing (Multiplicative ℤ)).val) f p
  rw [coe_aeval_eq_eval] at h
  exact h.symm

/-- The upper left entry of the image of `g` under `diag u` is the corresponding power of
`u`. -/
theorem entry_zero_zero_diag_apply (g : Multiplicative ℤ) (u : ℂˣ) :
    (entry g 0 0 : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) (diag u) =
      ((u ^ Multiplicative.toAdd g : ℂˣ) : ℂ) := by
  rw [entry_apply, coe_diag]
  simp

/-- The upper left entry of the image of the generator under `diag u` is `u`. -/
theorem entry_zero_zero_diag (u : ℂˣ) :
    (entry (Multiplicative.ofAdd 1) 0 0 :
      (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) (diag u) = (u : ℂ) := by
  rw [entry_apply, diag_ofAdd_one, coe_unitsDiag]
  simp

/-- The value at `diag u` of a polynomial in the upper left entry function of the generator is
the value of the polynomial at `u`. -/
theorem aeval_entry_apply (p : ℂ[X]) (u : ℂˣ) :
    (aeval (entry (Multiplicative.ofAdd 1) 0 0) p :
      (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) (diag u) = p.eval (u : ℂ) := by
  rw [aeval_coordinateRing_apply, entry_zero_zero_diag]

/-- A polynomial in the upper left entry of the image of the generator that vanishes on the
curve of diagonal representations is zero. -/
theorem eq_zero_of_aeval_entry_apply_eq_zero (p : ℂ[X])
    (h : ∀ ρ ∈ diagCurve.carrier, (aeval (entry (Multiplicative.ofAdd 1) 0 0) p :
      (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ = 0) : p = 0 := by
  have h0 : p * X = 0 := Polynomial.funext fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · have h1 := h (diag (Units.mk0 c hc)) ⟨_, rfl⟩
      rw [aeval_entry_apply] at h1
      simpa using Or.inl h1
  exact (mul_eq_zero.1 h0).resolve_right X_ne_zero

/-- On the curve of diagonal representations every regular function is a quotient of two
polynomials in the upper left entry of the image of the generator, the denominator being a
power of that entry. -/
theorem exists_aeval_entry_mul_eq (f : coordinateRing (Multiplicative ℤ)) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ ρ ∈ diagCurve.carrier,
      (aeval (entry (Multiplicative.ofAdd 1) 0 0) q :
          (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ *
          (f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
        (aeval (entry (Multiplicative.ofAdd 1) 0 0) p :
          (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ := by
  obtain ⟨p, n, h⟩ := exists_laurent f.2
  refine ⟨p, X ^ n, pow_ne_zero n X_ne_zero, ?_⟩
  rintro _ ⟨u, rfl⟩
  rw [aeval_entry_apply, aeval_entry_apply, ← h u]
  simp [mul_comm]

/-- The function field of the curve of diagonal representations of the infinite cyclic group
is the field of rational functions in the upper left entry of the image of the generator. -/
noncomputable def ratFuncEquivDiag : RatFunc ℂ ≃ₐ[ℂ] diagCurve.functionField :=
  diagCurve.ratFuncEquiv (aeval (entry (Multiplicative.ofAdd 1) 0 0))
    eq_zero_of_aeval_entry_apply_eq_zero exists_aeval_entry_mul_eq

/-- On polynomials, the identification of the function field of the diagonal curve is
restriction of the polynomial in the upper left entry function. -/
theorem ratFuncEquivDiag_algebraMap (p : ℂ[X]) :
    ratFuncEquivDiag (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (aeval (entry (Multiplicative.ofAdd 1) 0 0) p) :=
  diagCurve.ratFuncEquiv_algebraMap (aeval (entry (Multiplicative.ofAdd 1) 0 0))
    eq_zero_of_aeval_entry_apply_eq_zero exists_aeval_entry_mul_eq p

/-- The variable corresponds to the upper left entry of the image of the generator. -/
theorem ratFuncEquivDiag_X :
    ratFuncEquivDiag RatFunc.X =
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 0 0) := by
  rw [← RatFunc.algebraMap_X, ratFuncEquivDiag_algebraMap, aeval_X]

/-- The upper left entry of the image of the generator is a nonzero rational function on the
curve of diagonal representations. -/
theorem algebraMap_entry_zero_zero_ne_zero :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
      (entry (Multiplicative.ofAdd 1) 0 0) ≠ 0 := by
  rw [← ratFuncEquivDiag_X]
  exact (map_ne_zero_iff _ ratFuncEquivDiag.injective).2 RatFunc.X_ne_zero

/-- On the curve of diagonal representations, the upper left entry of the image of the
`n`-th power of the generator is the `n`-th power of that of the generator. -/
theorem algebraMap_entry_zero_zero (g : Multiplicative ℤ) :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField (entry g 0 0) =
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 0 0) ^ Multiplicative.toAdd g := by
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (Multiplicative.toAdd g)
  · rw [hk, zpow_natCast, ← map_pow, algebraMap_diagCurve_eq_iff]
    intro u
    simp [entry_apply, coe_diag, hk]
  · rw [hk, zpow_neg, zpow_natCast]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_pow, ← map_mul, ← map_one
      (algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField),
      algebraMap_diagCurve_eq_iff]
    intro u
    rw [MulMemClass.coe_mul, Pi.mul_apply, SubmonoidClass.coe_pow, Pi.pow_apply,
      entry_zero_zero_diag, entry_zero_zero_diag_apply, hk, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul]
    simp

/-- On the curve of diagonal representations, the lower right entry of the image of `g` is the
upper left entry of the image of `g⁻¹`. -/
theorem algebraMap_entry_one_one (g : Multiplicative ℤ) :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField (entry g 1 1) =
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 0 0) ^ (-Multiplicative.toAdd g) := by
  have h : algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField (entry g 1 1) =
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry g⁻¹ 0 0) := by
    rw [algebraMap_diagCurve_eq_iff]
    intro u
    simp [entry_apply, coe_diag]
  rw [h, algebraMap_entry_zero_zero, toAdd_inv]

/-- On the curve of diagonal representations the upper right entries vanish. -/
theorem algebraMap_entry_zero_one (g : Multiplicative ℤ) :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField (entry g 0 1) = 0 := by
  rw [← map_zero (algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField),
    algebraMap_diagCurve_eq_iff]
  intro u
  simp [entry_apply, coe_diag]

/-- On the curve of diagonal representations the lower left entries vanish. -/
theorem algebraMap_entry_one_zero (g : Multiplicative ℤ) :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField (entry g 1 0) = 0 := by
  rw [← map_zero (algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField),
    algebraMap_diagCurve_eq_iff]
  intro u
  simp [entry_apply, coe_diag]

/-- The pull-back to the curve of diagonal representations of the regular function `p(x)` on
the set of characters, `x` the coordinate, is `p(u + u⁻¹)`, where `u` is the upper left entry
of the image of the generator. -/
theorem algebraMap_pullback (p : ℂ[X]) (g : coordinateRing (Multiplicative ℤ))
    (hg : ∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
      (g : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
        (polyEquiv p : characterSet (Multiplicative ℤ) → ℂ) (characterMapB ρ)) :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField g =
      aeval (algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
          (entry (Multiplicative.ofAdd 1) 0 0) +
        (algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
          (entry (Multiplicative.ofAdd 1) 0 0))⁻¹) p := by
  have h1 : (algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
      (entry (Multiplicative.ofAdd 1) 0 0))⁻¹ =
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 1 1) := by
    rw [algebraMap_entry_one_one, toAdd_ofAdd, zpow_neg, zpow_one]
  rw [h1, ← map_add, aeval_algebraMap_apply, algebraMap_diagCurve_eq_iff]
  intro u
  rw [hg, polyEquiv_apply, aeval_coordinateRing_apply]
  simp [characterMapB, character, entry_apply, Matrix.trace_fin_two]

end CharacterVariety.Cyclic
