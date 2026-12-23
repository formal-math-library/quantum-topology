/-
Function fields of the curve of representations `t ↦ diag(u, u⁻¹, 1)` of the infinite cyclic
group in `SL₃(ℂ)` and of its curve of characters; the points of the first over the point at
infinity of the second.
-/
import Canon.Lemmas.AlgebraicSet.FunctionField
import Canon.Lemmas.AlgebraicSet.LineCurve
import Canon.Lemmas.CharacterVariety.CyclicLift
import Canon.Lemmas.CharacterVariety.CyclicThreeCharacter

/-!
# Lifting the point at infinity for the infinite cyclic group in `SL₃(ℂ)`

For the infinite cyclic group `Multiplicative ℤ` with generator `t = Multiplicative.ofAdd 1`,
let `diagCurve` be the curve of the representations `t ↦ diag(u, u⁻¹, 1)` in `SL₃(ℂ)` and
`curve` the curve of their characters (see `Canon.Lemmas.CharacterVariety.CyclicThree` and
`Canon.Lemmas.CharacterVariety.CyclicThreeCharacter`).

* The function field of `curve` is the field of rational functions in the coordinate `x`, the
  trace function of `t` (`CharacterVariety.CyclicThree.ratFuncEquivCurve`).
* The function field of `diagCurve` is the field of rational functions in `u`, the upper left
  entry of the image of `t` (`CharacterVariety.CyclicThree.ratFuncEquivDiag`).
* The character map induces `x ↦ u + u⁻¹ + 1`
  (`CharacterVariety.CyclicThree.functionFieldMap_X`).
* The point `x = ∞` is an ideal point of `curve`; the points `u = 0` and `u = ∞` of
  `diagCurve` are ideal points and lie over it, so each is a lift of it
  (`CharacterVariety.CyclicThree.isLift_zero`, `CharacterVariety.CyclicThree.isLift_infty`);
  a point `u = a` with `a ≠ 0` is not an ideal point and does not lie over it
  (`CharacterVariety.CyclicThree.not_isLift_at`): it lies over the point `x = a + a⁻¹ + 1`
  (`CharacterVariety.CyclicThree.liesOver_at_iff`).
* These are all: `curve` has one ideal point, `diagCurve` has two, and they are the lifts of
  the first (`CharacterVariety.CyclicThree.isIdealPoint_curve_iff`,
  `CharacterVariety.CyclicThree.isIdealPoint_diagCurve_iff`,
  `CharacterVariety.CyclicThree.isLift_iff`).
-/

namespace CharacterVariety.CyclicThree

open Polynomial AlgebraicSet Matrix

/-! ### The function field of the curve of characters -/

/-- A polynomial in the coordinate that vanishes at every character of the curve is zero. -/
theorem eq_zero_of_aeval_coordinate_apply_eq_zero (p : ℂ[X])
    (h : ∀ χ ∈ curve.carrier,
      (aeval coordinate p : characterSetSL 3 (Multiplicative ℤ) → ℂ) χ = 0) : p = 0 :=
  Polynomial.funext fun c => by
    obtain ⟨u, hu⟩ := exists_characterSL_diag_eq c
    have h1 := h (characterMapSL (diag u)) ((mem_charSet_iff _).2 ⟨u, rfl⟩)
    have h2 : (characterMapSL (diag u)).1 (Multiplicative.ofAdd 1) = c := hu
    rw [aeval_coordinate_apply, h2] at h1
    simpa using h1

/-- On the curve of characters every regular function is a polynomial in the coordinate. -/
theorem exists_aeval_coordinate_mul_eq (f : characterCoordinateRingSL 3 (Multiplicative ℤ)) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ χ ∈ curve.carrier,
      (aeval coordinate q : characterSetSL 3 (Multiplicative ℤ) → ℂ) χ *
          (f : characterSetSL 3 (Multiplicative ℤ) → ℂ) χ =
        (aeval coordinate p : characterSetSL 3 (Multiplicative ℤ) → ℂ) χ := by
  obtain ⟨p, hp⟩ := exists_polynomial f
  refine ⟨p, 1, one_ne_zero, fun χ hχ => ?_⟩
  rw [aeval_coordinate_apply, aeval_coordinate_apply, hp χ hχ, eval_one, one_mul]

/-- The function field of the curve of characters of the representations
`t ↦ diag(u, u⁻¹, 1)` is the field of rational functions in the coordinate. -/
noncomputable def ratFuncEquivCurve : RatFunc ℂ ≃ₐ[ℂ] curve.functionField :=
  curve.ratFuncEquiv (aeval coordinate) eq_zero_of_aeval_coordinate_apply_eq_zero
    exists_aeval_coordinate_mul_eq

/-- On polynomials, the identification of the function field is restriction of the polynomial
in the coordinate function. -/
theorem ratFuncEquivCurve_algebraMap (p : ℂ[X]) :
    ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap (characterCoordinateRingSL 3 (Multiplicative ℤ)) curve.functionField
        (aeval coordinate p) :=
  curve.ratFuncEquiv_algebraMap (aeval coordinate) eq_zero_of_aeval_coordinate_apply_eq_zero
    exists_aeval_coordinate_mul_eq p

/-- The variable corresponds to the coordinate function. -/
theorem ratFuncEquivCurve_X :
    ratFuncEquivCurve RatFunc.X =
      algebraMap (characterCoordinateRingSL 3 (Multiplicative ℤ)) curve.functionField
        coordinate := by
  rw [← RatFunc.algebraMap_X, ratFuncEquivCurve_algebraMap, aeval_X]

/-- On the curve of characters every regular function is, as a rational function, a polynomial
in the coordinate. -/
theorem exists_algebraMap_eq_ratFuncEquivCurve
    (f : characterCoordinateRingSL 3 (Multiplicative ℤ)) :
    ∃ p : ℂ[X], algebraMap (characterCoordinateRingSL 3 (Multiplicative ℤ))
      curve.functionField f = ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) p) := by
  obtain ⟨p, hp⟩ := exists_polynomial f
  refine ⟨p, ?_⟩
  rw [ratFuncEquivCurve_algebraMap, Curve.algebraMap_functionField_eq_iff]
  intro χ hχ
  rw [aeval_coordinate_apply, hp χ hχ]

/-! ### The function field of the curve of representations -/

/-- Two regular functions define the same rational function on the curve of the
representations `t ↦ diag(u, u⁻¹, 1)` exactly when they agree at every `diag u`. -/
theorem algebraMap_diagCurve_eq_iff (f g : coordinateRingSL 3 (Multiplicative ℤ)) :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField f =
        algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField g ↔
      ∀ u : ℂˣ, (f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) (diag u) =
        (g : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) (diag u) := by
  rw [Curve.algebraMap_functionField_eq_iff, diagCurve_carrier, diagSet, Set.forall_mem_range]

/-- The value at a representation of a polynomial in a regular function is the value of the
polynomial at the value of the function. -/
theorem aeval_coordinateRingSL_apply (f : coordinateRingSL 3 (Multiplicative ℤ)) (p : ℂ[X])
    (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) :
    (aeval f p : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) ρ =
      p.eval ((f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) ρ) := by
  have h := aeval_algHom_apply
    ((Pi.evalAlgHom ℂ (fun _ : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ => ℂ) ρ).comp
      (coordinateRingSL 3 (Multiplicative ℤ)).val) f p
  rw [coe_aeval_eq_eval] at h
  exact h.symm

/-- The value at `diag u` of a polynomial in the upper left entry function of the generator is
the value of the polynomial at `u`. -/
theorem aeval_entry_apply (p : ℂ[X]) (u : ℂˣ) :
    (aeval (entry 0 0) p :
      (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) (diag u) = p.eval (u : ℂ) := by
  rw [aeval_coordinateRingSL_apply, entry_zero_zero_diag]

/-- A polynomial in the upper left entry of the image of the generator that vanishes on the
curve of the representations `t ↦ diag(u, u⁻¹, 1)` is zero. -/
theorem eq_zero_of_aeval_entry_apply_eq_zero (p : ℂ[X])
    (h : ∀ ρ ∈ diagCurve.carrier, (aeval (entry 0 0) p :
      (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) ρ = 0) : p = 0 := by
  have h0 : p * X = 0 := Polynomial.funext fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · have h1 := h (diag (Units.mk0 c hc)) ⟨_, rfl⟩
      rw [aeval_entry_apply] at h1
      simpa using Or.inl h1
  exact (mul_eq_zero.1 h0).resolve_right X_ne_zero

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)` every regular function is a
quotient of two polynomials in the upper left entry of the image of the generator, the
denominator being a power of that entry. -/
theorem exists_aeval_entry_mul_eq (f : coordinateRingSL 3 (Multiplicative ℤ)) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ ρ ∈ diagCurve.carrier,
      (aeval (entry 0 0) q :
          (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) ρ *
          (f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) ρ =
        (aeval (entry 0 0) p :
          (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) ρ := by
  obtain ⟨p, n, h⟩ := exists_laurent f.2
  refine ⟨p, X ^ n, pow_ne_zero n X_ne_zero, ?_⟩
  rintro _ ⟨u, rfl⟩
  rw [aeval_entry_apply, aeval_entry_apply, ← h u]
  simp [mul_comm]

/-- The function field of the curve of the representations `t ↦ diag(u, u⁻¹, 1)` of the
infinite cyclic group is the field of rational functions in the upper left entry of the image
of the generator. -/
noncomputable def ratFuncEquivDiag : RatFunc ℂ ≃ₐ[ℂ] diagCurve.functionField :=
  diagCurve.ratFuncEquiv (aeval (entry 0 0))
    eq_zero_of_aeval_entry_apply_eq_zero exists_aeval_entry_mul_eq

/-- On polynomials, the identification of the function field of the curve of representations
is restriction of the polynomial in the upper left entry function. -/
theorem ratFuncEquivDiag_algebraMap (p : ℂ[X]) :
    ratFuncEquivDiag (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
        (aeval (entry 0 0) p) :=
  diagCurve.ratFuncEquiv_algebraMap (aeval (entry 0 0))
    eq_zero_of_aeval_entry_apply_eq_zero exists_aeval_entry_mul_eq p

/-- The variable corresponds to the upper left entry of the image of the generator. -/
theorem ratFuncEquivDiag_X :
    ratFuncEquivDiag RatFunc.X =
      algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
        (entry 0 0) := by
  rw [← RatFunc.algebraMap_X, ratFuncEquivDiag_algebraMap, aeval_X]

/-- The upper left entry of the image of the generator is a nonzero rational function on the
curve of the representations `t ↦ diag(u, u⁻¹, 1)`. -/
theorem algebraMap_entry_zero_zero_ne_zero :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
      (entry 0 0) ≠ 0 := by
  rw [← ratFuncEquivDiag_X]
  exact (map_ne_zero_iff _ ratFuncEquivDiag.injective).2 RatFunc.X_ne_zero

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)`, the middle diagonal entry of
the image of the generator is the inverse of the upper left entry. -/
theorem algebraMap_entry_one_one :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
        (entry 1 1) =
      (algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
        (entry 0 0))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one
    (algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField),
    algebraMap_diagCurve_eq_iff]
  intro u
  rw [MulMemClass.coe_mul, Pi.mul_apply, entry_one_one_diag,
    entry_zero_zero_diag, ← Units.val_mul, inv_mul_cancel]
  rfl

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)` every regular function is a
Laurent polynomial in the upper left entry of the image of the generator. -/
theorem exists_algebraMap_eq_ratFuncEquivDiag (g : coordinateRingSL 3 (Multiplicative ℤ)) :
    ∃ (p : ℂ[X]) (n : ℕ),
      algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField g =
        ratFuncEquivDiag (algebraMap ℂ[X] (RatFunc ℂ) p * (RatFunc.X⁻¹) ^ n) := by
  obtain ⟨p, n, h⟩ := exists_laurent g.2
  refine ⟨p, n, ?_⟩
  have hu := algebraMap_entry_zero_zero_ne_zero
  rw [map_mul, map_pow, map_inv₀, ratFuncEquivDiag_algebraMap, ratFuncEquivDiag_X, inv_pow,
    ← div_eq_mul_inv, eq_div_iff (pow_ne_zero n hu), ← map_pow, ← map_mul,
    algebraMap_diagCurve_eq_iff]
  intro u
  rw [aeval_entry_apply p u, ← h u, MulMemClass.coe_mul, Pi.mul_apply,
    SubmonoidClass.coe_pow, Pi.pow_apply, entry_zero_zero_diag]

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)`, the last diagonal entry of the
image of the generator is the constant `1`. -/
theorem algebraMap_entry_two_two :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField (entry 2 2) =
      1 := by
  rw [← map_one (algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField),
    algebraMap_diagCurve_eq_iff]
  intro u
  simp [entry_apply, diag_ofAdd_one, coe_unitsDiag]

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)`, the upper left entry of the
image of the `n`-th power of the generator is the `n`-th power of that of the generator. -/
theorem algebraMap_entryFunction_zero_zero (g : Multiplicative ℤ) :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
        (entryFunction g 0 0) =
      algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField (entry 0 0) ^
        Multiplicative.toAdd g := by
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (Multiplicative.toAdd g)
  · rw [hk, zpow_natCast, ← map_pow, algebraMap_diagCurve_eq_iff]
    intro u
    simp [entryFunction_apply, coe_diag, hk, entry_zero_zero_diag]
  · rw [hk, zpow_neg, zpow_natCast]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_pow, ← map_mul, ← map_one
      (algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField),
      algebraMap_diagCurve_eq_iff]
    intro u
    rw [MulMemClass.coe_mul, Pi.mul_apply, SubmonoidClass.coe_pow, Pi.pow_apply,
      entry_zero_zero_diag, entryFunction_apply, coe_diag, hk]
    simp

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)`, the middle diagonal entry of
the image of `g` is the upper left entry of the image of `g⁻¹`. -/
theorem algebraMap_entryFunction_one_one (g : Multiplicative ℤ) :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
        (entryFunction g 1 1) =
      algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField (entry 0 0) ^
        (-Multiplicative.toAdd g) := by
  have h : algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
      (entryFunction g 1 1) =
      algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
        (entryFunction g⁻¹ 0 0) := by
    rw [algebraMap_diagCurve_eq_iff]
    intro u
    rw [entryFunction_apply, entryFunction_apply, coe_diag, coe_diag, toAdd_inv, zpow_neg]
    simp
  rw [h, algebraMap_entryFunction_zero_zero, toAdd_inv]

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)`, the last diagonal entry of the
image of every element is the constant `1`. -/
theorem algebraMap_entryFunction_two_two (g : Multiplicative ℤ) :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
        (entryFunction g 2 2) = 1 := by
  rw [← map_one (algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField),
    algebraMap_diagCurve_eq_iff]
  intro u
  simp [entryFunction_apply, coe_diag]

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)` the off-diagonal entries of the
image of every element vanish. -/
theorem algebraMap_entryFunction_of_ne (g : Multiplicative ℤ) {i j : Fin 3} (hij : i ≠ j) :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
        (entryFunction g i j) = 0 := by
  rw [← map_zero (algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField),
    algebraMap_diagCurve_eq_iff]
  intro u
  simp [entryFunction_apply, coe_diag, Matrix.diagonal_apply_ne _ hij]

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)`, the matrix of the entry
functions of the `n`-th power of the generator, restricted to the curve, is the diagonal matrix
with entries `u ^ n`, `u ^ (-n)` and `1`, where `u` is the variable of the field of rational
functions. -/
theorem algebraMap_entryFunction_eq_diagonal (g : Multiplicative ℤ) :
    (Matrix.of fun i j : Fin 3 => algebraMap (coordinateRingSL 3 (Multiplicative ℤ))
        diagCurve.functionField (entryFunction g i j)) =
      Matrix.diagonal ![ratFuncEquivDiag RatFunc.X ^ Multiplicative.toAdd g,
        ratFuncEquivDiag RatFunc.X ^ (-Multiplicative.toAdd g), 1] := by
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simp [algebraMap_entryFunction_zero_zero, ratFuncEquivDiag_X]
    · simp [algebraMap_entryFunction_one_one, ratFuncEquivDiag_X]
    · simp [algebraMap_entryFunction_two_two]
  · rw [Matrix.of_apply, algebraMap_entryFunction_of_ne g hij, Matrix.diagonal_apply_ne _ hij]

/-! ### Regular functions at the places -/

/-- The point of the smooth projective model of the curve of characters given by a place `y`
of the field of rational functions in its coordinate `x`. -/
noncomputable abbrev curvePlace (y : Place ℂ (RatFunc ℂ)) : Place ℂ curve.functionField :=
  Place.comap ratFuncEquivCurve.symm y

/-- A rational function in the coordinate `x` is regular at `curvePlace y` exactly when it is
regular at `y`. -/
theorem ratFuncEquivCurve_mem_curvePlace_iff (y : Place ℂ (RatFunc ℂ)) (r : RatFunc ℂ) :
    ratFuncEquivCurve r ∈ (curvePlace y).ring ↔ r ∈ y.ring := by
  rw [Place.mem_comap_ring_iff, AlgEquiv.symm_apply_apply]

/-- The point of the smooth projective model of the curve of the representations
`t ↦ diag(u, u⁻¹, 1)` given by a place `y` of the field of rational functions in the upper
left entry `u` of the image of the generator. -/
noncomputable abbrev diagPlace (y : Place ℂ (RatFunc ℂ)) : Place ℂ diagCurve.functionField :=
  Place.comap ratFuncEquivDiag.symm y

/-- A rational function in the entry `u` is regular at `diagPlace y` exactly when it is regular
at `y`. -/
theorem ratFuncEquivDiag_mem_diagPlace_iff (y : Place ℂ (RatFunc ℂ)) (r : RatFunc ℂ) :
    ratFuncEquivDiag r ∈ (diagPlace y).ring ↔ r ∈ y.ring := by
  rw [Place.mem_comap_ring_iff, AlgEquiv.symm_apply_apply]

/-- The coordinate function has a pole at the point at infinity of the curve of characters. -/
theorem coordinate_notMem_ring_infty :
    algebraMap (characterCoordinateRingSL 3 (Multiplicative ℤ)) curve.functionField coordinate ∉
      (curvePlace (placeInfty ℂ)).ring := by
  rw [← ratFuncEquivCurve_X, ratFuncEquivCurve_mem_curvePlace_iff]
  exact RatFunc.X_notMem_ringAtInfty

/-- Every regular function is, on the curve of characters, regular at the point `x = a`. -/
theorem algebraMap_mem_ring_at (a : ℂ) (f : characterCoordinateRingSL 3 (Multiplicative ℤ)) :
    algebraMap (characterCoordinateRingSL 3 (Multiplicative ℤ)) curve.functionField f ∈
      (curvePlace (placeAt a)).ring := by
  obtain ⟨p, hp⟩ := exists_algebraMap_eq_ratFuncEquivCurve f
  rw [hp, ratFuncEquivCurve_mem_curvePlace_iff]
  exact RatFunc.algebraMap_mem_ringAt a p

/-- The point `x = a` and the point at infinity of the curve of characters have different
local rings. -/
theorem ring_at_ne_ring_infty (a : ℂ) :
    (curvePlace (placeAt a)).ring ≠ (curvePlace (placeInfty ℂ)).ring := fun h =>
  coordinate_notMem_ring_infty (h ▸ algebraMap_mem_ring_at a coordinate)

/-- Different points `x = a` and `x = b` of the curve of characters have different local
rings. -/
theorem ring_at_ne_ring_at {a b : ℂ} (hab : a ≠ b) :
    (curvePlace (placeAt a)).ring ≠ (curvePlace (placeAt b)).ring := by
  intro h
  have h1 : ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) (X - C a))⁻¹ ∈
      (curvePlace (placeAt b)).ring := by
    rw [ratFuncEquivCurve_mem_curvePlace_iff]
    exact RatFunc.inv_X_sub_C_mem_ringAt hab
  rw [← h, ratFuncEquivCurve_mem_curvePlace_iff] at h1
  exact RatFunc.inv_X_sub_C_notMem_ringAt a h1

/-- Every regular function is, on the curve of the representations `t ↦ diag(u, u⁻¹, 1)`,
regular at the point `u = a` for `a ≠ 0`. -/
theorem algebraMap_mem_diag_ring_at {a : ℂ} (ha : a ≠ 0)
    (g : coordinateRingSL 3 (Multiplicative ℤ)) :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField g ∈
      (diagPlace (placeAt a)).ring := by
  obtain ⟨p, n, hp⟩ := exists_algebraMap_eq_ratFuncEquivDiag g
  rw [hp, ratFuncEquivDiag_mem_diagPlace_iff]
  have h1 := RatFunc.inv_X_sub_C_mem_ringAt (Ne.symm ha)
  rw [map_zero, sub_zero, RatFunc.algebraMap_X] at h1
  exact mul_mem (RatFunc.algebraMap_mem_ringAt a p) (pow_mem h1 n)

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)` the middle diagonal entry of the
image of the generator, which is `u⁻¹`, has a pole at the point `u = 0`. -/
theorem algebraMap_entry_one_one_notMem_diag_ring_zero :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField (entry 1 1) ∉
      (diagPlace (placeAt 0)).ring := by
  rw [algebraMap_entry_one_one, ← ratFuncEquivDiag_X, ← map_inv₀,
    ratFuncEquivDiag_mem_diagPlace_iff]
  have h1 := RatFunc.inv_X_sub_C_notMem_ringAt (0 : ℂ)
  rwa [map_zero, sub_zero, RatFunc.algebraMap_X] at h1

/-- On the curve of the representations `t ↦ diag(u, u⁻¹, 1)` the upper left entry `u` of the
image of the generator has a pole at the point `u = ∞`. -/
theorem algebraMap_entry_zero_zero_notMem_diag_ring_infty :
    algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField (entry 0 0) ∉
      (diagPlace (placeInfty ℂ)).ring := by
  rw [← ratFuncEquivDiag_X, ratFuncEquivDiag_mem_diagPlace_iff]
  exact RatFunc.X_notMem_ringAtInfty

/-! ### Points over the point at infinity -/

section Comap

variable {φ : curve.functionField →+* diagCurve.functionField}
  (hφ : ∀ (f : characterCoordinateRingSL 3 (Multiplicative ℤ))
    (g : coordinateRingSL 3 (Multiplicative ℤ)),
    (∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ,
      (g : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) ρ =
        (f : characterSetSL 3 (Multiplicative ℤ) → ℂ) (characterMapSL ρ)) →
    φ (algebraMap (characterCoordinateRingSL 3 (Multiplicative ℤ)) curve.functionField f) =
      algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField g)

include hφ in
/-- In the rational coordinates, a homomorphism of function fields compatible with the character
map fixes the constants. -/
theorem symm_map_algebraMap (c : ℂ) :
    ratFuncEquivDiag.symm (φ (ratFuncEquivCurve (algebraMap ℂ (RatFunc ℂ) c))) =
      algebraMap ℂ (RatFunc ℂ) c := by
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply ℂ
      (characterCoordinateRingSL 3 (Multiplicative ℤ)) curve.functionField,
    hφ _ (algebraMap ℂ (coordinateRingSL 3 (Multiplicative ℤ)) c) fun ρ => rfl,
    ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

include hφ in
/-- In the rational coordinates, a homomorphism of function fields compatible with the character
map sends `x` to `u + u⁻¹ + 1`. -/
theorem symm_map_X :
    ratFuncEquivDiag.symm (φ (ratFuncEquivCurve RatFunc.X)) =
      RatFunc.X + RatFunc.X⁻¹ + 1 := by
  have h := hφ coordinate (entry 0 0 + entry 1 1 + entry 2 2) fun ρ => by
    simp [coordinate, traceRegularSL, characterMapSL, traceFunctionSL, characterSL, entry_apply,
      Matrix.trace, Fin.sum_univ_three]
  have h2 : algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField
      (entry 0 0 + entry 1 1 + entry 2 2) =
      ratFuncEquivDiag (RatFunc.X + RatFunc.X⁻¹ + 1) := by
    simp only [map_add, map_inv₀, map_one, algebraMap_entry_two_two, algebraMap_entry_one_one,
      ratFuncEquivDiag_X]
  rw [ratFuncEquivCurve_X, h, h2, AlgEquiv.symm_apply_apply]

include hφ in
/-- A point of the curve of the representations `t ↦ diag(u, u⁻¹, 1)`, given by a place `y` of
the field of rational functions in `u`, lies over the point `x = ∞` of the curve of characters
exactly when `u + u⁻¹` has a pole at `y`. -/
theorem comap_place_eq_iff (y : Place ℂ (RatFunc ℂ)) :
    (curvePlace (placeInfty ℂ)).ring = (diagPlace y).ring.comap φ ↔
      (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) ∉ y.ring := by
  classical
  have hone : (RatFunc.X + RatFunc.X⁻¹ + 1 : RatFunc ℂ) ∈ y.ring ↔
      (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) ∈ y.ring := add_mem_cancel_right (one_mem _)
  constructor
  · intro h hy
    have h1 : ratFuncEquivCurve RatFunc.X ∈ (diagPlace y).ring.comap φ := by
      rw [ValuationSubring.mem_comap, Place.mem_comap_ring_iff, symm_map_X hφ]
      exact hone.2 hy
    rw [← h, Place.mem_comap_ring_iff, AlgEquiv.symm_apply_apply] at h1
    exact RatFunc.X_notMem_ringAtInfty h1
  · intro hy
    let ψ : RatFunc ℂ →+* RatFunc ℂ :=
      (ratFuncEquivDiag.symm : diagCurve.functionField →+* RatFunc ℂ).comp
        (φ.comp (ratFuncEquivCurve : RatFunc ℂ →+* curve.functionField))
    let w := y.ring.valuation.comap ψ
    have hw : w.IsTrivialOn ℂ := Valuation.IsTrivialOn.of_le_one w fun c => by
      change y.ring.valuation
        (ratFuncEquivDiag.symm (φ (ratFuncEquivCurve (algebraMap ℂ (RatFunc ℂ) c)))) ≤ 1
      rw [symm_map_algebraMap hφ, ValuationSubring.valuation_le_one_iff]
      exact y.algebraMap_mem c
    have hX : 1 < w RatFunc.X := by
      change 1 < y.ring.valuation (ratFuncEquivDiag.symm (φ (ratFuncEquivCurve RatFunc.X)))
      rw [symm_map_X hφ, ← not_le, ValuationSubring.valuation_le_one_iff, hone]
      exact hy
    have he := RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hX
    ext z
    obtain ⟨r, rfl⟩ := ratFuncEquivCurve.surjective z
    rw [Place.mem_comap_ring_iff, AlgEquiv.symm_apply_apply, ValuationSubring.mem_comap,
      Place.mem_comap_ring_iff]
    have h1 := he r 1
    rw [map_one, map_one] at h1
    exact h1.symm.trans (ValuationSubring.valuation_le_one_iff _ _)

include hφ in
/-- In the rational coordinates, a homomorphism of function fields compatible with the character
map sends a polynomial `p(x)` to `p(u + u⁻¹ + 1)`. -/
theorem symm_map_polynomial (p : ℂ[X]) :
    ratFuncEquivDiag.symm (φ (ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) p))) =
      aeval (RatFunc.X + RatFunc.X⁻¹ + 1 : RatFunc ℂ) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
  | monomial n k =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      ← RatFunc.algebraMap_eq_C, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      symm_map_algebraMap hφ, symm_map_X hφ, map_mul, map_pow, aeval_C, aeval_X]

include hφ in
/-- A point `u = a` with `a ≠ 0` of the curve of the representations `t ↦ diag(u, u⁻¹, 1)`
lies over the point `x = a + a⁻¹ + 1` of the curve of characters. -/
theorem comap_place_at_eq {a : ℂ} (ha : a ≠ 0) :
    (curvePlace (placeAt (a + a⁻¹ + 1))).ring = (diagPlace (placeAt a)).ring.comap φ := by
  let ψ : RatFunc ℂ →+* RatFunc ℂ :=
    (ratFuncEquivDiag.symm : diagCurve.functionField →+* RatFunc ℂ).comp
      (φ.comp (ratFuncEquivCurve : RatFunc ℂ →+* curve.functionField))
  let w := ((idealXSubC a).valuation (RatFunc ℂ)).comap ψ
  have hy : (RatFunc.X + RatFunc.X⁻¹ + 1 : RatFunc ℂ) ∈ RatFunc.ringAt a :=
    add_mem (Cyclic.X_add_inv_mem_ringAt ha) (one_mem _)
  have hlt : (idealXSubC a).valuation (RatFunc ℂ)
      (RatFunc.X + RatFunc.X⁻¹ + 1 - algebraMap ℂ (RatFunc ℂ) (a + a⁻¹ + 1)) < 1 := by
    have e : (RatFunc.X + RatFunc.X⁻¹ + 1 - algebraMap ℂ (RatFunc ℂ) (a + a⁻¹ + 1) :
        RatFunc ℂ) = RatFunc.X + RatFunc.X⁻¹ - algebraMap ℂ (RatFunc ℂ) (a + a⁻¹) := by
      rw [map_add _ (a + a⁻¹) 1, map_one]
      ring
    rw [e]
    exact Cyclic.valuation_X_add_inv_sub_lt_one ha
  have h2 : w (algebraMap ℂ[X] (RatFunc ℂ) (X - C (a + a⁻¹ + 1))) < 1 := by
    change (idealXSubC a).valuation (RatFunc ℂ) (ratFuncEquivDiag.symm
      (φ (ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) (X - C (a + a⁻¹ + 1)))))) < 1
    rw [symm_map_polynomial hφ, map_sub, aeval_X, aeval_C]
    exact hlt
  have h1 : ∀ p : ℂ[X], p.eval (a + a⁻¹ + 1) ≠ 0 → w (algebraMap ℂ[X] (RatFunc ℂ) p) = 1 := by
    intro p hp
    change (idealXSubC a).valuation (RatFunc ℂ) (ratFuncEquivDiag.symm
      (φ (ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) p)))) = 1
    rw [symm_map_polynomial hφ]
    obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (a := a + a⁻¹ + 1) (p := p)
    have hpg : p = C (p.eval (a + a⁻¹ + 1)) + (X - C (a + a⁻¹ + 1)) * g := by
      rw [← hg]
      ring
    have hconst : (idealXSubC a).valuation (RatFunc ℂ)
        (algebraMap ℂ (RatFunc ℂ) (p.eval (a + a⁻¹ + 1))) = 1 := by
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
        (idealXSubC a).valuation_eq_one_iff_notMem]
      intro hmem
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hmem
      have h3 := congrArg (Polynomial.eval a) hq
      simp only [eval_C, eval_mul, eval_sub, eval_X, sub_self, zero_mul] at h3
      exact hp h3
    have hrest : (idealXSubC a).valuation (RatFunc ℂ)
        ((RatFunc.X + RatFunc.X⁻¹ + 1 - algebraMap ℂ (RatFunc ℂ) (a + a⁻¹ + 1)) *
          aeval (RatFunc.X + RatFunc.X⁻¹ + 1 : RatFunc ℂ) g) < 1 := by
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le hlt (Cyclic.aeval_mem_ringAt hy g)
    conv_lhs => rw [hpg]
    rw [map_add, map_mul, map_sub, aeval_C, aeval_C, aeval_X, add_comm,
      Valuation.map_add_eq_of_lt_right _ (by rw [hconst]; exact hrest), hconst]
  ext z
  obtain ⟨r, rfl⟩ := ratFuncEquivCurve.surjective z
  rw [ratFuncEquivCurve_mem_curvePlace_iff]
  exact (Cyclic.valuation_le_one_iff_mem_ringAt w (a + a⁻¹ + 1) h1 h2 r).symm

end Comap

/-! ### The lifts of the ideal point -/

/-- The embedding of function fields induced by the character map sends the restriction of a
regular function on the set of characters to the restriction of its pull-back. -/
theorem functionFieldMap_algebraMap (f : characterCoordinateRingSL 3 (Multiplicative ℤ))
    (g : coordinateRingSL 3 (Multiplicative ℤ))
    (hg : ∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ,
      (g : (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ) ρ =
        (f : characterSetSL 3 (Multiplicative ℤ) → ℂ) (characterMapSL ρ)) :
    functionFieldMap diagCurve curve closure_characterMapSL_image_diagCurve
        (algebraMap (characterCoordinateRingSL 3 (Multiplicative ℤ)) curve.functionField f) =
      algebraMap (coordinateRingSL 3 (Multiplicative ℤ)) diagCurve.functionField g := by
  have h : characterComap 3 (Multiplicative ℤ) f = g :=
    Subtype.ext (funext fun ρ => (hg ρ).symm)
  rw [← h]
  exact Ideal.ResidueField.map_algebraMap _ _ _ _ f

/-- In the rational coordinates, the embedding of function fields induced by the character map
sends `x` to `u + u⁻¹ + 1`. -/
theorem functionFieldMap_X :
    ratFuncEquivDiag.symm (functionFieldMap diagCurve curve
        closure_characterMapSL_image_diagCurve (ratFuncEquivCurve RatFunc.X)) =
      RatFunc.X + RatFunc.X⁻¹ + 1 :=
  symm_map_X functionFieldMap_algebraMap

/-- The point of the curve of the representations `t ↦ diag(u, u⁻¹, 1)` given by a place `y`
of the field of rational functions in `u` lies over the point `x = ∞` of the curve of
characters exactly when `u + u⁻¹` has a pole at `y`. -/
theorem liesOver_iff (y : Place ℂ (RatFunc ℂ)) :
    LiesOver diagCurve (diagPlace y) curve (curvePlace (placeInfty ℂ)) ↔
      (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) ∉ y.ring :=
  ⟨fun ⟨_, h⟩ => (comap_place_eq_iff functionFieldMap_algebraMap y).1 h, fun hy =>
    ⟨closure_characterMapSL_image_diagCurve,
      (comap_place_eq_iff functionFieldMap_algebraMap y).2 hy⟩⟩

/-- The point `x = ∞` is an ideal point of the curve of characters: the trace function of the
generator has a pole there. -/
theorem isIdealPoint_curve_infty : curve.IsIdealPoint (curvePlace (placeInfty ℂ)) :=
  ⟨coordinate, coordinate_notMem_ring_infty⟩

/-- A point `x = a` is not an ideal point of the curve of characters. -/
theorem not_isIdealPoint_curve_at (a : ℂ) : ¬ curve.IsIdealPoint (curvePlace (placeAt a)) :=
  fun ⟨f, hf⟩ => hf (algebraMap_mem_ring_at a f)

/-- The point `u = 0` is an ideal point of the curve of the representations
`t ↦ diag(u, u⁻¹, 1)`: the entry `u⁻¹` has a pole there. -/
theorem isIdealPoint_diagCurve_zero : diagCurve.IsIdealPoint (diagPlace (placeAt 0)) :=
  ⟨entry 1 1, algebraMap_entry_one_one_notMem_diag_ring_zero⟩

/-- The point `u = ∞` is an ideal point of the curve of the representations
`t ↦ diag(u, u⁻¹, 1)`: the entry `u` has a pole there. -/
theorem isIdealPoint_diagCurve_infty : diagCurve.IsIdealPoint (diagPlace (placeInfty ℂ)) :=
  ⟨entry 0 0, algebraMap_entry_zero_zero_notMem_diag_ring_infty⟩

/-- A point `u = a` with `a ≠ 0` is not an ideal point of the curve of the representations
`t ↦ diag(u, u⁻¹, 1)`. -/
theorem not_isIdealPoint_diagCurve_at {a : ℂ} (ha : a ≠ 0) :
    ¬ diagCurve.IsIdealPoint (diagPlace (placeAt a)) :=
  fun ⟨g, hg⟩ => hg (algebraMap_mem_diag_ring_at ha g)

/-- The curve of the representations `t ↦ diag(u, u⁻¹, 1)` in `SL₃(ℂ)` with its point `u = 0`
is a lift of the curve of their characters with its ideal point `x = ∞`. -/
theorem isLift_zero :
    IsLift diagCurve (diagPlace (placeAt 0)) curve (curvePlace (placeInfty ℂ)) :=
  ⟨isIdealPoint_curve_infty, isIdealPoint_diagCurve_zero,
    (liesOver_iff _).2 Cyclic.X_add_inv_notMem_ringAt_zero⟩

/-- The curve of the representations `t ↦ diag(u, u⁻¹, 1)` in `SL₃(ℂ)` with its point `u = ∞`
is a lift of the curve of their characters with its ideal point `x = ∞`. -/
theorem isLift_infty :
    IsLift diagCurve (diagPlace (placeInfty ℂ)) curve (curvePlace (placeInfty ℂ)) :=
  ⟨isIdealPoint_curve_infty, isIdealPoint_diagCurve_infty,
    (liesOver_iff _).2 Cyclic.X_add_inv_notMem_ringAtInfty⟩

/-- A point `u = a` with `a ≠ 0` of the curve of the representations `t ↦ diag(u, u⁻¹, 1)`
does not lie over the point `x = ∞` of the curve of characters. -/
theorem not_liesOver_at {a : ℂ} (ha : a ≠ 0) :
    ¬ LiesOver diagCurve (diagPlace (placeAt a)) curve (curvePlace (placeInfty ℂ)) :=
  fun h => (liesOver_iff _).1 h (Cyclic.X_add_inv_mem_ringAt ha)

/-- The curve of the representations `t ↦ diag(u, u⁻¹, 1)` in `SL₃(ℂ)` with a point `u = a`,
`a ≠ 0`, is not a lift of the curve of their characters with its ideal point `x = ∞`. -/
theorem not_isLift_at {a : ℂ} (ha : a ≠ 0) :
    ¬ IsLift diagCurve (diagPlace (placeAt a)) curve (curvePlace (placeInfty ℂ)) :=
  fun h => not_liesOver_at ha h.2.2

/-- A point `u = a` with `a ≠ 0` of the curve of the representations `t ↦ diag(u, u⁻¹, 1)`
lies over the point `x = b` of the curve of characters exactly when `b = a + a⁻¹ + 1`. -/
theorem liesOver_at_iff {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    LiesOver diagCurve (diagPlace (placeAt a)) curve (curvePlace (placeAt b)) ↔
      b = a + a⁻¹ + 1 := by
  have h := comap_place_at_eq functionFieldMap_algebraMap ha
  constructor
  · rintro ⟨_, hb⟩
    by_contra hne
    exact ring_at_ne_ring_at hne (hb.trans h.symm)
  · rintro rfl
    exact ⟨closure_characterMapSL_image_diagCurve, h⟩

/-- The point `u = 0` of the curve of the representations `t ↦ diag(u, u⁻¹, 1)` does not lie
over a point `x = a` of the curve of characters. -/
theorem not_liesOver_zero_at (a : ℂ) :
    ¬ LiesOver diagCurve (diagPlace (placeAt 0)) curve (curvePlace (placeAt a)) := by
  rintro ⟨_, h⟩
  obtain ⟨_, h'⟩ := isLift_zero.2.2
  exact ring_at_ne_ring_infty a (h.trans h'.symm)

/-- No point of the curve of the representations `t ↦ diag(u, u⁻¹, 1)` is a lift of the curve
of characters with a point `x = b`, which is not an ideal point. -/
theorem not_isLift_of_at (y : Place ℂ diagCurve.functionField) (b : ℂ) :
    ¬ IsLift diagCurve y curve (curvePlace (placeAt b)) :=
  fun h => not_isIdealPoint_curve_at b h.1

/-! ### All the ideal points and all the lifts -/

/-- Every point of the smooth projective model of the curve of characters is the point
`x = ∞` or a point `x = a`. -/
theorem ring_eq_curvePlace (x : Place ℂ curve.functionField) :
    x.ring = (curvePlace (placeInfty ℂ)).ring ∨
      ∃ a : ℂ, x.ring = (curvePlace (placeAt a)).ring := by
  have hC : ∀ c : ℂ, RatFunc.C c ∈ (Place.comap ratFuncEquivCurve x).ring := fun c => by
    rw [← RatFunc.algebraMap_eq_C]
    exact (Place.comap ratFuncEquivCurve x).algebraMap_mem c
  have congr : ∀ y : Place ℂ (RatFunc ℂ), (Place.comap ratFuncEquivCurve x).ring = y.ring →
      x.ring = (curvePlace y).ring := fun y h => by
    ext z
    rw [Place.mem_comap_ring_iff, ← h, Place.mem_comap_ring_iff, AlgEquiv.apply_symm_apply]
  rcases RatFunc.eq_ringAtInfty_or_exists_eq_ringAt _ hC with h | ⟨a, h⟩
  · exact Or.inl (congr (placeInfty ℂ) h)
  · exact Or.inr ⟨a, congr (placeAt a) h⟩

/-- Every point of the smooth projective model of the curve of the representations
`t ↦ diag(u, u⁻¹, 1)` is the point `u = ∞` or a point `u = a`. -/
theorem ring_eq_diagPlace (y : Place ℂ diagCurve.functionField) :
    y.ring = (diagPlace (placeInfty ℂ)).ring ∨
      ∃ a : ℂ, y.ring = (diagPlace (placeAt a)).ring := by
  have hC : ∀ c : ℂ, RatFunc.C c ∈ (Place.comap ratFuncEquivDiag y).ring := fun c => by
    rw [← RatFunc.algebraMap_eq_C]
    exact (Place.comap ratFuncEquivDiag y).algebraMap_mem c
  have congr : ∀ y' : Place ℂ (RatFunc ℂ), (Place.comap ratFuncEquivDiag y).ring = y'.ring →
      y.ring = (diagPlace y').ring := fun y' h => by
    ext z
    rw [Place.mem_comap_ring_iff, ← h, Place.mem_comap_ring_iff, AlgEquiv.apply_symm_apply]
  rcases RatFunc.eq_ringAtInfty_or_exists_eq_ringAt _ hC with h | ⟨a, h⟩
  · exact Or.inl (congr (placeInfty ℂ) h)
  · exact Or.inr ⟨a, congr (placeAt a) h⟩

/-- Whether a point of the curve of representations is a lift of a point of the curve of
characters depends only on the local rings of the two points. -/
theorem isLift_congr {y y' : Place ℂ diagCurve.functionField}
    {x x' : Place ℂ curve.functionField} (hy : y.ring = y'.ring) (hx : x.ring = x'.ring) :
    IsLift diagCurve y curve x ↔ IsLift diagCurve y' curve x' := by
  simp only [IsLift, LiesOver, Curve.IsIdealPoint, hy, hx]

/-- Whether a point of the curve of representations lies over a point of the curve of
characters depends only on the local rings of the two points. -/
theorem liesOver_congr {y y' : Place ℂ diagCurve.functionField}
    {x x' : Place ℂ curve.functionField} (hy : y.ring = y'.ring) (hx : x.ring = x'.ring) :
    LiesOver diagCurve y curve x ↔ LiesOver diagCurve y' curve x' := by
  simp only [LiesOver, hy, hx]

/-- The points of the curve of the representations `t ↦ diag(u, u⁻¹, 1)` that lie over the
point `x = ∞` of the curve of characters are the points `u = 0` and `u = ∞`. -/
theorem liesOver_infty_iff (y : Place ℂ diagCurve.functionField) :
    LiesOver diagCurve y curve (curvePlace (placeInfty ℂ)) ↔
      y.ring = (diagPlace (placeAt 0)).ring ∨ y.ring = (diagPlace (placeInfty ℂ)).ring := by
  constructor
  · intro hy
    rcases ring_eq_diagPlace y with h | ⟨a, h⟩
    · exact Or.inr h
    · by_cases ha : a = 0
      · subst ha
        exact Or.inl h
      · exact absurd ((liesOver_congr h rfl).1 hy) (not_liesOver_at ha)
  · rintro (h | h)
    · exact (liesOver_congr h rfl).2 isLift_zero.2.2
    · exact (liesOver_congr h rfl).2 isLift_infty.2.2

/-- The curve of characters of the representations `t ↦ diag(u, u⁻¹, 1)` has exactly one ideal
point, the point `x = ∞`. -/
theorem isIdealPoint_curve_iff (x : Place ℂ curve.functionField) :
    curve.IsIdealPoint x ↔ x.ring = (curvePlace (placeInfty ℂ)).ring := by
  constructor
  · rintro ⟨f, hf⟩
    rcases ring_eq_curvePlace x with h | ⟨a, h⟩
    · exact h
    · rw [h] at hf
      exact absurd (algebraMap_mem_ring_at a f) hf
  · intro h
    exact ⟨coordinate, h ▸ coordinate_notMem_ring_infty⟩

/-- The curve of the representations `t ↦ diag(u, u⁻¹, 1)` has exactly two ideal points, the
points `u = 0` and `u = ∞`. -/
theorem isIdealPoint_diagCurve_iff (y : Place ℂ diagCurve.functionField) :
    diagCurve.IsIdealPoint y ↔ y.ring = (diagPlace (placeAt 0)).ring ∨
      y.ring = (diagPlace (placeInfty ℂ)).ring := by
  constructor
  · rintro ⟨g, hg⟩
    rcases ring_eq_diagPlace y with h | ⟨a, h⟩
    · exact Or.inr h
    · by_cases ha : a = 0
      · subst ha
        exact Or.inl h
      · rw [h] at hg
        exact absurd (algebraMap_mem_diag_ring_at ha g) hg
  · rintro (h | h)
    · exact ⟨entry 1 1, h ▸ algebraMap_entry_one_one_notMem_diag_ring_zero⟩
    · exact ⟨entry 0 0, h ▸ algebraMap_entry_zero_zero_notMem_diag_ring_infty⟩

/-- The ideal point `x = ∞` of the curve of characters of the representations
`t ↦ diag(u, u⁻¹, 1)` has exactly two lifts on the curve of these representations: the points
`u = 0` and `u = ∞`. -/
theorem isLift_iff (y : Place ℂ diagCurve.functionField) :
    IsLift diagCurve y curve (curvePlace (placeInfty ℂ)) ↔
      y.ring = (diagPlace (placeAt 0)).ring ∨ y.ring = (diagPlace (placeInfty ℂ)).ring := by
  constructor
  · intro h
    exact (isIdealPoint_diagCurve_iff y).1 h.2.1
  · rintro (h | h)
    · exact (isLift_congr h rfl).2 isLift_zero
    · exact (isLift_congr h rfl).2 isLift_infty

end CharacterVariety.CyclicThree
