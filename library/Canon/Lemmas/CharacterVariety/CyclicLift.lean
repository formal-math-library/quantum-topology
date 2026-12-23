/-
Points of the smooth projective models of the character variety of the infinite cyclic group
and of its curve of diagonal representations: regular functions at them, and the points of the
second over the point at infinity of the first.
-/
import Canon.Lemmas.AlgebraicSet.FunctionField
import Canon.Lemmas.CharacterVariety.CyclicFunctionField
import Mathlib.NumberTheory.RatFunc.Ostrowski

/-!
# Places on the cyclic model, and lifting the point at infinity

The curve `curve` of characters of the infinite cyclic group has function field `ℂ(x)`, `x` the
coordinate, and its curve `diagCurve` of diagonal representations has function field `ℂ(u)`,
`u` the upper left entry of the image of the generator; the character map induces
`x ↦ u + u⁻¹` (see `Canon.Lemmas.CharacterVariety.CyclicFunctionField`). The places of `ℂ(X)`
at a point `a` and at infinity are transported to both, as `curvePlace` and `diagPlace`.

## Regular functions at the places

* On `curve`, every regular function is regular at `x = a`, and the coordinate has a pole at
  `x = ∞`.
* On `diagCurve`, every regular function is regular at `u = a` for `a ≠ 0`, the lower right
  entry `u⁻¹` has a pole at `u = 0`, and `u` has a pole at `u = ∞`.

## Points over the point at infinity

For any homomorphism of these function fields that is compatible with the character map on
regular functions, a point of the smooth projective model of the diagonal curve lies over the
point `x = ∞` exactly when `u + u⁻¹` has a pole there
(`CharacterVariety.Cyclic.comap_place_eq_iff`): the points `u = 0` and `u = ∞` do, the points
`u = a` with `a ≠ 0` do not.  The point `u = a` with `a ≠ 0` lies over the point `x = a + a⁻¹`
(`CharacterVariety.Cyclic.comap_place_at_eq`).
-/

namespace CharacterVariety.Cyclic

open Polynomial AlgebraicSet Matrix

/-! ### Regular functions at the places -/

/-- The point of the smooth projective model of the character variety of the infinite cyclic
group given by a place `y` of the field of rational functions in its coordinate `x`. -/
noncomputable abbrev curvePlace (y : Place ℂ (RatFunc ℂ)) : Place ℂ curve.functionField :=
  Place.comap ratFuncEquivCurve.symm y

/-- A rational function in the coordinate `x` is regular at `curvePlace y` exactly when it is
regular at `y`. -/
theorem ratFuncEquivCurve_mem_curvePlace_iff (y : Place ℂ (RatFunc ℂ)) (r : RatFunc ℂ) :
    ratFuncEquivCurve r ∈ (curvePlace y).ring ↔ r ∈ y.ring := by
  rw [Place.mem_comap_ring_iff, AlgEquiv.symm_apply_apply]

/-- The point of the smooth projective model of the curve of diagonal representations of the
infinite cyclic group given by a place `y` of the field of rational functions in the upper left
entry `u` of the image of the generator. -/
noncomputable abbrev diagPlace (y : Place ℂ (RatFunc ℂ)) : Place ℂ diagCurve.functionField :=
  Place.comap ratFuncEquivDiag.symm y

/-- A rational function in the entry `u` is regular at `diagPlace y` exactly when it is regular
at `y`. -/
theorem ratFuncEquivDiag_mem_diagPlace_iff (y : Place ℂ (RatFunc ℂ)) (r : RatFunc ℂ) :
    ratFuncEquivDiag r ∈ (diagPlace y).ring ↔ r ∈ y.ring := by
  rw [Place.mem_comap_ring_iff, AlgEquiv.symm_apply_apply]

/-- The coordinate function has a pole at the point at infinity of the character variety of
the infinite cyclic group. -/
theorem coordinate_notMem_ring_infty :
    algebraMap (characterCoordinateRing (Multiplicative ℤ)) curve.functionField coordinate ∉
      (curvePlace (placeInfty ℂ)).ring := by
  rw [← ratFuncEquivCurve_X, ratFuncEquivCurve_mem_curvePlace_iff]
  exact RatFunc.X_notMem_ringAtInfty

/-- Every regular function on the character variety of the infinite cyclic group is regular at
the point `x = a`. -/
theorem algebraMap_mem_ring_at (a : ℂ) (f : characterCoordinateRing (Multiplicative ℤ)) :
    algebraMap (characterCoordinateRing (Multiplicative ℤ)) curve.functionField f ∈
      (curvePlace (placeAt a)).ring := by
  obtain ⟨p, rfl⟩ := polyHom_surjective f
  rw [← ratFuncEquivCurve_algebraMap, ratFuncEquivCurve_mem_curvePlace_iff]
  exact RatFunc.algebraMap_mem_ringAt a p

/-- The point `x = a` and the point at infinity of the character variety of the infinite
cyclic group have different local rings. -/
theorem ring_at_ne_ring_infty (a : ℂ) :
    (curvePlace (placeAt a)).ring ≠
      (curvePlace (placeInfty ℂ)).ring := fun h =>
  coordinate_notMem_ring_infty (h ▸ algebraMap_mem_ring_at a coordinate)

/-- Different points `x = a` and `x = b` of the character variety of the infinite cyclic group
have different local rings. -/
theorem ring_at_ne_ring_at {a b : ℂ} (hab : a ≠ b) :
    (curvePlace (placeAt a)).ring ≠
      (curvePlace (placeAt b)).ring := by
  intro h
  have h1 : ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) (X - C a))⁻¹ ∈
      (curvePlace (placeAt b)).ring := by
    rw [ratFuncEquivCurve_mem_curvePlace_iff]
    exact RatFunc.inv_X_sub_C_mem_ringAt hab
  rw [← h, ratFuncEquivCurve_mem_curvePlace_iff] at h1
  exact RatFunc.inv_X_sub_C_notMem_ringAt a h1

/-- Every regular function on the representation variety of the infinite cyclic group is, on
the curve of diagonal representations, regular at the point `u = a` for `a ≠ 0`. -/
theorem algebraMap_mem_diag_ring_at {a : ℂ} (ha : a ≠ 0)
    (g : coordinateRing (Multiplicative ℤ)) :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField g ∈
      (diagPlace (placeAt a)).ring := by
  obtain ⟨p, n, h⟩ := exists_laurent g.2
  have hu := algebraMap_entry_zero_zero_ne_zero
  have key : algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField g =
      ratFuncEquivDiag (algebraMap ℂ[X] (RatFunc ℂ) p *
        ((algebraMap ℂ[X] (RatFunc ℂ) (X - C 0))⁻¹) ^ n) := by
    rw [map_mul, map_pow, map_inv₀, ratFuncEquivDiag_algebraMap, ratFuncEquivDiag_algebraMap,
      map_zero, sub_zero, aeval_X, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero n hu),
      ← map_pow, ← map_mul, algebraMap_diagCurve_eq_iff]
    intro u
    rw [aeval_entry_apply p u, ← h u, MulMemClass.coe_mul, Pi.mul_apply,
      SubmonoidClass.coe_pow, Pi.pow_apply, entry_zero_zero_diag]
  rw [key, ratFuncEquivDiag_mem_diagPlace_iff]
  exact mul_mem (RatFunc.algebraMap_mem_ringAt a p)
    (pow_mem (RatFunc.inv_X_sub_C_mem_ringAt (Ne.symm ha)) n)

/-- On the curve of diagonal representations the lower right entry of the image of the
generator, which is `u⁻¹`, has a pole at the point `u = 0`. -/
theorem algebraMap_entry_one_one_notMem_diag_ring_zero :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 1 1) ∉
      (diagPlace (placeAt 0)).ring := by
  have key : algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
      (entry (Multiplicative.ofAdd 1) 1 1) =
      ratFuncEquivDiag (algebraMap ℂ[X] (RatFunc ℂ) (X - C 0))⁻¹ := by
    rw [map_inv₀, ratFuncEquivDiag_algebraMap, map_zero, sub_zero, aeval_X,
      algebraMap_entry_one_one, toAdd_ofAdd, zpow_neg, zpow_one]
  rw [key, ratFuncEquivDiag_mem_diagPlace_iff]
  exact RatFunc.inv_X_sub_C_notMem_ringAt 0

/-- On the curve of diagonal representations the upper left entry `u` of the image of the
generator has a pole at the point `u = ∞`. -/
theorem algebraMap_entry_zero_zero_notMem_diag_ring_infty :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 0 0) ∉
      (diagPlace (placeInfty ℂ)).ring := by
  rw [← ratFuncEquivDiag_X, ratFuncEquivDiag_mem_diagPlace_iff]
  exact RatFunc.X_notMem_ringAtInfty

/-- Every point of the smooth projective model of the character variety of the infinite cyclic
group is given by a place of the field of rational functions in the coordinate. -/
theorem curvePlace_comap_ring (x : Place ℂ curve.functionField) :
    (curvePlace (Place.comap ratFuncEquivCurve x)).ring = x.ring := by
  ext z
  rw [Place.mem_comap_ring_iff, Place.mem_comap_ring_iff, AlgEquiv.apply_symm_apply]

/-- Every point of the smooth projective model of the curve of diagonal representations is
given by a place of the field of rational functions in the entry `u`. -/
theorem diagPlace_comap_ring (y : Place ℂ diagCurve.functionField) :
    (diagPlace (Place.comap ratFuncEquivDiag y)).ring = y.ring := by
  ext z
  rw [Place.mem_comap_ring_iff, Place.mem_comap_ring_iff, AlgEquiv.apply_symm_apply]

/-- At a point of the smooth projective model of the character variety of the infinite cyclic
group where the coordinate function is regular, every regular function is regular. -/
theorem algebraMap_mem_of_coordinate_mem (x : Place ℂ curve.functionField)
    (h : algebraMap (characterCoordinateRing (Multiplicative ℤ)) curve.functionField coordinate ∈
        x.ring)
    (f : characterCoordinateRing (Multiplicative ℤ)) :
    algebraMap (characterCoordinateRing (Multiplicative ℤ)) curve.functionField f ∈ x.ring := by
  obtain ⟨p, rfl⟩ := polyHom_surjective f
  rw [polyHom, ← aeval_algebraMap_apply]
  exact x.aeval_mem h p

open Classical in
/-- The point at infinity is the only point of the smooth projective model of the character
variety of the infinite cyclic group at which the coordinate function has a pole. -/
theorem ring_eq_ring_infty_of_coordinate_notMem (x : Place ℂ curve.functionField)
    (h : algebraMap (characterCoordinateRing (Multiplicative ℤ)) curve.functionField coordinate ∉
        x.ring) :
    x.ring = (curvePlace (placeInfty ℂ)).ring := by
  let w := x.ring.valuation.comap (ratFuncEquivCurve : RatFunc ℂ →+* curve.functionField)
  have hw : w.IsTrivialOn ℂ := Valuation.IsTrivialOn.of_le_one w fun c => by
    change x.ring.valuation (ratFuncEquivCurve (algebraMap ℂ (RatFunc ℂ) c)) ≤ 1
    rw [AlgEquiv.commutes, ValuationSubring.valuation_le_one_iff]
    exact x.algebraMap_mem c
  have hX : 1 < w RatFunc.X := by
    change 1 < x.ring.valuation (ratFuncEquivCurve RatFunc.X)
    rw [ratFuncEquivCurve_X, ← not_le, ValuationSubring.valuation_le_one_iff]
    exact h
  have he := RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hX
  ext z
  obtain ⟨r, rfl⟩ := ratFuncEquivCurve.surjective z
  rw [ratFuncEquivCurve_mem_curvePlace_iff]
  have h1 := he r 1
  rw [map_one, map_one] at h1
  exact (ValuationSubring.valuation_le_one_iff _ _).symm.trans h1

/-- On the curve of diagonal representations, the lower right entry of the image of the
generator is the inverse of the upper left entry. -/
theorem algebraMap_entry_one_one_generator :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 1 1) =
      (algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 0 0))⁻¹ := by
  rw [algebraMap_entry_one_one, toAdd_ofAdd, zpow_neg, zpow_one]

/-- At a point of the smooth projective model of the curve of diagonal representations where
the two diagonal entries `u` and `u⁻¹` of the image of the generator are regular, every regular
function is regular. -/
theorem algebraMap_mem_of_entry_mem (y : Place ℂ diagCurve.functionField)
    (h0 : algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
      (entry (Multiplicative.ofAdd 1) 0 0) ∈ y.ring)
    (h1 : algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
      (entry (Multiplicative.ofAdd 1) 1 1) ∈ y.ring)
    (g : coordinateRing (Multiplicative ℤ)) :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField g ∈ y.ring := by
  obtain ⟨p, n, h⟩ := exists_laurent g.2
  have key : algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField g =
      aeval (algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 0 0)) p *
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 1 1) ^ n := by
    rw [aeval_algebraMap_apply, ← map_pow, ← map_mul, algebraMap_diagCurve_eq_iff]
    intro u
    rw [MulMemClass.coe_mul, Pi.mul_apply, aeval_entry_apply p u, ← h u,
      SubmonoidClass.coe_pow, Pi.pow_apply, entry_apply, diag_ofAdd_one, coe_unitsDiag]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  rw [key]
  exact mul_mem (y.aeval_mem h0 p) (pow_mem h1 n)

/-- At a point of the smooth projective model of the curve of diagonal representations, the
trace `u + u⁻¹` of the image of the generator is regular exactly when both diagonal entries
`u` and `u⁻¹` are. -/
theorem algebraMap_entry_add_entry_mem_iff (y : Place ℂ diagCurve.functionField) :
    algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 0 0 + entry (Multiplicative.ofAdd 1) 1 1) ∈ y.ring ↔
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 0 0) ∈ y.ring ∧
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField
        (entry (Multiplicative.ofAdd 1) 1 1) ∈ y.ring := by
  rw [map_add]
  constructor
  · intro h
    rcases y.ring.mem_or_inv_mem (algebraMap (coordinateRing (Multiplicative ℤ))
      diagCurve.functionField (entry (Multiplicative.ofAdd 1) 0 0)) with h0 | h0
    · exact ⟨h0, by simpa using sub_mem h h0⟩
    · rw [← algebraMap_entry_one_one_generator] at h0
      exact ⟨by simpa using sub_mem h h0, h0⟩
  · rintro ⟨h0, h1⟩
    exact add_mem h0 h1

/-! ### Points over the point at infinity -/

/-- The rational function `X + X⁻¹` has a pole at the origin. -/
theorem X_add_inv_notMem_ringAt_zero :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) ∉ RatFunc.ringAt (0 : ℂ) := by
  intro h
  have hX : (RatFunc.X : RatFunc ℂ) ∈ RatFunc.ringAt (0 : ℂ) := by
    rw [← RatFunc.algebraMap_X]
    exact RatFunc.algebraMap_mem_ringAt 0 X
  have h1 := RatFunc.inv_X_sub_C_notMem_ringAt (0 : ℂ)
  rw [map_zero, sub_zero, RatFunc.algebraMap_X] at h1
  exact h1 (by simpa using sub_mem h hX)

open Classical in
/-- The rational function `X + X⁻¹` has a pole at infinity. -/
theorem X_add_inv_notMem_ringAtInfty :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) ∉ RatFunc.ringAtInfty ℂ := by
  intro h
  have hX : (RatFunc.X⁻¹ : RatFunc ℂ) ∈ RatFunc.ringAtInfty ℂ := by
    change RatFunc.inftyValuation ℂ RatFunc.X⁻¹ ≤ 1
    rw [map_inv₀, RatFunc.inftyValuation.X, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp]
    decide
  exact RatFunc.X_notMem_ringAtInfty (by simpa using sub_mem h hX)

/-- The rational function `X + X⁻¹` has no pole at a point other than the origin. -/
theorem X_add_inv_mem_ringAt {a : ℂ} (ha : a ≠ 0) :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) ∈ RatFunc.ringAt a := by
  have hX : (RatFunc.X : RatFunc ℂ) ∈ RatFunc.ringAt a := by
    rw [← RatFunc.algebraMap_X]
    exact RatFunc.algebraMap_mem_ringAt a X
  have h1 := RatFunc.inv_X_sub_C_mem_ringAt (Ne.symm ha)
  rw [map_zero, sub_zero, RatFunc.algebraMap_X] at h1
  exact add_mem hX h1


/-- A valuation of the field of rational functions that is `1` on the polynomials not vanishing
at `c` and smaller than `1` on `X - c` takes on a nonzero polynomial the value of `X - c` to the
power the multiplicity of `c` as a root. -/
theorem valuation_algebraMap_eq_pow_rootMultiplicity {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation (RatFunc ℂ) Γ) (c : ℂ)
    (h1 : ∀ p : ℂ[X], p.eval c ≠ 0 → v (algebraMap ℂ[X] (RatFunc ℂ) p) = 1)
    {p : ℂ[X]} (hp : p ≠ 0) :
    v (algebraMap ℂ[X] (RatFunc ℂ) p) =
      v (algebraMap ℂ[X] (RatFunc ℂ) (X - C c)) ^ p.rootMultiplicity c := by
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  have hqc : q.eval c ≠ 0 := fun h => hdvd (dvd_iff_isRoot.2 h)
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, map_mul, map_pow, h1 q hqc, mul_one]

/-- For a valuation of the field of rational functions that is `1` on the polynomials not
vanishing at `c` and smaller than `1` on `X - c`, a quotient of two nonzero polynomials has value
at most `1` exactly when `c` is a root of the denominator of multiplicity at most that of the
numerator. -/
theorem valuation_div_le_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (RatFunc ℂ) Γ) (c : ℂ)
    (h1 : ∀ p : ℂ[X], p.eval c ≠ 0 → v (algebraMap ℂ[X] (RatFunc ℂ) p) = 1)
    (h2 : v (algebraMap ℂ[X] (RatFunc ℂ) (X - C c)) < 1) {p q : ℂ[X]} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    v (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) ≤ 1 ↔
      q.rootMultiplicity c ≤ p.rootMultiplicity c := by
  have ht0 : 0 < v (algebraMap ℂ[X] (RatFunc ℂ) (X - C c)) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 (X_sub_C_ne_zero c)
  rw [map_div₀, valuation_algebraMap_eq_pow_rootMultiplicity v c h1 hp,
    valuation_algebraMap_eq_pow_rootMultiplicity v c h1 hq, div_le_one₀ (pow_pos ht0 _),
    pow_le_pow_iff_right_of_lt_one₀ ht0 h2]

/-- A valuation of the field of rational functions that is `1` on the polynomials not vanishing
at `c` and smaller than `1` on `X - c` has the rational functions without a pole at `c` as its
valuation ring. -/
theorem valuation_le_one_iff_mem_ringAt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (RatFunc ℂ) Γ) (c : ℂ)
    (h1 : ∀ p : ℂ[X], p.eval c ≠ 0 → v (algebraMap ℂ[X] (RatFunc ℂ) p) = 1)
    (h2 : v (algebraMap ℂ[X] (RatFunc ℂ) (X - C c)) < 1) (r : RatFunc ℂ) :
    v r ≤ 1 ↔ r ∈ RatFunc.ringAt c := by
  have hu1 : ∀ p : ℂ[X], p.eval c ≠ 0 →
      (idealXSubC c).valuation (RatFunc ℂ) (algebraMap ℂ[X] (RatFunc ℂ) p) = 1 := by
    intro p hp
    rw [(idealXSubC c).valuation_eq_one_iff_notMem]
    intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hmem
    exact hp (by rw [hq]; simp)
  have hu2 : (idealXSubC c).valuation (RatFunc ℂ) (algebraMap ℂ[X] (RatFunc ℂ) (X - C c)) < 1 :=
    ((idealXSubC c).valuation_lt_one_iff_mem _).2 (Ideal.subset_span rfl)
  induction r using RatFunc.induction_on with
  | f p q hq =>
    by_cases hp : p = 0
    · subst hp
      simp only [map_zero, zero_div, zero_le, true_iff]
      exact zero_mem _
    · rw [valuation_div_le_one_iff v c h1 h2 hp hq]
      exact (valuation_div_le_one_iff _ c hu1 hu2 hp hq).symm


/-- A polynomial in a rational function without a pole at `a` has no pole at `a`. -/
theorem aeval_mem_ringAt {a : ℂ} {y : RatFunc ℂ} (hy : y ∈ RatFunc.ringAt a) (p : ℂ[X]) :
    aeval y p ∈ RatFunc.ringAt a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n k =>
    rw [aeval_monomial, RatFunc.algebraMap_eq_C]
    exact mul_mem (RatFunc.C_mem_ringAt a k) (pow_mem hy n)

/-- For `a ≠ 0` the rational function `X + X⁻¹ - (a + a⁻¹)` vanishes at `a`. -/
theorem valuation_X_add_inv_sub_lt_one {a : ℂ} (ha : a ≠ 0) :
    (idealXSubC a).valuation (RatFunc ℂ)
      (RatFunc.X + RatFunc.X⁻¹ - algebraMap ℂ (RatFunc ℂ) (a + a⁻¹)) < 1 := by
  have hX0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hC0 : (RatFunc.C a : RatFunc ℂ) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact ha
  have hXinv : (RatFunc.X⁻¹ : RatFunc ℂ) ∈ RatFunc.ringAt a := by
    have h1 := RatFunc.inv_X_sub_C_mem_ringAt (Ne.symm ha)
    rwa [map_zero, sub_zero, RatFunc.algebraMap_X] at h1
  have hz : (1 - RatFunc.C a⁻¹ * RatFunc.X⁻¹ : RatFunc ℂ) ∈ RatFunc.ringAt a :=
    sub_mem (one_mem _) (mul_mem (RatFunc.C_mem_ringAt a a⁻¹) hXinv)
  have hXa : (idealXSubC a).valuation (RatFunc ℂ) (algebraMap ℂ[X] (RatFunc ℂ) (X - C a)) < 1 :=
    ((idealXSubC a).valuation_lt_one_iff_mem _).2 (Ideal.subset_span rfl)
  have heq : (RatFunc.X + RatFunc.X⁻¹ - algebraMap ℂ (RatFunc ℂ) (a + a⁻¹) : RatFunc ℂ) =
      algebraMap ℂ[X] (RatFunc ℂ) (X - C a) * (1 - RatFunc.C a⁻¹ * RatFunc.X⁻¹) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, map_add,
      map_inv₀]
    field_simp
    ring
  rw [heq, map_mul]
  exact mul_lt_one_of_lt_of_le hXa hz


variable {φ : curve.functionField →+* diagCurve.functionField}
  (hφ : ∀ (f : characterCoordinateRing (Multiplicative ℤ)) (g : coordinateRing (Multiplicative ℤ)),
    (∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
      (g : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
        (f : characterSet (Multiplicative ℤ) → ℂ) (characterMapB ρ)) →
    φ (algebraMap (characterCoordinateRing (Multiplicative ℤ)) curve.functionField f) =
      algebraMap (coordinateRing (Multiplicative ℤ)) diagCurve.functionField g)

include hφ in
/-- In the rational coordinates, a homomorphism of function fields compatible with the character
map fixes the constants. -/
theorem symm_map_algebraMap (c : ℂ) :
    ratFuncEquivDiag.symm (φ (ratFuncEquivCurve (algebraMap ℂ (RatFunc ℂ) c))) =
      algebraMap ℂ (RatFunc ℂ) c := by
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply ℂ
      (characterCoordinateRing (Multiplicative ℤ))
    curve.functionField, hφ _ (algebraMap ℂ (coordinateRing (Multiplicative ℤ)) c) fun ρ => rfl,
    ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

include hφ in
/-- In the rational coordinates, a homomorphism of function fields compatible with the character
map sends `x` to `u + u⁻¹`. -/
theorem symm_map_X :
    ratFuncEquivDiag.symm (φ (ratFuncEquivCurve RatFunc.X)) = RatFunc.X + RatFunc.X⁻¹ := by
  have h := hφ coordinate (entry (Multiplicative.ofAdd 1) 0 0 + entry (Multiplicative.ofAdd 1) 1 1)
    fun ρ => by
      simp [coordinate, characterMapB, traceFunction, character, entry_apply, Matrix.trace_fin_two]
  rw [ratFuncEquivCurve_X, h, map_add, algebraMap_entry_one_one, toAdd_ofAdd, zpow_neg, zpow_one,
    ← ratFuncEquivDiag_X, map_add, map_inv₀, AlgEquiv.symm_apply_apply]

include hφ in
/-- In the rational coordinates, a homomorphism of function fields compatible with the character
map sends a polynomial `p(x)` to `p(u + u⁻¹)`. -/
theorem symm_map_polynomial (p : ℂ[X]) :
    ratFuncEquivDiag.symm (φ (ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) p))) =
      aeval (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
  | monomial n k =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      ← RatFunc.algebraMap_eq_C, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      symm_map_algebraMap hφ, symm_map_X hφ, map_mul, map_pow, aeval_C, aeval_X]

include hφ in
/-- A point of the curve of diagonal representations, given by a place `y` of the field of
rational functions in `u`, lies over the point `x = ∞` of the curve of characters exactly when
`u + u⁻¹` has a pole at `y`. -/
theorem comap_place_eq_iff (y : Place ℂ (RatFunc ℂ)) :
    (curvePlace (placeInfty ℂ)).ring =
        (diagPlace y).ring.comap φ ↔
      (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) ∉ y.ring := by
  classical
  constructor
  · intro h hy
    have h1 : ratFuncEquivCurve RatFunc.X ∈
        (diagPlace y).ring.comap φ := by
      rw [ValuationSubring.mem_comap, Place.mem_comap_ring_iff, symm_map_X hφ]
      exact hy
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
      rw [symm_map_X hφ, ← not_le, ValuationSubring.valuation_le_one_iff]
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
/-- The point `u = 0` of the curve of diagonal representations lies over the point `x = ∞` of
the curve of characters. -/
theorem comap_place_zero_eq :
    (curvePlace (placeInfty ℂ)).ring =
      (diagPlace (placeAt 0)).ring.comap φ :=
  (comap_place_eq_iff hφ (placeAt 0)).2 X_add_inv_notMem_ringAt_zero

include hφ in
/-- The point `u = ∞` of the curve of diagonal representations lies over the point `x = ∞` of
the curve of characters. -/
theorem comap_place_infty_eq :
    (curvePlace (placeInfty ℂ)).ring =
      (diagPlace (placeInfty ℂ)).ring.comap φ :=
  (comap_place_eq_iff hφ (placeInfty ℂ)).2 X_add_inv_notMem_ringAtInfty

include hφ in
/-- A point `u = a` with `a ≠ 0` of the curve of diagonal representations does not lie over the
point `x = ∞` of the curve of characters. -/
theorem comap_place_ne {a : ℂ} (ha : a ≠ 0) :
    (curvePlace (placeInfty ℂ)).ring ≠
      (diagPlace (placeAt a)).ring.comap φ :=
  fun h => (comap_place_eq_iff hφ (placeAt a)).1 h (X_add_inv_mem_ringAt ha)

include hφ in
/-- The point `u = 1` of the curve of diagonal representations does not lie over the point
`x = ∞` of the curve of characters. -/
theorem comap_place_one_ne :
    (curvePlace (placeInfty ℂ)).ring ≠
      (diagPlace (placeAt 1)).ring.comap φ :=
  comap_place_ne hφ one_ne_zero

include hφ in
/-- A point `u = a` with `a ≠ 0` of the curve of diagonal representations lies over the point
`x = a + a⁻¹` of the curve of characters. -/
theorem comap_place_at_eq {a : ℂ} (ha : a ≠ 0) :
    (curvePlace (placeAt (a + a⁻¹))).ring = (diagPlace (placeAt a)).ring.comap φ := by
  let ψ : RatFunc ℂ →+* RatFunc ℂ :=
    (ratFuncEquivDiag.symm : diagCurve.functionField →+* RatFunc ℂ).comp
      (φ.comp (ratFuncEquivCurve : RatFunc ℂ →+* curve.functionField))
  let w := ((idealXSubC a).valuation (RatFunc ℂ)).comap ψ
  have hy : (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) ∈ RatFunc.ringAt a := X_add_inv_mem_ringAt ha
  have hlt := valuation_X_add_inv_sub_lt_one ha
  have h2 : w (algebraMap ℂ[X] (RatFunc ℂ) (X - C (a + a⁻¹))) < 1 := by
    change (idealXSubC a).valuation (RatFunc ℂ) (ratFuncEquivDiag.symm
      (φ (ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) (X - C (a + a⁻¹)))))) < 1
    rw [symm_map_polynomial hφ, map_sub, aeval_X, aeval_C]
    exact hlt
  have h1 : ∀ p : ℂ[X], p.eval (a + a⁻¹) ≠ 0 → w (algebraMap ℂ[X] (RatFunc ℂ) p) = 1 := by
    intro p hp
    change (idealXSubC a).valuation (RatFunc ℂ) (ratFuncEquivDiag.symm
      (φ (ratFuncEquivCurve (algebraMap ℂ[X] (RatFunc ℂ) p)))) = 1
    rw [symm_map_polynomial hφ]
    obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (a := a + a⁻¹) (p := p)
    have hpg : p = C (p.eval (a + a⁻¹)) + (X - C (a + a⁻¹)) * g := by
      rw [← hg]; ring
    have hconst : (idealXSubC a).valuation (RatFunc ℂ)
        (algebraMap ℂ (RatFunc ℂ) (p.eval (a + a⁻¹))) = 1 := by
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
        (idealXSubC a).valuation_eq_one_iff_notMem]
      intro hmem
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hmem
      have h3 := congrArg (Polynomial.eval a) hq
      simp only [eval_C, eval_mul, eval_sub, eval_X, sub_self, zero_mul] at h3
      exact hp h3
    have hrest : (idealXSubC a).valuation (RatFunc ℂ)
        ((RatFunc.X + RatFunc.X⁻¹ - algebraMap ℂ (RatFunc ℂ) (a + a⁻¹)) *
          aeval (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) g) < 1 := by
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le hlt (aeval_mem_ringAt hy g)
    conv_lhs => rw [hpg]
    rw [map_add, map_mul, map_sub, aeval_C, aeval_C, aeval_X, add_comm,
      Valuation.map_add_eq_of_lt_right _ (by rw [hconst]; exact hrest), hconst]
  ext z
  obtain ⟨r, rfl⟩ := ratFuncEquivCurve.surjective z
  rw [ratFuncEquivCurve_mem_curvePlace_iff]
  exact (valuation_le_one_iff_mem_ringAt w (a + a⁻¹) h1 h2 r).symm

end CharacterVariety.Cyclic
