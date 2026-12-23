/-
Tests for torus links and torus knots.
-/
import Canon.Knot.Torus
import Canon.Knot.Torus.Witnesses.Annulus
import Canon.Knot.Torus.Witnesses.Carrier
import Canon.Knot.Torus.Witnesses.Hopf
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.Torus.Witnesses.Linking
import Canon.Knot.Torus.Witnesses.Radius
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Knot.TorusKnot
import Canon.Lemmas.Knot.TorusKnotCurve
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for `Knot.torusLink` and `Knot.torusKnot`
-/

namespace Knot

namespace TorusSanity

open Real
open scoped Manifold ContDiff

/-! ### Values of the parametrization -/

/-- The torus knot `T(p, q)` is the curve `t ↦ (e^{iqt}, e^{ipt}) / √2`: its first complex
coordinate winds `q` times and its second one `p` times. -/
theorem torusKnot_apply (p q : ℤ) (h : Int.gcd p q = 1) (t : ℝ) :
    (torusKnot p q h 0 t).1 =
      !₂[cos (q * t) / √2, sin (q * t) / √2, cos (p * t) / √2, sin (p * t) / √2] := by
  show torusCurve p q 0 t = _
  simp [torusCurve, torusPoint, h, div_eq_inv_mul]

/-- The torus knot `T(2, 3)` starts at the point `(1, 0, 1, 0) / √2`. -/
theorem torusKnot_two_three_zero :
    (torusKnot 2 3 (by decide) 0 0).1 = !₂[1 / √2, 0, 1 / √2, 0] := by
  rw [torusKnot_apply]
  simp

/-- After a quarter of its period the torus knot `T(2, 3)` is at `(0, -1, -1, 0) / √2`. -/
theorem torusKnot_two_three_quarter :
    (torusKnot 2 3 (by decide) 0 (π / 2)).1 = !₂[0, -1 / √2, -1 / √2, 0] := by
  rw [torusKnot_apply]
  have h1 : ((3 : ℤ) : ℝ) * (π / 2) = π / 2 + π := by push_cast; ring
  have h2 : ((2 : ℤ) : ℝ) * (π / 2) = π := by push_cast; ring
  rw [h1, h2]
  simp [cos_add, sin_add]

/-- The velocity of the torus knot `T(p, q)` at its base point `(1, 0, 1, 0) / √2` is
`(0, q, 0, p) / √2`: the first complex coordinate turns counterclockwise at speed `q` and the
second at speed `p`. -/
theorem deriv_torusKnot_zero (p q : ℤ) (h : Int.gcd p q = 1) :
    deriv (fun t => (torusKnot p q h 0 t).1) 0 = !₂[0, q / √2, 0, p / √2] := by
  have hf : (fun t => (torusKnot p q h 0 t).1) = fun t : ℝ =>
      !₂[cos (q * t) / √2, sin (q * t) / √2, cos (p * t) / √2, sin (p * t) / √2] :=
    funext fun t => torusKnot_apply p q h t
  rw [hf]
  apply HasDerivAt.deriv
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa using (hasDerivAt_cos_mul (q : ℝ) 0).div_const (√2)
  · simpa using (hasDerivAt_sin_mul (q : ℝ) 0).div_const (√2)
  · simpa using (hasDerivAt_cos_mul (p : ℝ) 0).div_const (√2)
  · simpa using (hasDerivAt_sin_mul (p : ℝ) 0).div_const (√2)

/-- The first component of the torus link `T(2, 2)` is the great circle `z₁ = z₂`, run through as
`t ↦ (e^{it}, e^{it}) / √2`. -/
theorem torusLink_two_two_zero (t : ℝ) :
    (torusLink 2 2 ⟨0, by decide⟩ t).1 = !₂[cos t / √2, sin t / √2, cos t / √2, sin t / √2] := by
  show torusCurve 2 2 0 t = _
  simp [torusCurve, torusPoint, div_eq_inv_mul]

/-- The second component of the torus link `T(2, 2)` is the great circle `z₁ = -z₂`, run through
as `t ↦ (i e^{it}, -i e^{it}) / √2`. -/
theorem torusLink_two_two_one (t : ℝ) :
    (torusLink 2 2 ⟨1, by decide⟩ t).1 =
      !₂[-sin t / √2, cos t / √2, sin t / √2, -cos t / √2] := by
  have key : torusCurve 2 2 1 t = torusPoint (1 / √2) (1 / √2) (t + π / 2) (t - π / 2) := by
    have h : Int.gcd 2 2 = 2 := by decide
    have e1 : (1 : ℝ) * t + 2 * π * 1 * 2 / (2 ^ 2 + 2 ^ 2) = t + π / 2 := by ring
    have e2 : (1 : ℝ) * t - 2 * π * 1 * 2 / (2 ^ 2 + 2 ^ 2) = t - π / 2 := by ring
    simp only [torusCurve, h, Nat.cast_ofNat, Int.cast_ofNat, Nat.cast_one, Int.ediv_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Int.cast_one, e1, e2]
  show torusCurve 2 2 1 t = _
  rw [key]
  simp only [torusPoint, cos_add_pi_div_two, sin_add_pi_div_two, cos_sub_pi_div_two,
    sin_sub_pi_div_two]
  simp [div_eq_inv_mul]

/-- The torus link `T(4, 6)` has two components, and the first one is the torus knot `T(2, 3)`. -/
theorem torusLink_four_six_zero (t : ℝ) :
    (torusLink 4 6 ⟨0, by decide⟩ t).1 = (torusKnot 2 3 (by decide) 0 t).1 := by
  rw [torusKnot_apply]
  show torusCurve 4 6 0 t = _
  have h : Int.gcd 4 6 = 2 := by decide
  simp only [torusCurve, torusPoint, h]
  norm_num
  simp [div_eq_inv_mul]

/-- The first component of the torus link `T(2, 2)` is the torus knot `T(1, 1)`, the great circle
`z₁ = z₂`. -/
theorem torusLink_two_two_zero_eq_torusKnot (t : ℝ) :
    (torusLink 2 2 ⟨0, by decide⟩ t).1 = (torusKnot 1 1 (by decide) 0 t).1 := by
  rw [torusKnot_apply, torusLink_two_two_zero]
  simp

/-- For coprime `p`, `q` every component of the torus link `T(p, q)` is the torus knot `T(p, q)`:
the link has one component, so the index chosen in `torusKnot` does not matter. -/
theorem torusLink_component_eq_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    (i : Fin (Int.gcd p q)) : (torusLink p q).component i = torusKnot p q h := by
  have hi : i = ⟨0, h ▸ Nat.one_pos⟩ := Fin.ext (by have := i.isLt; omega)
  rw [hi]
  rfl

/-- The torus link `T(0, 0)` has no component: its image is empty. -/
theorem carrier_torusLink_zero_zero : (torusLink 0 0).carrier = ∅ := by
  have h : IsEmpty (Fin (Int.gcd 0 0)) := by
    rw [Int.gcd_zero_left]
    exact Fin.isEmpty
  simp [Link.carrier]

/-! ### The points of a torus link -/

/-- The complex number `e^{ia}` in coordinates. -/
theorem exp_mul_I_eq_mk (a : ℝ) : Complex.exp (a * Complex.I) = ⟨cos a, sin a⟩ := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Dividing by the greatest common divisor commutes with cross multiplication. -/
theorem int_mul_ediv_gcd_comm (p q : ℤ) :
    p * (q / (Int.gcd p q : ℤ)) = q * (p / (Int.gcd p q : ℤ)) := by
  have h1 := Int.ediv_mul_cancel (Int.gcd_dvd_left p q)
  have h2 := Int.ediv_mul_cancel (Int.gcd_dvd_right p q)
  calc p * (q / (Int.gcd p q : ℤ))
      = (p / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ)) * (q / (Int.gcd p q : ℤ)) := by rw [h1]
    _ = (q / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ)) * (p / (Int.gcd p q : ℤ)) := by ring
    _ = q * (p / (Int.gcd p q : ℤ)) := by rw [h2]

/-- Every point `(z₁, z₂)` of the torus link `T(p, q)` satisfies `(√2 z₁)^p = (√2 z₂)^q`. -/
theorem torusLink_carrier_equation (p q : ℤ)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ (torusLink p q).carrier) :
    (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ) ^ p = (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ) ^ q := by
  obtain ⟨k, t, rfl⟩ : ∃ (k : Fin (Int.gcd p q)) (t : ℝ), torusLink p q k t = x := by
    simpa [Link.carrier] using hx
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hpq : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by
    have hd : 0 < Int.gcd p q := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    intro h0
    have hp : (p : ℝ) = 0 := by nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]
    have hq : (q : ℝ) = 0 := by nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]
    have hp' : p = 0 := by exact_mod_cast hp
    have hq' : q = 0 := by exact_mod_cast hq
    rw [hp', hq'] at hd
    simp at hd
  set a : ℝ := ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t
    + 2 * π * (k : ℕ) * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) with ha
  set b : ℝ := ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t
    - 2 * π * (k : ℕ) * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) with hb
  have hx : (torusLink p q k t).1 = torusPoint (1 / √2) (1 / √2) a b := rfl
  have e0 : √2 * (torusLink p q k t).1 0 = cos a := by
    rw [hx, torusPoint.apply_zero]; field_simp
  have e1 : √2 * (torusLink p q k t).1 1 = sin a := by
    rw [hx, torusPoint.apply_one]; field_simp
  have e2 : √2 * (torusLink p q k t).1 2 = cos b := by
    rw [hx, torusPoint.apply_two]; field_simp
  have e3 : √2 * (torusLink p q k t).1 3 = sin b := by
    rw [hx, torusPoint.apply_three]; field_simp
  rw [e0, e1, e2, e3, ← exp_mul_I_eq_mk, ← exp_mul_I_eq_mk, ← Complex.exp_int_mul,
    ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(k : ℕ), ?_⟩
  have hcomm : (p : ℝ) * ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) =
      (q : ℝ) * ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast int_mul_ediv_gcd_comm p q
  have key : (p : ℝ) * a = q * b + (k : ℕ) * (2 * π) := by
    rw [ha, hb]
    field_simp
    linear_combination ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * t * hcomm
  have keyC : ((p : ℝ) : ℂ) * (a : ℂ) = (q : ℝ) * (b : ℂ) + ((k : ℕ) : ℝ) * (2 * π) := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at keyC ⊢
  linear_combination Complex.I * keyC

/-- Every point of a torus link lies on the Clifford torus `|z₁|² = |z₂|² = 1/2`. -/
theorem torusLink_carrier_subset_cliffordTorus (p q : ℤ)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ (torusLink p q).carrier) :
    x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 := by
  obtain ⟨k, t, rfl⟩ : ∃ (k : Fin (Int.gcd p q)) (t : ℝ), torusLink p q k t = x := by
    simpa [Link.carrier] using hx
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : ∃ a b, (torusLink p q k t).1 = torusPoint (1 / √2) (1 / √2) a b := ⟨_, _, rfl⟩
  obtain ⟨a, b, hab⟩ := hx
  rw [hab]
  simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, mul_pow, div_pow, h2, one_pow]
  constructor
  · have := cos_sq_add_sin_sq a
    linarith
  · have := cos_sq_add_sin_sq b
    linarith

/-- A point `(z₁, z₂)` of `S³ ⊂ ℂ²` lies on the torus link `T(p, q)`, for `p`, `q` not both zero,
if and only if `|z₁|² = |z₂|² = 1/2` and `(√2 z₁)^p = (√2 z₂)^q`. -/
theorem mem_carrier_torusLink_iff (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusLink p q).carrier ↔
      x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 ∧
        (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ) ^ p = (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ) ^ q :=
  _root_.Knot.mem_carrier_torusLink_iff p q hpq x

/-- A point `(z₁, z₂)` of `S³ ⊂ ℂ²` lies on the torus knot `T(p, q)` if and only if
`|z₁|² = |z₂|² = 1/2` and `(√2 z₁)^p = (√2 z₂)^q`. -/
theorem mem_carrier_torusKnot_iff (p q : ℤ) (h : Int.gcd p q = 1)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusKnot p q h).carrier ↔
      x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 ∧
        (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ) ^ p = (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ) ^ q :=
  _root_.Knot.mem_carrier_torusKnot_iff p q h x

/-- The torus knot `T(p, q)` has the same points as the torus link `T(p, q)`. -/
theorem carrier_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    (torusKnot p q h).carrier = (torusLink p q).carrier :=
  _root_.Knot.carrier_torusKnot p q h

/-- The point `(1, -1) / √2` of the Clifford torus is not on the torus knot `T(2, 3)`. -/
theorem torusKnot_two_three_avoids (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : x ∈ (torusKnot 2 3 (by decide)).carrier) : x.1 ≠ !₂[1 / √2, 0, -1 / √2, 0] := by
  intro h
  have h3 := ((_root_.Knot.mem_carrier_torusKnot_iff 2 3 (by decide) x).1 hx).2.2
  have h2 : √2 * (1 / √2) = 1 := by
    have : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
  have e : √2 * (-1 / √2) = -1 := by rw [neg_div, mul_neg, h2]
  rw [h] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2, e, mul_zero] at h3
  have h4 := congrArg Complex.re h3
  have e1 : ((⟨1, 0⟩ : ℂ)) = 1 := rfl
  have e2 : ((⟨-1, 0⟩ : ℂ)) = -1 := by apply Complex.ext <;> simp
  rw [e1, e2] at h4
  norm_num at h4

/-- The torus link `T(2, 2)` is the union of the two great circles `z₂ = z₁` and `z₂ = -z₁`. -/
theorem mem_carrier_torusLink_two_two_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusLink 2 2).carrier ↔
      (x.1 2 = x.1 0 ∧ x.1 3 = x.1 1) ∨ (x.1 2 = -x.1 0 ∧ x.1 3 = -x.1 1) :=
  _root_.Knot.mem_carrier_torusLink_two_two_iff x

/-- The torus knot `T(p, q)` has exactly `|p|` points on the circle `z₂ = 1/√2` of the Clifford
torus, a meridian of the solid torus `|z₁| ≤ 1/√2`. -/
theorem ncard_torusKnot_inter_meridian (p q : ℤ) (h : Int.gcd p q = 1) (hp : p ≠ 0) :
    {x ∈ (torusKnot p q h).carrier | x.1 2 = 1 / √2 ∧ x.1 3 = 0}.ncard = p.natAbs :=
  ncard_carrier_torusKnot_inter_meridian p q h hp

/-- The torus knot `T(p, q)` has exactly `|q|` points on the circle `z₁ = 1/√2` of the Clifford
torus, a longitude of the solid torus `|z₁| ≤ 1/√2`. -/
theorem ncard_torusKnot_inter_longitude (p q : ℤ) (h : Int.gcd p q = 1) (hq : q ≠ 0) :
    {x ∈ (torusKnot p q h).carrier | x.1 0 = 1 / √2 ∧ x.1 1 = 0}.ncard = q.natAbs :=
  ncard_carrier_torusKnot_inter_longitude p q h hq

/-- The torus link `T(p, q)` has exactly `|p|` points on the circle `z₂ = 1/√2` of the Clifford
torus. -/
theorem ncard_torusLink_inter_meridian (p q : ℤ) (hp : p ≠ 0) :
    {x ∈ (torusLink p q).carrier | x.1 2 = 1 / √2 ∧ x.1 3 = 0}.ncard = p.natAbs :=
  ncard_carrier_torusLink_inter_meridian p q hp

/-- The torus link `T(p, q)` has exactly `|q|` points on the circle `z₁ = 1/√2` of the Clifford
torus. -/
theorem ncard_torusLink_inter_longitude (p q : ℤ) (hq : q ≠ 0) :
    {x ∈ (torusLink p q).carrier | x.1 0 = 1 / √2 ∧ x.1 1 = 0}.ncard = q.natAbs :=
  ncard_carrier_torusLink_inter_longitude p q hq

/-- For positive integers `p` and `q`, the set of the points `(z₁, z₂)` of `S³ ⊂ ℂ²` with
`z₁^p = z₂^q`, which lies on a torus `|z₁| = r₁`, `|z₂| = r₂` that is the Clifford torus only
for `p = q`, is the set of points of a link isotopic to the torus link `T(p, q)`. -/
theorem exists_isotopic_torusLink_carrier_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd p q),
      L.IsotopicB (torusLink p q) ∧
        L.carrier = {x | (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} :=
  TorusRadius.exists_isotopic_torusLink_carrier_eq hp hq

/-- For coprime positive integers `p` and `q`, the set of the points `(z₁, z₂)` of `S³ ⊂ ℂ²` with
`z₁^p = z₂^q` is the set of points of a knot isotopic to the torus knot `T(p, q)`. -/
theorem exists_isotopic_torusKnot_carrier_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd p q = 1) :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsotopicB (torusKnot p q h) ∧
        K.carrier = {x | (⟨x.1 0, x.1 1⟩ : ℂ) ^ p = (⟨x.1 2, x.1 3⟩ : ℂ) ^ q} :=
  TorusRadius.exists_isotopic_torusKnot_carrier_eq hp hq h

/-- The Clifford torus `|z₁| = |z₂| = 1/√2` minus the torus knot `T(p, q)` is an open annulus: it
is homeomorphic to the product of a circle and a line.  So the knot is a simple closed curve on the
torus that does not bound a disc there. -/
theorem cliffordTorus_diff_torusKnot_homeomorph (p q : ℤ) (h : Int.gcd p q = 1) :
    Nonempty (↥({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2} \
          (torusKnot p q h).carrier) ≃ₜ Circle × ℝ) :=
  TorusAnnulus.nonempty_homeomorph_cliffordTorus_diff_torusKnot p q h

/-! ### Symmetries -/

/-- Changing the signs of both `p` and `q` reverses the orientation of the torus knot. -/
theorem torusKnot_neg_neg (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd (-p) (-q) = 1) :
    torusKnot (-p) (-q) h' = (torusKnot p q h).reverse :=
  _root_.Knot.torusKnot_neg_neg p q h h'

/-- Changing the sign of `q` reflects the torus knot in the hyperplane `x₁ = 0` of `ℝ⁴`, that is,
conjugates the first complex coordinate: `T(p, -q)` is the mirror image of `T(p, q)`. -/
theorem torusKnot_neg_right (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd p (-q) = 1) (t : ℝ) :
    (torusKnot p (-q) h' 0 t).1 =
      !₂[(torusKnot p q h 0 t).1 0, -(torusKnot p q h 0 t).1 1, (torusKnot p q h 0 t).1 2,
        (torusKnot p q h 0 t).1 3] := by
  rw [torusKnot_apply, torusKnot_apply]
  push_cast
  simp [neg_div]

/-- Torus knots are invertible: reversing the orientation gives an isotopic knot. -/
theorem torusKnot_isotopic_reverse (p q : ℤ) (h : Int.gcd p q = 1) :
    (torusKnot p q h).IsotopicB (torusKnot p q h).reverse :=
  _root_.Knot.torusKnot_isotopic_reverse p q h

/-- Exchanging `p` and `q` does not change the torus knot up to isotopy. -/
theorem torusKnot_isotopic_swap (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd q p = 1) :
    (torusKnot p q h).IsotopicB (torusKnot q p h') :=
  _root_.Knot.torusKnot_isotopic_swap p q h h'

/-- With `d = gcd(p, q)`, every component of the torus link `T(p, q)` is isotopic to the torus knot
`T(p / d, q / d)`: the link consists of `d` parallel copies of this knot. -/
theorem torusLink_component_isotopic (p q : ℤ) (k : Fin (Int.gcd p q))
    (h : Int.gcd (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) = 1) :
    ((torusLink p q).component k).IsotopicB
      (torusKnot (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) h) :=
  _root_.Knot.torusLink_component_isotopic p q k h

/-! ### Knot and link types -/

/-- The torus link `T(2, 2)` is the Hopf link of the two coordinate circles of `S³ ⊂ ℂ²`: a link
whose components are `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` is isotopic to it. -/
theorem hopf_isotopic_torusLink_two_two
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, (L 0 t).1 = !₂[cos t, sin t, 0, 0]) (h1 : ∀ t, (L 1 t).1 = !₂[0, 0, cos t, sin t]) :
    L.IsotopicB (torusLink 2 2) := by
  have hL : L = TorusHopf.coordinateHopf := by
    refine Link.ext fun i t => Subtype.ext ?_
    fin_cases i
    · exact (h0 t).trans (TorusHopf.coordinateHopf_zero t).symm
    · exact (h1 t).trans (TorusHopf.coordinateHopf_one t).symm
  rw [hL]
  exact TorusHopf.coordinateHopf_isotopic_torusLink

/-- The torus link `T(2, 2)` is the positive Hopf link made of two copies of the unknot `T(1, 1)`:
its first component is the torus knot `T(1, 1)`, the great circle `z₁ = z₂`, and its two components
have linking number `+1`. -/
theorem torusLink_two_two_component_and_sphereLinkingNumber :
    (torusLink 2 2).component ⟨0, by decide⟩ = torusKnot 1 1 (by decide) ∧
      (torusLink 2 2).sphereLinkingNumber ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
  refine ⟨Link.ext fun i t => Subtype.ext ?_, TorusHopf.sphereLinkingNumber_torusLink_two_two⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [torusKnot_apply]
  exact (torusLink_two_two_zero t).trans (by simp)

/-- The torus knot `T(p, 1)` winds `p` times around the great circle `z₂ = 0`: the link formed by
this circle, run through as `t ↦ (e^{it}, 0)`, and by `T(p, 1)` has linking number `p`.  For
`p = 1` it is the positive Hopf link. -/
theorem exists_link_greatCircle_torusKnot_sphereLinkingNumber (p : ℤ) :
    ∃ L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, (L 0 t).1 = !₂[cos t, sin t, 0, 0]) ∧ L.component 1 = torusKnot p 1 (by simp) ∧
        L.sphereLinkingNumber 0 1 = p :=
  ⟨TorusHopf.windingLink p, TorusHopf.windingLink_zero p,
    TorusHopf.windingLink_component_one p _, TorusHopf.sphereLinkingNumber_windingLink p⟩

/-- A torus knot `T(p, q)` with `p ∣ q` or `q ∣ p`, that is, with `p` or `q` equal to `1` or `-1`,
is the unknot. -/
theorem torusKnot_isotopic_unknot_of_dvd (p q : ℤ) (h : Int.gcd p q = 1) (hd : p ∣ q ∨ q ∣ p) :
    (torusKnot p q h).IsotopicB unknot.toSphere :=
  _root_.Knot.torusKnot_isotopic_unknot_of_dvd p q h hd

/-- The torus knot `T(2, 3)` is the right-handed trefoil. -/
theorem rightTrefoil_isotopic_torusKnot_two_three :
    rightTrefoil.toSphere.IsotopicB (torusKnot 2 3 (by decide)) :=
  (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)).trans
    (_root_.Knot.torusKnot_isotopic_swap 3 2 _ _)

/-- The torus knot `T(2, -3)` is the left-handed trefoil. -/
theorem leftTrefoil_isotopic_torusKnot_two_neg_three :
    leftTrefoil.toSphere.IsotopicB (torusKnot 2 (-3) (by decide)) :=
  (TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot (by decide)).trans
    (_root_.Knot.torusKnot_isotopic_swap (-3) 2 _ _)

/-- The torus knot `T(2, 3)` is knotted: it is not isotopic to the unknot. -/
theorem not_isotopic_torusKnot_two_three_unknot :
    ¬ (torusKnot 2 3 (by decide)).IsotopicB unknot.toSphere := fun h =>
  TrefoilTorus.not_isotopic_torusKnot_three_two_unknot (by decide)
    ((_root_.Knot.torusKnot_isotopic_swap 3 2 _ _).trans h)

/-- A knot of the 3-sphere that runs once through the great circle `t ↦ (e^{it}, 0)` is the image
of the plane circle `Knot.unknot` under the inverse stereographic projection. -/
theorem eq_unknot_toSphere (U : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hU : ∀ t, (U 0 t).1 = !₂[cos t, sin t, 0, 0]) : U = unknot.toSphere := by
  refine Link.ext fun i t => Subtype.ext ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [hU, Link.coe_unknot_toSphere_apply]

/-- A torus knot `T(p, q)` with `p ∣ q` or `q ∣ p` is isotopic to the great circle
`t ↦ (e^{it}, 0)`. -/
theorem torusKnot_isotopic_greatCircle_of_dvd (p q : ℤ) (h : Int.gcd p q = 1)
    (hd : p ∣ q ∨ q ∣ p) (U : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hU : ∀ t, (U 0 t).1 = !₂[cos t, sin t, 0, 0]) : (torusKnot p q h).IsotopicB U :=
  eq_unknot_toSphere U hU ▸ _root_.Knot.torusKnot_isotopic_unknot_of_dvd p q h hd

/-- The torus knot `T(2, 3)` is not isotopic to the great circle `t ↦ (e^{it}, 0)`. -/
theorem not_isotopic_torusKnot_two_three_greatCircle
    (U : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hU : ∀ t, (U 0 t).1 = !₂[cos t, sin t, 0, 0]) :
    ¬ (torusKnot 2 3 (by decide)).IsotopicB U :=
  eq_unknot_toSphere U hU ▸ not_isotopic_torusKnot_two_three_unknot

/-- The torus knot `T(2, 3)` is the knot of `ℝ³` that winds twice around the axis of a torus of
revolution and three times around its core, as a right-handed screw,
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)`, seen in the 3-sphere through the
inverse stereographic projection `x ↦ (2x, ‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem torusKnot_two_three_isotopic_of_trefoil
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : ∀ t, K 0 t =
      !₂[(2 + cos (3 * t)) * cos (2 * t), (2 + cos (3 * t)) * sin (2 * t), -sin (3 * t)])
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : ∀ t, (L 0 t).1 = !₂[2 * K 0 t 0 / (‖K 0 t‖ ^ 2 + 1), 2 * K 0 t 1 / (‖K 0 t‖ ^ 2 + 1),
      2 * K 0 t 2 / (‖K 0 t‖ ^ 2 + 1), (‖K 0 t‖ ^ 2 - 1) / (‖K 0 t‖ ^ 2 + 1)]) :
    L.IsotopicB (torusKnot 2 3 (by decide)) := by
  have hK' : K = rightTrefoil := by
    refine Link.ext fun i t => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hK]
    rfl
  have hL' : L = rightTrefoil.toSphere := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hL, Link.coe_toSphere_apply, hK']
  rw [hL']
  exact rightTrefoil_isotopic_torusKnot_two_three

/-- The set of points of the torus knot `T(p, q)` is a torus knot in the sense of the class
`Knot.IsTorusKnot` of subsets of the 3-sphere. -/
theorem torusKnot_carrier_isTorusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    IsTorusKnot (torusKnot p q h).carrier := by
  rw [carrier_torusKnot_eq_range_cliffordCurve]
  exact ⟨cliffordCurve p q, isEmbedding_cliffordCurve (Int.isCoprime_iff_gcd_eq_one.2 h),
    by rintro _ ⟨z, rfl⟩; exact (exists_cliffordMap_eq_iff _).1 ⟨z ^ q, z ^ p, rfl⟩,
    AmbientIsotopic.refl _⟩

end TorusSanity

end Knot
