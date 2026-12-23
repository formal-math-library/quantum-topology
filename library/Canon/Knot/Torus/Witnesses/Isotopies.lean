/-
Isotopies between torus knots: unknots among them, exchange of the two indices, inversion.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.TorusKnotSwap

/-!
# Isotopies between torus knots

The torus knot `T(p, q)` of `Knot.torusKnot` is the curve `t ↦ (e^{iqt}, e^{ipt}) / √2` in the
unit sphere of `ℂ² = ℝ⁴`.  This file gives explicit isotopies in the 3-sphere:

* `Knot.torusKnot_one_right_isotopic_unknot`: `T(p, 1)` is isotopic to the unknot, by shrinking
  the second complex coordinate;
* `Knot.torusKnot_isotopic_swap` (in `Canon/Lemmas/Knot/TorusKnotSwap.lean`): `T(p, q)` is
  isotopic to `T(q, p)`;
* `Knot.torusKnot_one_left_isotopic_unknot`: `T(1, q)` is isotopic to the unknot;
* `Knot.torusKnot_isotopic_reverse`: `T(p, q)` is isotopic to itself with the orientation
  reversed, by the rotation that conjugates both complex coordinates;
* `Knot.torusKnot_isotopic_unknot_of_dvd`: `T(p, q)` is isotopic to the unknot when `p ∣ q` or
  `q ∣ p`;
* `Knot.torusLink_component_isotopic`: every component of the torus link `T(p, q)` is isotopic to
  the torus knot `T(p / d, q / d)`, `d = gcd(p, q)`.
-/

open Real
open scoped Manifold ContDiff EuclideanSpace

namespace Knot

/-- The torus knot `T(p, 1)` is isotopic to the unknot of the 3-sphere: the curves
`t ↦ (cos φ e^{it}, sin φ e^{ipt})`, for `φ` from `π/4` to `0`, join it to the great circle
`t ↦ (e^{it}, 0)`. -/
theorem torusKnot_one_right_isotopic_unknot (p : ℤ) (h : Int.gcd p 1 = 1) :
    (torusKnot p 1 h).IsotopicB unknot.toSphere := by
  have hcos : ∀ u ∈ Set.Icc (0 : ℝ) 1, cos (π / 4 * (1 - u)) ≠ 0 := by
    intro u hu
    have h1 : 0 ≤ π / 4 * (1 - u) := mul_nonneg (by positivity) (by linarith [hu.2])
    have h2 : π / 4 * (1 - u) ≤ π / 4 := by
      have : π / 4 * (1 - u) ≤ π / 4 * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hu.1]) (by positivity)
      linarith
    exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
  refine Link.isotopic_of_sphereCurveFamily _ _
    (fun u _ t => torusPoint (cos (π / 4 * (1 - u))) (sin (π / 4 * (1 - u)))
      (((1 : ℤ) : ℝ) * t + 0) ((p : ℝ) * t + 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact torusPoint.contDiff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · intro u _ i t
    exact torusPoint.mem_sphere _ _ (cos_sq_add_sin_sq _)
  · intro u _ i
    exact torusPoint.periodic_affine _ _ 1 p 0 0
  · intro u hu i t
    have hf : HasDerivAt (fun s : ℝ => ((1 : ℤ) : ℝ) * s + 0) ((1 : ℤ) : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (((1 : ℤ) : ℝ))).add_const 0
    have hg : HasDerivAt (fun s : ℝ => (p : ℝ) * s + 0) (p : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (p : ℝ)).add_const 0
    refine torusPoint.deriv_ne_zero hf hg (Or.inl ?_)
    simpa using hcos u hu
  · intro u hu i j s t hst
    refine ⟨Subsingleton.elim i j, ?_⟩
    obtain ⟨k, hk⟩ := (torusPoint.eq_iff.1 hst).1.resolve_left (hcos u hu)
    exact ⟨k, by rw [← hk]; push_cast; ring⟩
  · intro i t
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [coe_torusKnot]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have h4 : cos (π / 4) = 1 / √2 := by
      rw [cos_pi_div_four, div_eq_div_iff (by norm_num) h2, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h4' : sin (π / 4) = 1 / √2 := by
      rw [sin_pi_div_four, div_eq_div_iff (by norm_num) h2, Real.mul_self_sqrt (by norm_num)]
      norm_num
    simp [h4, h4']
  · intro i t
    rw [Link.coe_unknot_toSphere_apply]
    simp [torusPoint]

/-- The torus knot `T(1, q)` is isotopic to the unknot of the 3-sphere. -/
theorem torusKnot_one_left_isotopic_unknot (q : ℤ) (h : Int.gcd 1 q = 1) :
    (torusKnot 1 q h).IsotopicB unknot.toSphere :=
  (torusKnot_isotopic_swap 1 q h (by rw [Int.gcd_comm]; exact h)).trans
    (torusKnot_one_right_isotopic_unknot q _)

/-- Torus knots are invertible: `T(p, q)` is isotopic to itself with the orientation reversed.
The rotation of `ℝ⁴` by a half turn in the plane of the two imaginary coordinates conjugates both
complex coordinates, and so reverses the knot. -/
theorem torusKnot_isotopic_reverse (p q : ℤ) (h : Int.gcd p q = 1) :
    (torusKnot p q h).IsotopicB (torusKnot p q h).reverse := by
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have i1 := (torusKnot p q h).isotopic_rotate_coordRotation h13 π
  have e : (torusKnot p q h).rotate (InnerProductGeometry.coordRotation 1 3 h13 π)
      = (torusKnot p q h).reverse := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Link.coe_rotate_apply]
    show _ = (torusKnot p q h 0 (-t) : EuclideanSpace ℝ (Fin 4))
    rw [coe_torusKnot, coe_torusKnot]
    ext k
    simp only [InnerProductGeometry.coordRotation_apply]
    fin_cases k <;> simp
  rw [← e]
  exact i1

/-- Changing the signs of both `p` and `q` reverses the orientation of the torus knot. -/
theorem torusKnot_neg_neg (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd (-p) (-q) = 1) :
    torusKnot (-p) (-q) h' = (torusKnot p q h).reverse := by
  refine Link.ext fun i t => Subtype.ext ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  show (torusKnot (-p) (-q) h' 0 t : EuclideanSpace ℝ (Fin 4)) = (torusKnot p q h 0 (-t)).1
  rw [coe_torusKnot, coe_torusKnot]
  push_cast
  simp only [neg_mul, mul_neg]

/-- The torus knot `T(p, -1)` is isotopic to the unknot of the 3-sphere. -/
theorem torusKnot_neg_one_right_isotopic_unknot (p : ℤ) (h : Int.gcd p (-1) = 1) :
    (torusKnot p (-1) h).IsotopicB unknot.toSphere := by
  have h1 : Int.gcd (-p) 1 = 1 := by simp
  have h2 : Int.gcd (- -p) (-1) = 1 := by simp
  have e : torusKnot (- -p) (-1) h2 = (torusKnot (-p) 1 h1).reverse := torusKnot_neg_neg (-p) 1 h1 h2
  have e' : (torusKnot p (-1) h).reverse = torusKnot (-p) 1 h1 := by
    have e2 : torusKnot p (-1) h = torusKnot (- -p) (-1) h2 := by
      congr 1
      exact (neg_neg p).symm
    rw [e2, e]
    refine Link.ext fun i t => ?_
    simp
  exact (torusKnot_isotopic_reverse p (-1) h).trans
    (e' ▸ torusKnot_one_right_isotopic_unknot (-p) h1)

/-- The torus knot `T(-1, q)` is isotopic to the unknot of the 3-sphere. -/
theorem torusKnot_neg_one_left_isotopic_unknot (q : ℤ) (h : Int.gcd (-1) q = 1) :
    (torusKnot (-1) q h).IsotopicB unknot.toSphere :=
  (torusKnot_isotopic_swap (-1) q h (by rw [Int.gcd_comm]; exact h)).trans
    (torusKnot_neg_one_right_isotopic_unknot q _)

/-- **A torus knot one of whose indices divides the other is the unknot.**  For coprime `p`, `q`
with `p ∣ q` or `q ∣ p`, that is, with `p` or `q` equal to `1` or `-1`, the torus knot `T(p, q)`
is isotopic to the unknot of the 3-sphere. -/
theorem torusKnot_isotopic_unknot_of_dvd (p q : ℤ) (h : Int.gcd p q = 1) (hd : p ∣ q ∨ q ∣ p) :
    (torusKnot p q h).IsotopicB unknot.toSphere := by
  rcases hd with hd | hd
  · have h1 : p ∣ ((Int.gcd p q : ℕ) : ℤ) := Int.dvd_coe_gcd (dvd_refl p) hd
    rw [h, Nat.cast_one] at h1
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one h1) with rfl | rfl
    · exact torusKnot_one_left_isotopic_unknot q h
    · exact torusKnot_neg_one_left_isotopic_unknot q h
  · have h1 : q ∣ ((Int.gcd p q : ℕ) : ℤ) := Int.dvd_coe_gcd hd (dvd_refl q)
    rw [h, Nat.cast_one] at h1
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one h1) with rfl | rfl
    · exact torusKnot_one_right_isotopic_unknot p h
    · exact torusKnot_neg_one_right_isotopic_unknot p h

/-- **The components of a torus link are parallel torus knots.**  With `d = gcd(p, q)`, every
component of the torus link `T(p, q)` is isotopic to the torus knot `T(p / d, q / d)`: it is its
image under a rotation of each of the two complex coordinates. -/
theorem torusLink_component_isotopic (p q : ℤ) (k : Fin (Int.gcd p q))
    (h : Int.gcd (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) = 1) :
    ((torusLink p q).component k).IsotopicB
      (torusKnot (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) h) := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  set K := torusKnot (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) h with hK
  set a : ℝ := 2 * π * (k : ℕ) * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) with ha
  set b : ℝ := -(2 * π * (k : ℕ) * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) with hb
  have i1 := K.isotopic_rotate_coordRotation h01 a
  have i2 := (K.rotate (InnerProductGeometry.coordRotation 0 1 h01 a)).isotopic_rotate_coordRotation
    h23 b
  have e : (K.rotate (InnerProductGeometry.coordRotation 0 1 h01 a)).rotate
      (InnerProductGeometry.coordRotation 2 3 h23 b) = (torusLink p q).component k := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Link.coe_rotate_apply, Link.coe_rotate_apply, hK, coe_torusKnot, Link.component_apply]
    show _ = torusCurve p q k t
    rw [torusCurve, ← ha, sub_eq_add_neg, ← hb]
    ext j
    simp only [InnerProductGeometry.coordRotation_apply]
    fin_cases j <;> simp [cos_add, sin_add] <;> ring
  rw [← e]
  exact (i1.trans i2).symm

end Knot
