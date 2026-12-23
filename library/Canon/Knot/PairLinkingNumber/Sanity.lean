/-
Tests for the linking number of two closed curves.
-/
import Canon.Knot.PairLinkingNumber
import Canon.Knot.LinkingNumber.Sanity
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Tests for `Knot.lk`

Throughout, `A` and `B` are maps `ℝ → ℝ³`; a closed curve is such a map of period `2π`.

* The definition by a spanning disc: when a disc spanned by `A` meets `B` transversally in
  finitely many points, `lk(A, B)` is the number of these points counted with signs
  (`lk_eq_sum_sign_of_disc`), whatever the disc; it is `0` when the disc misses `B`, in particular
  for two curves on different sides of a plane.
* Symmetry: `lk(A, B) = lk(B, A)`.
* Values: the circles `t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)` have linking number
  `-1`, in either order, and `+1` when the second is run through in the other direction; when the
  second is run through `k` times, a closed curve that is not injective for `|k| ≥ 2`, the linking
  number is `-k`; two distant circles have linking number `0`.
* Properties: for closed curves that do not meet, the integral of Gauss divided by `4π` is an
  integer, so that the nearest integer is the integral itself; `lk` does not change while the two
  curves are deformed without meeting each other; it changes sign when one of the curves is
  reversed and under the mirror image, and it is multiplied by `k` when one curve is run through
  `k` times.
* Links: for two components of a link `lk` is their linking number `Knot.Link.linkingNumber`, an
  isotopy invariant, given in a projection by half the sum of the signs of the crossings between
  the two components.
-/

namespace Knot

namespace LkSanity

open scoped Manifold
open LinkingNumberSanity

variable {A B : ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### The formula of Gauss -/

/-- The integer `lk(A, B)` is the linking number `Knot.curveLinkingNumber` of the two curves, which
is defined through the Gauss linking integral in coordinates. -/
theorem lk_eq_curveLinkingNumber (A B : ℝ → EuclideanSpace ℝ (Fin 3)) :
    lk A B = curveLinkingNumber A B := by
  rw [lk, integral_det_eq_linkingIntegral, curveLinkingNumber]

/-- **The formula of Gauss holds exactly**: for two continuously differentiable closed curves that
do not meet, the integral of Gauss divided by `4π` is an integer, the integer `lk(A, B)`, so that
nothing is lost in taking the nearest integer. -/
theorem lk_cast (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpA : Function.Periodic A (2 * Real.pi)) (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ s t, A s ≠ B t) :
    (lk A B : ℝ) = 1 / (4 * Real.pi) *
      ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi,
        Matrix.det (Matrix.of ![⇑(A s - B t), ⇑(deriv A s), ⇑(deriv B t)]) / ‖A s - B t‖ ^ 3 := by
  obtain ⟨m, hm⟩ := exists_int_linkingIntegral hA hB hpA hpB hne
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  rw [lk_eq_curveLinkingNumber, Link.curveLinkingNumber_eq_of_linkingIntegral_eq hm,
    integral_det_eq_linkingIntegral, hm]
  field_simp

/-! ### The definition by a spanning disc -/

/-- **The definition by a spanning disc.**  Let `B` be a closed curve, and let the closed curves
`H u`, for `a ≤ u ≤ b` with `a < 0 < b`, sweep out a disc spanned by the closed curve `A`: the
curve `H a` is `A`, the curve `H b` is constant, and `H` is twice continuously differentiable.
Suppose that the disc meets `B` only along the curve `H 0`, at the finitely many points
`H 0 p.1 = B p.2` for `p ∈ S`, and transversally.  Then `lk(A, B)` is the number of these points
counted with signs: a point counts `+1` when the outward normal `-∂H/∂u` of the curve `H 0` in the
disc, the tangent `∂H/∂s` of that curve and the tangent of `B` form a positive frame of `ℝ³`, and
`-1` otherwise.  The right-hand side is computed on the disc and the left-hand side does not
mention it: every such disc gives the same count.  Neither curve need be injective. -/
theorem lk_eq_sum_sign_of_disc (hB : ContDiff ℝ 2 B) (hpB : Function.Periodic B (2 * Real.pi))
    {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b x₀ y₀ : ℝ}
    (ha : a < 0) (hb : 0 < b) (hH : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2)
    (hper : ∀ u s, H u (s + 2 * Real.pi) = H u s) (hHa : H a = A) (hHb : ∀ s, H b s = H b 0)
    (S : Finset (ℝ × ℝ))
    (hSq : ∀ p ∈ S, p.1 ∈ Set.Ioo x₀ (x₀ + 2 * Real.pi) ∧ p.2 ∈ Set.Ioo y₀ (y₀ + 2 * Real.pi))
    (hS : ∀ p ∈ S, H 0 p.1 = B p.2)
    (honly : ∀ u ∈ Set.Icc a b, ∀ s t, H u s = B t → u = 0 ∧
      ∃ p ∈ S, (∃ m : ℤ, s = p.1 + m * (2 * Real.pi)) ∧ ∃ k : ℤ, t = p.2 + k * (2 * Real.pi))
    (hD : ∀ p ∈ S, Matrix.det (Matrix.of ![⇑(-deriv (fun v => H v p.1) 0), ⇑(deriv (H 0) p.1),
      ⇑(deriv B p.2)]) ≠ 0) :
    (lk A B : ℝ) = ∑ p ∈ S, Real.sign (Matrix.det (Matrix.of
      ![⇑(-deriv (fun v => H v p.1) 0), ⇑(deriv (H 0) p.1), ⇑(deriv B p.2)])) := by
  have hB' : ContDiff ℝ 2 fun p : ℝ × ℝ => B p.2 := hB.comp contDiff_snd
  have htp : ∀ p : ℝ × ℝ, tripleProduct (deriv (H 0) p.1) (deriv B p.2)
      (deriv (fun v => H v p.1) 0 - deriv (fun _ : ℝ => B p.2) 0) =
      -Matrix.det (Matrix.of ![⇑(-deriv (fun v => H v p.1) 0), ⇑(deriv (H 0) p.1),
        ⇑(deriv B p.2)]) := by
    intro p
    rw [deriv_const, sub_zero, tripleProduct]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.neg_apply]
    ring
  have key := linkingIntegral_sub_eq_of_crossings (g₁ := H) (g₂ := fun _ => B) ha hb hH hB' hper
    (fun _ t => hpB t) S hSq hS honly
    (fun p hp => by rw [htp p]; exact neg_ne_zero.2 (hD p hp))
  have hconst : linkingIntegral (fun _ => H b 0) B = 0 :=
    GaussLinking.gaussLinking_const_left (2 * Real.pi) (fun t => coords3 (B t))
      (coords3 (H b 0))
  simp only [htp, Real.sign_neg, Finset.sum_neg_distrib] at key
  rw [show H b = fun _ => H b 0 from funext hHb, hconst, hHa] at key
  have hA : ContDiff ℝ 1 A := by
    rw [← hHa]
    exact (hH.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hne : ∀ s t, A s ≠ B t := fun s t h => by
    rw [← hHa] at h
    exact ha.ne (honly a ⟨le_rfl, ha.le.trans hb.le⟩ s t h).1
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  rw [lk_cast hA (hB.of_le (by norm_num)) (hHa ▸ hper a) hpB hne,
    integral_det_eq_linkingIntegral, one_div, inv_mul_eq_div, div_eq_iff hpi]
  linarith

/-- Two closed curves of which the first bounds a disc that does not meet the second have linking
number `0`: if the closed curves `H u`, for `0 ≤ u ≤ 1`, shrink `A = H 0` to the constant curve
`H 1` without meeting `B`, then `lk(A, B) = 0`. -/
theorem lk_eq_zero_of_shrinks (hB : ContDiff ℝ 2 B) (hpB : Function.Periodic B (2 * Real.pi))
    {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2)
    (hper : ∀ u s, H u (s + 2 * Real.pi) = H u s) (h0 : H 0 = A) (h1 : ∀ s, H 1 s = H 1 0)
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, H u s ≠ B t) : lk A B = 0 := by
  have hB' : ContDiff ℝ 2 fun p : ℝ × ℝ => B p.2 := hB.comp contDiff_snd
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := H) (g₂ := fun _ => B) hH hB' hper
    (fun _ t => hpB t) (u := 0) (u' := 1)
    (fun v hv s t => hne v (by rwa [Set.uIcc_of_le zero_le_one] at hv) s t)
  have hconst : linkingIntegral (fun _ => H 1 0) B = 0 :=
    GaussLinking.gaussLinking_const_left (2 * Real.pi) (fun t => coords3 (B t))
      (coords3 (H 1 0))
  rw [h0, show H 1 = fun _ => H 1 0 from funext h1, hconst] at key
  rw [lk_eq_curveLinkingNumber]
  exact Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0) (by rw [key]; simp)

/-- Two closed curves on different sides of a plane have linking number `0`. -/
theorem lk_eq_zero_of_inner_lt (hA : ContDiff ℝ 2 A) (hpA : Function.Periodic A (2 * Real.pi))
    (hB : ContDiff ℝ 2 B) (hpB : Function.Periodic B (2 * Real.pi))
    (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (hAv : ∀ s, inner ℝ v (A s) < c)
    (hBv : ∀ t, c < inner ℝ v (B t)) : lk A B = 0 := by
  refine lk_eq_zero_of_shrinks hB hpB (H := fun u s => (1 - u) • A s + u • A 0) ?_
    (fun u s => ?_) ?_ (fun s => ?_) (fun u hu s t h => ?_)
  · have hA' : ContDiff ℝ 2 fun p : ℝ × ℝ => A p.2 := hA.comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).smul hA').add (contDiff_fst.smul contDiff_const)
  · simp only [hpA s]
  · funext s
    simp
  · simp
  · have h1 : inner ℝ v ((1 - u) • A s + u • A 0) < c := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      rcases hu.2.eq_or_lt with h1 | h1
      · rw [h1]
        linarith [hAv 0]
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 (hAv s)),
          mul_nonneg hu.1 (sub_nonneg.2 (hAv 0).le)]
    rw [h] at h1
    exact lt_irrefl _ (h1.trans (hBv t))

/-! ### Symmetry -/

/-- **Symmetry**, `lk(A, B) = lk(B, A)`, for two continuously differentiable curves that do not
meet. -/
theorem lk_symm (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hne : ∀ s t, A s ≠ B t) :
    lk A B = lk B A := by
  rw [lk_eq_curveLinkingNumber, lk_eq_curveLinkingNumber, curveLinkingNumber, curveLinkingNumber,
    linkingIntegral_symm hA hB hne]

/-! ### Values -/

/-- The circle `t ↦ (cos t, sin t, 0)` is the first circle of the Hopf link. -/
private theorem hopfCurve_zero_eq :
    (fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) = hopfCurve 0 := by
  funext t
  simp [hopfCurve]

/-- The circle `t ↦ (1 + cos t, 0, sin t)` is the second circle of the Hopf link. -/
private theorem hopfCurve_one_eq :
    (fun t : ℝ => (!₂[1 + Real.cos t, 0, Real.sin t] : EuclideanSpace ℝ (Fin 3))) =
      hopfCurve 1 := by
  funext t
  simp [hopfCurve]

/-- Example: the circles `t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)` have linking
number `-1`.  The second circle passes downwards through the disc spanned by the first. -/
theorem lk_hopf :
    lk (fun t => !₂[Real.cos t, Real.sin t, 0]) (fun t => !₂[1 + Real.cos t, 0, Real.sin t]) =
      -1 := by
  rw [lk_eq_curveLinkingNumber, hopfCurve_zero_eq, hopfCurve_one_eq]
  exact Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1)
    (by rw [linkingIntegral_hopfCurve (by decide)]; push_cast; ring)

/-- Example of the symmetry: the same two circles in the other order have linking number `-1`
too. -/
theorem lk_hopf_swap :
    lk (fun t => !₂[1 + Real.cos t, 0, Real.sin t]) (fun t => !₂[Real.cos t, Real.sin t, 0]) =
      -1 := by
  rw [lk_eq_curveLinkingNumber, hopfCurve_zero_eq, hopfCurve_one_eq]
  exact Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1)
    (by rw [linkingIntegral_hopfCurve (by decide)]; push_cast; ring)

/-- Example: when the second circle is run through `k` times, `t ↦ (1 + cos kt, 0, sin kt)`, the
linking number with the circle `t ↦ (cos t, sin t, 0)` is `-k`.  For `|k| ≥ 2` the second curve is
a closed curve that is not injective, for `k = 0` it is constant, and for `k = -1` it is the
second circle with the other orientation.  In particular every integer is a linking number. -/
theorem lk_hopf_winding (k : ℤ) :
    lk (fun t => !₂[Real.cos t, Real.sin t, 0])
      (fun t => !₂[1 + Real.cos (k * t), 0, Real.sin (k * t)]) = -k := by
  have h : (fun t : ℝ => (!₂[1 + Real.cos (k * t), 0, Real.sin (k * t)] :
      EuclideanSpace ℝ (Fin 3))) = fun t => hopfCurve 1 (k * t) := by
    funext t
    simp [hopfCurve]
  rw [lk_eq_curveLinkingNumber, hopfCurve_zero_eq, h]
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -k) ?_
  rw [linkingIntegral_comp_int_mul_right ((contDiff_hopfCurve 0).of_le ENat.LEInfty.out)
    ((contDiff_hopfCurve 1).of_le ENat.LEInfty.out) (periodic_hopfCurve 1)
    (fun s t h => absurd (hopfCurve_injective h).1 (by decide)) k,
    linkingIntegral_hopfCurve (by decide)]
  push_cast
  ring

/-- Example: when the second circle is run through in the other direction,
`t ↦ (1 + cos t, 0, -sin t)`, it passes upwards through the disc spanned by the first circle
`t ↦ (cos t, sin t, 0)`, and the linking number is `+1`. -/
theorem lk_hopf_reversed :
    lk (fun t => !₂[Real.cos t, Real.sin t, 0]) (fun t => !₂[1 + Real.cos t, 0, -Real.sin t]) =
      1 := by
  have h := lk_hopf_winding (-1)
  simpa using h

/-- Example: the unit circles of the plane `z = 0` with centres `(0, 0, 0)` and `(3, 0, 0)` have
linking number `0`. -/
theorem lk_distant_circles :
    lk (fun t => !₂[Real.cos t, Real.sin t, 0]) (fun t => !₂[3 + Real.cos t, Real.sin t, 0]) =
      0 := by
  have h0 : (fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) =
      xyCircle 0 := by
    funext t
    simp [xyCircle]
  rw [lk_eq_curveLinkingNumber, h0]
  exact Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0)
    (by rw [show (fun t : ℝ => (!₂[3 + Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) =
      xyCircle 3 from rfl, linkingIntegral_xyCircle]; simp)

/-- The circles `t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)` cannot be separated by a
plane: their linking number is not `0`. -/
theorem not_exists_inner_lt_hopf :
    ¬ ∃ (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      (∀ s : ℝ, inner ℝ v (!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) < c) ∧
        ∀ t : ℝ, c < inner ℝ v (!₂[1 + Real.cos t, 0, Real.sin t] : EuclideanSpace ℝ (Fin 3)) := by
  rintro ⟨v, c, hA, hB⟩
  have h := lk_eq_zero_of_inner_lt (A := fun t => !₂[Real.cos t, Real.sin t, 0])
    (B := fun t => !₂[1 + Real.cos t, 0, Real.sin t])
    (hopfCurve_zero_eq ▸ (contDiff_hopfCurve 0).of_le ENat.LEInfty.out)
    (hopfCurve_zero_eq ▸ periodic_hopfCurve 0)
    (hopfCurve_one_eq ▸ (contDiff_hopfCurve 1).of_le ENat.LEInfty.out)
    (hopfCurve_one_eq ▸ periodic_hopfCurve 1) v c hA hB
  rw [lk_hopf] at h
  exact absurd h (by decide)

/-! ### Properties -/

/-- The linking number does not change while the two closed curves are deformed without meeting
each other: if `g₁ u` and `g₂ u` are closed curves, twice continuously differentiable in both
parameters, and `g₁ u` does not meet `g₂ u` for any `u`, then `lk (g₁ u) (g₂ u)` does not depend
on `u`.  Each curve may cross itself during the deformation. -/
theorem lk_eq_of_family {g₁ g₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₁ p.1 p.2)
    (h₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₂ p.1 p.2)
    (hp₁ : ∀ u, Function.Periodic (g₁ u) (2 * Real.pi))
    (hp₂ : ∀ u, Function.Periodic (g₂ u) (2 * Real.pi))
    (hne : ∀ u s t, g₁ u s ≠ g₂ u t) (u u' : ℝ) : lk (g₁ u) (g₂ u) = lk (g₁ u') (g₂ u') := by
  rw [lk_eq_curveLinkingNumber, lk_eq_curveLinkingNumber, curveLinkingNumber, curveLinkingNumber,
    linkingIntegral_eq_of_contDiff_family h₁ h₂ hp₁ hp₂ hne u u']

/-- Running the second curve through `k` times multiplies the linking number by `k`. -/
theorem lk_comp_int_mul_right (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpA : Function.Periodic A (2 * Real.pi)) (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ s t, A s ≠ B t) (k : ℤ) : lk A (fun t => B (k * t)) = k * lk A B := by
  obtain ⟨m, hm⟩ := exists_int_linkingIntegral hA hB hpA hpB hne
  rw [lk_eq_curveLinkingNumber, lk_eq_curveLinkingNumber,
    Link.curveLinkingNumber_eq_of_linkingIntegral_eq hm]
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := k * m) ?_
  rw [linkingIntegral_comp_int_mul_right hA hB hpB hne k, hm]
  push_cast
  ring

/-- Reversing the orientation of the first curve changes the sign of the linking number. -/
theorem lk_comp_neg_left (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpA : Function.Periodic A (2 * Real.pi)) (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ s t, A s ≠ B t) : lk (fun s => A (-s)) B = -lk A B := by
  obtain ⟨m, hm⟩ := exists_int_linkingIntegral hA hB hpA hpB hne
  rw [lk_eq_curveLinkingNumber, lk_eq_curveLinkingNumber,
    Link.curveLinkingNumber_eq_of_linkingIntegral_eq hm]
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -m) ?_
  rw [linkingIntegral_comp_neg_left B hpA, hm]
  push_cast
  ring

/-- Reversing the orientation of the second curve changes the sign of the linking number. -/
theorem lk_comp_neg_right (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpA : Function.Periodic A (2 * Real.pi)) (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ s t, A s ≠ B t) : lk A (fun t => B (-t)) = -lk A B := by
  obtain ⟨m, hm⟩ := exists_int_linkingIntegral hA hB hpA hpB hne
  rw [lk_eq_curveLinkingNumber, lk_eq_curveLinkingNumber,
    Link.curveLinkingNumber_eq_of_linkingIntegral_eq hm]
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -m) ?_
  rw [linkingIntegral_comp_neg_right A hpB, hm]
  push_cast
  ring

/-- The mirror images of two closed curves that do not meet, in the plane `z = 0`, have the
opposite linking number. -/
theorem lk_mirror (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hpA : Function.Periodic A (2 * Real.pi)) (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ s t, A s ≠ B t) :
    lk (fun s => !₂[A s 0, A s 1, -A s 2]) (fun t => !₂[B t 0, B t 1, -B t 2]) = -lk A B := by
  obtain ⟨m, hm⟩ := exists_int_linkingIntegral hA hB hpA hpB hne
  rw [lk_eq_curveLinkingNumber, lk_eq_curveLinkingNumber,
    Link.curveLinkingNumber_eq_of_linkingIntegral_eq hm]
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -m) ?_
  rw [linkingIntegral_mirror, hm]
  push_cast
  ring

/-! ### Links -/

/-- For two different components of a link in `ℝ³`, which are closed curves that do not meet,
`lk` is the linking number `Knot.Link.linkingNumber` of the two components. -/
theorem lk_eq_linkingNumber {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (hij : i ≠ j) : lk (L i) (L j) = L.linkingNumber i j := by
  rw [lk_eq_curveLinkingNumber, Link.linkingNumber, if_neg hij]

/-- The linking number of the two components of a link with two components is an isotopy
invariant. -/
theorem lk_eq_of_isotopic {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : L.IsotopicB L') : lk (L 0) (L 1) = lk (L' 0) (L' 1) := by
  rw [lk_eq_linkingNumber L (by decide), lk_eq_linkingNumber L' (by decide)]
  exact linkingNumber_eq_of_isotopic h 0 1

/-- The formula by crossings: if the plane diagram `D` is the vertical projection of the link
`L` with components `A = L 0` and `B = L 1`, then twice `lk(A, B)` is the sum of the local
writhes of the crossings of `D` between the two components.  So each crossing between `A` and
`B` counts `+1/2` or `-1/2`, according to its sign. -/
theorem two_mul_lk_eq_sum_localWrithe {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    {D : Diagram.PlaneDiagram 2} (hD : D.IsProjectionOf L) :
    2 * lk (L 0) (L 1) =
      ∑ᶠ p ∈ D.crossings ∩ (Set.range (D 0) ∩ Set.range (D 1)), D.localWrithe p := by
  rw [lk_eq_linkingNumber L (by decide)]
  exact two_mul_linkingNumber_eq_sum_localWrithe hD (by decide)

/-- The formula by overcrossings: in the vertical projection `D` of the link `L` with components
`A = L 0` and `B = L 1`, the number `lk(A, B)` is the sum of the local writhes of the crossings
at which `A` passes over `B`. -/
theorem lk_eq_sum_localWrithe_over {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    {D : Diagram.PlaneDiagram 2} (hD : D.IsProjectionOf L) :
    lk (L 0) (L 1) =
      ∑ᶠ p ∈ {p | ∃ s t, D 0 s = p ∧ D 1 t = p ∧ D.IsOver 0 s}, D.localWrithe p := by
  rw [lk_eq_linkingNumber L (by decide)]
  exact linkingNumber_eq_sum_localWrithe_over hD (by decide)

end LkSanity

end Knot
