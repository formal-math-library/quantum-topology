/-
The full twist of an annulus between two rectangles.
-/
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Isotopy
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Radial
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Turning
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# The full twist of an annulus between two rectangles

The full twist turns the outer part of the annulus `A_{1,1}` once about the hole and fixes both
boundary rectangles.  It carries the radial tangle to a tangle that is not isotopic to it, because
the change of the argument along a string is the same before and after an isotopy that fixes the
end points of the string.

## Main results

* `ComparisonTheorems.AnnularIsotopy.Examples.log_change_eq`: the change of a logarithm along a path is
  the same along homotopic paths with the same ends.
* `ComparisonTheorems.AnnularIsotopy.Examples.not_isIsotopic_fullTwist`: the radial tangle of `A_{1,1}`
  is not isotopic to its image under the full twist.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set Complex AnnularTL PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology Real

/-! ### The change of a logarithm along a path -/

/-- Two continuous logarithms of one function of a real variable change by the same amount. -/
theorem sub_eq_sub_of_exp_eq {A B : ℝ → ℂ} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ s, exp (A s) = exp (B s)) (s s' : ℝ) : A s - A s' = B s - B s' := by
  have h1 : A = fun x => B x + (A s' - B s') := by
    refine isCoveringMap_exp.eq_of_comp_eq hA (hB.add continuous_const) ?_ s' (by simp)
    ext x
    simp only [Function.comp_apply, exp_add, exp_sub, h]
    rw [div_self (exp_ne_zero _), mul_one]
  rw [congrFun h1 s]
  ring

/-- The change of a logarithm along a path does not change when the path is deformed with fixed
ends: `F` is a deformation, with the time as first variable, and `A` and `B` are logarithms of the
first and of the last path. -/
theorem log_change_eq {F : ℝ × ℝ → ℂ} (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) {A B : ℝ → ℂ}
    (hA : Continuous A) (hB : Continuous B) (hFA : ∀ s, exp (A s) = F (0, s))
    (hFB : ∀ s, exp (B s) = F (1, s)) (h₀ : ∀ t, F (t, 0) = F (0, 0))
    (h₁ : ∀ t, F (t, 1) = F (0, 1)) : A 1 - A 0 = B 1 - B 0 := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨F, hF⟩
    (a₀ := (0, 0)) (exp_log (h0 (0, 0))) h0
  have hL' : ∀ x, exp (L x) = F x := fun x => congrFun hL x
  have hc : ∀ s₀, (∀ t, F (t, s₀) = F (0, s₀)) → L (1, s₀) = L (0, s₀) := fun s₀ hs => by
    have := sub_eq_sub_of_exp_eq (A := fun t => L (t, s₀)) (B := fun _ => L (0, s₀))
      (by fun_prop) continuous_const (fun t => by rw [hL', hL', hs]) 1 0
    simpa [sub_eq_zero] using this
  have ha := sub_eq_sub_of_exp_eq hA (B := fun s => L (0, s)) (by fun_prop)
    (fun s => by rw [hL', hFA]) 1 0
  have hb := sub_eq_sub_of_exp_eq hB (B := fun s => L (1, s)) (by fun_prop)
    (fun s => by rw [hL', hFB]) 1 0
  rw [ha, hb, hc 1 h₁, hc 0 h₀]

/-! ### The full twist -/

/-- The angle by which the full twist turns a point whose coordinate has the squared norm `ρ`: zero
near the hole and one full turn outside the unit circle. -/
noncomputable def twistAngle (ρ : ℝ) : ℝ := 2 * π * Real.smoothTransition (4 * ρ - 3)

/-- The angle of the full twist depends smoothly on the squared norm. -/
theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Coordinates of the plane in which the hole of `A_{1,1}` has the centre `0` and lies inside the
unit circle, which lies inside the outer rectangle. -/
noncomputable def roundCoord : ℂ → ℂ := ellipticCoord (3 / 2) ⟨1, 1 / 2⟩

/-- The coordinates `roundCoord` are smooth. -/
theorem contDiff_roundCoord : ContDiff ℝ ∞ roundCoord := contDiff_ellipticCoord _ _

/-- The full twist of the annulus `A_{1,1}` about its hole. -/
noncomputable def fullTwist : ℂ → ℂ := turn (3 / 2) ⟨1, 1 / 2⟩ twistAngle

/-- The full twist in the other direction. -/
noncomputable def fullTwistInv : ℂ → ℂ := turn (3 / 2) ⟨1, 1 / 2⟩ (-twistAngle)

/-- In the coordinates `roundCoord` the full twist turns the point `w` by the angle
`twistAngle (|w| ^ 2)`. -/
theorem roundCoord_fullTwist (z : ℂ) :
    roundCoord (fullTwist z) =
      roundCoord z * exp (twistAngle (normSq (roundCoord z)) * I) :=
  ellipticCoord_turn (by norm_num) twistAngle z

/-- The full twist turns the points with `|w| ^ 2` outside `(3/4, 1)` by a multiple of `2 π`. -/
theorem exp_twistAngle {ρ : ℝ} (h : ρ ∉ Ioo (3 / 4 : ℝ) 1) : exp (twistAngle ρ * I) = 1 := by
  rw [twistAngle]
  by_cases h2 : ρ ≤ 3 / 4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · have h3 : 1 ≤ ρ := by
      by_contra h4
      exact h ⟨not_le.1 h2, not_le.1 h4⟩
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, exp_eq_one_iff]
    exact ⟨1, by push_cast; ring⟩

/-- The region between the two ellipses lies in the interior of the annulus. -/
theorem mem_annulus_of_normSq_roundCoord {z : ℂ}
    (h : normSq (roundCoord z) ∈ Ioo (3 / 4 : ℝ) 1) :
    z ∈ annulus 1 1 \ frontier (annulus 1 1) := by
  rw [normSq_apply, roundCoord, ellipticCoord] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : ((z.re - 1) / (3 / 2)) ^ 2 < 1 := by nlinarith [sq_nonneg (z.im - 1 / 2)]
  have h4 : (z.im - 1 / 2) ^ 2 < 1 := by nlinarith [sq_nonneg ((z.re - 1) / (3 / 2))]
  have h5 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h3)
  have h6 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h4)
  have h7 : ¬(z.re ∈ Icc (0 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 1) := by
    rintro ⟨⟨h7, h8⟩, h9, h10⟩
    have h11 : (z.re - 1) ^ 2 ≤ 1 := by nlinarith
    have h12 : (z.im - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [mem_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num) (by norm_num)]
    exact ⟨⟨⟨by linarith [h5.1], by linarith [h5.2]⟩, by linarith [h6.1], by linarith [h6.2]⟩,
      fun h => h7 ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩⟩
  · rw [mem_frontier_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num)
      (by norm_num)]
    rintro (⟨-, -, h | h | h | h⟩ | ⟨h, h', -⟩)
    · linarith [h5.1]
    · linarith [h5.2]
    · linarith [h6.1]
    · linarith [h6.2]
    · exact h7 ⟨h, h'⟩

/-- The full twist is a diffeomorphism of the plane that preserves the annulus `A_{1,1}` and fixes
its boundary. -/
theorem isDiffeoRelBoundary_fullTwist :
    IsDiffeoRelBoundary (annulus 1 1) fullTwist fullTwistInv :=
  isDiffeoRelBoundary_turn (by norm_num) contDiff_twistAngle fun z => by
    by_cases h : normSq (roundCoord z) ∈ Ioo (3 / 4 : ℝ) 1
    · exact Or.inr (mem_annulus_of_normSq_roundCoord h)
    · exact Or.inl (exp_twistAngle h)

/-! ### The radial tangle and its image under the full twist -/

/-- On the radial tangle of `A_{1,1}` the principal logarithm of the coordinate is continuous. -/
theorem roundCoord_mem_slitPlane {z : ℂ} (hz : z ∈ (radial 1).curve) :
    roundCoord z ∈ slitPlane := by
  obtain ⟨hA, i, h1, h2, h3⟩ := mem_radial_curve.1 hz
  have hi : i = 1 := le_antisymm h2 h1
  subst hi
  rw [mem_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num)
    (by norm_num)] at hA
  by_cases him : z.im = 1 / 2
  · rw [him, radialPos_of_mem_Icc (by norm_num)] at h3
    exact absurd ⟨by rw [h3]; norm_num, by rw [him]; norm_num⟩ hA.2
  · exact Or.inr (sub_ne_zero.2 him)

/-- The upper string of the radial tangle of `A_{1,1}`, from `(1, 1)` to `(5/2, 5/2)`; the parameter
is cut off outside the unit interval. -/
noncomputable def upperString (s : ℝ) : ℂ :=
  ⟨1 + 3 / 2 * max 0 (min s 1), 1 + 3 / 2 * max 0 (min s 1)⟩

/-- The upper string is a continuous path. -/
theorem continuous_upperString : Continuous upperString := by
  have h : upperString = fun s => (((1 + 3 / 2 * max 0 (min s 1) : ℝ) : ℂ) +
      ((1 + 3 / 2 * max 0 (min s 1) : ℝ) : ℂ) * I) := funext fun s => mk_eq_add_mul_I _ _
  rw [h]
  fun_prop

/-- The upper string lies on the radial tangle of `A_{1,1}`. -/
theorem upperString_mem (s : ℝ) : upperString s ∈ (radial 1).curve := by
  have h0 : 0 ≤ max 0 (min s 1) := le_max_left _ _
  have h1 : max 0 (min s 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  refine mem_radial_curve.2 ⟨?_, 1, le_rfl, le_rfl, ?_⟩
  · rw [mem_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num) (by norm_num)]
    simp only [upperString]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, fun h => by linarith [h.2.2]⟩
  · rw [radialPos_of_one_le (by simp only [upperString]; linarith)]
    simp only [upperString]
    norm_num

/-- The upper string begins on the boundary of the annulus. -/
theorem upperString_zero_mem : upperString 0 ∈ frontier (annulus 1 1) := by
  rw [mem_frontier_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [upperString]

/-- The upper string ends on the boundary of the annulus. -/
theorem upperString_one_mem : upperString 1 ∈ frontier (annulus 1 1) := by
  rw [mem_frontier_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [upperString]

/-- **The hole makes no turn.**  The radial tangle of `A_{1,1}` is not isotopic to its image under
the full twist. -/
theorem not_isIsotopic_fullTwist :
    ¬(radial 1).IsIsotopic (map (a := .marked 1) (b := .marked 1) isDiffeoRelBoundary_fullTwist
      (radial 1)) := by
  rintro ⟨H, hH, h1⟩
  have hH' : IsIsotopyRelBoundary (annulus 1 1) H := hH
  have h1' : H 1 '' (radial 1).curve = fullTwist '' (radial 1).curve := h1
  have hcl : ∀ s : ℝ, max 0 (min s 1) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hup : ∀ s, upperString s ∈ annulus 1 1 := fun s => (mem_radial_curve.1 (upperString_mem s)).1
  have hfix : ∀ t : ℝ, ∀ z ∈ frontier (annulus 1 1), H (max 0 (min t 1)) z = z := fun t z hz =>
    (hH'.2.2 _ (hcl t)).2.2 hz
  -- the deformation of the string, seen in the round coordinate
  let F : ℝ × ℝ → ℂ := fun x => roundCoord (H (max 0 (min x.1 1)) (upperString x.2))
  have hF : Continuous F := contDiff_roundCoord.continuous.comp
    (hH'.1.continuousOn.comp_continuous (f := fun x : ℝ × ℝ => (max 0 (min x.1 1), upperString x.2))
      ((by fun_prop : Continuous fun x : ℝ × ℝ => max 0 (min x.1 1)).prodMk
        (continuous_upperString.comp continuous_snd)) fun x => ⟨hcl x.1, hup x.2⟩)
  have hF0 : ∀ x, F x ≠ 0 := fun x h0 => by
    have h2 : H (max 0 (min x.1 1)) (upperString x.2) ∈ annulus 1 1 :=
      (hH'.2.2 _ (hcl x.1)).1.mapsTo (hup x.2)
    have h3 : ((H (max 0 (min x.1 1)) (upperString x.2)).re - 1) / (3 / 2) = 0 := congrArg re h0
    have h4 : (H (max 0 (min x.1 1)) (upperString x.2)).im - 1 / 2 = 0 := congrArg im h0
    rw [mem_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num)
      (by norm_num)] at h2
    exact h2.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- the last stage of the deformation, carried back by the inverse twist
  let δ : ℝ → ℂ := fun s => fullTwistInv (H 1 (upperString s))
  have hδ : Continuous δ := (isDiffeoRelBoundary_fullTwist.contDiff_inv).continuous.comp
    ((contDiffOn_stage hH' ⟨zero_le_one, le_rfl⟩).continuousOn.comp_continuous
      continuous_upperString hup)
  have hδT : ∀ s, δ s ∈ (radial 1).curve := fun s => by
    have h2 : H 1 (upperString s) ∈ fullTwist '' (radial 1).curve :=
      h1' ▸ mem_image_of_mem _ (upperString_mem s)
    obtain ⟨w, hw, hw'⟩ := h2
    simp only [δ]
    rw [← hw', isDiffeoRelBoundary_fullTwist.left_inv w]
    exact hw
  have hδH : ∀ s, fullTwist (δ s) = H 1 (upperString s) := fun s =>
    isDiffeoRelBoundary_fullTwist.right_inv _
  have hlog : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ s, γ s ∈ (radial 1).curve) →
      Continuous fun s => log (roundCoord (γ s)) := fun hγ hT =>
    (contDiff_roundCoord.continuous.comp hγ).clog fun s => roundCoord_mem_slitPlane (hT s)
  have hne : ∀ {z}, z ∈ (radial 1).curve → roundCoord z ≠ 0 := fun hz =>
    slitPlane_ne_zero (roundCoord_mem_slitPlane hz)
  have key := log_change_eq hF hF0 (A := fun s => log (roundCoord (upperString s)))
    (B := fun s => log (roundCoord (δ s)) + (twistAngle (normSq (roundCoord (δ s))) : ℝ) * I)
    (hlog continuous_upperString upperString_mem)
    ((hlog hδ hδT).add ((continuous_ofReal.comp (contDiff_twistAngle.continuous.comp
      (contDiff_normSq.continuous.comp (contDiff_roundCoord.continuous.comp hδ)))).mul
        continuous_const))
    (fun s => by
      simp only [F]
      rw [exp_log (hne (upperString_mem s)), min_eq_left zero_le_one, max_self]
      exact congrArg _ (hH'.2.1 (hup s)).symm)
    (fun s => by
      have h2 := roundCoord_fullTwist (δ s)
      rw [hδH] at h2
      simp only [F]
      rw [exp_add, exp_log (hne (hδT s)), ← h2, min_self, max_eq_right zero_le_one])
    (fun t => by
      simp only [F]
      rw [hfix t _ upperString_zero_mem, hfix 0 _ upperString_zero_mem])
    (fun t => by
      simp only [F]
      rw [hfix t _ upperString_one_mem, hfix 0 _ upperString_one_mem])
  have hend : ∀ s, upperString s ∈ frontier (annulus 1 1) → δ s = upperString s := fun s hs => by
    simp only [δ]
    rw [show H 1 (upperString s) = upperString s from (hH'.2.2 1 ⟨zero_le_one, le_rfl⟩).2.2 hs]
    exact isDiffeoRelBoundary_fullTwist.eqOn_inv hs
  have ha0 : twistAngle (normSq (roundCoord (upperString 0))) = 0 := by
    rw [twistAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
    norm_num [upperString, roundCoord, ellipticCoord, normSq_apply]
  have ha1 : twistAngle (normSq (roundCoord (upperString 1))) = 2 * π := by
    rw [twistAngle, Real.smoothTransition.one_of_one_le, mul_one]
    norm_num [upperString, roundCoord, ellipticCoord, normSq_apply]
  simp only [hend 0 upperString_zero_mem, hend 1 upperString_one_mem, ha0, ha1, ofReal_zero,
    zero_mul, add_zero] at key
  have h2 : ((2 * π : ℝ) : ℂ) * I = 0 := by linear_combination -key
  exact mul_ne_zero (ofReal_ne_zero.2 Real.two_pi_pos.ne') I_ne_zero h2

end ComparisonTheorems.AnnularIsotopy.Examples
