/-
The angle and meridian coordinates around the cores of the standard handlebody.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Surface.StandardModel

/-!
# Coordinates around the cores of the standard handlebody

The core of the `i`-th hole of the standard handlebody of genus `g` is the circle of radius
`1 / (2 g)` about the centre of the hole in the horizontal plane.  This file gives the two
coordinates about it: the complex numbers `toAxis i q`, whose direction is the angle along the
core, and `toCore i q`, the position in the meridian disc.

## Main definitions

* `Knot.CassonGordon.Filling.toAxis`, `Knot.CassonGordon.Filling.toCore`: the coordinates.
* `Knot.CassonGordon.Filling.torusPoint`: the point with given coordinates.

## Main results

* `Knot.CassonGordon.Filling.exists_tubeRadius`: small tubes lie in the open handlebody.
-/

open Metric Set Surface.StandardModel
open scoped Manifold ContDiff

noncomputable section

namespace Knot.CassonGordon.Filling

variable {g : ℕ}

/-- Space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The centre of a hole. -/
def centre (i : Fin g) : ℝ := -1 + (2 * (i : ℝ) + 1) / g

/-- The radius of the cores. -/
def coreRadius (g : ℕ) : ℝ := 1 / (2 * (g : ℝ))

/-- The horizontal position relative to the axis of a hole. -/
def toAxis (i : Fin g) (q : E3) : ℂ := ⟨q 0 - centre i, q 1⟩

/-- The position in the meridian half-plane relative to the core of a hole. -/
def toCore (i : Fin g) (q : E3) : ℂ := ⟨‖toAxis i q‖ - coreRadius g, q 2⟩

/-- The point over the direction `a` at the position `w` of the meridian half-plane. -/
def torusPoint (i : Fin g) (a : ℂ) (w : ℂ) : E3 :=
  !₂[centre i + (coreRadius g + w.re) * a.re, (coreRadius g + w.re) * a.im, w.im]

/-- The radius of the cores is positive. -/
theorem coreRadius_pos (i : Fin g) : 0 < coreRadius g := by
  have : (0 : ℝ) < g := Nat.cast_pos.2 i.pos
  unfold coreRadius
  positivity

/-- The centres are at least four core radii apart. -/
theorem four_coreRadius_le {i j : Fin g} (hij : i ≠ j) :
    4 * coreRadius g ≤ |centre i - centre j| := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 i.pos
  have h : centre i - centre j = 2 * (((i : ℕ) : ℤ) - (j : ℕ) : ℤ) / (g : ℝ) := by
    unfold centre
    push_cast
    field_simp
    ring
  have h1 : (1 : ℝ) ≤ |((((i : ℕ) : ℤ) - (j : ℕ) : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
      Int.one_le_abs fun h0 => hij (Fin.ext (by omega))
    exact_mod_cast this
  rw [h, abs_div, abs_mul, abs_two, abs_of_pos hg, coreRadius, le_div_iff₀ hg]
  field_simp
  linarith

/-- The centres lie two core radii inside the unit disc. -/
theorem abs_centre_add_le (i : Fin g) : |centre i| + 2 * coreRadius g ≤ 1 := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 i.pos
  have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  have h2 : 2 * coreRadius g = 1 / g := by unfold coreRadius; field_simp
  have h : centre i = (2 * (i : ℝ) + 1 - g) / g := by unfold centre; field_simp; ring
  rw [h, h2, abs_div, abs_of_pos hg, ← add_div, div_le_one hg]
  have : |2 * (i : ℝ) + 1 - g| ≤ g - 1 := abs_le.2 ⟨by linarith [(i : ℕ).cast_nonneg (α := ℝ)],
    by linarith⟩
  linarith

/-- The relative position is smooth. -/
theorem contDiff_toAxis (i : Fin g) {n : WithTop ℕ∞} : ContDiff ℝ n (toAxis i) := by
  have h0 : ContDiff ℝ n fun q : E3 => q 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ n fun q : E3 => q 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  exact (Complex.equivRealProdCLM.symm.contDiff.comp ((h0.sub contDiff_const).prodMk h1) :)

/-- The meridian coordinate is continuous. -/
theorem continuous_toCore (i : Fin g) : Continuous (toCore i) := by
  have h := (contDiff_toAxis (n := 0) i).continuous
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    ((h.norm.sub continuous_const).prodMk (PiLp.continuous_apply 2 _ 2)) :)

/-- The meridian coordinate is smooth off the axis. -/
theorem contDiffAt_toCore (i : Fin g) {q : E3} (hq : toAxis i q ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (toCore i) q := by
  have h2 : ContDiffAt ℝ n (fun p : E3 => p 2) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
  exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q
    ((((contDiff_toAxis i).contDiffAt.norm ℝ hq).sub contDiffAt_const).prodMk h2) :)

/-- The points of the standard surface and inside it avoid the axes. -/
theorem toAxis_ne_zero_of_defect_nonpos (i : Fin g) {q : E3} (hq : defect g q ≤ 0) :
    toAxis i q ≠ 0 := fun h => by
  have h0 : 0 ≤ profile g (q 0) (q 1) := by
    have : q 2 ^ 2 - profile g (q 0) (q 1) ≤ 0 := hq
    nlinarith [sq_nonneg (q 2)]
  have h1 := (profile_nonneg_iff.1 h0).2 i
  have hx : q 0 - centre i = 0 := congrArg Complex.re h
  have hy : q 1 = 0 := congrArg Complex.im h
  have hr := radius_pos i
  have h2 : hole g i (q 0) (q 1) = -(1 / (3 * (g : ℝ))) ^ 2 := by
    rw [hole, ← centre, hx, hy]; ring
  nlinarith

/-- Near a core the axis of its hole is avoided. -/
theorem toAxis_ne_zero_of_norm_toCore_lt {i : Fin g} {q : E3} (h : ‖toCore i q‖ < coreRadius g) :
    toAxis i q ≠ 0 := fun h0 => by
  have := (Complex.abs_re_le_norm (toCore i q)).trans_lt h
  simp only [toCore, h0, norm_zero, zero_sub, abs_neg, abs_of_pos (coreRadius_pos i)] at this
  exact lt_irrefl _ this

/-- Near a core the horizontal position relative to another hole is large. -/
theorem two_coreRadius_le_norm_toAxis {i j : Fin g} (hij : i ≠ j) {q : E3}
    (h : ‖toCore i q‖ ≤ coreRadius g / 2) : 2 * coreRadius g ≤ ‖toAxis j q‖ := by
  have h1 : ‖toAxis i q‖ - coreRadius g ≤ coreRadius g / 2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm (toCore i q)).trans h)
  have h2 : ((centre j - centre i : ℝ) : ℂ) = toAxis i q - toAxis j q := by
    apply Complex.ext <;> simp [toAxis]
  have h3 : |centre j - centre i| ≤ ‖toAxis i q‖ + ‖toAxis j q‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real (centre j - centre i), h2]
    exact norm_sub_le _ _
  linarith [four_coreRadius_le hij.symm, coreRadius_pos i]

/-- Small tubes about different cores are disjoint, and avoid the other cores. -/
theorem coreRadius_le_re_toCore {i j : Fin g} (hij : i ≠ j) {q : E3}
    (h : ‖toCore i q‖ ≤ coreRadius g / 2) : coreRadius g ≤ (toCore j q).re := by
  have := two_coreRadius_le_norm_toAxis hij h
  show coreRadius g ≤ ‖toAxis j q‖ - coreRadius g
  linarith

/-- The core lies in the open handlebody. -/
theorem defect_neg_of_toCore_eq_zero {i : Fin g} {q : E3} (h : toCore i q = 0) :
    defect g q < 0 := by
  have hρ := coreRadius_pos i
  have hz : q 2 = 0 := congrArg Complex.im h
  have hn : ‖toAxis i q‖ = coreRadius g := sub_eq_zero.1 (congrArg Complex.re h)
  have hsq : (q 0 - centre i) ^ 2 + q 1 ^ 2 = coreRadius g ^ 2 := by
    rw [← hn, Complex.sq_norm, Complex.normSq_apply]; simp [toAxis]; ring
  have hholes : ∀ j, 0 < hole g j (q 0) (q 1) := fun j => by
    have h13 : 1 / (3 * (g : ℝ)) = 2 / 3 * coreRadius g := by
      unfold coreRadius; ring
    have h2 : coreRadius g ≤ ‖toAxis j q‖ := by
      rcases eq_or_ne i j with rfl | hij
      · exact hn.ge
      · linarith [two_coreRadius_le_norm_toAxis hij (q := q) (by rw [h, norm_zero]; positivity)]
    have h3 : coreRadius g ^ 2 ≤ (q 0 - centre j) ^ 2 + q 1 ^ 2 := by
      have := pow_le_pow_left₀ hρ.le h2 2
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simpa [toAxis, sq] using this
    rw [hole, ← centre, h13]
    nlinarith
  have hdisc : 0 < 1 - q 0 ^ 2 - q 1 ^ 2 := by
    have h1 : ‖((centre i : ℝ) : ℂ) + toAxis i q‖ ≤ 1 - coreRadius g :=
      (norm_add_le _ _).trans (by
        rw [Complex.norm_real, Real.norm_eq_abs, hn]; linarith [abs_centre_add_le i])
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    have h3 : coreRadius g ≤ 1 := by linarith [abs_centre_add_le i, abs_nonneg (centre i)]
    simp [toAxis] at h2
    nlinarith
  show q 2 ^ 2 - profile g (q 0) (q 1) < 0
  rw [hz, profile_eq]
  have := mul_pos hdisc (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hholes j)
  linarith

/-- A closed tube about a core is compact. -/
theorem isCompact_tube (i : Fin g) (ε : ℝ) : IsCompact {q : E3 | ‖toCore i q‖ ≤ ε} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_toCore i).norm continuous_const)
    (isBounded_closedBall (x := (0 : E3)) (r := |centre i| + 3 * (|ε| + coreRadius g)) |>.subset ?_)
  intro q (hq : ‖toCore i q‖ ≤ ε)
  have h1 : ‖toAxis i q‖ - coreRadius g ≤ ε :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm (toCore i q)).trans hq)
  have h2 : |q 2| ≤ ε := (Complex.abs_im_le_norm (toCore i q)).trans hq
  have hx : |q 0 - centre i| ≤ ‖toAxis i q‖ := Complex.abs_re_le_norm (toAxis i q)
  have hy : |q 1| ≤ ‖toAxis i q‖ := Complex.abs_im_le_norm (toAxis i q)
  have h3 : |q 0| ≤ |q 0 - centre i| + |centre i| := by
    simpa using abs_add_le (q 0 - centre i) (centre i)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨by linarith [abs_nonneg (centre i), abs_nonneg ε, coreRadius_pos i],
    ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2), abs_nonneg (centre i),
    le_abs_self ε, coreRadius_pos i, sq_nonneg ε]

/-- **Small tubes.** Some positive radius, at most half the radius of the cores, makes all closed
tubes lie in the open handlebody. -/
theorem exists_tubeRadius (g : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (i : Fin g) (q : E3),
    ‖toCore i q‖ ≤ ε → ε ≤ coreRadius g / 2 ∧ defect g q < 0 := by
  have key : ∀ i : Fin g, ∃ ε : ℝ, 0 < ε ∧ ∀ q : E3,
      ‖toCore i q‖ ≤ ε → ε ≤ coreRadius g / 2 ∧ defect g q < 0 := by
    intro i
    set K := {q : E3 | ‖toCore i q‖ ≤ coreRadius g / 2} ∩ {q | 0 ≤ defect g q}
    have hρ := coreRadius_pos i
    have hK : IsCompact K := (isCompact_tube i _).inter_right
      (isClosed_le continuous_const (contDiff_defect g).continuous)
    rcases K.eq_empty_or_nonempty with hK0 | hK0
    · exact ⟨coreRadius g / 2, by positivity, fun q hq =>
        ⟨le_rfl, not_le.1 fun h => eq_empty_iff_forall_notMem.1 hK0 q ⟨hq, h⟩⟩⟩
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hK0 (continuous_toCore i).norm.continuousOn
    have hpos : 0 < ‖toCore i p‖ :=
      norm_pos_iff.2 fun h => not_lt.2 hp.2 (defect_neg_of_toCore_eq_zero h)
    refine ⟨‖toCore i p‖ / 2, by positivity, fun q hq => ⟨?_, not_le.1 fun h => ?_⟩⟩
    · linarith [show ‖toCore i p‖ ≤ coreRadius g / 2 from hp.1]
    · have := hmin (show q ∈ K from ⟨hq.trans (by linarith [hp.1.out]), h⟩)
      linarith [this.out]
  choose ε hε hq using key
  rcases isEmpty_or_nonempty (Fin g) with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
  exact ⟨ε i₀, hε i₀, fun i q h => ⟨(hi₀ i (Finset.mem_univ i)).trans
    (hq i q (h.trans (hi₀ i (Finset.mem_univ i)))).1,
    (hq i q (h.trans (hi₀ i (Finset.mem_univ i)))).2⟩⟩

/-- The coordinates of `torusPoint`. -/
theorem toAxis_torusPoint (i : Fin g) (a w : ℂ) :
    toAxis i (torusPoint i a w) = ((coreRadius g + w.re : ℝ) : ℂ) * a := by
  apply Complex.ext <;> simp [toAxis, torusPoint]

/-- The meridian coordinate of `torusPoint`. -/
theorem toCore_torusPoint (i : Fin g) {a w : ℂ} (ha : ‖a‖ = 1) (hw : ‖w‖ < coreRadius g) :
    toCore i (torusPoint i a w) = w := by
  have h : 0 < coreRadius g + w.re := by
    linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  apply Complex.ext
  · show ‖toAxis i _‖ - coreRadius g = w.re
    rw [toAxis_torusPoint, norm_mul, Complex.norm_real, ha, mul_one, Real.norm_eq_abs,
      abs_of_pos h, add_sub_cancel_left]
  · simp [toCore, torusPoint]

/-- A point has its coordinates. -/
theorem torusPoint_toCore (i : Fin g) (q : E3) :
    torusPoint i (Complex.circleArg (toAxis i q)) (toCore i q) = q := by
  have h : ((‖toAxis i q‖ : ℝ) : ℂ) * Complex.circleArg (toAxis i q) = toAxis i q :=
    Complex.norm_mul_circleArg _
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h0 h1
  ext k
  fin_cases k
  · simp [torusPoint, toCore, h0]
    simp [toAxis]
  · simp [torusPoint, toCore, h1]
    simp [toAxis]
  · simp [torusPoint, toCore]

/-- `torusPoint` is smooth in both coordinates. -/
theorem contDiff_torusPoint (i : Fin g) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℂ × ℂ => torusPoint i p.1 p.2 := by
  have hre : ContDiff ℝ n fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ n fun z : ℂ => z.im := Complex.imCLM.contDiff
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k
  · simpa [torusPoint] using contDiff_const.add
      ((contDiff_const.add (hre.comp contDiff_snd)).mul (hre.comp contDiff_fst))
  · simpa [torusPoint] using
      (contDiff_const.add (hre.comp contDiff_snd)).mul (him.comp contDiff_fst)
  · simpa [torusPoint, Function.comp_def] using him.comp contDiff_snd

end Knot.CassonGordon.Filling
