/-
The clasp of the standard model of a graph clasper: a family of closed curves from the inner
parallel of one of its two solid tori to the reversed meridian of the other.
-/
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.LeafLoops

/-!
# Sweeping the inner parallel of a clasp onto a meridian

The two solid tori of an edge of the standard model of a graph clasper are the standard solid
torus `Clasper.stdTube`, whose core is a circle of radius `2` about the point `1` with heights,
and its image under the half turn `Clasper.stdFlip false` of the band, whose core is a circle of
radius `2` about `21/5`.  The two cores are clasped.  The inner parallel of the second solid
torus, the image under the half turn of `t ↦ stdTube (t, -1)`, bounds a disc which the first core
crosses once, at the point `(0, 3)`.  This file gives the resulting free homotopy, in the
complement of the cores, from this parallel to a meridian of the first solid torus, run
backwards:

* `Clasper.claspSweep`: the family of closed curves;
* `Clasper.claspChamber`: the closed cylinder of radius `39/20` about the vertical line over
  `21/5`, without the first core, in which the family stays
  (`Clasper.claspSweep_mem_claspChamber`);
* `Clasper.claspSweep_zero`, `Clasper.claspSweep_one`: its two ends;
* `Clasper.slotRot_ne_slotRot_stdTube`, `Clasper.slotRot_ne_slotRot_stdFlip_stdTube`: the
  chamber, rotated to any slot, meets none of the six cores of the standard model of a Y-graph;
* `Clasper.slotRot_stdFlip_ne_slotRot_stdFlip_stdTube`: the image of the chamber under the half
  turn of the band, rotated to any slot, meets none of the three cores at the leaves.
-/

noncomputable section

namespace Clasper

/-- A closed curve of the standard model, for `u` on the unit circle: an ellipse with centre
`(0, c)` and half-axes `r` along the real axis of the plane and `ρ` along the imaginary axis or,
for `ρ = 0` and `b ≠ 0`, across the plane; the numbers `a` and `b` give it heights. -/
def claspLoop (a b c r ρ : ℝ) (u : ℂ) : ℝ × ℂ :=
  (-(a * (u ^ 3).im / 4) - b * u.im,
    ((c - r * u.re : ℝ) : ℂ) + ((-(ρ * u.im) : ℝ) : ℂ) * Complex.I)

/-- The height and the two plane coordinates of a point of the curves `Clasper.claspLoop`. -/
theorem claspLoop_coords (a b c r ρ : ℝ) (u : ℂ) :
    (claspLoop a b c r ρ u).1 = -(a * (u ^ 3).im / 4) - b * u.im ∧
      (claspLoop a b c r ρ u).2.re = c - r * u.re ∧
      (claspLoop a b c r ρ u).2.im = -(ρ * u.im) := by
  unfold claspLoop
  refine ⟨rfl, ?_, ?_⟩ <;> simp

/-- The chamber of the clasp of the standard model: the closed cylinder of radius `39/20` about
the vertical line over the point `21/5`, without the core of the standard solid torus. -/
def claspChamber : Set (ℝ × ℂ) := {p | ‖p.2 - 21 / 5‖ ≤ 39 / 20 ∧ ∀ t : ℝ, p ≠ stdTube (t, 0)}

/-- The imaginary part of the cube of a point `u` of the unit circle is
`Im u · (4 (Re u)² - 1)`. -/
theorem im_pow_three_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    (u ^ 3).im = u.im * (4 * u.re ^ 2 - 1) := by
  have h1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at this
    nlinarith
  have h2 : (u ^ 3).im = 3 * u.re ^ 2 * u.im - u.im ^ 3 := by
    simp [pow_succ, Complex.mul_im, Complex.mul_re]
    ring
  rw [h2]
  linear_combination (-u.im) * h1

/-- A curve `Clasper.claspLoop` lies in the chamber of the clasp when its projection to the plane
lies in the disc of radius `39/20` about `21/5` and has the point `3`, where the core of the
standard solid torus crosses the plane, strictly between its two real points. -/
theorem claspLoop_mem_claspChamber {a b c r ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hρr : ρ ≤ r) (hρb : 0 < ρ + b) (ha' : a = 0 ∨ r < 2 * (c - 3))
    (hcyl : |c - 21 / 5| + r ≤ 39 / 20) (hc2 : c - r < 3) (hc3 : 3 < c + r) {u : ℂ}
    (hu : ‖u‖ = 1) : claspLoop a b c r ρ u ∈ claspChamber := by
  obtain ⟨e1, e2, e3⟩ := claspLoop_coords a b c r ρ u
  have hxy : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at this
    nlinarith
  have hr : 0 < r := by linarith
  have hx1 : u.re ≤ 1 := by nlinarith [sq_nonneg u.im]
  have hx2 : -1 ≤ u.re := by nlinarith [sq_nonneg u.im]
  have hc := abs_le.1 (show |c - 21 / 5| ≤ 39 / 20 - r by linarith)
  refine ⟨?_, fun t ht => ?_⟩
  · -- the cylinder
    have hsplit : (claspLoop a b c r ρ u).2 - 21 / 5 =
        ((c - 21 / 5 : ℝ) : ℂ) +
          (((-(r * u.re) : ℝ) : ℂ) + ((-(ρ * u.im) : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp [e2]
        ring
      · simp [e3]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hn1 : ‖((c - 21 / 5 : ℝ) : ℂ)‖ = |c - 21 / 5| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hn2 : ‖((-(r * u.re) : ℝ) : ℂ) + ((-(ρ * u.im) : ℝ) : ℂ) * Complex.I‖ ≤ r := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      refine Real.sqrt_le_iff.2 ⟨hr.le, ?_⟩
      have h1 : r ^ 2 - ((r * u.re) ^ 2 + (ρ * u.im) ^ 2) = (r - ρ) * (r + ρ) * u.im ^ 2 := by
        linear_combination (-r ^ 2) * hxy
      have h2 : 0 ≤ (r - ρ) * (r + ρ) * u.im ^ 2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.2 hρr) (add_nonneg hr.le hρ)) (sq_nonneg _)
      simp
      linarith
    rw [hn1]
    linarith
  · -- the core
    obtain ⟨f1, f2, f3⟩ := stdTube_coords t 0
    rw [ht] at e1 e2 e3
    rw [f1] at e1
    rw [f2] at e2
    rw [f3] at e3
    simp only [Complex.zero_im, Complex.zero_re, zero_div, sub_zero, add_zero] at e1 e2 e3
    rw [im_pow_three_of_norm_eq_one hu] at e1
    have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    have h3 : Real.sin (3 * t) = Real.sin t * (4 * Real.cos t ^ 2 - 1) := by
      rw [Real.sin_three_mul]
      linear_combination (-4 * Real.sin t) * hsc
    rw [h3] at e1
    -- the cosine of the parameter of the core is at least `5/8`
    have hcos : 5 / 8 ≤ Real.cos t := by nlinarith
    have hpos1 : 0 < 4 * Real.cos t ^ 2 - 1 := by nlinarith
    have hpos2 : 0 ≤ a * (4 * u.re ^ 2 - 1) := by
      rcases ha' with h0 | h0
      · rw [h0, zero_mul]
      · have hx : 1 / 2 < u.re := by
          have : Real.cos t ≤ 1 := Real.cos_le_one t
          nlinarith
        exact mul_nonneg ha (by nlinarith)
    have hbr : 0 < ρ * (4 * Real.cos t ^ 2 - 1) / 8 + a * (4 * u.re ^ 2 - 1) / 4 + b := by
      rcases hρ.lt_or_eq with h0 | h0
      · have := mul_pos h0 hpos1
        linarith
      · have : 0 < b := by linarith
        rw [← h0]
        linarith
    have hy : u.im * (ρ * (4 * Real.cos t ^ 2 - 1) / 8 + a * (4 * u.re ^ 2 - 1) / 4 + b) = 0 := by
      linear_combination e1 + ((4 * Real.cos t ^ 2 - 1) / 8) * e3
    have hy0 : u.im = 0 := by
      rcases mul_eq_zero.1 hy with h0 | h0
      · exact h0
      · exact absurd h0 hbr.ne'
    have hs0 : Real.sin t = 0 := by
      rw [hy0] at e3
      linarith
    have hc1 : Real.cos t = 1 := by
      have : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by
        rw [hs0] at hsc
        linear_combination hsc
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · linarith
    have hx : (u.re - 1) * (u.re + 1) = 0 := by
      rw [hy0] at hxy
      linear_combination hxy
    rw [hc1] at e2
    rcases mul_eq_zero.1 hx with h0 | h0
    · have : u.re = 1 := by linarith
      rw [this] at e2
      linarith
    · have : u.re = -1 := by linarith
      rw [this] at e2
      linarith

/-- The sweep of the clasp: a family of closed curves `z ↦ claspSweep (τ, z)`, `z` on the unit
circle, which starts at `τ = 0` with the image under the half turn of the band of the inner
parallel of the standard solid torus and ends at `τ = 1` with the meridian of the standard solid
torus run backwards.  The curve loses its heights, shrinks towards the point where the core of
the standard solid torus crosses the plane while making a half turn, and is then tilted into
the meridian disc. -/
def claspSweep (q : ℝ × ℂ) : ℝ × ℂ :=
  claspLoop (max 0 (1 - 2 * q.1)) (q.1 / 20) (21 / 5 - 6 * q.1 / 5) (39 / 20 - 19 * q.1 / 10)
    (39 / 20 * (1 - q.1)) (Complex.exp ((Real.pi * q.1 : ℝ) * Complex.I) * q.2)

/-- The sweep of the clasp is continuous. -/
theorem continuous_claspSweep : Continuous claspSweep := by
  unfold claspSweep claspLoop
  fun_prop

/-- The sweep of the clasp stays in the chamber of the clasp. -/
theorem claspSweep_mem_claspChamber {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ = 1) : claspSweep (τ, z) ∈ claspChamber := by
  obtain ⟨h0, h1⟩ := hτ
  have hu : ‖Complex.exp ((Real.pi * τ : ℝ) * Complex.I) * z‖ = 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hz, one_mul]
  refine claspLoop_mem_claspChamber (le_max_left _ _) (by positivity) (by nlinarith)
    (by nlinarith) (by nlinarith) ?_ ?_ (by nlinarith) (by nlinarith) hu
  · rcases le_total (1 - 2 * τ) 0 with h | h
    · exact Or.inl (max_eq_left h)
    · right
      show 39 / 20 - 19 * τ / 10 < 2 * (21 / 5 - 6 * τ / 5 - 3)
      linarith
  · show |21 / 5 - 6 * τ / 5 - 21 / 5| + (39 / 20 - 19 * τ / 10) ≤ 39 / 20
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- On the unit circle, the sine of three times the argument is the imaginary part of the
cube. -/
theorem sin_three_mul_arg {z : ℂ} (hz : ‖z‖ = 1) : Real.sin (3 * z.arg) = (z ^ 3).im := by
  have h1 : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  have h2 : z ^ 3 = Complex.exp (((3 * z.arg : ℝ) : ℂ) * Complex.I) := by
    rw [← h1, ← Complex.exp_nat_mul, h1]
    push_cast
    ring_nf
  rw [h2, Complex.exp_ofReal_mul_I_im]

/-- The sweep of the clasp starts with the image under the half turn of the band of the inner
parallel `t ↦ stdTube (t, -1)` of the standard solid torus. -/
theorem claspSweep_zero {z : ℂ} (hz : ‖z‖ = 1) :
    claspSweep (0, z) = stdFlip false (stdTube (z.arg, -1)) := by
  have h1 : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  rw [stdFlip_false_apply]
  unfold claspSweep claspLoop stdTube
  simp only [mul_zero, sub_zero, max_eq_right zero_le_one]
  rw [h1, sin_three_mul_arg hz]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp
  · simp
    ring
  · simp
    exact Or.inl (by norm_num)

/-- The sweep of the clasp ends with the meridian `w ↦ stdTube (0, w)` of the standard solid
torus, run backwards. -/
theorem claspSweep_one {z : ℂ} (hz : ‖z‖ = 1) : claspSweep (1, z) = stdTube (0, z⁻¹) := by
  have h1 : z⁻¹ = (starRingEnd ℂ) z := Complex.inv_eq_conj hz
  rw [h1]
  unfold claspSweep claspLoop stdTube
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp
    ring
  · simp
    ring
  · simp

/-! ### The chamber and the cores at the three slots -/

/-- If the rotations to two distinct slots carry `ζ` and `x₀ + w`, with `x₀` real, to the same
point, then the real part of `ζ` is at most `-x₀ / 2 + ‖w‖`: the two slots are a third of a turn
apart. -/
theorem re_le_of_slotDir_mul_eq {k m : Fin 3} (h : k ≠ m) {ζ w : ℂ} {x₀ : ℝ}
    (heq : slotDir k * ζ = slotDir m * ((x₀ : ℂ) + w)) : ζ.re ≤ -x₀ / 2 + ‖w‖ := by
  have key : ∀ d : ℂ, d.re = -1 / 2 → ‖d‖ = 1 → slotDir m = slotDir k * d →
      ζ.re ≤ -x₀ / 2 + ‖w‖ := by
    intro d hre hn hm
    rw [hm, mul_assoc] at heq
    have hζ : ζ = d * ((x₀ : ℂ) + w) := mul_left_cancel₀ (slotDir_ne_zero k) heq
    have h1 : ζ.re = -x₀ / 2 + (d * w).re := by
      rw [hζ, mul_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre]
      ring
    have h2 : (d * w).re ≤ ‖w‖ := by
      have := Complex.re_le_norm (d * w)
      rwa [norm_mul, hn, one_mul] at this
    linarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases slotDir_eq_mul_of_ne h with h' | h'
  · refine key _ rfl ?_ h'
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by nlinarith
    rw [this, Real.sqrt_one]
  · refine key _ rfl ?_ h'
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have : (-1 / 2 : ℝ) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2 = 1 := by nlinarith
    rw [this, Real.sqrt_one]

/-- The rotation to the slot `0` is the identity. -/
theorem slotRot_zero_apply (p : ℝ × ℂ) : slotRot 0 p = p := by
  simp [slotRot, slotDir_eq_cases]

/-- The real part of a point of the chamber of the clasp is at least `9/4`. -/
theorem le_re_of_mem_claspChamber {p : ℝ × ℂ} (hp : p ∈ claspChamber) : 9 / 4 ≤ p.2.re := by
  have h1 := (Complex.abs_re_le_norm (p.2 - 21 / 5)).trans hp.1
  have h2 : (p.2 - 21 / 5).re = p.2.re - 21 / 5 := by
    rw [Complex.sub_re]
    norm_num
  rw [h2] at h1
  have := (abs_le.1 h1).1
  linarith

/-- The second coordinate of the core of the standard solid torus. -/
theorem stdTube_zero_snd (t : ℝ) :
    (stdTube (t, 0)).2 = ((1 : ℝ) : ℂ) + 2 * Complex.exp ((t : ℂ) * Complex.I) := by
  simp [stdTube]

/-- The rotation of the chamber of the clasp to a slot does not meet the core of the standard
solid torus at any slot. -/
theorem slotRot_ne_slotRot_stdTube {p : ℝ × ℂ} (hp : p ∈ claspChamber) (k m : Fin 3) (t : ℝ) :
    slotRot k p ≠ slotRot m (stdTube (t, 0)) := by
  intro heq
  by_cases hkm : k = m
  · subst hkm
    exact hp.2 t (slotRot_injective k heq)
  · have h2 : slotDir k * p.2 = slotDir m * (stdTube (t, 0)).2 := congrArg Prod.snd heq
    rw [stdTube_zero_snd] at h2
    have h4 := re_le_of_slotDir_mul_eq hkm h2
    have h5 : ‖(2 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      simp
    have h6 := le_re_of_mem_claspChamber hp
    rw [h5] at h4
    linarith

/-- The rotation of the chamber of the clasp to a slot does not meet the image under the half
turn of the band of the core of the standard solid torus, rotated to any slot. -/
theorem slotRot_ne_slotRot_stdFlip_stdTube {p : ℝ × ℂ} (hp : p ∈ claspChamber) (k m : Fin 3)
    (t : ℝ) : slotRot k p ≠ slotRot m (stdFlip false (stdTube (t, 0))) := by
  intro heq
  have h5 : ‖-((2 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ = 2 := by
    rw [norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp
  have h3 : (stdFlip false (stdTube (t, 0))).2 =
      ((21 / 5 : ℝ) : ℂ) + -((2 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [stdFlip_false_apply, stdTube_zero_snd]
    push_cast
    ring
  by_cases hkm : k = m
  · subst hkm
    have h1 : p = stdFlip false (stdTube (t, 0)) := slotRot_injective k heq
    have h2 := hp.1
    rw [h1, h3] at h2
    have h4 : ((21 / 5 : ℝ) : ℂ) + -((2 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - 21 / 5 =
        -((2 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
      push_cast
      ring
    rw [h4, h5] at h2
    norm_num at h2
  · have h2 : slotDir k * p.2 = slotDir m * (stdFlip false (stdTube (t, 0))).2 :=
      congrArg Prod.snd heq
    rw [h3] at h2
    have h4 := re_le_of_slotDir_mul_eq hkm h2
    have h6 := le_re_of_mem_claspChamber hp
    rw [h5] at h4
    linarith

/-- The image under the half turn of the band of the chamber of the clasp, rotated to a slot,
does not meet the image under the half turn of the band of the core of the standard solid torus,
rotated to any slot. -/
theorem slotRot_stdFlip_ne_slotRot_stdFlip_stdTube {p : ℝ × ℂ} (hp : p ∈ claspChamber)
    (k m : Fin 3) (t : ℝ) :
    slotRot k (stdFlip false p) ≠ slotRot m (stdFlip false (stdTube (t, 0))) := by
  intro heq
  by_cases hkm : k = m
  · subst hkm
    have h1 : stdFlip false p = stdFlip false (stdTube (t, 0)) := slotRot_injective k heq
    rw [stdFlip_false_apply, stdFlip_false_apply] at h1
    exact hp.2 t (Prod.ext (Prod.mk.inj h1).1 (sub_right_injective (Prod.mk.inj h1).2))
  · have h2 : slotDir m * (stdFlip false (stdTube (t, 0))).2 = slotDir k * (stdFlip false p).2 :=
      (congrArg Prod.snd heq).symm
    have h3 : (stdFlip false p).2 = ((1 : ℝ) : ℂ) + (21 / 5 - p.2) := by
      rw [stdFlip_false_apply]
      push_cast
      ring
    rw [h3] at h2
    have h4 := re_le_of_slotDir_mul_eq (Ne.symm hkm) h2
    have h5 : ‖(21 / 5 : ℂ) - p.2‖ ≤ 39 / 20 := by
      rw [norm_sub_rev]
      exact hp.1
    have h6 : (stdFlip false (stdTube (t, 0))).2.re = 21 / 5 - 2 * Real.cos t := by
      rw [stdFlip_false_apply, stdTube_zero_snd]
      simp [Complex.exp_ofReal_mul_I_re]
      ring
    rw [h6] at h4
    have := Real.cos_le_one t
    linarith

end Clasper
