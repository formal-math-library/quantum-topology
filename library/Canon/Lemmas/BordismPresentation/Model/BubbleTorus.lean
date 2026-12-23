/-
A pair of pants times a circle, glued by opposite twists of its legs and pinched along them, is a
disc times a circle.
-/
import Canon.Lemmas.Bordism.CircleBalanceTwists

/-!
# The shear of the bubble of Modularity

Let `L` be the map of the standard pair of pants of the plane which twists the collar of the
leg about `-1 / 4` positively and that of the leg about `1 / 4` negatively.  The mapping torus of
`L`, with the circles over the points of the two legs collapsed, is the product of the closed unit
disc with the circle, by a map which is the identity over the waist.  The map turns the collars of
the legs by a part of a turn which grows along the torus, shears the circle by a map of the plane
without the two centres to the circle, of winding number `-1` about the first, `1` about the
second and `0` about both, and squeezes the holes to their centres.

## Main definitions

* `BordismPresentation.Model.twistPath G σ`: the turn of the collars of the legs at time `σ`.
* `BordismPresentation.Model.shearMap G p`: the map from `ℝ × planePants` to the solid torus.

## Main results

* `BordismPresentation.Model.continuousOn_shearMap`, `mapsTo_shearMap`, `surjOn_shearMap`.
* `BordismPresentation.Model.shearMap_eq_iff`: the fibres.
* `BordismPresentation.Model.shearMap_of_norm_eq_one`: the waist is not moved.
-/

open Set Filter
open scoped Topology ComplexConjugate
open BordismB.PlanarBalance

noncomputable section

namespace BordismPresentation.Model

/-- The direction of a complex number, `1` at `0`. -/
def unitDir (v : ℂ) : Circle :=
  Circle.exp v.arg

/-- The value of `unitDir` away from zero is `v / ‖v‖`. -/
theorem coe_unitDir {v : ℂ} (hv : v ≠ 0) : (unitDir v : ℂ) = v / ‖v‖ := by
  have h : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
  rw [eq_div_iff h, unitDir, Circle.coe_exp, mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- The direction of minus the conjugate of a point of the circle is that point of the plane. -/
theorem coe_unitDir_neg_conj (w : Circle) : (unitDir (-conj (w : ℂ)) : ℂ) = -conj (w : ℂ) := by
  have hn : ‖-conj (w : ℂ)‖ = 1 := by rw [norm_neg, Complex.norm_conj, Circle.norm_coe]
  rw [coe_unitDir (norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)), hn, Complex.ofReal_one,
    div_one]

/-- `unitDir` is continuous away from zero. -/
theorem continuousOn_unitDir : ContinuousOn unitDir {v | v ≠ 0} := by
  refine (Topology.IsInducing.continuousOn_iff (g := fun w : Circle => (w : ℂ))
    Topology.IsInducing.subtypeVal).2 ?_
  refine ContinuousOn.congr (f := fun v : ℂ => v / ‖v‖) ?_ fun v hv => coe_unitDir hv
  exact continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    fun v hv => by simpa using hv

/-- The weight of the disc about `c`: `1` up to the radius `1 / 8`, `0` from the radius `1 / 6`. -/
def legWeight (c z : ℂ) : ℝ :=
  max 0 (min 1 ((1 / 6 - ‖z - c‖) * 24))

/-- The weight of the outer region: `0` up to the radius `5 / 12`, `1` from the radius `1 / 2`. -/
def waistWeight (z : ℂ) : ℝ :=
  max 0 (min 1 ((‖z‖ - 5 / 12) * 12))

/-- The map whose direction is the shear: near `-1 / 4` it is `-(z + 1 / 4)⁻¹`, near `1 / 4` it
is `z - 1 / 4`, and from the radius `1 / 2` it is `1`. -/
def shearValue (z : ℂ) : ℂ :=
  (1 - waistWeight z) *
      (((1 - legWeight (-1 / 4) z) * (z - 1 / 4) - legWeight (-1 / 4) z) /
        ((1 - legWeight (1 / 4) z) * (z - -1 / 4) + legWeight (1 / 4) z)) +
    waistWeight z

/-- The factor by which the squeeze moves a point at distance `r` from a centre. -/
def squeezeFactor (r : ℝ) : ℝ :=
  min 0 (2 - (4 * r)⁻¹)

/-- The squeeze of the two holes to their centres. -/
def squeezeHoles (z : ℂ) : ℂ :=
  z + squeezeFactor ‖z - -1 / 4‖ * (z - -1 / 4) + squeezeFactor ‖z - 1 / 4‖ * (z - 1 / 4)

variable (G : ℝ → ℝ)

/-- The collars of the legs turned by the part `σ` of a negative and of a positive turn. -/
def twistPath (σ : ℝ) (z : ℂ) : ℂ :=
  radialTurn (-1 / 4) G (2 * Real.pi * σ, radialTurn (1 / 4) G (-(2 * Real.pi * σ), z))

/-- **The shear**: the point `z` at the time `σ` goes to the squeeze of the turned point, and the
time is sheared by the direction of `shearValue` there. -/
def shearMap (p : ℝ × ℂ) : ℂ × Circle :=
  (squeezeHoles (twistPath G p.1 p.2),
    Circle.exp (2 * Real.pi * p.1) * unitDir (shearValue (twistPath G p.1 p.2)))

variable {G}

section Plane

/-- The two leg centres are at distance `1/2`. -/
theorem norm_centre_diff : ‖(1 / 4 : ℂ) - -1 / 4‖ = 1 / 2 := by norm_num

/-- A point near one centre is far from the other. -/
theorem far_of_near {z : ℂ} {r : ℝ} (h : ‖z - -1 / 4‖ ≤ r) : 1 / 2 - r ≤ ‖z - 1 / 4‖ := by
  have := norm_sub_le_norm_sub_add_norm_sub (1 / 4 : ℂ) z (-1 / 4)
  rw [norm_centre_diff, norm_sub_rev (1 / 4 : ℂ) z] at this
  linarith

/-- A point near one centre is far from the other. -/
theorem far_of_near' {z : ℂ} {r : ℝ} (h : ‖z - 1 / 4‖ ≤ r) : 1 / 2 - r ≤ ‖z - -1 / 4‖ := by
  have := norm_sub_le_norm_sub_add_norm_sub (1 / 4 : ℂ) z (-1 / 4)
  rw [norm_centre_diff, norm_sub_rev (1 / 4 : ℂ) z] at this
  linarith

/-- A point near a centre is inside the disc. -/
theorem norm_le_of_near {c z : ℂ} (hc : c = -1 / 4 ∨ c = 1 / 4) {r : ℝ} (h : ‖z - c‖ ≤ r) :
    ‖z‖ ≤ 1 / 4 + r := by
  have := norm_sub_norm_le z c
  rw [norm_centre hc] at this
  linarith

/-- The standard pair of pants. -/
theorem mem_pants_iff {z : ℂ} :
    z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} ↔
      ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z - -1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖ := by
  rw [mem_ofPred_eq, show z - -1 / 4 = z + 1 / 4 by ring]

/-- A weight of a disc lies in `[0, 1]`. -/
theorem legWeight_mem (c z : ℂ) : legWeight c z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The weight of a leg is `1` within distance `1/8` of its centre. -/
theorem legWeight_of_le {c z : ℂ} (h : ‖z - c‖ ≤ 1 / 8) : legWeight c z = 1 := by
  rw [legWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The weight of a leg is `0` from distance `1/6` of its centre on. -/
theorem legWeight_of_ge {c z : ℂ} (h : 1 / 6 ≤ ‖z - c‖) : legWeight c z = 0 :=
  max_eq_left (le_trans (min_le_right _ _) (by linarith))

/-- The weight of the waist is `1` from radius `1/2` on. -/
theorem waistWeight_of_ge {z : ℂ} (h : 1 / 2 ≤ ‖z‖) : waistWeight z = 1 := by
  rw [waistWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The weight of the waist is `0` up to radius `5/12`. -/
theorem waistWeight_of_le {z : ℂ} (h : ‖z‖ ≤ 5 / 12) : waistWeight z = 0 :=
  max_eq_left (le_trans (min_le_right _ _) (by linarith))

/-- The weight of the waist lies in the unit interval. -/
theorem waistWeight_mem (z : ℂ) : waistWeight z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The numerator of the shear vanishes at most at the right centre. -/
theorem shearNum_ne_zero {z : ℂ} (h : z ≠ 1 / 4) :
    ((1 - legWeight (-1 / 4) z) * (z - 1 / 4) - legWeight (-1 / 4) z : ℂ) ≠ 0 := by
  intro e
  by_cases hn : 1 / 6 ≤ ‖z - -1 / 4‖
  · rw [legWeight_of_ge hn] at e
    exact h (sub_eq_zero.1 (by simpa using e))
  · obtain ⟨hw, hw'⟩ := legWeight_mem (-1 / 4) z
    have hre := (Complex.re_le_norm (z - -1 / 4)).trans (not_le.1 hn).le
    have e' := congrArg Complex.re e
    simp at hre e'
    norm_num at hre e'
    nlinarith

/-- The denominator of the shear vanishes at most at the left centre. -/
theorem shearDen_ne_zero {z : ℂ} (h : z ≠ -1 / 4) :
    ((1 - legWeight (1 / 4) z) * (z - -1 / 4) + legWeight (1 / 4) z : ℂ) ≠ 0 := by
  intro e
  by_cases hn : 1 / 6 ≤ ‖z - 1 / 4‖
  · rw [legWeight_of_ge hn] at e
    simp [sub_eq_zero, h] at e
  · obtain ⟨hw, hw'⟩ := legWeight_mem (1 / 4) z
    have hre := (abs_le.1 ((Complex.abs_re_le_norm (z - 1 / 4)).trans (not_le.1 hn).le)).1
    have e' := congrArg Complex.re e
    simp at hre e'
    norm_num at hre e'
    nlinarith

/-- The map whose direction is the shear vanishes nowhere off the centres. -/
theorem shearValue_ne_zero {z : ℂ} (h₁ : z ≠ -1 / 4) (h₂ : z ≠ 1 / 4) : shearValue z ≠ 0 := by
  rcases eq_or_ne (waistWeight z) 0 with hl | hl
  · rw [shearValue, hl]
    simp only [Complex.ofReal_zero, sub_zero, one_mul, add_zero]
    exact div_ne_zero (shearNum_ne_zero h₂) (shearDen_ne_zero h₁)
  · intro e
    have hz : 5 / 12 < ‖z‖ := not_le.1 fun h => hl (waistWeight_of_le h)
    have hf : ∀ c : ℂ, (c = -1 / 4 ∨ c = 1 / 4) → 1 / 6 ≤ ‖z - c‖ := fun c hc =>
      not_lt.1 fun hlt => by linarith [norm_le_of_near hc hlt.le]
    rw [shearValue, legWeight_of_ge (hf _ (Or.inl rfl)), legWeight_of_ge (hf _ (Or.inr rfl))] at e
    simp only [Complex.ofReal_zero, sub_zero, one_mul, add_zero] at e
    rw [div_eq_mul_inv] at e
    have hne : z - -1 / 4 ≠ 0 := sub_ne_zero.2 h₁
    have e' : z = ((1 / 4 - waistWeight z / 2 : ℝ) : ℂ) := by
      have := congrArg (· * (z - -1 / 4)) e
      simp only [add_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one, zero_mul] at this
      push_cast
      linear_combination this
    obtain ⟨hw, hw'⟩ := waistWeight_mem z
    rw [e', Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [show |1 / 4 - waistWeight z / 2| ≤ 1 / 4 from abs_le.2 ⟨by linarith, by linarith⟩]

/-- The value of the shear is continuous away from the two centres. -/
theorem continuousOn_shearValue : ContinuousOn shearValue {z | z ≠ -1 / 4 ∧ z ≠ 1 / 4} := by
  have hw : Continuous waistWeight := by unfold waistWeight; fun_prop
  have hl : ∀ c, Continuous (legWeight c) := fun c => by unfold legWeight; fun_prop
  unfold shearValue
  refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop)
    (by fun_prop) fun z hz => shearDen_ne_zero hz.1)) (by fun_prop)

/-- Near the first centre the shear is minus the conjugate direction. -/
theorem unitDir_shearValue_left {z : ℂ} {w : Circle} {r : ℝ} (h0 : 0 < r) (h : r ≤ 1 / 8)
    (hz : z = -1 / 4 + (r : ℂ) * w) : (unitDir (shearValue z) : ℂ) = -conj (w : ℂ) := by
  have e : ‖z - -1 / 4‖ = r := by
    rw [hz, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  have hv : shearValue z = ((r⁻¹ : ℝ) : ℂ) * -conj (w : ℂ) := by
    rw [shearValue, legWeight_of_le (e.le.trans h),
      legWeight_of_ge (le_trans (by linarith) (far_of_near (e.le.trans h))),
      waistWeight_of_le ((norm_le_of_near (Or.inl rfl) (e.le.trans h)).trans (by linarith)), hz,
      add_sub_cancel_left, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    push_cast
    have := Circle.coe_ne_zero w
    have : (r : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
    ring
  have hn : ‖shearValue z‖ = r⁻¹ := by
    rw [hv, norm_mul, norm_neg, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
  have hne : shearValue z ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    exact (inv_pos.2 h0).ne hn
  rw [coe_unitDir hne, hn, hv, mul_div_cancel_left₀ _ (by simpa using h0.ne')]

/-- Near the second centre the shear is the direction. -/
theorem unitDir_shearValue_right {z : ℂ} {w : Circle} {r : ℝ} (h0 : 0 < r) (h : r ≤ 1 / 8)
    (hz : z = 1 / 4 + (r : ℂ) * w) : unitDir (shearValue z) = w := by
  have e : ‖z - 1 / 4‖ = r := by
    rw [hz, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  have hv : shearValue z = (r : ℂ) * w := by
    rw [shearValue, legWeight_of_le (e.le.trans h),
      legWeight_of_ge (le_trans (by linarith) (far_of_near' (e.le.trans h))),
      waistWeight_of_le ((norm_le_of_near (Or.inr rfl) (e.le.trans h)).trans (by linarith)), hz,
      add_sub_cancel_left]
    push_cast
    ring
  have hn : ‖shearValue z‖ = r := by
    rw [hv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hne : shearValue z ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    exact h0.ne hn
  exact Subtype.ext
    (by rw [coe_unitDir hne, hn, hv, mul_div_cancel_left₀ _ (by simpa using h0.ne')])

/-- From the radius `1 / 2` the shear is trivial. -/
theorem unitDir_shearValue_outer {z : ℂ} (h : 1 / 2 ≤ ‖z‖) : unitDir (shearValue z) = 1 := by
  rw [shearValue, waistWeight_of_ge h]
  simp [unitDir]

/-- The squeeze is trivial from radius `1/8` on. -/
theorem squeezeFactor_of_ge {r : ℝ} (h : 1 / 8 ≤ r) : squeezeFactor r = 0 :=
  min_eq_left (by
    have h' : (4 * r)⁻¹ ≤ (4 * (1 / 8 : ℝ))⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    norm_num at h' ⊢
    linarith)

/-- Up to radius `1/8` the squeeze sends `r` to `3 * (r - 1/12)`. -/
theorem squeezeFactor_of_le {r : ℝ} (h0 : 0 < r) (h : r ≤ 1 / 8) :
    (1 + squeezeFactor r) * r = 3 * (r - 1 / 12) := by
  have h' : (4 * (1 / 8 : ℝ))⁻¹ ≤ (4 * r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  rw [squeezeFactor, min_eq_right (by norm_num at h' ⊢; linarith)]
  field_simp
  ring

/-- The squeeze near the left centre, in polar coordinates. -/
theorem squeezeHoles_left {z : ℂ} {w : Circle} {r : ℝ} (h0 : 0 < r) (h : r ≤ 1 / 8)
    (hz : z = -1 / 4 + (r : ℂ) * w) :
    squeezeHoles z = -1 / 4 + ((3 * (r - 1 / 12) : ℝ) : ℂ) * w := by
  have e : ‖z - -1 / 4‖ = r := by
    rw [hz, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  rw [squeezeHoles, e, squeezeFactor_of_ge (le_trans (by linarith) (far_of_near (e.le.trans h))),
    hz, ← squeezeFactor_of_le h0 h]
  push_cast
  ring

/-- The squeeze near the right centre, in polar coordinates. -/
theorem squeezeHoles_right {z : ℂ} {w : Circle} {r : ℝ} (h0 : 0 < r) (h : r ≤ 1 / 8)
    (hz : z = 1 / 4 + (r : ℂ) * w) :
    squeezeHoles z = 1 / 4 + ((3 * (r - 1 / 12) : ℝ) : ℂ) * w := by
  have e : ‖z - 1 / 4‖ = r := by
    rw [hz, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  rw [squeezeHoles, e, squeezeFactor_of_ge (le_trans (by linarith) (far_of_near' (e.le.trans h))),
    hz, ← squeezeFactor_of_le h0 h]
  push_cast
  ring

/-- The squeeze fixes the points away from the two legs. -/
theorem squeezeHoles_of_far {z : ℂ} (h₁ : 1 / 8 ≤ ‖z - -1 / 4‖) (h₂ : 1 / 8 ≤ ‖z - 1 / 4‖) :
    squeezeHoles z = z := by
  rw [squeezeHoles, squeezeFactor_of_ge h₁, squeezeFactor_of_ge h₂]
  simp

/-- The squeeze keeps a point in or out of the small disc about each centre, and carries the
punctured small discs onto the discs. -/
theorem squeezeHoles_cases {z : ℂ}
    (hz : 1 / 12 ≤ ‖z - -1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖) :
    (‖z - -1 / 4‖ < 1 / 8 ∧ ‖squeezeHoles z - -1 / 4‖ = 3 * (‖z - -1 / 4‖ - 1 / 12)) ∨
      (‖z - 1 / 4‖ < 1 / 8 ∧ ‖squeezeHoles z - 1 / 4‖ = 3 * (‖z - 1 / 4‖ - 1 / 12)) ∨
      (1 / 8 ≤ ‖z - -1 / 4‖ ∧ 1 / 8 ≤ ‖z - 1 / 4‖ ∧ squeezeHoles z = z) := by
  rcases lt_or_ge ‖z - -1 / 4‖ (1 / 8) with h | h₁
  · obtain ⟨w, hw⟩ := BordismB.exists_eq_centre_add (-1 / 4) z
    refine Or.inl ⟨h, ?_⟩
    rw [squeezeHoles_left (by linarith [hz.1]) h.le hw, add_sub_cancel_left, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hz.1])]
  rcases lt_or_ge ‖z - 1 / 4‖ (1 / 8) with h | h₂
  · obtain ⟨w, hw⟩ := BordismB.exists_eq_centre_add (1 / 4) z
    refine Or.inr (Or.inl ⟨h, ?_⟩)
    rw [squeezeHoles_right (by linarith [hz.2]) h.le hw, add_sub_cancel_left, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hz.2])]
  exact Or.inr (Or.inr ⟨h₁, h₂, squeezeHoles_of_far h₁ h₂⟩)

end Plane

section Path

variable (hG : ∀ r, 1 / 8 ≤ r → G r = 1)

include hG in
/-- Near the first centre only the first collar turns. -/
theorem twistPath_left {σ : ℝ} {z : ℂ} (h : ‖z - -1 / 4‖ ≤ 1 / 8) :
    twistPath G σ z = radialTurn (-1 / 4) G (2 * Real.pi * σ, z) := by
  rw [twistPath, radialTurn_of_one (hG _ (le_trans (by norm_num) (far_of_near h)))]

include hG in
/-- Near the second centre only the second collar turns. -/
theorem twistPath_right {σ : ℝ} {z : ℂ} (h : ‖z - 1 / 4‖ ≤ 1 / 8) :
    twistPath G σ z = radialTurn (1 / 4) G (-(2 * Real.pi * σ), z) := by
  rw [twistPath]
  refine radialTurn_of_one (hG _ (le_trans (by norm_num) (far_of_near' (r := 1 / 8) ?_))) _
  rwa [norm_radialTurn_sub]

include hG in
/-- Off the two collars nothing turns. -/
theorem twistPath_far {σ : ℝ} {z : ℂ} (h₁ : 1 / 8 ≤ ‖z - -1 / 4‖) (h₂ : 1 / 8 ≤ ‖z - 1 / 4‖) :
    twistPath G σ z = z := by
  rw [twistPath, radialTurn_of_one (hG _ h₂), radialTurn_of_one (hG _ h₁)]

/-- The three regions of the plane. -/
theorem region_cases (z : ℂ) :
    ‖z - -1 / 4‖ ≤ 1 / 8 ∨ ‖z - 1 / 4‖ ≤ 1 / 8 ∨
      (1 / 8 ≤ ‖z - -1 / 4‖ ∧ 1 / 8 ≤ ‖z - 1 / 4‖) := by
  rcases le_total ‖z - -1 / 4‖ (1 / 8) with h | h₁
  · exact Or.inl h
  rcases le_total ‖z - 1 / 4‖ (1 / 8) with h | h₂
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨h₁, h₂⟩)

include hG in
/-- The turn backwards undoes the turn. -/
theorem twistPath_neg (σ : ℝ) (z : ℂ) : twistPath G (-σ) (twistPath G σ z) = z := by
  rcases region_cases z with h | h | ⟨h₁, h₂⟩
  · rw [twistPath_left hG h, twistPath_left hG (by rwa [norm_radialTurn_sub]), mul_neg,
      radialTurn_neg]
  · rw [twistPath_right hG h, twistPath_right hG (by rwa [norm_radialTurn_sub]), mul_neg,
      radialTurn_neg]
  · rw [twistPath_far hG h₁ h₂, twistPath_far hG h₁ h₂]

include hG in
/-- The twist by `-σ` followed by that by `σ` is the identity. -/
theorem twistPath_twistPath_neg (σ : ℝ) (z : ℂ) : twistPath G σ (twistPath G (-σ) z) = z := by
  simpa using twistPath_neg hG (-σ) z

/-- At time `0` nothing has turned. -/
theorem twistPath_zero (z : ℂ) : twistPath G 0 z = z := by
  simp [twistPath, radialTurn]

include hG in
/-- The turn keeps the two distances to the centres where they are small, and the points of the
disc in the disc. -/
theorem twistPath_mem {σ : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z - -1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖) :
    ‖twistPath G σ z‖ ≤ 1 ∧ 1 / 12 ≤ ‖twistPath G σ z - -1 / 4‖ ∧
      1 / 12 ≤ ‖twistPath G σ z - 1 / 4‖ := by
  rcases region_cases z with h | h | ⟨h₁, h₂⟩
  · rw [twistPath_left hG h]
    have h' := norm_radialTurn_sub (-1 / 4) G (2 * Real.pi * σ) z
    exact ⟨(norm_le_of_near (Or.inl rfl) (h'.le.trans h)).trans (by norm_num), h' ▸ hz.2.1,
      le_trans (by norm_num) (far_of_near (h'.le.trans h))⟩
  · rw [twistPath_right hG h]
    have h' := norm_radialTurn_sub (1 / 4) G (-(2 * Real.pi * σ)) z
    exact ⟨(norm_le_of_near (Or.inr rfl) (h'.le.trans h)).trans (by norm_num),
      le_trans (by norm_num) (far_of_near' (h'.le.trans h)), h' ▸ hz.2.2⟩
  · rwa [twistPath_far hG h₁ h₂]

/-- The path of twists is jointly continuous. -/
theorem continuous_twistPath (hc : Continuous G) :
    Continuous fun p : ℝ × ℂ => twistPath G p.1 p.2 := by
  unfold twistPath radialTurn
  fun_prop

/-- A circle of radius `r` about a centre is turned rigidly. -/
theorem radialTurn_circle {c : ℂ} {r : ℝ} (h0 : 0 ≤ r) (hr : G r = 0) (a : ℝ) (w : Circle) :
    radialTurn c G (a, c + (r : ℂ) * w) = c + (r : ℂ) * (Circle.exp a * w : Circle) := by
  rw [radialTurn, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h0, hr, Circle.coe_mul, Circle.coe_exp]
  push_cast
  ring

end Path

section Shear

variable (hc : Continuous G) (hG₀ : G (1 / 12) = 0) (hG : ∀ r, 1 / 8 ≤ r → G r = 1)

/-- The pair of pants of the plane. -/
abbrev planePants : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z - -1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖}

/-- The plane pants avoid the two leg centres. -/
theorem ne_centre_of_mem {z : ℂ} (hz : z ∈ planePants) : z ≠ -1 / 4 ∧ z ≠ 1 / 4 := by
  obtain ⟨-, h₁, h₂⟩ := hz
  constructor <;> rintro rfl
  · rw [sub_self, norm_zero] at h₁
    linarith
  · rw [sub_self, norm_zero] at h₂
    linarith

include hc hG in
/-- The shear is continuous. -/
theorem continuousOn_shearMap : ContinuousOn (shearMap G) (univ ×ˢ planePants) := by
  have ht := continuous_twistPath (G := G) hc
  have hm : MapsTo (fun p : ℝ × ℂ => twistPath G p.1 p.2) (univ ×ˢ planePants) planePants :=
    fun p hp => twistPath_mem hG hp.2
  have hs : ContinuousOn squeezeHoles planePants := by
    have hk : ∀ c : ℂ, (∀ z ∈ planePants, z ≠ c) →
        ContinuousOn (fun z => (squeezeFactor ‖z - c‖ : ℂ)) planePants := fun c hc' => by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine continuous_min.comp_continuousOn (continuousOn_const.prodMk (continuousOn_const.sub
        (ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_)))
      exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.2 (sub_ne_zero.2 (hc' z hz)))
    exact (continuousOn_id.add ((hk _ fun z hz => (ne_centre_of_mem hz).1).mul (by fun_prop))).add
      ((hk _ fun z hz => (ne_centre_of_mem hz).2).mul (by fun_prop))
  refine (hs.comp ht.continuousOn hm).prodMk ((Continuous.continuousOn (by fun_prop)).mul ?_)
  refine continuousOn_unitDir.comp ((continuousOn_shearValue.mono
    fun z hz => ne_centre_of_mem hz).comp ht.continuousOn hm) fun p hp => ?_
  exact shearValue_ne_zero (ne_centre_of_mem (hm hp)).1 (ne_centre_of_mem (hm hp)).2

/-- The squeeze of the pair of pants lies in the disc. -/
theorem norm_squeezeHoles_le {z : ℂ} (hz : z ∈ planePants) : ‖squeezeHoles z‖ ≤ 1 := by
  rcases squeezeHoles_cases hz.2 with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, -, e⟩
  · have := norm_le_of_near (r := 1 / 8) (Or.inl rfl) (e.le.trans (by linarith))
    linarith
  · have := norm_le_of_near (r := 1 / 8) (Or.inr rfl) (e.le.trans (by linarith))
    linarith
  · rw [e]
    exact hz.1

include hG in
/-- The shear maps into the solid torus. -/
theorem mapsTo_shearMap :
    MapsTo (shearMap G) (univ ×ˢ planePants) (Metric.closedBall 0 1 ×ˢ univ) :=
  fun _ hp => ⟨mem_closedBall_zero_iff.2 (norm_squeezeHoles_le (twistPath_mem hG hp.2)), trivial⟩

/-- A point on the unit circle is not moved. -/
theorem shearMap_of_norm_eq_one (hG : ∀ r, 1 / 8 ≤ r → G r = 1) (σ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    shearMap G (σ, z) = (z, Circle.exp (2 * Real.pi * σ)) := by
  have h₁ := le_norm_sub_centre (Or.inl rfl) (show (1 : ℝ) / 2 ≤ ‖z‖ by linarith)
  have h₂ := le_norm_sub_centre (Or.inr rfl) (show (1 : ℝ) / 2 ≤ ‖z‖ by linarith)
  rw [shearMap, twistPath_far hG h₁ h₂, squeezeHoles_of_far h₁ h₂,
    unitDir_shearValue_outer (by linarith), mul_one]

include hG₀ hG in
/-- On the circle of the first leg the shear does not depend on the time. -/
theorem shearMap_left (σ : ℝ) (w : Circle) :
    shearMap G (σ, -1 / 4 + ((1 / 12 : ℝ) : ℂ) * w) = (-1 / 4, unitDir (-conj (w : ℂ))) := by
  have hz : ‖-1 / 4 + ((1 / 12 : ℝ) : ℂ) * (w : ℂ) - -1 / 4‖ ≤ 1 / 8 := by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  rw [shearMap, twistPath_left hG hz, radialTurn_circle (by norm_num) hG₀]
  have hv := unitDir_shearValue_left (r := 1 / 12) (w := Circle.exp (2 * Real.pi * σ) * w)
    (by norm_num) (by norm_num) rfl
  refine Prod.ext ((squeezeHoles_left (by norm_num) (by norm_num) rfl).trans (by simp))
    (Circle.ext ?_)
  change ((Circle.exp (2 * Real.pi * σ) * unitDir (shearValue _) : Circle) : ℂ) = _
  have he : (Circle.exp (2 * Real.pi * σ) : ℂ) * conj (Circle.exp (2 * Real.pi * σ) : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  rw [Circle.coe_mul, hv, coe_unitDir_neg_conj, Circle.coe_mul, (starRingEnd ℂ).map_mul, mul_neg,
    ← mul_assoc, he,
    one_mul]

include hG₀ hG in
/-- On the circle of the second leg the shear does not depend on the time. -/
theorem shearMap_right (σ : ℝ) (w : Circle) :
    shearMap G (σ, 1 / 4 + ((1 / 12 : ℝ) : ℂ) * w) = (1 / 4, w) := by
  have hz : ‖1 / 4 + ((1 / 12 : ℝ) : ℂ) * (w : ℂ) - 1 / 4‖ ≤ 1 / 8 := by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  rw [shearMap, twistPath_right hG hz, radialTurn_circle (by norm_num) hG₀]
  refine Prod.ext ((squeezeHoles_right (by norm_num) (by norm_num) rfl).trans (by simp)) ?_
  rw [unitDir_shearValue_right (r := 1 / 12) (w := Circle.exp (-(2 * Real.pi * σ)) * w)
    (by norm_num) (by norm_num) rfl, ← mul_assoc, ← Circle.exp_add, add_neg_cancel,
    Circle.exp_zero, one_mul]

/-- The squeeze carries exactly the two circles to the centres. -/
theorem squeezeHoles_eq_centre {z : ℂ} (hz : z ∈ planePants) :
    (squeezeHoles z = -1 / 4 ↔ ‖z - -1 / 4‖ = 1 / 12) ∧
      (squeezeHoles z = 1 / 4 ↔ ‖z - 1 / 4‖ = 1 / 12) := by
  rcases squeezeHoles_cases hz.2 with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h₁, h₂, e⟩
  · have hf := far_of_near (r := 1 / 8) h.le
    have hf' := far_of_near (r := 1 / 8) (e.le.trans (by linarith [hz.2.1]))
    refine ⟨⟨fun he => ?_, fun he => ?_⟩, ⟨fun he => ?_, fun he => ?_⟩⟩
    · rw [he, sub_self, norm_zero] at e
      linarith
    · rw [he, sub_self, mul_zero, norm_eq_zero, sub_eq_zero] at e
      exact e
    · rw [he, sub_self, norm_zero] at hf'
      linarith
    · linarith
  · have hf := far_of_near' (r := 1 / 8) h.le
    have hf' := far_of_near' (r := 1 / 8) (e.le.trans (by linarith [hz.2.2]))
    refine ⟨⟨fun he => ?_, fun he => ?_⟩, ⟨fun he => ?_, fun he => ?_⟩⟩
    · rw [he, sub_self, norm_zero] at hf'
      linarith
    · linarith
    · rw [he, sub_self, norm_zero] at e
      linarith
    · rw [he, sub_self, mul_zero, norm_eq_zero, sub_eq_zero] at e
      exact e
  · rw [e]
    refine ⟨⟨fun he => ?_, fun he => ?_⟩, ⟨fun he => ?_, fun he => ?_⟩⟩
    · exact absurd he (ne_centre_of_mem hz).1
    · linarith
    · exact absurd he (ne_centre_of_mem hz).2
    · linarith

/-- Off the two circles the squeeze is injective. -/
theorem squeezeHoles_injOn {z z' : ℂ} (hz : z ∈ planePants) (hz' : z' ∈ planePants)
    (e : squeezeHoles z = squeezeHoles z') (h₁ : ‖z - -1 / 4‖ ≠ 1 / 12)
    (h₂ : ‖z - 1 / 4‖ ≠ 1 / 12) : z = z' := by
  have undo : ∀ {z : ℂ} {c : ℂ}, z ∈ planePants → ‖z - c‖ < 1 / 8 → 1 / 12 < ‖z - c‖ →
      (c = -1 / 4 ∨ c = 1 / 4) →
      z - c = ((‖z - c‖ / (3 * (‖z - c‖ - 1 / 12)) : ℝ) : ℂ) * (squeezeHoles z - c) := by
    intro z c hz h h' hc
    obtain ⟨w, hw⟩ := BordismB.exists_eq_centre_add c z
    rcases hc with rfl | rfl
    · rw [squeezeHoles_left (by linarith) h.le hw, add_sub_cancel_left, ← mul_assoc,
        ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith)]
      exact sub_eq_iff_eq_add'.2 hw
    · rw [squeezeHoles_right (by linarith) h.le hw, add_sub_cancel_left, ← mul_assoc,
        ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith)]
      exact sub_eq_iff_eq_add'.2 hw
  rcases squeezeHoles_cases hz.2 with ⟨h, a⟩ | ⟨h, a⟩ | ⟨ha, hb, a⟩
  · have hf := far_of_near (r := 1 / 8) (a.le.trans (by linarith [hz.2.1]))
    rcases squeezeHoles_cases hz'.2 with ⟨h', a'⟩ | ⟨h', a'⟩ | ⟨ha', -, a'⟩
    · have hr : ‖z - -1 / 4‖ = ‖z' - -1 / 4‖ := by rw [e, a'] at a; linarith
      have hp := lt_of_le_of_ne hz.2.1 (Ne.symm h₁)
      have u := undo hz h hp (Or.inl rfl)
      rw [hr, e, ← undo hz' h' (hr ▸ hp) (Or.inl rfl)] at u
      exact sub_left_inj.1 u
    · rw [e, a'] at hf
      linarith
    · rw [e, a'] at a
      linarith
  · have hf := far_of_near' (r := 1 / 8) (a.le.trans (by linarith [hz.2.2]))
    rcases squeezeHoles_cases hz'.2 with ⟨h', a'⟩ | ⟨h', a'⟩ | ⟨-, hb', a'⟩
    · rw [e, a'] at hf
      linarith
    · have hr : ‖z - 1 / 4‖ = ‖z' - 1 / 4‖ := by rw [e, a'] at a; linarith
      have hp := lt_of_le_of_ne hz.2.2 (Ne.symm h₂)
      have u := undo hz h hp (Or.inr rfl)
      rw [hr, e, ← undo hz' h' (hr ▸ hp) (Or.inr rfl)] at u
      exact sub_left_inj.1 u
    · rw [e, a'] at a
      linarith
  · rw [a] at e
    rcases squeezeHoles_cases hz'.2 with ⟨h', a'⟩ | ⟨h', a'⟩ | ⟨-, -, a'⟩
    · rw [← e] at a'
      linarith
    · rw [← e] at a'
      linarith
    · exact e.trans a'

include hG₀ hG in
/-- **The fibres of the shear** on `[0, 1] × planePants`: a point of a leg at all times, and the
two ends
joined by the twist of the legs. -/
theorem shearMap_eq_iff {σ σ' : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1) {z z' : ℂ}
    (hz : z ∈ planePants) (hz' : z' ∈ planePants) :
    shearMap G (σ, z) = shearMap G (σ', z') ↔
      (σ = σ' ∧ z = z') ∨ (z = z' ∧ (‖z - -1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12)) ∨
        (σ = 0 ∧ σ' = 1 ∧ z' = twistPath G (-1) z) ∨
        (σ = 1 ∧ σ' = 0 ∧ z = twistPath G (-1) z') := by
  have hon : ∀ {c y : ℂ}, ‖y - c‖ = 1 / 12 → ∃ w : Circle, y = c + ((1 / 12 : ℝ) : ℂ) * w :=
    fun {c y} h => by
      obtain ⟨w, hw⟩ := BordismB.exists_eq_centre_add c y
      exact ⟨w, by rwa [h] at hw⟩
  have hkeep : ∀ (t : ℝ) {y : ℂ}, y ∈ planePants →
      (‖twistPath G t y - -1 / 4‖ = 1 / 12 ↔ ‖y - -1 / 4‖ = 1 / 12) ∧
        (‖twistPath G t y - 1 / 4‖ = 1 / 12 ↔ ‖y - 1 / 4‖ = 1 / 12) := by
    intro t y hy
    rcases region_cases y with h | h | ⟨a, b⟩
    · rw [twistPath_left hG h, norm_radialTurn_sub]
      refine ⟨Iff.rfl, ⟨fun e => ?_, fun e => ?_⟩⟩
      · have := far_of_near (r := 1 / 8)
          ((norm_radialTurn_sub (-1 / 4) G (2 * Real.pi * t) y).le.trans h)
        linarith
      · have := far_of_near h
        linarith
    · rw [twistPath_right hG h, norm_radialTurn_sub]
      refine ⟨⟨fun e => ?_, fun e => ?_⟩, Iff.rfl⟩
      · have := far_of_near' (r := 1 / 8)
          ((norm_radialTurn_sub (1 / 4) G (-(2 * Real.pi * t)) y).le.trans h)
        linarith
      · have := far_of_near' h
        linarith
    · rw [twistPath_far hG a b]
      exact ⟨Iff.rfl, Iff.rfl⟩
  constructor
  · intro e
    have e₁ : squeezeHoles (twistPath G σ z) = squeezeHoles (twistPath G σ' z') :=
      congrArg Prod.fst e
    have hm := twistPath_mem hG (σ := σ) hz
    have hm' := twistPath_mem hG (σ := σ') hz'
    by_cases h₁ : ‖z - -1 / 4‖ = 1 / 12
    · have c := (squeezeHoles_eq_centre hm).1.2 ((hkeep σ hz).1.2 h₁)
      have h₁' := (hkeep σ' hz').1.1 ((squeezeHoles_eq_centre hm').1.1 (e₁.symm.trans c))
      obtain ⟨w, rfl⟩ := hon h₁
      obtain ⟨w', rfl⟩ := hon h₁'
      rw [shearMap_left hG₀ hG, shearMap_left hG₀ hG, Prod.mk.injEq] at e
      have e₂ := congrArg (fun c : Circle => (c : ℂ)) e.2
      simp only [coe_unitDir_neg_conj, neg_inj, (starRingEnd ℂ).injective.eq_iff] at e₂
      exact Or.inr (Or.inl ⟨by rw [e₂], Or.inl h₁⟩)
    by_cases h₂ : ‖z - 1 / 4‖ = 1 / 12
    · have c := (squeezeHoles_eq_centre hm).2.2 ((hkeep σ hz).2.2 h₂)
      have h₂' := (hkeep σ' hz').2.1 ((squeezeHoles_eq_centre hm').2.1 (e₁.symm.trans c))
      obtain ⟨w, rfl⟩ := hon h₂
      obtain ⟨w', rfl⟩ := hon h₂'
      rw [shearMap_right hG₀ hG, shearMap_right hG₀ hG, Prod.mk.injEq] at e
      exact Or.inr (Or.inl ⟨by rw [e.2], Or.inr h₂⟩)
    have hw : twistPath G σ z = twistPath G σ' z' :=
      squeezeHoles_injOn hm hm' e₁ (mt (hkeep σ hz).1.1 h₁) (mt (hkeep σ hz).2.1 h₂)
    have e₂ : Circle.exp (2 * Real.pi * σ) = Circle.exp (2 * Real.pi * σ') := by
      have := congrArg Prod.snd e
      simp only [shearMap, hw] at this
      exact mul_right_cancel this
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e₂
    have hk' : σ = σ' + k := by
      have : 2 * Real.pi * σ = 2 * Real.pi * (σ' + k) := by rw [hk]; ring
      exact mul_left_cancel₀ (by positivity) this
    have hk0 : k = 0 ∨ k = 1 ∨ k = -1 := by
      have a : (-2 : ℝ) < k := by linarith [hσ.1, hσ'.2]
      have b : (k : ℝ) < 2 := by linarith [hσ.2, hσ'.1]
      have a' : (-2 : ℤ) < k := by exact_mod_cast a
      have b' : k < 2 := by exact_mod_cast b
      omega
    rcases hk0 with rfl | rfl | rfl
    · left
      simp only [Int.cast_zero, add_zero] at hk'
      subst hk'
      refine ⟨rfl, ?_⟩
      have := congrArg (twistPath G (-σ)) hw
      rwa [twistPath_neg hG, twistPath_neg hG] at this
    · simp only [Int.cast_one] at hk'
      have a : σ = 1 := by linarith [hσ.2, hσ'.1]
      have b : σ' = 0 := by linarith
      subst a b
      rw [twistPath_zero] at hw
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by rw [← hw, twistPath_neg hG]⟩))
    · simp only [Int.cast_neg, Int.cast_one] at hk'
      have b : σ' = 1 := by linarith [hσ'.2, hσ.1]
      have a : σ = 0 := by linarith
      subst a b
      rw [twistPath_zero] at hw
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [hw, twistPath_neg hG]⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, h | h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · obtain ⟨w, rfl⟩ := hon h
      rw [shearMap_left hG₀ hG, shearMap_left hG₀ hG]
    · obtain ⟨w, rfl⟩ := hon h
      rw [shearMap_right hG₀ hG, shearMap_right hG₀ hG]
    · simp only [shearMap, twistPath_twistPath_neg hG, twistPath_zero, mul_zero, Circle.exp_zero,
        mul_one, Circle.exp_two_pi]
    · simp only [shearMap, twistPath_twistPath_neg hG, twistPath_zero, mul_zero, Circle.exp_zero,
        mul_one, Circle.exp_two_pi]

/-- A turn of the circle at some time of the unit interval. -/
theorem exists_exp_mem (w : Circle) :
    ∃ σ ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * σ) = w := by
  refine ⟨Int.fract ((w : ℂ).arg / (2 * Real.pi)),
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity), Circle.exp_sub,
    show 2 * Real.pi * (⌊(w : ℂ).arg / (2 * Real.pi)⌋ : ℝ) =
      ⌊(w : ℂ).arg / (2 * Real.pi)⌋ * (2 * Real.pi) by ring, Circle.exp_int_mul_two_pi, div_one,
    Circle.exp_arg]

include hG₀ hG in
/-- **The shear is onto the solid torus**, from the times of the unit interval. -/
theorem surjOn_shearMap :
    SurjOn (shearMap G) (Icc (0 : ℝ) 1 ×ˢ planePants) (Metric.closedBall 0 1 ×ˢ univ) := by
  rintro ⟨q, s⟩ ⟨hq, -⟩
  have hq' : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.1 hq
  -- a point of the pair of pants squeezed to `q`
  by_cases hc₁ : q = -1 / 4
  · subst hc₁
    refine ⟨(0, -1 / 4 + ((1 / 12 : ℝ) : ℂ) * (unitDir (-conj (s : ℂ)) : Circle)),
      ⟨by simp, ?_⟩, ?_⟩
    · have e : ‖-1 / 4 + ((1 / 12 : ℝ) : ℂ) * (unitDir (-conj (s : ℂ)) : Circle) - -1 / 4‖ =
          1 / 12 := by
        rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
        norm_num
      exact ⟨(norm_le_of_near (Or.inl rfl) e.le).trans (by norm_num), e.ge,
        le_trans (by norm_num) (far_of_near e.le)⟩
    · rw [shearMap_left hG₀ hG]
      refine Prod.ext rfl (Circle.ext ?_)
      change ((unitDir _ : Circle) : ℂ) = (s : ℂ)
      rw [coe_unitDir_neg_conj, coe_unitDir_neg_conj, map_neg, Complex.conj_conj, neg_neg]
  by_cases hc₂ : q = 1 / 4
  · subst hc₂
    refine ⟨(0, 1 / 4 + ((1 / 12 : ℝ) : ℂ) * (s : ℂ)), ⟨by simp, ?_⟩, shearMap_right hG₀ hG 0 s⟩
    have e : ‖1 / 4 + ((1 / 12 : ℝ) : ℂ) * (s : ℂ) - 1 / 4‖ = 1 / 12 := by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      norm_num
    exact ⟨(norm_le_of_near (Or.inr rfl) e.le).trans (by norm_num),
      le_trans (by norm_num) (far_of_near' e.le), e.ge⟩
  obtain ⟨y, hy, hyq⟩ : ∃ y ∈ planePants, squeezeHoles y = q := by
    by_cases h₁ : ‖q - -1 / 4‖ < 1 / 8
    · obtain ⟨w, hw⟩ := BordismB.exists_eq_centre_add (-1 / 4) q
      have hp : 0 < ‖q - -1 / 4‖ := norm_pos_iff.2 (sub_ne_zero.2 hc₁)
      refine ⟨-1 / 4 + ((1 / 12 + ‖q - -1 / 4‖ / 3 : ℝ) : ℂ) * w, ?_, ?_⟩
      · have e : ‖-1 / 4 + ((1 / 12 + ‖q - -1 / 4‖ / 3 : ℝ) : ℂ) * (w : ℂ) - -1 / 4‖ =
            1 / 12 + ‖q - -1 / 4‖ / 3 := by
          rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have h8 : ‖-1 / 4 + ((1 / 12 + ‖q - -1 / 4‖ / 3 : ℝ) : ℂ) * (w : ℂ) - -1 / 4‖ ≤ 1 / 8 := by
          rw [e]
          linarith
        exact ⟨(norm_le_of_near (Or.inl rfl) h8).trans (by norm_num), by rw [e]; linarith,
          le_trans (by norm_num) (far_of_near h8)⟩
      · rw [squeezeHoles_left (r := 1 / 12 + ‖q - -1 / 4‖ / 3) (by linarith) (by linarith) rfl,
          show 3 * (1 / 12 + ‖q - -1 / 4‖ / 3 - 1 / 12) = ‖q - -1 / 4‖ by ring]
        exact hw.symm
    by_cases h₂ : ‖q - 1 / 4‖ < 1 / 8
    · obtain ⟨w, hw⟩ := BordismB.exists_eq_centre_add (1 / 4) q
      have hp : 0 < ‖q - 1 / 4‖ := norm_pos_iff.2 (sub_ne_zero.2 hc₂)
      refine ⟨1 / 4 + ((1 / 12 + ‖q - 1 / 4‖ / 3 : ℝ) : ℂ) * w, ?_, ?_⟩
      · have e : ‖1 / 4 + ((1 / 12 + ‖q - 1 / 4‖ / 3 : ℝ) : ℂ) * (w : ℂ) - 1 / 4‖ =
            1 / 12 + ‖q - 1 / 4‖ / 3 := by
          rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have h8 : ‖1 / 4 + ((1 / 12 + ‖q - 1 / 4‖ / 3 : ℝ) : ℂ) * (w : ℂ) - 1 / 4‖ ≤ 1 / 8 := by
          rw [e]
          linarith
        exact ⟨(norm_le_of_near (Or.inr rfl) h8).trans (by norm_num),
          le_trans (by norm_num) (far_of_near' h8), by rw [e]; linarith⟩
      · rw [squeezeHoles_right (r := 1 / 12 + ‖q - 1 / 4‖ / 3) (by linarith) (by linarith) rfl,
          show 3 * (1 / 12 + ‖q - 1 / 4‖ / 3 - 1 / 12) = ‖q - 1 / 4‖ by ring]
        exact hw.symm
    rw [not_lt] at h₁ h₂
    exact ⟨q, ⟨hq', le_trans (by norm_num) h₁, le_trans (by norm_num) h₂⟩,
      squeezeHoles_of_far h₁ h₂⟩
  obtain ⟨σ, hσ, hσs⟩ := exists_exp_mem (s * (unitDir (shearValue y))⁻¹)
  refine ⟨(σ, twistPath G (-σ) y), ⟨hσ, twistPath_mem hG hy⟩, ?_⟩
  simp only [shearMap, twistPath_twistPath_neg hG, hyq, hσs, inv_mul_cancel_right]

end Shear

end BordismPresentation.Model
