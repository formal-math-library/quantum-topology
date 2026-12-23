import Canon.Lemmas.Topology.DiscTwist
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rays from two neighbouring punctures and the half turn about their midpoint

In the coordinate `z` in which two neighbouring punctures are the points `±1`, the half twist that
exchanges them is `Braid.Ray.halfTurn`: it rotates the circle of radius `r` by the angle
`π (1 - ramp r)`, where `ramp` rises from `0` at `r ≤ 1` to `1` at `r ≥ 2`.  A ray from `-1` or
from `1` that goes down to infinity is drawn as a graph in polar coordinates, of
`Braid.Ray.leftGraph c` or `Braid.Ray.rightGraph c`, the two functions that are affine in `ramp r`
and end at the angle `c`.  The half turn carries the ray of `leftGraph c` exactly onto the ray of
`rightGraph c`.

The side of a point with respect to such a ray is the imaginary part `Braid.Ray.side g z` of
`z exp (-i g)`, which is continuous in the whole plane and for points of the lower half plane has
the sign of `arg z - g`.

## Main results

* `Braid.Ray.side_rightGraph_halfTurn`, `Braid.Ray.halfTurn_mem_rightWindow_iff`: the half turn
  carries the left rays and their windows to the right ones.
* `Braid.Ray.side_mirror`: the reflection in the imaginary axis exchanges left and right.
* `Braid.Ray.straight_mul_side_pos`, `Braid.Ray.eq_or_eq_of_mem_straightSet`: the straight ray
  below `-1` and the ray of `leftGraph c` differ only over a closed set that meets the real axis in
  the punctures.
* `Braid.Ray.edgeFun_neg_and_cutFun_neg`, `Braid.Ray.eq_or_eq_of_mem_cutSet`: the same for the
  segment between the punctures and the pair of a left and a right ray.
-/

namespace Braid

namespace Ray

open Complex

/-- The function that is `0` up to the radius `1`, `1` from the radius `2` on and affine in
between. -/
noncomputable def ramp (r : ℝ) : ℝ :=
  max 0 (min 1 (r - 1))

/-- The ramp is continuous. -/
theorem continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

/-- The ramp is not negative. -/
theorem ramp_nonneg (r : ℝ) : 0 ≤ ramp r :=
  le_max_left _ _

/-- The ramp is at most one. -/
theorem ramp_le_one (r : ℝ) : ramp r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The ramp vanishes up to the radius one. -/
theorem ramp_of_le_one {r : ℝ} (h : r ≤ 1) : ramp r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The ramp is one from the radius two on. -/
theorem ramp_of_two_le {r : ℝ} (h : 2 ≤ r) : ramp r = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The ramp is positive beyond the radius one. -/
theorem ramp_pos {r : ℝ} (h : 1 < r) : 0 < ramp r :=
  lt_max_of_lt_right (lt_min one_pos (by linarith))

/-- The angle of the ray from `-1` that ends at the angle `c`. -/
noncomputable def leftGraph (c r : ℝ) : ℝ :=
  -Real.pi + (c + Real.pi) * ramp r

/-- The angle of the ray from `1` that ends at the angle `c`. -/
noncomputable def rightGraph (c r : ℝ) : ℝ :=
  c * ramp r

/-- The left graphs are continuous. -/
theorem continuous_leftGraph (c : ℝ) : Continuous (leftGraph c) :=
  continuous_const.add (continuous_const.mul continuous_ramp)

/-- The right graphs are continuous. -/
theorem continuous_rightGraph (c : ℝ) : Continuous (rightGraph c) :=
  continuous_const.mul continuous_ramp

/-- Up to the radius one a left graph is `-π`. -/
theorem leftGraph_of_le_one (c : ℝ) {r : ℝ} (h : r ≤ 1) : leftGraph c r = -Real.pi := by
  simp [leftGraph, ramp_of_le_one h]

/-- Up to the radius one a right graph is `0`. -/
theorem rightGraph_of_le_one (c : ℝ) {r : ℝ} (h : r ≤ 1) : rightGraph c r = 0 := by
  simp [rightGraph, ramp_of_le_one h]

/-- From the radius two on a left graph is its final angle. -/
theorem leftGraph_of_two_le (c : ℝ) {r : ℝ} (h : 2 ≤ r) : leftGraph c r = c := by
  simp [leftGraph, ramp_of_two_le h]

/-- From the radius two on a right graph is its final angle. -/
theorem rightGraph_of_two_le (c : ℝ) {r : ℝ} (h : 2 ≤ r) : rightGraph c r = c := by
  simp [rightGraph, ramp_of_two_le h]

/-- A left graph runs between `-π` and its final angle. -/
theorem leftGraph_mem {c : ℝ} (hc : -Real.pi ≤ c) (r : ℝ) :
    -Real.pi ≤ leftGraph c r ∧ leftGraph c r ≤ c := by
  constructor <;> unfold leftGraph <;> nlinarith [ramp_nonneg r, ramp_le_one r]

/-- A right graph runs between its final angle and `0`. -/
theorem rightGraph_mem {c : ℝ} (hc : c ≤ 0) (r : ℝ) :
    c ≤ rightGraph c r ∧ rightGraph c r ≤ 0 := by
  constructor <;> unfold rightGraph <;> nlinarith [ramp_nonneg r, ramp_le_one r]

/-- Left graphs are monotone in the final angle. -/
theorem leftGraph_mono {a b : ℝ} (h : a ≤ b) (r : ℝ) : leftGraph a r ≤ leftGraph b r := by
  unfold leftGraph
  nlinarith [ramp_nonneg r]

/-- Right graphs are monotone in the final angle. -/
theorem rightGraph_mono {a b : ℝ} (h : a ≤ b) (r : ℝ) : rightGraph a r ≤ rightGraph b r :=
  mul_le_mul_of_nonneg_right h (ramp_nonneg r)

/-- Beyond the radius one left graphs are strictly monotone in the final angle. -/
theorem leftGraph_lt {a b r : ℝ} (h : a < b) (hr : 1 < r) : leftGraph a r < leftGraph b r := by
  unfold leftGraph
  nlinarith [ramp_pos hr]

/-- Beyond the radius one right graphs are strictly monotone in the final angle. -/
theorem rightGraph_lt {a b r : ℝ} (h : a < b) (hr : 1 < r) : rightGraph a r < rightGraph b r :=
  mul_lt_mul_of_pos_right h (ramp_pos hr)

/-! ### The side of a point -/

/-- The imaginary part of `z` rotated by `-g`. -/
noncomputable def side (g : ℝ) (z : ℂ) : ℝ :=
  (z * exp (((-g : ℝ) : ℂ) * I)).im

/-- The side, in terms of the sine and the cosine of the angle. -/
theorem side_eq (g : ℝ) (z : ℂ) : side g z = z.im * Real.cos g - z.re * Real.sin g := by
  rw [side, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [Real.cos_neg, Real.sin_neg, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_re]
  ring

/-- The side is continuous when the angle depends continuously on the point. -/
theorem continuous_side {g : ℂ → ℝ} (hg : Continuous g) : Continuous fun z => side (g z) z := by
  simp only [side_eq]
  fun_prop

/-- The side for a graph over the radius is continuous. -/
theorem continuous_side_norm {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun z : ℂ => side (g ‖z‖) z :=
  continuous_side (hg.comp continuous_norm)

/-- A rotation followed by the side is the side of a shifted angle. -/
theorem side_mul_exp (g α : ℝ) (z : ℂ) : side g (z * exp ((α : ℂ) * I)) = side (g - α) z := by
  rw [side, side, mul_assoc, ← exp_add]
  congr 3
  push_cast
  ring

/-- The side as the sine of the difference of the angles. -/
theorem side_eq_norm_mul_sin (g : ℝ) (z : ℂ) : side g z = ‖z‖ * Real.sin (arg z - g) := by
  rw [side_eq, Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc]
  rw [Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]

/-- The argument of a point of the lower half plane lies strictly between `-π` and `0`. -/
theorem arg_mem_of_im_neg {z : ℂ} (hz : z.im < 0) : -Real.pi < arg z ∧ arg z < 0 :=
  ⟨neg_pi_lt_arg z, arg_neg_iff.2 hz⟩

/-- In the lower half plane the side is positive exactly for larger arguments. -/
theorem side_pos_iff {g : ℝ} (hg : -Real.pi ≤ g) (hg' : g ≤ 0) {z : ℂ} (hz : z.im < 0) :
    0 < side g z ↔ g < arg z := by
  obtain ⟨h1, h2⟩ := arg_mem_of_im_neg hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 fun h => by simp [h] at hz
  rw [side_eq_norm_mul_sin, mul_pos_iff_of_pos_left hn]
  constructor
  · intro h
    by_contra hcon
    exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)).not_gt h
  · exact fun h => Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- In the lower half plane the side is negative exactly for smaller arguments. -/
theorem side_neg_iff {g : ℝ} (hg : -Real.pi ≤ g) (hg' : g ≤ 0) {z : ℂ} (hz : z.im < 0) :
    side g z < 0 ↔ arg z < g := by
  obtain ⟨h1, h2⟩ := arg_mem_of_im_neg hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 fun h => by simp [h] at hz
  rw [side_eq_norm_mul_sin]
  constructor
  · intro h
    by_contra hcon
    exact (mul_nonneg hn.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))).not_gt h
  · exact fun h => mul_neg_of_pos_of_neg hn
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

/-- In the lower half plane the side is not negative exactly for arguments that are not
smaller. -/
theorem side_nonneg_iff {g : ℝ} (hg : -Real.pi ≤ g) (hg' : g ≤ 0) {z : ℂ} (hz : z.im < 0) :
    0 ≤ side g z ↔ g ≤ arg z := by
  rw [← not_lt, side_neg_iff hg hg' hz, not_lt]

/-- In the lower half plane the side is not positive exactly for arguments that are not
larger. -/
theorem side_nonpos_iff {g : ℝ} (hg : -Real.pi ≤ g) (hg' : g ≤ 0) {z : ℂ} (hz : z.im < 0) :
    side g z ≤ 0 ↔ arg z ≤ g := by
  rw [← not_lt, side_pos_iff hg hg' hz, not_lt]

/-- The side of a real point. -/
theorem side_of_im_zero {g : ℝ} {z : ℂ} (hz : z.im = 0) : side g z = -(z.re * Real.sin g) := by
  simp [side_eq, hz]

/-- A real point of norm one is `1` or `-1`. -/
theorem eq_or_eq_of_im_zero {z : ℂ} (hz : z.im = 0) (h : |z.re| = 1) : z = 1 ∨ z = -1 :=
  (abs_eq zero_le_one).1 h |>.imp (fun h => Complex.ext h hz) fun h => Complex.ext h (by simp [hz])

/-- The norm of a real point is the absolute value of its real part. -/
theorem norm_eq_abs_re {z : ℂ} (hz : z.im = 0) : ‖z‖ = |z.re| :=
  (abs_re_eq_norm.2 hz).symm

/-- The sine of a left graph is negative beyond the radius one. -/
theorem sin_leftGraph_neg {c : ℝ} (hc : -Real.pi < c) (hc' : c < 0) {r : ℝ} (hr : 1 < r) :
    Real.sin (leftGraph c r) < 0 := by
  have := leftGraph_mem hc.le r
  refine Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) ?_
  unfold leftGraph
  nlinarith [ramp_pos hr]

/-- The sine of a right graph is negative beyond the radius one. -/
theorem sin_rightGraph_neg {c : ℝ} (hc : -Real.pi < c) (hc' : c < 0) {r : ℝ} (hr : 1 < r) :
    Real.sin (rightGraph c r) < 0 := by
  have := rightGraph_mem hc'.le r
  exact Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_neg_of_pos hc' (ramp_pos hr)) (by linarith)

/-! ### The half turn -/

/-- The half twist that exchanges `-1` and `1`. -/
noncomputable def halfTurn (z : ℂ) : ℂ :=
  z * exp (((Real.pi * (1 - ramp ‖z‖) : ℝ) : ℂ) * I)

/-- The half turn is the twist of radius two and angle `π` about the origin. -/
theorem halfTurn_eq_rotate (z : ℂ) : halfTurn z = DiscTwist.rotate 0 2 Real.pi z := by
  have h : DiscTwist.profile 2 ‖z‖ = 1 - ramp ‖z‖ := by
    unfold DiscTwist.profile ramp
    rcases le_total ‖z‖ 1 with h | h
    · rw [min_eq_left (by linarith), max_eq_right zero_le_one,
        max_eq_left ((min_le_right _ _).trans (by linarith)), sub_zero]
    rcases le_total ‖z‖ 2 with h' | h'
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
        max_eq_right zero_le_one, sub_self]
  simp [halfTurn, DiscTwist.rotate, h]

/-- A twist of radius `2 ρ` and angle `π` about `c` is the half turn in the coordinate
`(z - c) / ρ`. -/
theorem rotate_eq_add_mul_halfTurn (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    DiscTwist.rotate c (2 * ρ) Real.pi z = c + (ρ : ℂ) * halfTurn ((z - c) / (ρ : ℂ)) := by
  have hn : ‖(z - c) / (ρ : ℂ)‖ = ‖z - c‖ / ρ := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have hp : DiscTwist.profile 2 ‖(z - c) / (ρ : ℂ)‖ = DiscTwist.profile (2 * ρ) ‖z - c‖ := by
    unfold DiscTwist.profile
    rw [hn]
    congr 2
    field_simp
  rw [halfTurn_eq_rotate, DiscTwist.rotate, DiscTwist.rotate, sub_zero, hp, zero_add, ← mul_assoc,
    mul_div_cancel₀ _ (ofReal_ne_zero.2 hρ.ne')]

/-- The half turn preserves the norm. -/
theorem norm_halfTurn (z : ℂ) : ‖halfTurn z‖ = ‖z‖ := by
  rw [halfTurn, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- Up to the radius one the half turn is the point reflection. -/
theorem halfTurn_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : halfTurn z = -z := by
  simp [halfTurn, ramp_of_le_one hz, exp_pi_mul_I]

/-- From the radius two on the half turn is the identity. -/
theorem halfTurn_of_two_le_norm {z : ℂ} (hz : 2 ≤ ‖z‖) : halfTurn z = z := by
  simp [halfTurn, ramp_of_two_le hz]

/-- The half turn carries the left ray of each final angle to the right ray of that angle. -/
theorem side_rightGraph_halfTurn (c : ℝ) (z : ℂ) :
    side (rightGraph c ‖z‖) (halfTurn z) = side (leftGraph c ‖z‖) z := by
  rw [halfTurn, side_mul_exp]
  congr 1
  unfold rightGraph leftGraph
  ring

/-- Two left rays bound a window in the lower half plane outside the disc of the punctures. -/
def leftWindow (a b : ℝ) : Set ℂ :=
  {z | z.im < 0 ∧ 1 < ‖z‖ ∧ 0 < side (leftGraph a ‖z‖) z ∧ side (leftGraph b ‖z‖) z < 0}

/-- Two right rays bound a window in the lower half plane outside the disc of the punctures. -/
def rightWindow (a b : ℝ) : Set ℂ :=
  {z | z.im < 0 ∧ 1 < ‖z‖ ∧ 0 < side (rightGraph a ‖z‖) z ∧ side (rightGraph b ‖z‖) z < 0}

/-- Windows of left rays are open. -/
theorem isOpen_leftWindow (a b : ℝ) : IsOpen (leftWindow a b) :=
  (isOpen_lt continuous_im continuous_const).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_const (continuous_side_norm (continuous_leftGraph a))).inter
        (isOpen_lt (continuous_side_norm (continuous_leftGraph b)) continuous_const)))

/-- Windows of right rays are open. -/
theorem isOpen_rightWindow (a b : ℝ) : IsOpen (rightWindow a b) :=
  (isOpen_lt continuous_im continuous_const).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_const (continuous_side_norm (continuous_rightGraph a))).inter
        (isOpen_lt (continuous_side_norm (continuous_rightGraph b)) continuous_const)))

/-- A rotation that keeps the argument in the open interval from `-π` to `0` keeps a point in the
lower half plane, and moves the argument by its angle. -/
theorem im_mul_exp_neg_and_arg_mul_exp {z : ℂ} (hz : z ≠ 0) {α : ℝ}
    (h1 : -Real.pi < arg z + α) (h2 : arg z + α < 0) :
    (z * exp ((α : ℂ) * I)).im < 0 ∧ arg (z * exp ((α : ℂ) * I)) = arg z + α := by
  have he : z * exp ((α : ℂ) * I) = (‖z‖ : ℂ) * exp (((arg z + α : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  have harg : arg (z * exp ((α : ℂ) * I)) = arg z + α := by
    rw [he, arg_real_mul _ (norm_pos_iff.2 hz), arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [Real.pi_pos]
  exact ⟨arg_neg_iff.1 (harg ▸ h2), harg⟩

/-- The half turn carries the windows of the left rays to those of the right rays. -/
theorem halfTurn_mem_rightWindow_iff {a b : ℝ} (ha : -Real.pi ≤ a) (ha' : a ≤ 0)
    (hb : -Real.pi ≤ b) (hb' : b ≤ 0) (z : ℂ) :
    halfTurn z ∈ rightWindow a b ↔ z ∈ leftWindow a b := by
  have hla := leftGraph_mem ha ‖z‖
  have hlb := leftGraph_mem hb ‖z‖
  have hra := rightGraph_mem ha' ‖z‖
  have hrb := rightGraph_mem hb' ‖z‖
  simp only [rightWindow, leftWindow, Set.mem_ofPred_eq, norm_halfTurn,
    side_rightGraph_halfTurn]
  constructor
  · rintro ⟨him, hr, hpa, hpb⟩
    refine ⟨?_, hr, ?_⟩
    · have hpa' := hpa
      have hpb' := hpb
      rw [← side_rightGraph_halfTurn, side_pos_iff (by linarith) hra.2 him] at hpa'
      rw [← side_rightGraph_halfTurn, side_neg_iff (by linarith) hrb.2 him] at hpb'
      have hw : halfTurn z ≠ 0 := fun h => by rw [h] at him; simp at him
      have h := im_mul_exp_neg_and_arg_mul_exp hw (α := -(Real.pi * (1 - ramp ‖z‖)))
        (by simp only [leftGraph, rightGraph] at *; linarith)
        (by simp only [leftGraph, rightGraph] at *; linarith)
      have hz : halfTurn z * exp (((-(Real.pi * (1 - ramp ‖z‖)) : ℝ) : ℂ) * I) = z := by
        rw [halfTurn, mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, add_neg_cancel]
        simp
      rw [← hz]
      exact h.1
    · exact ⟨hpa, hpb⟩
  · rintro ⟨him, hr, hpa, hpb⟩
    refine ⟨?_, hr, hpa, hpb⟩
    rw [side_pos_iff hla.1 (by linarith) him] at hpa
    rw [side_neg_iff hlb.1 (by linarith) him] at hpb
    exact (im_mul_exp_neg_and_arg_mul_exp (fun h => by simp [h] at him)
      (by simp only [leftGraph, rightGraph] at *; linarith)
      (by simp only [leftGraph, rightGraph] at *; linarith)).1

/-! ### The reflection in the imaginary axis -/

/-- The reflection in the imaginary axis. -/
noncomputable def mirror (z : ℂ) : ℂ :=
  -starRingEnd ℂ z

/-- The reflection preserves the norm. -/
theorem norm_mirror (z : ℂ) : ‖mirror z‖ = ‖z‖ := by
  simp [mirror]

/-- The reflection changes the sign of the real part. -/
@[simp] theorem mirror_re (z : ℂ) : (mirror z).re = -z.re := by
  simp [mirror]

/-- The reflection keeps the imaginary part. -/
@[simp] theorem mirror_im (z : ℂ) : (mirror z).im = z.im := by
  simp [mirror]

/-- The reflection exchanges the two sides, and an angle `g` with `-π - g`. -/
theorem side_mirror (g : ℝ) (z : ℂ) : side g (mirror z) = -side (-Real.pi - g) z := by
  rw [side_eq, side_eq, mirror_re, mirror_im]
  have h : -Real.pi - g = -(g + Real.pi) := by ring
  rw [h, Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- The reflection exchanges the right graphs with the left graphs. -/
theorem neg_pi_sub_rightGraph (c r : ℝ) :
    -Real.pi - rightGraph c r = leftGraph (-Real.pi - c) r := by
  unfold leftGraph rightGraph
  ring

/-! ### The straight ray against a left ray -/

/-- The set over which the straight ray below `-1` and the left ray of final angle `c` differ. -/
def straightSet (c : ℝ) : Set ℂ :=
  {z | z.im ≤ 0 ∧ 1 ≤ ‖z‖ ∧
    ((0 ≤ z.re + 1 ∧ side (leftGraph c ‖z‖) z ≤ 0) ∨
      (z.re + 1 ≤ 0 ∧ 0 ≤ side (leftGraph c ‖z‖) z))}

/-- The set between the straight ray and a left ray is closed. -/
theorem isClosed_straightSet (c : ℝ) : IsClosed (straightSet c) := by
  have h := continuous_side_norm (continuous_leftGraph c)
  refine (isClosed_le continuous_im continuous_const).inter
    ((isClosed_le continuous_const continuous_norm).inter (IsClosed.union ?_ ?_))
  · exact (isClosed_le continuous_const (continuous_re.add continuous_const)).inter
      (isClosed_le h continuous_const)
  · exact (isClosed_le (continuous_re.add continuous_const) continuous_const).inter
      (isClosed_le continuous_const h)

/-- On the real axis the set between the straight ray and a left ray consists of punctures. -/
theorem eq_or_eq_of_mem_straightSet {c : ℝ} (hc : -Real.pi < c) (hc' : c < 0) {z : ℂ}
    (hz : z ∈ straightSet c) (him : z.im = 0) : z = 1 ∨ z = -1 := by
  obtain ⟨-, hr, h⟩ := hz
  refine eq_or_eq_of_im_zero him ?_
  rw [norm_eq_abs_re him] at hr h
  by_contra hne
  have hr' : 1 < |z.re| := lt_of_le_of_ne hr (Ne.symm hne)
  have hsin := sin_leftGraph_neg hc hc' hr'
  rw [side_of_im_zero him] at h
  rcases lt_abs.1 hr' with h1 | h1 <;> rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith

/-- In the lower half plane, outside the set between them, the straight ray and a left ray have
the same side. -/
theorem straight_mul_side_pos {c : ℝ} {z : ℂ} (hz : z.im < 0) (hzs : z ∉ straightSet c) :
    0 < (z.re + 1) * side (leftGraph c ‖z‖) z := by
  rcases lt_or_ge ‖z‖ 1 with hr | hr
  · rw [leftGraph_of_le_one c hr.le]
    have hre : 0 < z.re + 1 := by linarith [abs_lt.1 ((abs_re_le_norm z).trans_lt hr)]
    refine mul_pos hre ?_
    simp [side_eq]
    exact hz
  · simp only [straightSet, Set.mem_ofPred_eq, hz.le, hr, true_and, not_or, not_and, not_le] at hzs
    rcases lt_trichotomy (z.re + 1) 0 with h | h | h
    · exact mul_pos_of_neg_of_neg h (hzs.2 h.le)
    · exact absurd (hzs.1 h.ge) (hzs.2 h.le).not_gt
    · exact mul_pos h (hzs.1 h.le)

/-- The set between the straight ray and a left ray with final angle just before `-π / 2` stays
close to the left of the imaginary axis. -/
theorem re_mem_of_mem_straightSet {c δ R : ℝ} (hδ : δ < Real.pi / 2)
    (hc : -(Real.pi / 2) - δ ≤ c) (hc' : c < -(Real.pi / 2)) {z : ℂ} (hz : z ∈ straightSet c)
    (him : z.im < 0) (hR : ‖z‖ ≤ R) : -(2 + R * δ) ≤ z.re ∧ z.re < 0 := by
  obtain ⟨-, hr, h⟩ := hz
  have hg := leftGraph_mem (c := c) (by linarith [Real.pi_pos]) ‖z‖
  have hn : 0 < ‖z‖ := zero_lt_one.trans_le hr
  obtain ⟨h1, h2⟩ := arg_mem_of_im_neg him
  have hRδ : 0 ≤ R * δ := mul_nonneg (hn.le.trans hR) (by linarith)
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [side_nonpos_iff hg.1 (by linarith [Real.pi_pos]) him] at hb
    refine ⟨by linarith, ?_⟩
    rw [← Complex.norm_mul_cos_arg z, ← Real.cos_neg]
    exact mul_neg_of_pos_of_neg hn
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  · refine ⟨?_, by linarith⟩
    rw [side_nonneg_iff hg.1 (by linarith [Real.pi_pos]) him] at hb
    rcases le_total ‖z‖ 2 with h' | h'
    · linarith [neg_abs_le z.re, abs_re_le_norm z]
    · rw [leftGraph_of_two_le c h'] at hb
      rw [← Complex.norm_mul_cos_arg z]
      have hcos : -δ ≤ Real.cos (arg z) := by
        rw [← Real.sin_add_pi_div_two]
        rcases le_total 0 (arg z + Real.pi / 2) with h0 | h0
        · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)]
        · linarith [Real.le_sin h0]
      nlinarith

/-- A window of left rays with final angles close to `-π / 2` stays close to the imaginary
axis. -/
theorem abs_re_le_of_mem_leftWindow {a b δ R : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2)
    (ha : -(Real.pi / 2) - δ ≤ a) (hb : b ≤ -(Real.pi / 2) + δ) (hab : a ≤ b) {z : ℂ}
    (hz : z ∈ leftWindow a b) (hR : ‖z‖ ≤ R) : |z.re| ≤ 2 + R * δ := by
  obtain ⟨him, hr, hpa, hpb⟩ := hz
  have hRδ : 0 ≤ R * δ := mul_nonneg (le_trans (norm_nonneg z) hR) hδ
  rcases le_total ‖z‖ 2 with h' | h'
  · linarith [abs_re_le_norm z]
  rw [leftGraph_of_two_le a h', side_pos_iff (by linarith) (by linarith) him] at hpa
  rw [leftGraph_of_two_le b h', side_neg_iff (by linarith) (by linarith) him] at hpb
  rw [← Complex.norm_mul_cos_arg z, abs_mul, abs_norm, ← Real.sin_add_pi_div_two]
  have h1 : |Real.sin (arg z + Real.pi / 2)| ≤ δ :=
    Real.abs_sin_le_abs.trans (abs_le.2 ⟨by linarith, by linarith⟩)
  nlinarith [abs_nonneg (Real.sin (arg z + Real.pi / 2))]

/-! ### The segment against a left and a right ray -/

/-- The transverse coordinate of the segment between the punctures, negative below it. -/
noncomputable def edgeFun (z : ℂ) : ℝ :=
  min z.im (1 - ‖z‖)

/-- The transverse coordinate of the left ray of final angle `c₁` minus the right ray of final
angle `c₂`, positive between them. -/
noncomputable def cutFun (c₁ c₂ : ℝ) (z : ℂ) : ℝ :=
  max (1 - ‖z‖) (min (side (leftGraph c₁ ‖z‖) z) (-side (rightGraph c₂ ‖z‖) z))

/-- The cut function is continuous. -/
theorem continuous_cutFun (c₁ c₂ : ℝ) : Continuous (cutFun c₁ c₂) :=
  (continuous_const.sub continuous_norm).max
    ((continuous_side_norm (continuous_leftGraph c₁)).min
      (continuous_side_norm (continuous_rightGraph c₂)).neg)

/-- The open region in which the segment is cut: the disc of the punctures with the part of the
lower half plane between the left ray of angle `a` and the right ray of angle `b`. -/
def cutRegion (a b : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1} ∪
    {z | z.im < 0 ∧ 0 < side (leftGraph a ‖z‖) z ∧ side (rightGraph b ‖z‖) z < 0}

/-- The closed set over which the segment and the two rays differ. -/
def cutSet (c₁ c₂ : ℝ) : Set ℂ :=
  {z | z.im ≤ 0 ∧
    (‖z‖ ≤ 1 ∨ (0 ≤ side (leftGraph c₁ ‖z‖) z ∧ side (rightGraph c₂ ‖z‖) z ≤ 0))}

/-- The cut region is open. -/
theorem isOpen_cutRegion (a b : ℝ) : IsOpen (cutRegion a b) :=
  (isOpen_lt continuous_norm continuous_const).union
    ((isOpen_lt continuous_im continuous_const).inter
      ((isOpen_lt continuous_const (continuous_side_norm (continuous_leftGraph a))).inter
        (isOpen_lt (continuous_side_norm (continuous_rightGraph b)) continuous_const)))

/-- The cut set is closed. -/
theorem isClosed_cutSet (c₁ c₂ : ℝ) : IsClosed (cutSet c₁ c₂) :=
  (isClosed_le continuous_im continuous_const).inter
    ((isClosed_le continuous_norm continuous_const).union
      ((isClosed_le continuous_const (continuous_side_norm (continuous_leftGraph c₁))).inter
        (isClosed_le (continuous_side_norm (continuous_rightGraph c₂)) continuous_const)))

/-- On the real axis the cut set consists of the segment between the punctures. -/
theorem eq_or_eq_of_mem_cutSet {c₁ c₂ : ℝ} (h₁ : -Real.pi < c₁) (h₁' : c₁ < 0)
    (h₂ : -Real.pi < c₂) (h₂' : c₂ < 0) {z : ℂ} (hz : z ∈ cutSet c₁ c₂) (him : z.im = 0) :
    ‖z‖ < 1 ∨ z = 1 ∨ z = -1 := by
  rcases lt_or_ge ‖z‖ 1 with hr | hr
  · exact Or.inl hr
  refine Or.inr (eq_or_eq_of_im_zero him ?_)
  obtain ⟨-, h⟩ := hz
  rw [norm_eq_abs_re him] at hr h
  by_contra hne
  have hr' : 1 < |z.re| := lt_of_le_of_ne hr (Ne.symm hne)
  have hs₁ := sin_leftGraph_neg h₁ h₁' hr'
  have hs₂ := sin_rightGraph_neg h₂ h₂' hr'
  rw [side_of_im_zero him, side_of_im_zero him] at h
  rcases h with h | ⟨ha, hb⟩
  · linarith
  rcases lt_abs.1 hr' with h1 | h1 <;> nlinarith

/-- The cut set, with the punctures removed, lies in every cut region around it. -/
theorem mem_cutRegion_of_mem_cutSet {a b c₁ c₂ : ℝ} (ha : -Real.pi ≤ a) (hac : a < c₁)
    (hc₁ : c₁ < 0) (hc₂ : -Real.pi < c₂) (hcb : c₂ < b) (hb : b ≤ 0) {z : ℂ}
    (hz : z ∈ cutSet c₁ c₂) (h1 : z ≠ 1) (h2 : z ≠ -1) : z ∈ cutRegion a b := by
  rcases eq_or_lt_of_le hz.1 with him | him
  · exact Or.inl ((eq_or_eq_of_mem_cutSet (ha.trans_lt hac) hc₁ hc₂ (hcb.trans_le hb) hz
      him).resolve_right (not_or.2 ⟨h1, h2⟩))
  obtain ⟨ha1, ha2⟩ := arg_mem_of_im_neg him
  have hla := leftGraph_mem ha ‖z‖
  have hlc := leftGraph_mem (ha.trans hac.le) ‖z‖
  have hrb := rightGraph_mem hb ‖z‖
  have hrc := rightGraph_mem (hcb.le.trans hb) ‖z‖
  refine Or.inr ⟨him, ?_, ?_⟩
  · rw [side_pos_iff hla.1 (by linarith) him]
    rcases le_or_gt ‖z‖ 1 with hr | hr
    · rw [leftGraph_of_le_one a hr]
      exact ha1
    · obtain h | ⟨h, -⟩ := hz.2
      · exact absurd h hr.not_ge
      rw [side_nonneg_iff hlc.1 (by linarith) him] at h
      exact (leftGraph_lt hac hr).trans_le h
  · rw [side_neg_iff (by linarith) hrb.2 him]
    rcases le_or_gt ‖z‖ 1 with hr | hr
    · rw [rightGraph_of_le_one b hr]
      exact ha2
    · obtain h | ⟨-, h⟩ := hz.2
      · exact absurd h hr.not_ge
      rw [side_nonpos_iff (by linarith) hrc.2 him] at h
      exact h.trans_lt (rightGraph_lt hcb hr)

/-- In a cut region and outside the cut set the edge function and the cut function are both
positive or both negative. -/
theorem edgeFun_neg_and_cutFun_neg {a b c₁ c₂ : ℝ} {z : ℂ} (hz : z ∈ cutRegion a b)
    (hzs : z ∉ cutSet c₁ c₂) :
    (edgeFun z < 0 ∧ cutFun c₁ c₂ z < 0) ∨ (0 < edgeFun z ∧ 0 < cutFun c₁ c₂ z) := by
  rcases le_or_gt ‖z‖ 1 with hr | hr
  · have him : 0 < z.im := not_le.1 fun h => hzs ⟨h, Or.inl hr⟩
    have hr' : ‖z‖ < 1 := hz.resolve_right fun h => absurd h.1 him.not_gt
    exact Or.inr ⟨lt_min him (sub_pos.2 hr'), lt_max_of_lt_left (sub_pos.2 hr')⟩
  · have him : z.im < 0 := (hz.resolve_left fun h => absurd h hr.not_gt).1
    refine Or.inl ⟨(min_le_left _ _).trans_lt him, max_lt (sub_neg.2 hr) ?_⟩
    by_contra h
    have h' := le_min_iff.1 (not_lt.1 h)
    exact hzs ⟨him.le, Or.inr ⟨h'.1, neg_nonneg.1 h'.2⟩⟩

/-- The cut function has no zero in the closed disc of the punctures off the real axis, and is
positive inside it. -/
theorem cutFun_pos_of_norm_le_one {c₁ c₂ : ℝ} {z : ℂ} (hr : ‖z‖ ≤ 1)
    (hz : ‖z‖ < 1 ∨ z.im < 0) : 0 < cutFun c₁ c₂ z := by
  rcases hz with hz | hz
  · exact lt_max_of_lt_left (sub_pos.2 hz)
  · refine lt_max_of_lt_right (lt_min ?_ ?_)
    · simpa [leftGraph_of_le_one c₁ hr, side_eq] using hz
    · simpa [rightGraph_of_le_one c₂ hr, side_eq] using hz

/-- Outside the disc of the punctures the cut function has the sign of the smaller of the two
sides. -/
theorem cutFun_sign_of_one_lt {c₁ c₂ : ℝ} {z : ℂ} (hr : 1 < ‖z‖) :
    (0 < cutFun c₁ c₂ z ↔
      0 < side (leftGraph c₁ ‖z‖) z ∧ side (rightGraph c₂ ‖z‖) z < 0) ∧
    (cutFun c₁ c₂ z < 0 ↔
      side (leftGraph c₁ ‖z‖) z < 0 ∨ 0 < side (rightGraph c₂ ‖z‖) z) := by
  have h1 : ¬(0 < 1 - ‖z‖) := by linarith
  have h2 : 1 - ‖z‖ < 0 := by linarith
  exact ⟨by simp [cutFun, h1], by simp [cutFun, h2]⟩

end Ray

end Braid
