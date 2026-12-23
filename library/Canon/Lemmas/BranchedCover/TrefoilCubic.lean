/-
The roots of a family of cubics form a threefold covering branched along the trefoil.
-/
import Canon.Lemmas.BranchedCover.PolarCover
import Canon.Lemmas.BranchedCover.SmoothLink
import Canon.Lemmas.BranchedCover.ThreeFold.FinishMonodromy
import Canon.Lemmas.Knot.MilnorFibreCharts
import Canon.Lemmas.Knot.WeightedRay
import Canon.Lemmas.Links3.Covering.PolynomialRoots
import Canon.Lemmas.Topology.BranchedCover.Unbranched
import Canon.Lemmas.Topology.CubicCovering

/-!
# The roots of a cubic as a covering branched along the trefoil

The cubic `x³ - 3 Z₁ x + 2 Z₂` has three distinct roots unless `Z₁³ = Z₂²`, where it has a double
root `t` and a simple root `-2 t`, `t = Z₂ / Z₁`.  The points `(Z₁, Z₂) / √2` of the 3-sphere with
`Z₁³ = Z₂²` form the trefoil.  So the pairs of a point of the 3-sphere and a root of its cubic form
a covering with three sheets branched along the trefoil, in which two sheets come together at each
point of the knot.

Off the circles `Z₁ = 0` and `Z₂ = 0` the 3-sphere has the coordinates `J = Z₁³ / Z₂²`, which is `1`
on the trefoil, and the argument of `Z₂ / Z₁`.  The covering has the coordinates `η = x Z₁ / Z₂` and
the same argument, and it is `η ↦ η³ / (3 η - 2)` in them.

## Main definitions

* `BranchedCover.TrefoilCubic.Roots`: the pairs of a point and a root.
* `BranchedCover.TrefoilCubic.proj`: the projection of the pairs to the 3-sphere.

## Main results

* `BranchedCover.TrefoilCubic.isThreeFoldModel_proj`: the projection is a threefold covering
  branched along the trefoil.
* `BranchedCover.TrefoilCubic.isBranchedCoveringOverLink_proj`,
  `BranchedCover.TrefoilCubic.connectedSpace_roots`: it is a branched covering over the torus knot
  `T(3, 2)`, and its total space is connected.
-/

open Knot.Milnor Knot.OpenBook Metric Polynomial Set Topology
open Published3.AlgebraicFunction (singularSet rootSpace rootCovering isCoveringMap_rootCovering)

noncomputable section

namespace BranchedCover.TrefoilCubic

/-- The 3-sphere: the unit sphere of `ℝ⁴`. -/
abbrev Sphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The value at `x` of the cubic `x³ - 3 Z₁ x + 2 Z₂` of the pair `(Z₁, Z₂)`. -/
def cubic (p : ℂ × ℂ) (x : ℂ) : ℂ :=
  x ^ 3 - 3 * p.1 * x + 2 * p.2

/-- The pairs of a point of the 3-sphere and a root of its cubic. -/
abbrev Roots : Type :=
  {q : Sphere × ℂ // cubic (coords q.1) q.2 = 0}

/-- The projection of the pairs to the 3-sphere. -/
def proj (q : Roots) : Sphere :=
  q.1.1

/-- The projection is continuous. -/
theorem continuous_proj : Continuous proj :=
  continuous_fst.comp continuous_subtype_val

/-- The scaled coordinates are continuous. -/
theorem continuous_coords : Continuous fun y : Sphere => coords y := by
  have h1 : Continuous fun y : Sphere => z₁ y := continuous_z₁.comp continuous_subtype_val
  have h2 : Continuous fun y : Sphere => z₂ y := continuous_z₂.comp continuous_subtype_val
  exact (continuous_const.mul h1).prodMk (continuous_const.mul h2)

/-- The cubic depends continuously on the pair and on the number. -/
theorem continuous_cubic : Continuous fun q : (ℂ × ℂ) × ℂ => cubic q.1 q.2 := by
  unfold cubic
  fun_prop

/-! ### The roots -/

/-- The two double roots and the simple one. -/
theorem cubic_cusp (t x : ℂ) : cubic (t ^ 2, t ^ 3) x = (x - t) ^ 2 * (x + 2 * t) := by
  unfold cubic
  ring

/-- A cubic of the family has roots `u`, `v` and `-u - v`. -/
theorem exists_roots (p : ℂ × ℂ) :
    ∃ u v : ℂ, ∀ x, cubic p x = (x - u) * (x - v) * (x + u + v) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (X ^ 3 - C (3 * p.1) * X + C (2 * p.2) : ℂ[X]) (by
    have : (X ^ 3 - C (3 * p.1) * X + C (2 * p.2) : ℂ[X]).degree = 3 := by compute_degree!
    rw [this]
    norm_num)
  have hu' : u ^ 3 - 3 * p.1 * u + 2 * p.2 = 0 := by simpa [IsRoot] using hu
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (12 * p.1 - 3 * u ^ 2) two_pos
  refine ⟨u, (-u + s) / 2, fun x => ?_⟩
  unfold cubic
  linear_combination hu' + (x - u) / 4 * hs

/-- The discriminant of the cubic in terms of its roots. -/
theorem discr_eq {p : ℂ × ℂ} {u v : ℂ} (h : ∀ x, cubic p x = (x - u) * (x - v) * (x + u + v)) :
    108 * (p.1 ^ 3 - p.2 ^ 2) = ((u - v) * (2 * u + v) * (u + 2 * v)) ^ 2 := by
  have h0 := h 0
  have h1 := h 1
  simp only [cubic] at h0 h1
  have e2 : p.2 = u * v * (u + v) / 2 := by linear_combination h0 / 2
  have e1 : p.1 = (u ^ 2 + u * v + v ^ 2) / 3 := by linear_combination (h0 - h1) / 3
  rw [e1, e2]
  ring

/-- The trefoil: the points with `Z₁³ = Z₂²`. -/
def trefoil : Set Sphere :=
  {y | (coords y).1 ^ 3 = (coords y).2 ^ 2}

/-- It is the torus knot `T(3, 2)`. -/
theorem trefoil_eq (h : Int.gcd 3 2 = 1) : trefoil = (Knot.torusKnot 3 2 h).carrier := by
  have := carrier_torusKnot (p := 3) (q := 2) (by norm_num) h
  refine Eq.trans ?_ this.symm
  ext y
  simp only [trefoil, zeroSet, mem_ofPred_eq, poly, coords, sub_eq_zero]

/-- Off the trefoil the cubic has three roots. -/
theorem encard_roots {y : Sphere} (hy : y ∉ trefoil) :
    {x : ℂ | cubic (coords y) x = 0}.encard = 3 := by
  obtain ⟨u, v, h⟩ := exists_roots (coords y)
  have hd := discr_eq h
  have hne : (u - v) * (2 * u + v) * (u + 2 * v) ≠ 0 := fun h0 => hy <| by
    rw [h0] at hd
    exact sub_eq_zero.1 (by linear_combination hd / 108)
  obtain ⟨⟨h1, h2⟩, h3⟩ := mul_ne_zero_iff.1 hne |>.imp_left mul_ne_zero_iff.1
  have hset : {x : ℂ | cubic (coords y) x = 0} = {u, v, -u - v} := by
    ext x
    simp only [mem_ofPred_eq, h, mul_eq_zero, sub_eq_zero, mem_insert_iff, mem_singleton_iff,
      or_assoc]
    refine or_congr_right (or_congr_right ⟨fun h => ?_, fun h => ?_⟩)
    · linear_combination h
    · rw [h]
      ring
  rw [hset, encard_eq_three]
  refine ⟨u, v, -u - v, sub_ne_zero.1 h1, fun h => h2 ?_, fun h => h3 ?_, rfl⟩
  · linear_combination h
  · linear_combination h

/-- On the trefoil the first coordinate is not zero. -/
theorem coords_fst_ne_zero {y : Sphere} (hy : y ∈ trefoil) : (coords y).1 ≠ 0 := fun h => by
  have h2 : (coords y).1 ^ 3 = (coords y).2 ^ 2 := hy
  rw [h, zero_pow three_ne_zero, eq_comm, sq_eq_zero_iff] at h2
  exact coords_ne_zero y (Prod.ext h h2)

/-- The quotient `t = Z₂ / Z₁` of the coordinates. -/
def slope (y : Sphere) : ℂ :=
  (coords y).2 / (coords y).1

/-- On the trefoil the coordinates are the square and the cube of their quotient. -/
theorem coords_eq {y : Sphere} (hy : y ∈ trefoil) : coords y = (slope y ^ 2, slope y ^ 3) := by
  have h1 := coords_fst_ne_zero hy
  have h2 : (coords y).1 ^ 3 = (coords y).2 ^ 2 := hy
  refine Prod.ext ?_ ?_
  · simp only [slope, div_pow, ← h2]
    field_simp
  · simp only [slope, div_pow, h2, pow_succ (coords y).2 2]
    field_simp

/-- On the trefoil the quotient is not zero. -/
theorem slope_ne_zero {y : Sphere} (hy : y ∈ trefoil) : slope y ≠ 0 := fun h => by
  have h1 := congrArg Prod.fst (coords_eq hy)
  rw [h] at h1
  exact coords_fst_ne_zero hy (by simpa using h1)

/-- On the trefoil the roots are the quotient, with multiplicity two, and its product with `-2`. -/
theorem roots_eq {y : Sphere} (hy : y ∈ trefoil) :
    {x : ℂ | cubic (coords y) x = 0} = {slope y, -2 * slope y} := by
  ext x
  rw [mem_ofPred_eq, coords_eq hy, cubic_cusp, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero,
    mem_insert_iff, mem_singleton_iff]
  refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
  · linear_combination h
  · rw [h]
    ring

/-! ### The covering off the trefoil -/

/-- The family of cubics, as polynomials. -/
def family (y : Sphere) : ℂ[X] :=
  X ^ 3 - C (3 * (coords y).1) * X + C (2 * (coords y).2)

/-- The values of the polynomials. -/
theorem eval_family (y : Sphere) (x : ℂ) : (family y).eval x = cubic (coords y) x := by
  simp [family, cubic]

/-- There are fewer than three roots exactly on the trefoil. -/
theorem singularSet_family : singularSet family 3 = trefoil := by
  ext y
  simp only [singularSet, mem_ofPred_eq, eval_family]
  refine ⟨fun h => by_contra fun hy => h (encard_roots hy), fun hy h => ?_⟩
  rw [roots_eq hy] at h
  have h1 := encard_insert_le {-2 * slope y} (slope y)
  rw [h, encard_singleton] at h1
  norm_num at h1

/-- The trefoil is closed. -/
theorem isClosed_trefoil : IsClosed trefoil :=
  isClosed_eq (continuous_coords.fst.pow 3) (continuous_coords.snd.pow 2)

/-- Off the trefoil the projection is a covering. -/
theorem isCoveringMapOn_proj : IsCoveringMapOn proj trefoilᶜ := by
  have h1 : IsCoveringMap (rootCovering family 3) := by
    refine isCoveringMap_rootCovering (fun y => ?_) fun i => ?_
    · unfold family
      compute_degree
    · simp only [family, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X]
      have h1 := (continuous_const (y := (3 : ℂ))).mul continuous_coords.fst
      have h2 := (continuous_const (y := (2 : ℂ))).mul continuous_coords.snd
      split_ifs
      all_goals
        first
        | exact (continuous_const.sub (h1.mul continuous_const)).add h2
        | exact (continuous_const.sub (h1.mul continuous_const)).add continuous_const
  refine .of_isCoveringMap_restrictPreimage _ isClosed_trefoil.isOpen_compl
    (isClosed_trefoil.isOpen_compl.preimage continuous_proj) ?_
  have e : trefoilᶜ = (singularSet family 3)ᶜ := congrArg compl singularSet_family.symm
  let φ : (proj ⁻¹' trefoilᶜ) ≃ₜ rootSpace family 3 :=
    { toFun m := ⟨m.1.1, fun h => m.2 (singularSet_family.subset h),
        (eval_family _ _).trans m.1.2⟩
      invFun m := ⟨⟨m.1, (eval_family _ _).symm.trans m.2.2⟩,
        fun h => m.2.1 (singularSet_family.symm.subset h)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (h1.comp_homeomorph φ).homeomorph_comp (Homeomorph.setCongr e.symm)

/-! ### Coordinates -/

/-- The function `J = Z₁³ / Z₂²`. -/
def ratio (y : Sphere) : ℂ :=
  (coords y).1 ^ 3 / (coords y).2 ^ 2

/-- The coordinates in terms of the two functions. -/
theorem coords_eq_ratio {y : Sphere} (h1 : (coords y).1 ≠ 0) (h2 : (coords y).2 ≠ 0) :
    coords y = (ratio y * slope y ^ 2, ratio y * slope y ^ 3) := by
  refine Prod.ext ?_ ?_ <;> simp only [ratio, slope] <;> field_simp

/-- The function `J` at the point on a weighted ray. -/
theorem ratio_rayPoint {p : ℂ × ℂ} (hp : p ≠ 0) : ratio (rayPoint p) = p.1 ^ 3 / p.2 ^ 2 := by
  obtain ⟨c, hc, h⟩ := exists_coords_rayPoint hp
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  simp only [ratio, h, dilate]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_div_mul_left _ _ (pow_ne_zero _ hc')]

/-- The quotient of the coordinates at the point on a weighted ray. -/
theorem exists_slope_rayPoint {p : ℂ × ℂ} (hp : p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ slope (rayPoint p) = c * (p.2 / p.1) := by
  obtain ⟨c, hc, h⟩ := exists_coords_rayPoint hp
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  refine ⟨c, hc, ?_⟩
  simp only [slope, h, dilate]
  rw [pow_succ, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hc'), mul_div_assoc]

/-- The points where both coordinates are not zero and the argument of the quotient, less that of
`s`, is not `π`. -/
def chartSource (s : Circle) : Set Sphere :=
  {y | (coords y).1 ≠ 0 ∧ slope y / s ∈ Complex.slitPlane}

/-- Both coordinates are not zero there. -/
theorem coords_snd_ne_zero {s : Circle} {y : Sphere} (hy : y ∈ chartSource s) :
    (coords y).2 ≠ 0 := fun h => by
  have h1 := Complex.slitPlane_ne_zero hy.2
  simp [slope, h] at h1

/-- The quotient is continuous where it is defined. -/
theorem continuousOn_slope : ContinuousOn slope {y | (coords y).1 ≠ 0} :=
  continuous_coords.snd.continuousOn.div continuous_coords.fst.continuousOn fun _ h => h

/-- These points form an open set. -/
theorem isOpen_chartSource (s : Circle) : IsOpen (chartSource s) :=
  (continuousOn_slope.div_const (s : ℂ)).isOpen_inter_preimage
    (isOpen_ne_fun continuous_coords.fst continuous_const) Complex.isOpen_slitPlane

/-- The unit number with the argument `θ`, times `s`. -/
def unit (s : Circle) (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I) * s

/-- It is not zero. -/
theorem unit_ne_zero (s : Circle) (θ : ℝ) : unit s θ ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) s.coe_ne_zero

/-- The point with given values of the two functions `J` and the argument. -/
def point (s : Circle) (q : ℂ × ℝ) : Sphere :=
  rayPoint (q.1 * unit s q.2 ^ 2, q.1 * unit s q.2 ^ 3)

/-- The pair is not zero. -/
theorem pair_ne_zero (s : Circle) {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    (q.1 * unit s q.2 ^ 2, q.1 * unit s q.2 ^ 3) ≠ 0 := fun h =>
  mul_ne_zero hq (pow_ne_zero 2 (unit_ne_zero s q.2)) (congrArg Prod.fst h)

/-- The value of `J` at the point. -/
theorem ratio_point (s : Circle) {q : ℂ × ℝ} (hq : q.1 ≠ 0) : ratio (point s q) = q.1 := by
  have := unit_ne_zero s q.2
  rw [point, ratio_rayPoint (pair_ne_zero s hq)]
  field_simp

/-- The quotient of the coordinates at the point. -/
theorem exists_slope_point (s : Circle) {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ slope (point s q) = c * unit s q.2 := by
  obtain ⟨c, hc, h⟩ := exists_slope_rayPoint (pair_ne_zero s hq)
  have := unit_ne_zero s q.2
  refine ⟨c, hc, h.trans ?_⟩
  field_simp

/-- The argument of the quotient at the point. -/
theorem arg_slope_point (s : Circle) {q : ℂ × ℝ} (hq : q.1 ≠ 0) (h : q.2 ∈ Ioo (-Real.pi) Real.pi) :
    (slope (point s q) / s).arg = q.2 := by
  obtain ⟨c, hc, hs⟩ := exists_slope_point s hq
  rw [hs, unit, mul_div_assoc, mul_div_cancel_right₀ _ s.coe_ne_zero, Complex.arg_real_mul _ hc,
    Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h.1, by linarith [h.2]⟩

/-- The coordinates of a point are those of the values of the two functions, dilated. -/
theorem exists_coords_eq_dilate {s : Circle} {y : Sphere} (hy : y ∈ chartSource s) :
    ∃ c : ℝ, 0 < c ∧ coords y = dilate c (ratio y * unit s (slope y / s).arg ^ 2,
      ratio y * unit s (slope y / s).arg ^ 3) := by
  have hs : slope y = ‖slope y / s‖ * unit s (slope y / s).arg := by
    rw [unit, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ s.coe_ne_zero]
  refine ⟨_, norm_pos_iff.2 (Complex.slitPlane_ne_zero hy.2), ?_⟩
  generalize ‖slope y / s‖ = c at hs
  generalize unit s (slope y / s).arg = u at hs
  rw [coords_eq_ratio hy.1 (coords_snd_ne_zero hy), hs]
  exact Prod.ext (by simp only [dilate]; ring) (by simp only [dilate]; ring)

/-- A point is determined by the values of the two functions. -/
theorem point_ratio_arg {s : Circle} {y : Sphere} (hy : y ∈ chartSource s) :
    point s (ratio y, (slope y / s).arg) = y := by
  have hr : ratio y ≠ 0 := div_ne_zero (pow_ne_zero 3 hy.1) (pow_ne_zero 2 (coords_snd_ne_zero hy))
  exact ((rayPoint_eq_iff (coords_ne_zero y) (pair_ne_zero s (q := (ratio y, _)) hr)).2
    (exists_coords_eq_dilate hy)).symm.trans (rayPoint_coords y)

/-- The point depends continuously on the values. -/
theorem continuousOn_point (s : Circle) : ContinuousOn (point s) {q | q.1 ≠ 0} := by
  have h : Continuous fun q : ℂ × ℝ => unit s q.2 := by
    unfold unit
    fun_prop
  exact continuousOn_rayPoint.comp ((continuous_fst.mul (h.pow 2)).prodMk
    (continuous_fst.mul (h.pow 3))).continuousOn fun q hq => pair_ne_zero s hq

/-- The argument of a number off the negative real axis. -/
theorem arg_mem_Ioo {z : ℂ} (hz : z ∈ Complex.slitPlane) : z.arg ∈ Ioo (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg z, (Complex.arg_le_pi z).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 hz).1⟩

/-- The point lies in the domain of the coordinates. -/
theorem point_mem (s : Circle) {q : ℂ × ℝ} (hq : q.1 ≠ 0) (h : q.2 ∈ Ioo (-Real.pi) Real.pi) :
    point s q ∈ chartSource s := by
  have h0 : slope (point s q) ≠ 0 := by
    obtain ⟨c, hc, hs⟩ := exists_slope_point s hq
    rw [hs]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (unit_ne_zero s q.2)
  refine ⟨fun h1 => h0 (by simp [slope, h1]), Complex.mem_slitPlane_iff_arg.2
    ⟨?_, div_ne_zero h0 s.coe_ne_zero⟩⟩
  rw [arg_slope_point s hq h]
  exact h.2.ne

/-- The coordinates of the 3-sphere off the two circles `Z₁ = 0` and `Z₂ = 0`. -/
def sphereChart (s : Circle) : OpenPartialHomeomorph Sphere (ℂ × ℝ) where
  toFun y := (ratio y, (slope y / s).arg)
  invFun := point s
  source := chartSource s
  target := {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo (-Real.pi) Real.pi}
  map_source' _ hy := ⟨div_ne_zero (pow_ne_zero 3 hy.1) (pow_ne_zero 2 (coords_snd_ne_zero hy)),
    arg_mem_Ioo hy.2⟩
  map_target' _ hq := point_mem s hq.1 hq.2
  left_inv' _ hy := point_ratio_arg hy
  right_inv' _ hq := Prod.ext (ratio_point s hq.1) (arg_slope_point s hq.1 hq.2)
  open_source := isOpen_chartSource s
  open_target := (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd)
  continuousOn_toFun :=
    ((continuous_coords.fst.pow 3).continuousOn.div (continuous_coords.snd.pow 2).continuousOn
      fun _ hy => pow_ne_zero 2 (coords_snd_ne_zero hy)).prodMk fun y hy =>
        ContinuousAt.comp_continuousWithinAt (f := fun y => slope y / s)
          (Complex.continuousAt_arg hy.2)
          ((continuousOn_slope.mono fun _ h => h.1).div_const (s : ℂ) y hy)
  continuousOn_invFun := (continuousOn_point s).mono fun _ h => h.1

/-- The value of the cubic at a multiple of the quotient of the coordinates. -/
theorem cubic_mul_slope {y : Sphere} (h1 : (coords y).1 ≠ 0) (h2 : (coords y).2 ≠ 0) (η : ℂ) :
    cubic (coords y) (η * slope y) = slope y ^ 3 * (η ^ 3 - ratio y * (3 * η - 2)) := by
  conv_lhs => rw [coords_eq_ratio h1 h2]
  unfold cubic
  ring

/-- The function `η ↦ η³ / (3 η - 2)`. -/
def model (η : ℂ) : ℂ :=
  η ^ 3 / (3 * η - 2)

/-- The pair of a point and a root with given coordinates. -/
def pairOf (s : Circle) (q : ℂ × ℝ) : Sphere × ℂ :=
  (point s (model q.1, q.2), q.1 * slope (point s (model q.1, q.2)))

/-- The coordinates of the pairs of a point and a root. -/
def rootsTarget : Set (ℂ × ℝ) :=
  {q | (q.1 ≠ 0 ∧ 3 * q.1 - 2 ≠ 0) ∧ q.2 ∈ Ioo (-Real.pi) Real.pi}

/-- The model function does not vanish there. -/
theorem model_ne_zero {q : ℂ × ℝ} (hq : q ∈ rootsTarget) : model q.1 ≠ 0 :=
  div_ne_zero (pow_ne_zero 3 hq.1.1) hq.1.2

/-- The second entry is a root. -/
theorem cubic_pairOf (s : Circle) {q : ℂ × ℝ} (hq : q ∈ rootsTarget) :
    cubic (coords (pairOf s q).1) (pairOf s q).2 = 0 := by
  have h := point_mem s (q := (model q.1, q.2)) (model_ne_zero hq) hq.2
  have h1 := hq.1.2
  rw [pairOf, cubic_mul_slope h.1 (coords_snd_ne_zero h), ratio_point s (model_ne_zero hq), model,
    div_mul_cancel₀ _ h1, sub_self, mul_zero]

/-- The quotient of the coordinates of a point in the domain is not zero. -/
theorem slope_ne_zero_of_mem {s : Circle} {y : Sphere} (hy : y ∈ chartSource s) : slope y ≠ 0 :=
  fun h => Complex.slitPlane_ne_zero hy.2 (by rw [h, zero_div])

/-- The multiple of the quotient of the coordinates that a root is solves an equation. -/
theorem root_spec {s : Circle} {m : Roots} (hm : proj m ∈ chartSource s) :
    (m.1.2 / slope (proj m) ≠ 0 ∧ 3 * (m.1.2 / slope (proj m)) - 2 ≠ 0) ∧
      model (m.1.2 / slope (proj m)) = ratio (proj m) := by
  have h0 := slope_ne_zero_of_mem hm
  have h2 := coords_snd_ne_zero hm
  have hr : ratio (proj m) ≠ 0 := div_ne_zero (pow_ne_zero 3 hm.1) (pow_ne_zero 2 h2)
  have h := cubic_mul_slope hm.1 h2 (m.1.2 / slope (proj m))
  rw [div_mul_cancel₀ _ h0, show cubic (coords (proj m)) m.1.2 = 0 from m.2, eq_comm, mul_eq_zero,
    or_iff_right (pow_ne_zero 3 h0), sub_eq_zero] at h
  have h3 : 3 * (m.1.2 / slope (proj m)) - 2 ≠ 0 := fun h3 => by
    rw [h3, mul_zero, pow_eq_zero_iff three_ne_zero] at h
    rw [h] at h3
    norm_num at h3
  refine ⟨⟨fun h1 => ?_, h3⟩, ?_⟩
  · rw [h1] at h
    exact hr (by linear_combination h / 2)
  · rw [model, h, mul_div_cancel_right₀ _ h3]

open Classical in
/-- The coordinates of the pairs of a point and a root; the pair `m₀` is a value without meaning. -/
def rootsChart (s : Circle) (m₀ : Roots) : OpenPartialHomeomorph Roots (ℂ × ℝ) where
  toFun m := (m.1.2 / slope (proj m), (slope (proj m) / s).arg)
  invFun q := if h : cubic (coords (pairOf s q).1) (pairOf s q).2 = 0 then ⟨pairOf s q, h⟩ else m₀
  source := proj ⁻¹' chartSource s
  target := rootsTarget
  map_source' _ hm := ⟨(root_spec hm).1, arg_mem_Ioo hm.2⟩
  map_target' q hq := by
    rw [dif_pos (cubic_pairOf s hq)]
    exact point_mem s (q := (model q.1, q.2)) (model_ne_zero hq) hq.2
  left_inv' m hm := by
    have h : pairOf s (m.1.2 / slope (proj m), (slope (proj m) / s).arg) = m.1 := by
      rw [pairOf, (root_spec hm).2, point_ratio_arg hm, div_mul_cancel₀ _ (slope_ne_zero_of_mem hm)]
      rfl
    have h' : cubic (coords (pairOf s (m.1.2 / slope (proj m), (slope (proj m) / s).arg)).1)
        (pairOf s (m.1.2 / slope (proj m), (slope (proj m) / s).arg)).2 = 0 := by
      rw [h]
      exact m.2
    rw [dif_pos h']
    exact Subtype.ext h
  right_inv' q hq := by
    have h := point_mem s (q := (model q.1, q.2)) (model_ne_zero hq) hq.2
    rw [dif_pos (cubic_pairOf s hq)]
    exact Prod.ext (mul_div_cancel_right₀ _ (slope_ne_zero_of_mem h))
      (arg_slope_point s (q := (model q.1, q.2)) (model_ne_zero hq) hq.2)
  open_source := (isOpen_chartSource s).preimage continuous_proj
  open_target := ((isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun ((continuous_const.mul continuous_fst).sub continuous_const)
      continuous_const)).inter (isOpen_Ioo.preimage continuous_snd)
  continuousOn_toFun := by
    have h : ContinuousOn (fun m : Roots => slope (proj m)) (proj ⁻¹' chartSource s) :=
      (continuousOn_slope.mono fun _ h => h.1).comp continuous_proj.continuousOn fun _ h => h
    exact ((continuous_snd.comp continuous_subtype_val).continuousOn.div h fun m hm =>
      slope_ne_zero_of_mem hm).prodMk fun m hm =>
        ContinuousAt.comp_continuousWithinAt (f := fun m => slope (proj m) / s)
          (Complex.continuousAt_arg hm.2) (h.div_const (s : ℂ) m hm)
  continuousOn_invFun := by
    have h1 : ContinuousOn (fun q : ℂ × ℝ => (model q.1, q.2)) rootsTarget :=
      ((continuous_fst.pow 3).continuousOn.div
        ((continuous_const.mul continuous_fst).sub continuous_const).continuousOn
          fun q hq => hq.1.2).prodMk continuous_snd.continuousOn
    have h2 : ContinuousOn (fun q : ℂ × ℝ => point s (model q.1, q.2)) rootsTarget :=
      (continuousOn_point s).comp h1 fun q hq => model_ne_zero hq
    have h3 : ContinuousOn (fun q : ℂ × ℝ => slope (point s (model q.1, q.2))) rootsTarget :=
      continuousOn_slope.comp h2 fun q hq =>
        (point_mem s (q := (model q.1, q.2)) (model_ne_zero hq) hq.2).1
    refine IsInducing.subtypeVal.continuousOn_iff.2
      ((h2.prodMk (continuous_fst.continuousOn.mul h3)).congr fun q hq => ?_)
    rw [Function.comp_apply, dif_pos (cubic_pairOf s hq)]
    rfl

/-! ### The branching indices -/

/-- A coordinate in which the model function less one is a power gives a branching index. -/
theorem hasBranchingChart_proj {η₀ : ℂ} {u : ℂ → ℂ} {u' : ℂ} {k : ℕ} (hk : 0 < k)
    (hu : HasStrictDerivAt u u' η₀) (hu' : u' ≠ 0) (hu0 : u η₀ = 0)
    (hpow : ∀ η, 3 * η - 2 ≠ 0 → model η - 1 = u η ^ k) {m : Roots} (hm : proj m ∈ trefoil)
    (hη : m.1.2 = η₀ * slope (proj m)) : HasBranchingIndex ℝ proj trefoil m k := by
  set φ := (hu.hasStrictFDerivAt_equiv hu').toOpenPartialHomeomorph u with hφ
  have hφsrc : η₀ ∈ φ.source := (hu.hasStrictFDerivAt_equiv hu').mem_toOpenPartialHomeomorph_source
  have hφcoe : ∀ z, φ z = u z := fun z => congrFun
    ((hu.hasStrictFDerivAt_equiv hu').toOpenPartialHomeomorph_coe) z
  have h0 := slope_ne_zero hm
  obtain ⟨s, hs⟩ : ∃ s : Circle, slope (proj m) / s ∈ Complex.slitPlane := by
    have h1 : ‖slope (proj m) / ‖slope (proj m)‖‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
    refine ⟨⟨slope (proj m) / ‖slope (proj m)‖, mem_sphere_zero_iff_norm.2 h1⟩, ?_⟩
    show slope (proj m) / (slope (proj m) / ‖slope (proj m)‖) ∈ Complex.slitPlane
    rw [div_div_cancel₀ h0]
    exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 h0)
  have hsrc : proj m ∈ chartSource s := ⟨coords_fst_ne_zero hm, hs⟩
  set Q := φ.prod (OpenPartialHomeomorph.refl ℝ)
  set Q' := ((Homeomorph.addRight (-1 : ℂ)).prodCongr (Homeomorph.refl ℝ)).toOpenPartialHomeomorph
  have hη' : m.1.2 / slope (proj m) = η₀ := by rw [hη, mul_div_cancel_right₀ _ h0]
  have hQv : ∀ v, Q v = (u v.1, v.2) := fun v => Prod.ext (hφcoe _) rfl
  have hQ'v : ∀ v, Q' v = (v.1 - 1, v.2) := fun v => Prod.ext (sub_eq_add_neg _ _).symm rfl
  refine HasBranchingIndex.of_charts hk (e := (rootsChart s m).trans Q)
    (e' := (sphereChart s).trans Q') ⟨hsrc, ?_, mem_univ _⟩ ?_ (fun y hy => ⟨hy.1, mem_univ _⟩)
    (fun y hy => ?_) fun y hy => ?_
  · show m.1.2 / slope (proj m) ∈ φ.source
    rwa [hη']
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hQv]
    show u (m.1.2 / slope (proj m)) = 0
    rw [hη', hu0]
  · rw [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      Function.comp_apply, hQ'v, hQv]
    obtain ⟨⟨-, h3⟩, h4⟩ := root_spec hy.1
    refine Prod.ext ?_ rfl
    show ratio (proj y) - 1 = u (y.1.2 / slope (proj y)) ^ k
    rw [← hpow _ h3, h4]
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hQ'v]
    show (coords y).1 ^ 3 = (coords y).2 ^ 2 ↔ (coords y).1 ^ 3 / (coords y).2 ^ 2 - 1 = 0
    rw [sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero 2 (coords_snd_ne_zero hy.1))]

/-- A double root has index two. -/
theorem hasBranchingChart_two {m : Roots} (hm : proj m ∈ trefoil) (h : m.1.2 = slope (proj m)) :
    HasBranchingIndex ℝ proj trefoil m 2 := by
  set r : ℂ → ℂ := fun η => (η + 2) / (3 * η - 2)
  have h1 : HasStrictDerivAt r _ 1 := ((hasStrictDerivAt_id (1 : ℂ)).add_const 2).fun_div
    (((hasStrictDerivAt_id (1 : ℂ)).const_mul 3).sub_const 2) (by norm_num)
  have h3 : r 1 ∈ Complex.slitPlane := .inl (by norm_num [r])
  have h2 : HasStrictDerivAt (fun η => (η - 1) * r η ^ ((2 : ℕ) : ℂ)⁻¹) _ 1 :=
    HasStrictDerivAt.mul ((hasStrictDerivAt_id (1 : ℂ)).sub_const 1)
      (h1.cpow_const (c := ((2 : ℕ) : ℂ)⁻¹) h3)
  have hs : ∀ η, (r η ^ ((2 : ℕ) : ℂ)⁻¹) ^ 2 = r η := fun η =>
    Complex.cpow_nat_inv_pow _ two_ne_zero
  refine hasBranchingChart_proj two_pos h2 ?_ (by simp) (fun η hη => ?_) hm
    (h.trans (one_mul _).symm)
  · have : r 1 ^ ((2 : ℕ) : ℂ)⁻¹ ≠ 0 := fun h0 => by
      have := hs 1
      rw [h0] at this
      norm_num [r] at this
    simpa using this
  · rw [mul_pow, hs]
    simp only [model, r]
    rw [div_sub_one hη, ← mul_div_assoc]
    congr 1
    ring

/-- A simple root has index one. -/
theorem hasBranchingChart_one {m : Roots} (hm : proj m ∈ trefoil)
    (h : m.1.2 = -2 * slope (proj m)) : HasBranchingIndex ℝ proj trefoil m 1 := by
  have h1 := (((hasStrictDerivAt_id (-2 : ℂ)).pow 3).fun_div
    (((hasStrictDerivAt_id (-2 : ℂ)).const_mul 3).sub_const 2) (by norm_num)).sub_const 1
  exact hasBranchingChart_proj one_pos h1 (by norm_num) (by norm_num)
    (fun η _ => by simp [model]) hm h

/-- The points over a point correspond to the roots of its cubic. -/
def fibreEquiv (y : Sphere) : proj ⁻¹' {y} ≃ {x : ℂ | cubic (coords y) x = 0} where
  toFun m := ⟨m.1.1.2,
    (congrArg (fun z : Sphere => cubic (coords z) m.1.1.2)
      (show m.1.1.1 = y from m.2)).symm.trans m.1.2⟩
  invFun x := ⟨⟨(y, x), x.2⟩, rfl⟩
  left_inv m := Subtype.ext (Subtype.ext (Prod.ext (Eq.symm m.2) rfl))
  right_inv _ := rfl

/-- **The trefoil.**  The projection of the pairs of a point of the 3-sphere and a root of its cubic
is a threefold covering branched along the trefoil. -/
theorem isThreeFoldModel_proj : IsThreeFoldModel proj trefoil where
  continuous := continuous_proj
  isCoveringMapOn := isCoveringMapOn_proj
  card_fiber y hy := by
    rw [Nat.card_congr (fibreEquiv y), Nat.card_coe_set_eq, ncard, encard_roots hy]
    rfl
  exists_pair y hy := by
    have h : ∀ x, cubic (coords y) x = 0 ↔ x = slope y ∨ x = -2 * slope y := fun x => by
      rw [← mem_singleton_iff (b := -2 * slope y), ← mem_insert_iff, ← roots_eq hy]
      rfl
    refine ⟨⟨(y, slope y), (h _).2 (.inl rfl)⟩, ⟨(y, -2 * slope y), (h _).2 (.inr rfl)⟩,
      fun h1 => slope_ne_zero hy ?_, ?_, hasBranchingChart_two hy rfl, hasBranchingChart_one hy rfl⟩
    · have h2 : slope y = -2 * slope y := congrArg (fun m : Roots => m.1.2) h1
      linear_combination h2 / 3
    · ext m
      refine ⟨fun hm => ?_, ?_⟩
      · obtain ⟨⟨z, x⟩, hx⟩ := m
        obtain rfl : z = y := hm
        rcases (h x).1 hx with rfl | rfl
        exacts [.inl rfl, .inr rfl]
      · rintro (rfl | rfl) <;> rfl

/-! ### The space of the roots -/

/-- The scaled coordinates are at most `2`. -/
theorem norm_coords_le (y : Sphere) : ‖(coords y).1‖ ≤ 2 ∧ ‖(coords y).2‖ ≤ 2 := by
  have h : weightedSize (coords y) 1 = 2 := by
    rw [weightedSize_coords, mem_sphere_zero_iff_norm.1 y.2]
    norm_num
  rw [weightedSize] at h
  generalize ‖(coords y).1‖ = a at *
  generalize ‖(coords y).2‖ = b at *
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

/-- The roots are bounded. -/
theorem norm_root_le {y : Sphere} {x : ℂ} (h : cubic (coords y) x = 0) : ‖x‖ ≤ 11 := by
  obtain ⟨h1, h2⟩ := norm_coords_le y
  have h3 : x ^ 3 + -3 * (coords y).1 * x + 2 * (coords y).2 = 0 := by
    rw [cubic] at h
    linear_combination h
  have h4 := CubicCovering.norm_root_le h3
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_ofNat] at h4
  linarith

/-- The space of the pairs of a point and a root is compact. -/
theorem compactSpace_roots : CompactSpace Roots := by
  have h0 : Continuous fun q : Sphere × ℂ => (coords q.1, q.2) :=
    (continuous_coords.comp continuous_fst).prodMk continuous_snd
  have h1 : IsClosed {q : Sphere × ℂ | cubic (coords q.1) q.2 = 0} :=
    isClosed_singleton.preimage (continuous_cubic.comp h0)
  have h2 : {q : Sphere × ℂ | cubic (coords q.1) q.2 = 0} ⊆ univ ×ˢ closedBall 0 11 :=
    fun q hq => ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_root_le hq)⟩
  exact isCompact_iff_compactSpace.1
    ((isCompact_univ.prod (isCompact_closedBall _ _)).of_isClosed_subset h1 h2)

/-- The space of the pairs of a point and a root is locally connected. -/
theorem locallyConnectedSpace_roots : LocallyConnectedSpace Roots := by
  have := Sphere3.locallyConnectedSpace_sphere
  refine locallyConnectedSpace_iff_connected_subsets.2 fun m N hN => ?_
  by_cases hm : proj m ∈ trefoil
  · obtain ⟨k, -, e, -, -, -, hx, -⟩ : ∃ k, HasBranchingIndex ℝ proj trefoil m k :=
      (isThreeFoldModel_proj.hasBranchingIndex hm).elim (fun h => ⟨2, h⟩) fun h => ⟨1, h⟩
    have h1 := Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx))
      (e.tendsto_symm hx hN)
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨e.symm '' ball (e m) r, ?_, ((convex_ball _ r).isPreconnected).image _
      (e.continuousOn_symm.mono fun q hq => (hrN hq).1), ?_⟩
    · exact (e.symm.isOpen_image_of_subset_source isOpen_ball fun q hq => (hrN hq).1).mem_nhds
        ⟨_, mem_ball_self hr, e.left_inv hx⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (hrN hq).2
  · obtain ⟨V, -, -, hVN, hn⟩ := (isCoveringMapOn_proj _ hm).exists_connectedComponentIn_subset hN
    exact ⟨_, hn, isPreconnected_connectedComponentIn, hVN⟩

/-- The space of the pairs of a point and a root is connected. -/
theorem connectedSpace_roots : ConnectedSpace Roots := by
  set c : ℂ × ℂ → ℂ × ℂ := fun q => (q.2, (3 * q.2 * q.1 - q.1 ^ 3) / 2) with hc
  have hc0 : ∀ q ∈ ({0}ᶜ : Set (ℂ × ℂ)), c q ≠ 0 := fun q hq h => hq <| by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1 : q.2 = 0 := h1
    have h2 : (3 * q.2 * q.1 - q.1 ^ 3) / 2 = 0 := h2
    rw [h1] at h2
    exact Prod.ext (by simpa using h2) h1
  have hcont : Continuous c := by fun_prop
  set f : ℂ × ℂ → Sphere × ℂ := fun q => (rayPoint (c q), rayScale (c q) * q.1)
  have hf : ContinuousOn f {0}ᶜ := (continuousOn_rayPoint.comp hcont.continuousOn hc0).prodMk
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_rayScale.comp hcont.continuousOn hc0)).mul continuous_fst.continuousOn)
  have himg : f '' {0}ᶜ = {q | cubic (coords q.1) q.2 = 0} := by
    ext q
    constructor
    · rintro ⟨q, hq, rfl⟩
      show cubic (coords (rayPoint (c q))) _ = 0
      rw [coe_rayPoint (hc0 q hq), coords_rayVec]
      simp only [cubic, dilate, hc]
      ring
    · intro hq
      have hq' : cubic (coords q.1) q.2 = 0 := hq
      have h1 : c (q.2, (coords q.1).1) = coords q.1 := by
        refine Prod.ext rfl ?_
        simp only [hc]
        rw [cubic] at hq'
        linear_combination - hq' / 2
      refine ⟨(q.2, (coords q.1).1), fun h => coords_ne_zero q.1 ?_, ?_⟩
      · rw [← h1, show (q.2, (coords q.1).1) = 0 from h]
        simp [hc]
      · have h2 : rayScale (coords q.1) = 1 := rayScale_eq (coords_ne_zero q.1) one_pos (by
          rw [weightedSize_coords, mem_sphere_zero_iff_norm.1 q.1.2]
          norm_num)
        refine Prod.ext ?_ ?_
        · show rayPoint (c (q.2, (coords q.1).1)) = q.1
          rw [h1, rayPoint_coords]
        · show (rayScale (c (q.2, (coords q.1).1)) : ℂ) * q.2 = q.2
          rw [h1, h2, Complex.ofReal_one, one_mul]
  have h : IsConnected ({0}ᶜ : Set (ℂ × ℂ)) := isConnected_compl_singleton_of_one_lt_rank (by
    rw [rank_prod', Complex.rank_real_complex]
    norm_num) 0
  exact isConnected_iff_connectedSpace.1 (himg.subst (motive := IsConnected) (h.image f hf))

/-- **The trefoil.**  The projection is a branched covering over the trefoil. -/
theorem isBranchedCoveringOverLink_proj (h : Int.gcd 3 2 = 1) :
    IsBranchedCoveringOverLink (Knot.torusKnot 3 2 h).carrier proj := by
  have := compactSpace_roots
  have := locallyConnectedSpace_roots
  rw [← trefoil_eq]
  exact isThreeFoldModel_proj.isBranchedCoveringOverLink
    (trefoil_eq h ▸ (Knot.torusKnot 3 2 h).isClassicalLink_carrier)

end BranchedCover.TrefoilCubic
