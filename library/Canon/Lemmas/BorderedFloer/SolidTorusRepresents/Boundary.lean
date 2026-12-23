/-
The boundary of the solid torus parametrised by the surface of the pointed matched circle of the
torus.
-/
import Canon.BorderedFloer.BorderedManifold
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Radii
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.BorderedFloer.TorusSurface

/-!
# The solid torus as a bordered manifold

The disc of radius one half is carried onto the round disc of radius `radius` in the square of the
angles, turned by an eighth of a turn and conjugated, and the rest radially onto the rest of the
square, sides to sides.  The orientation of the surface becomes that of the boundary with the
outward normal first.

## Main results

* `BorderedFloer.SolidModel.atAngles`, `BorderedFloer.SolidModel.angles`: polar coordinates.
* `BorderedFloer.SolidModel.boundaryMap`: the parametrisation, and its values on the parts of the
  surface.
* `BorderedFloer.SolidModel.isBorderedManifold`: the solid torus is a bordered manifold.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex ComplexConjugate Filter Module BorderedFloer.PlanarBand
open BorderedFloer.PointedMatchedCircle BorderedFloer.TorusSurface
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace BorderedFloer.SolidModel

/-- The point at the distance `s` from the core over the angles `z`. -/
def atAngles (s : ℝ) (z : ℂ) : SolidModel :=
  point ((s : ℂ) * exp ((z.re : ℂ) * I), exp ((z.im : ℂ) * I))

/-- The angles of a point. -/
def angles (y : SolidModel) : ℂ := ⟨(coe y).1.arg, (coe y).2.arg⟩

/-- The distance in angles of a point off the core from `(1, 1)`. -/
def angleDist (y : SolidModel) : ℝ :=
  torusDist (((‖(coe y).1‖⁻¹ : ℝ) : ℂ) * (coe y).1) (coe y).2

/-- The distance of the wall from the core. -/
def wall (y : SolidModel) : ℝ := 1 - depth (angleDist y)

/-- The pair of a point in polar coordinates. -/
theorem coe_atAngles {s : ℝ} (hs : |s| ≤ 1) (z : ℂ) :
    coe (atAngles s z) = ((s : ℂ) * exp ((z.re : ℂ) * I), exp ((z.im : ℂ) * I)) := by
  refine coe_point ⟨?_, norm_exp_ofReal_mul_I _⟩
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]
  exact hs

/-- Its distance from the core. -/
theorem norm_fst_atAngles {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (z : ℂ) :
    ‖(coe (atAngles s z)).1‖ = s := by
  rw [coe_atAngles (by rwa [abs_of_nonneg h0]), norm_mul, norm_exp_ofReal_mul_I, mul_one,
    norm_real, Real.norm_of_nonneg h0]

/-- Its distance in angles, for angles in the square. -/
theorem angleDist_atAngles {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) {z : ℂ} (hz : side z ≤ π) :
    angleDist (atAngles s z) = ‖z‖ := by
  rw [angleDist, norm_fst_atAngles h0.le h1, coe_atAngles (by rwa [abs_of_pos h0]), ← mul_assoc,
    ← ofReal_mul, inv_mul_cancel₀ h0.ne', ofReal_one, one_mul, torusDist_exp hz]

/-- The angles lie in the square and give the point back. -/
theorem angles_spec (y : SolidModel) :
    side (angles y) ≤ π ∧ atAngles ‖(coe y).1‖ (angles y) = y := by
  refine ⟨max_le (abs_arg_le_pi _) (abs_arg_le_pi _), ?_⟩
  refine isEmbedding_coe.injective ?_
  rw [coe_atAngles (by rw [abs_of_nonneg (norm_nonneg _)]; exact norm_fst y)]
  refine Prod.ext (norm_mul_exp_arg_mul_I _) ?_
  have := norm_mul_exp_arg_mul_I (coe y).2
  rwa [norm_snd, ofReal_one, one_mul] at this

/-- Off the core the distance in angles is the norm of the angles. -/
theorem angleDist_eq {y : SolidModel} (h : (coe y).1 ≠ 0) : angleDist y = ‖angles y‖ := by
  obtain ⟨h1, h2⟩ := angles_spec y
  conv_lhs => rw [← h2]
  exact angleDist_atAngles (norm_pos_iff.2 h) (norm_fst y) h1

/-- Points off the core agree when the distances do and the angles agree modulo full turns. -/
theorem atAngles_eq_iff {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hs' : 0 < s') (hs1' : s' ≤ 1)
    (z z' : ℂ) : atAngles s z = atAngles s' z' ↔
      s = s' ∧ exp ((z.re : ℂ) * I) = exp ((z'.re : ℂ) * I) ∧
        exp ((z.im : ℂ) * I) = exp ((z'.im : ℂ) * I) := by
  refine ⟨fun e => ?_, fun ⟨e1, e2, e3⟩ => by rw [atAngles, atAngles, e1, e2, e3]⟩
  have e1 : s = s' := by
    rw [← norm_fst_atAngles hs.le hs1 z, e, norm_fst_atAngles hs'.le hs1' z']
  have e2 := congrArg coe e
  rw [coe_atAngles (by rwa [abs_of_pos hs]), coe_atAngles (by rwa [abs_of_pos hs']), ← e1,
    Prod.mk.injEq] at e2
  exact ⟨e1, mul_left_cancel₀ (ofReal_ne_zero.2 hs.ne') e2.1, e2.2⟩

/-- Equal exponentials of angles in `[-π, π]`: the angles agree or both are at the ends. -/
theorem exp_eq_cases {x x' : ℝ} (hx : |x| ≤ π) (hx' : |x'| ≤ π)
    (h : exp ((x : ℂ) * I) = exp ((x' : ℂ) * I)) : x = x' ∨ |x| = π ∧ |x'| = π := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have hn' : x = x' + n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  obtain ⟨a1, a2⟩ := abs_le.1 hx
  obtain ⟨b1, b2⟩ := abs_le.1 hx'
  have hl : (-1 : ℤ) ≤ n := by
    have : (-1 : ℝ) ≤ n := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hu : n ≤ 1 := by
    have : (n : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  interval_cases n <;> push_cast at hn'
  · right
    rw [show x = -π by linarith, show x' = π by linarith, abs_neg, abs_of_pos Real.pi_pos]
    simp
  · left; linarith
  · right
    rw [show x = π by linarith, show x' = -π by linarith, abs_neg, abs_of_pos Real.pi_pos]
    simp

/-- Points of the square over one point of the torus agree or both lie on its sides. -/
theorem eq_or_side_eq {z z' : ℂ} (hz : side z ≤ π) (hz' : side z' ≤ π)
    (h1 : exp ((z.re : ℂ) * I) = exp ((z'.re : ℂ) * I))
    (h2 : exp ((z.im : ℂ) * I) = exp ((z'.im : ℂ) * I)) :
    z = z' ∨ side z = π ∧ side z' = π := by
  have a := (le_max_left _ _).trans hz
  have a' := (le_max_left _ _).trans hz'
  have b := (le_max_right _ _).trans hz
  have b' := (le_max_right _ _).trans hz'
  rcases exp_eq_cases a a' h1 with e | ⟨e, e'⟩
  · rcases exp_eq_cases b b' h2 with f | ⟨f, f'⟩
    · exact Or.inl (Complex.ext e f)
    · exact Or.inr ⟨le_antisymm hz (f ▸ le_max_right _ _), le_antisymm hz' (f' ▸ le_max_right _ _)⟩
  · exact Or.inr ⟨le_antisymm hz (e ▸ le_max_left _ _), le_antisymm hz' (e' ▸ le_max_left _ _)⟩

/-! ### The parametrisation -/

/-- The direction in the square of a point of the polygon. -/
def squareDir (z : ℂ) : ℂ := conj z * exp (((π / 4 : ℝ) : ℂ) * I)

/-- The point of the square under a point of the polygon. -/
def toAngles (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 / 2 then ((2 * radius : ℝ) : ℂ) * squareDir z
  else place (squareDir z) (2 * ‖z‖ - 1)

/-- The direction keeps the norm. -/
theorem norm_squareDir (z : ℂ) : ‖squareDir z‖ = ‖z‖ := by
  rw [squareDir, norm_mul, norm_conj, norm_exp_ofReal_mul_I, mul_one]

/-- From half way on the point is in polar coordinates. -/
theorem toAngles_of_le {z : ℂ} (h : 1 / 2 ≤ ‖z‖) :
    toAngles z = place (squareDir z) (2 * ‖z‖ - 1) := by
  unfold toAngles
  split_ifs with h'
  · rw [show 2 * ‖z‖ - 1 = 0 by linarith, place, zero_mul, add_zero, norm_squareDir,
      show ‖z‖ = 1 / 2 by linarith]
    congr 2
    ring
  · rfl

/-- Where the points go. -/
theorem toAngles_spec {z : ℂ} (hz : ‖z‖ ≤ 1) :
    side (toAngles z) ≤ π ∧ (side (toAngles z) = π → ‖z‖ = 1) ∧
      (‖z‖ ≤ 1 / 2 → ‖toAngles z‖ ≤ radius) ∧ (1 / 2 ≤ ‖z‖ → radius ≤ ‖toAngles z‖) ∧
      (‖toAngles z‖ ≤ radius → ‖z‖ ≤ 1 / 2) := by
  have hπ := Real.pi_gt_three
  obtain ⟨hR0, hR1⟩ := radius_mem
  rcases le_or_gt ‖z‖ (1 / 2) with h | h
  · have e : toAngles z = ((2 * radius : ℝ) : ℂ) * squareDir z := if_pos h
    have hn : ‖toAngles z‖ = 2 * radius * ‖z‖ := by
      rw [e, norm_mul, norm_real, Real.norm_of_nonneg (by linarith), norm_squareDir]
    have hle : ‖toAngles z‖ ≤ radius := by rw [hn]; nlinarith
    exact ⟨(side_le_norm _).trans (by linarith), fun e' => by
      linarith [side_le_norm (toAngles z)], fun _ => hle, fun h' => by rw [hn]; nlinarith,
      fun _ => h⟩
  · have hw : squareDir z ≠ 0 := norm_pos_iff.1 (by rw [norm_squareDir]; linarith)
    have hl : 2 * ‖z‖ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨-, g1, g2, g3, g4⟩ := place_spec hw hl
    rw [← toAngles_of_le h.le] at g1 g2 g3 g4
    exact ⟨g2, fun e => by linarith [g3.1 e], fun h' => by linarith, fun _ => g1, fun h' => by
      linarith [g4.1 (le_antisymm h' g1)]⟩

/-- The point of the square determines the point of the polygon. -/
theorem toAngles_inj {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (e : toAngles z = toAngles z') : z = z' := by
  have hdir : ∀ {a b : ℂ}, squareDir a = squareDir b → a = b := fun {a b} h =>
    (starRingEnd ℂ).injective (mul_right_cancel₀ (exp_ne_zero _) h)
  rcases le_or_gt ‖z‖ (1 / 2) with h | h
  · have h' : ‖z'‖ ≤ 1 / 2 :=
      (toAngles_spec hz').2.2.2.2 (e ▸ (toAngles_spec hz).2.2.1 h)
    rw [toAngles, toAngles, if_pos h, if_pos h'] at e
    exact hdir (mul_left_cancel₀ (ofReal_ne_zero.2 (by linarith [radius_mem.1])) e)
  · have h' : 1 / 2 < ‖z'‖ := by
      by_contra h'
      linarith [(toAngles_spec hz).2.2.2.2 (e ▸ (toAngles_spec hz').2.2.1 (not_lt.1 h'))]
    rw [toAngles_of_le h.le, toAngles_of_le h'.le] at e
    have hw : squareDir z ≠ 0 := norm_pos_iff.1 (by rw [norm_squareDir]; linarith)
    have hw' : squareDir z' ≠ 0 := norm_pos_iff.1 (by rw [norm_squareDir]; linarith)
    obtain ⟨el, c, hc, ew⟩ :=
      place_eq hw hw' ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e
    have hn := congrArg (fun v : ℂ => ‖v‖) ew
    simp only [norm_mul, norm_real, norm_squareDir, Real.norm_of_nonneg hc.le] at hn
    have hc1 : c = 1 := mul_right_cancel₀ (by linarith : ‖z‖ ≠ 0)
      (by rw [one_mul, ← hn]; linarith)
    refine hdir ?_
    rw [ew, hc1, ofReal_one, one_mul]

/-- Every point of the square is reached. -/
theorem exists_toAngles {w : ℂ} (hw : side w ≤ π) : ∃ z, ‖z‖ ≤ 1 ∧ toAngles z = w := by
  obtain ⟨hR0, -⟩ := radius_mem
  set u := w * exp (((-(π / 4) : ℝ) : ℂ) * I) with hu
  have hd : ∀ c : ℝ, squareDir ((c : ℂ) * conj u) = (c : ℂ) * w := fun c => by
    rw [squareDir, map_mul, conj_ofReal, conj_conj, hu, mul_assoc, mul_assoc, ← exp_add]
    push_cast
    simp
  rcases le_or_gt ‖w‖ radius with h | h
  · have hn : ‖((1 / (2 * radius) : ℝ) : ℂ) * conj u‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_conj, hu, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    refine ⟨_, hn.trans (by norm_num), ?_⟩
    rw [toAngles, if_pos hn, hd, ← mul_assoc, ← ofReal_mul, mul_one_div_cancel (by positivity),
      ofReal_one, one_mul]
  · obtain ⟨h0, hl, hp⟩ := place_proportion h.le hw
    set l := proportion w
    have hp' := norm_pos_iff.2 h0
    have hn : ‖(((1 + l) / 2 / ‖w‖ : ℝ) : ℂ) * conj u‖ = (1 + l) / 2 := by
      rw [norm_mul, norm_conj, hu, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (div_nonneg (by linarith [hl.1]) hp'.le), div_mul_cancel₀ _ hp'.ne']
    refine ⟨_, hn.le.trans (by linarith [hl.2]), ?_⟩
    rw [toAngles_of_le (by rw [hn]; linarith [hl.1]), hd, hn,
      place_smul (div_pos (by linarith [hl.1]) hp'), show 2 * ((1 + l) / 2) - 1 = l by ring, hp]

/-- The point of the square depends continuously on the point of the polygon. -/
theorem continuous_toAngles : Continuous toAngles := by
  refine continuous_if_le continuous_norm continuous_const (Continuous.continuousOn ?_)
    (fun z hz => ?_) fun z hz => ?_
  · unfold squareDir
    fun_prop
  · have h : squareDir z ≠ 0 := norm_pos_iff.1 (by
      rw [norm_squareDir]
      linarith [show (1 / 2 : ℝ) ≤ ‖z‖ from hz])
    have hc : ContinuousAt (fun z : ℂ => (squareDir z, 2 * ‖z‖ - 1)) z := by
      unfold squareDir
      fun_prop
    exact (ContinuousAt.comp (g := fun y : ℂ × ℝ => place y.1 y.2)
      (f := fun z : ℂ => (squareDir z, 2 * ‖z‖ - 1)) (continuousAt_place h) hc).continuousWithinAt
  · rw [show 2 * ‖z‖ - 1 = 0 by linarith [show ‖z‖ = 1 / 2 from hz], place, zero_mul, add_zero,
      norm_squareDir, show ‖z‖ = 1 / 2 from hz]
    congr 2
    ring

/-- On the boundary circle the point is the scaled square of the surface of the torus circle. -/
theorem toAngles_boundary {z : ℂ} (hz : ‖z‖ = 1) :
    ((toAngles z).re = 2 * π * (squareCoord z).1) ∧
      ((toAngles z).im = 2 * π * (squareCoord z).2) := by
  have h0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact one_pos)
  have hp := abs_add_abs_pos h0
  set k := ‖z‖ / (|z.re| + |z.im|) with hk
  have hk0 : 0 < k := div_pos (by rw [hz]; exact one_pos) hp
  set v : ℂ := ⟨2 * π * (squareCoord z).1, 2 * π * (squareCoord z).2⟩ with hv
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsd : (squareDir z).re = √2 / 2 * (z.re + z.im) ∧
      (squareDir z).im = √2 / 2 * (z.re - z.im) := by
    simp only [squareDir, mul_re, mul_im, conj_re, conj_im, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im, Real.cos_pi_div_four, Real.sin_pi_div_four]
    constructor <;> ring
  have hv' : v = ((π * k * √2 : ℝ) : ℂ) * squareDir z := by
    simp only [hv, squareCoord, toSquare, re_ofReal_mul, im_ofReal_mul, ← hk]
    apply Complex.ext <;> simp only [re_ofReal_mul, im_ofReal_mul, hsd.1, hsd.2]
    · linear_combination (-(π * k * (z.re + z.im) / 2)) * h2
    · linear_combination (-(π * k * (z.re - z.im) / 2)) * h2
  have hside : side v = π := by
    have := abs_squareCoord z
    rw [hz] at this
    rw [hv, side]
    simp only [abs_mul, abs_of_pos Real.pi_pos, abs_two]
    rw [← mul_max_of_nonneg _ _ (by positivity), this]
    ring
  have hR : radius ≤ ‖v‖ := by
    linarith [side_le_norm v, radius_mem.2, Real.pi_gt_three]
  obtain ⟨hv0, hl, hp'⟩ := place_proportion hR hside.le
  have hl1 : proportion v = 1 := (place_spec hv0 hl).2.2.2.1.1 (by rw [hp', hside])
  have e : toAngles z = v := by
    rw [toAngles_of_le (by rw [hz]; norm_num), hz, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      ← place_smul (c := π * k * √2) (by positivity), ← hv', ← hl1, hp']
  rw [e]
  exact ⟨rfl, rfl⟩

/-- The pairs of the pointed matched circle of the solid torus diagram alternate. -/
theorem torusCircle_partner : ∀ p, torusCircle.partner p = p + 2 := by decide

/-- Glued points of the polygon go to one point. -/
theorem atAngles_glued (x y : Metric.closedBall (0 : ℂ) 1) (h : torusCircle.IsGlued x y) :
    atAngles 1 (toAngles x) = atAngles 1 (toAngles y) := by
  obtain ⟨hx, hy⟩ := norm_eq_one_of_isGlued h
  obtain ⟨x1, x2⟩ := toAngles_boundary hx
  obtain ⟨y1, y2⟩ := toAngles_boundary hy
  have key : ∀ a b : ℝ, (a : UnitAddCircle) = b →
      exp (((2 * π * a : ℝ) : ℂ) * I) = exp (((2 * π * b : ℝ) : ℂ) * I) := fun a b e => by
    obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_iff_sub_mem.1 e :
      a - b ∈ AddSubgroup.zmultiples (1 : ℝ))
    simp only [zsmul_eq_mul, mul_one] at hm
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨m, ?_⟩
    rw [show a = b + m by linarith]
    push_cast
    ring
  have e := torusMap_glued torusCircle_partner x y h
  refine (atAngles_eq_iff one_pos le_rfl one_pos le_rfl _ _).2 ⟨rfl, ?_, ?_⟩
  · rw [x1, y1]
    exact key _ _ (congrArg Prod.fst e)
  · rw [x2, y2]
    exact key _ _ (congrArg Prod.snd e)

/-- The parametrisation of the boundary. -/
def boundaryMap : torusCircle.Surface → SolidModel :=
  Quot.lift (fun x => atAngles 1 (toAngles x)) atAngles_glued

/-- The point at a radius and a turn of the polygon. -/
theorem boundaryMap_polar {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    boundaryMap (Surface.polar torusCircle r t) =
      atAngles 1 (toAngles ((r : ℂ) * exp (((2 * π * t : ℝ) : ℂ) * I))) := by
  rw [Surface.polar, dif_pos hr]
  rfl

/-- The parametrisation is an embedding. -/
theorem isEmbedding_boundaryMap : Topology.IsEmbedding boundaryMap := by
  have hc : Continuous boundaryMap := by
    refine continuous_quot_lift _ (continuousOn_univ.1 (continuousOn_point
      (Continuous.continuousOn ?_) fun x _ => ⟨?_, norm_exp_ofReal_mul_I _⟩))
    · have h := continuous_toAngles.comp
        (continuous_subtype_val (p := (· ∈ Metric.closedBall (0 : ℂ) 1)))
      fun_prop
    · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_one]
  have hi : Function.Injective boundaryMap := by
    intro a b
    induction a using Quot.ind with
    | mk x =>
      induction b using Quot.ind with
      | mk y =>
        intro e
        have hx := mem_closedBall_zero_iff.1 x.2
        have hy := mem_closedBall_zero_iff.1 y.2
        obtain ⟨sx, bx, -⟩ := toAngles_spec hx
        obtain ⟨sy, by', -⟩ := toAngles_spec hy
        obtain ⟨-, e1, e2⟩ := (atAngles_eq_iff one_pos le_rfl one_pos le_rfl _ _).1 e
        rcases eq_or_side_eq sx sy e1 e2 with h | ⟨h, h'⟩
        · exact congrArg _ (Subtype.ext (toAngles_inj hx hy h))
        · obtain ⟨x1, x2⟩ := toAngles_boundary (bx h)
          obtain ⟨y1, y2⟩ := toAngles_boundary (by' h')
          rw [x1, y1] at e1
          rw [x2, y2] at e2
          have key : ∀ a b : ℝ, exp (((2 * π * a : ℝ) : ℂ) * I) =
              exp (((2 * π * b : ℝ) : ℂ) * I) → (a : UnitAddCircle) = b := fun a b h => by
            obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
            have hm' : 2 * π * a = 2 * π * b + m * (2 * π) := by
              have := congrArg im hm
              simpa using this
            refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨m, ?_⟩
            simp only [zsmul_eq_mul, mul_one]
            nlinarith [Real.pi_pos]
          exact mk_eq_of_torusMap torusCircle_partner (Prod.ext (key _ _ e1) (key _ _ e2))
  have : CompactSpace torusCircle.Surface := Quot.compactSpace
  exact (hc.isClosedEmbedding hi).isEmbedding

/-- The marked disc goes onto the round disc of the boundary. -/
theorem image_markedDisc : boundaryMap '' Surface.markedDisc torusCircle =
    {y | ‖(coe y).1‖ = 1 ∧ angleDist y ≤ radius} := by
  ext y
  constructor
  · rintro ⟨_, ⟨r, t, hr, rfl⟩, rfl⟩
    rw [boundaryMap_polar ⟨hr.1, by linarith [hr.2]⟩]
    set z := (r : ℂ) * exp (((2 * π * t : ℝ) : ℂ) * I)
    have hn : ‖z‖ = r := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.1]
    obtain ⟨hs, -, hd, -⟩ := toAngles_spec (z := z) (by linarith [hr.2])
    refine ⟨norm_fst_atAngles zero_le_one le_rfl _, ?_⟩
    rw [angleDist_atAngles one_pos le_rfl hs]
    exact hd (by linarith [hr.2])
  · rintro ⟨h1, h2⟩
    obtain ⟨hs, he⟩ := angles_spec y
    rw [angleDist_eq (norm_pos_iff.1 (by rw [h1]; exact one_pos))] at h2
    obtain ⟨z, hz, ez⟩ := exists_toAngles hs
    have hn : ‖z‖ ≤ 1 / 2 := (toAngles_spec hz).2.2.2.2 (ez ▸ h2)
    refine ⟨_, ⟨‖z‖, z.arg / (2 * π), ⟨norm_nonneg _, hn⟩, rfl⟩, ?_⟩
    rw [boundaryMap_polar ⟨norm_nonneg _, hz⟩, mul_div_cancel₀ _ (by positivity),
      norm_mul_exp_arg_mul_I, ez]
    rwa [h1] at he

/-- The rest of the surface goes onto the rest of the boundary. -/
theorem image_markedComplement : boundaryMap '' Surface.markedComplement torusCircle =
    {y | ‖(coe y).1‖ = 1 ∧ radius ≤ angleDist y} := by
  ext y
  constructor
  · rintro ⟨_, ⟨r, t, hr, rfl⟩, rfl⟩
    rw [boundaryMap_polar ⟨by linarith [hr.1], hr.2⟩]
    set z := (r : ℂ) * exp (((2 * π * t : ℝ) : ℂ) * I)
    have hn : ‖z‖ = r := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith [hr.1])]
    obtain ⟨hs, -, -, hd, -⟩ := toAngles_spec (z := z) (by linarith [hr.2])
    refine ⟨norm_fst_atAngles zero_le_one le_rfl _, ?_⟩
    rw [angleDist_atAngles one_pos le_rfl hs]
    exact hd (by linarith [hr.1])
  · rintro ⟨h1, h2⟩
    obtain ⟨hs, he⟩ := angles_spec y
    rw [angleDist_eq (norm_pos_iff.1 (by rw [h1]; exact one_pos))] at h2
    obtain ⟨z, hz, ez⟩ := exists_toAngles hs
    have hn : 1 / 2 ≤ ‖z‖ := by
      by_contra h
      push Not at h
      have e := toAngles z
      have : ‖toAngles z‖ = 2 * radius * ‖z‖ := by
        rw [toAngles, if_pos h.le, norm_mul, norm_real, norm_squareDir,
          Real.norm_of_nonneg (by linarith [radius_mem.1])]
      rw [ez] at this
      nlinarith [radius_mem.1]
    refine ⟨_, ⟨‖z‖, z.arg / (2 * π), ⟨hn, hz⟩, rfl⟩, ?_⟩
    rw [boundaryMap_polar ⟨norm_nonneg _, hz⟩, mul_div_cancel₀ _ (by positivity),
      norm_mul_exp_arg_mul_I, ez]
    rwa [h1] at he

/-- The parametrisation covers the boundary. -/
theorem range_boundaryMap : range boundaryMap = (𝓡∂ 3).boundary SolidModel := by
  rw [boundary_eq]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨a, rfl⟩
    induction a using Quot.ind with
    | mk x => exact norm_fst_atAngles zero_le_one le_rfl _
  · rcases le_total (angleDist y) radius with h | h
    · exact image_subset_range boundaryMap (Surface.markedDisc torusCircle)
        (by rw [image_markedDisc]; exact ⟨hy, h⟩)
    · exact image_subset_range boundaryMap (Surface.markedComplement torusCircle)
        (by rw [image_markedComplement]; exact ⟨hy, h⟩)

/-- The marked circle goes to the round circle, backwards from an eighth of a turn. -/
theorem boundaryMap_markedCircle (t : ℝ) : boundaryMap (Surface.markedCircle torusCircle t) =
    atAngles 1 ((radius : ℂ) * exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I)) := by
  rw [Surface.markedCircle, boundaryMap_polar (by norm_num)]
  congr 1
  rw [toAngles, if_pos (by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]; norm_num),
    squareDir, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_assoc,
    ← exp_add, ← mul_assoc, ← ofReal_mul, show 2 * radius * (1 / 2) = radius by ring]
  congr 2
  push_cast
  ring

/-- Unit vector of the axis of an arc. -/
def axis (i : Fin (2 * 1)) : ℂ := if i = 0 then 1 else I

/-- The cores of the handles go onto the axes outside the round disc. -/
theorem image_handleCore (i : Fin (2 * 1)) :
    boundaryMap '' Surface.handleCore torusCircle i =
      {y | ∃ a : ℝ, radius ≤ |a| ∧ |a| ≤ π ∧ y = atAngles 1 ((a : ℂ) * axis i)} := by
  have hreach : ∀ j : Fin (2 * 1), reach (axis j) = π := fun j => by
    unfold axis
    split_ifs <;> simp [reach, side]
  have hval : ∀ (q : Fin (4 * 1)) (r : ℝ), r ∈ Icc (1 / 2 : ℝ) 1 →
      boundaryMap (Surface.polar torusCircle r (((q : ℝ) + 1 / 2) / (4 * (1 : ℕ)))) =
        atAngles 1 ((((if q = 0 ∨ q = 3 then (1 : ℝ) else -1) *
          (radius + (2 * r - 1) * (π - radius)) : ℝ) : ℂ) * axis (torusCircle.matching q)) := by
    intro q r hr
    have hr0 : 0 < r := by linarith [hr.1]
    set z := (r : ℂ) * exp (((2 * π * (((q : ℝ) + 1 / 2) / (4 * (1 : ℕ))) : ℝ) : ℂ) * I) with hz
    have hn : ‖z‖ = r := by
      rw [hz, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
    rw [boundaryMap_polar ⟨hr0.le, hr.2⟩, ← hz, toAngles_of_le (by rw [hn]; exact hr.1), hn]
    congr 1
    have hdir : squareDir z = (r : ℂ) * exp (((-(q : ℝ) * (π / 2) : ℝ) : ℂ) * I) := by
      rw [squareDir, hz, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I,
        mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    have hu : exp (((-(q : ℝ) * (π / 2) : ℝ) : ℂ) * I) =
        ((if q = 0 ∨ q = 3 then (1 : ℝ) else -1 : ℝ) : ℂ) * axis (torusCircle.matching q) := by
      have e : exp (((-(q : ℝ) * (π / 2) : ℝ) : ℂ) * I) = (-I) ^ (q : ℕ) := by
        rw [show ((-(q : ℝ) * (π / 2) : ℝ) : ℂ) * I = (q : ℕ) * (-(π / 2 * I)) by push_cast; ring,
          exp_nat_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
      rw [e]
      fin_cases q <;> simp [axis, torusCircle, pow_succ]
    have hne : exp (((-(q : ℝ) * (π / 2) : ℝ) : ℂ) * I) ≠ 0 := exp_ne_zero _
    have hside : reach (exp (((-(q : ℝ) * (π / 2) : ℝ) : ℂ) * I)) = π := by
      rw [reach, norm_exp_ofReal_mul_I, mul_one, hu, side]
      split_ifs <;> unfold axis <;> split_ifs <;> simp
    rw [hdir, place_smul hr0, place, hside, norm_exp_ofReal_mul_I, div_one, hu, ← mul_assoc,
      ← ofReal_mul, mul_comm (radius + _)]
  ext y
  constructor
  · rintro ⟨_, ⟨q, r, hq, hr, rfl⟩, rfl⟩
    subst hq
    refine ⟨_, ?_, ?_, hval q r hr⟩
    all_goals
      have hπ := Real.pi_gt_three
      have h0 : 0 ≤ (2 * r - 1) * (π - radius) :=
        mul_nonneg (by linarith [hr.1]) (by linarith [radius_mem.2])
      have h1 : (2 * r - 1) * (π - radius) ≤ π - radius :=
        mul_le_of_le_one_left (by linarith [radius_mem.2]) (by linarith [hr.2])
      split_ifs <;> rw [abs_mul] <;>
        simp only [abs_one, abs_neg, one_mul] <;>
        rw [abs_of_nonneg (by linarith [radius_mem.1])] <;> linarith
  · rintro ⟨a, ha, ha', rfl⟩
    have hπR : 0 < π - radius := by linarith [radius_mem.2, Real.pi_gt_three]
    set r := ((|a| - radius) / (π - radius) + 1) / 2 with hrdef
    have hr : r ∈ Icc (1 / 2 : ℝ) 1 := by
      have h0 : 0 ≤ (|a| - radius) / (π - radius) := div_nonneg (by linarith) hπR.le
      have h1 : (|a| - radius) / (π - radius) ≤ 1 := (div_le_one hπR).2 (by linarith)
      constructor <;> rw [hrdef] <;> linarith
    have hback : radius + (2 * r - 1) * (π - radius) = |a| := by
      rw [hrdef]
      field_simp
      ring
    obtain ⟨q, hq, hsign⟩ : ∃ q : Fin (4 * 1), torusCircle.matching q = i ∧
        (if q = 0 ∨ q = 3 then (1 : ℝ) else -1) * |a| = a := by
      fin_cases i <;> rcases le_total 0 a with h | h
      · exact ⟨0, rfl, by simp [abs_of_nonneg h]⟩
      · exact ⟨2, rfl, by simp [abs_of_nonpos h]⟩
      · exact ⟨3, rfl, by simp [abs_of_nonneg h]⟩
      · exact ⟨1, rfl, by simp [abs_of_nonpos h]⟩
    exact ⟨_, ⟨q, r, hq, hr, rfl⟩, by rw [hval q r hr, hback, hsign, hq]⟩

/-- The centre of the polygon goes to a point with the coordinates of the ray through one. -/
theorem centre_centre : centre (atAngles 1 0) = (some 1, 1) := by
  have h := coe_atAngles (s := 1) (by norm_num) (0 : ℂ)
  have h1 : (coe (atAngles 1 0)).1 = 1 := by simp [h]
  have h2 : angle (atAngles 1 0) = 1 := Circle.ext (by simp [angle, h])
  rw [centre, h2, dif_neg (by simp [h1])]
  refine Prod.ext (congrArg some (Circle.ext ?_)) rfl
  simp [h1]

/-- The chart at the centre on the boundary: the depth and the two angles. -/
theorem chart_atAngles {z : ℂ} (hz : ‖z‖ < 1) :
    atAngles 1 z ∈ (extChartAt (𝓡∂ 3) (atAngles 1 0)).source ∧
      extChartAt (𝓡∂ 3) (atAngles 1 0) (atAngles 1 z) = triple 0 z.re z.im := by
  have hc := coe_atAngles (s := 1) (by norm_num) z
  have hπ := Real.pi_gt_three
  have hre : |z.re| < π := ((abs_re_le_norm z).trans_lt hz).trans (by linarith)
  have him : |z.im| < π := ((abs_im_le_norm z).trans_lt hz).trans (by linarith)
  obtain ⟨a1, a2⟩ := polar_mem_slitPlane one_pos hre
  obtain ⟨b1, b2⟩ := polar_mem_slitPlane one_pos him
  rw [ofReal_one, one_mul] at a1 a2 b1 b2
  have hd : coe (atAngles 1 z) ∈ dom (centre (atAngles 1 0)) := by
    rw [centre_centre, hc]
    exact ⟨by simpa using a1, by simpa using b1⟩
  refine ⟨by rw [extChartAt_source]; exact hd, ?_⟩
  rw [extChartAt_apply _ hd, centre_centre, hc]
  simp [coord, a2, b2]

/-- The standard frame at the centre of the boundary is negative. -/
theorem exists_negative_frame : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
    (TangentSpace (𝓡∂ 3) (atAngles 1 0)),
    (∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
      (EuclideanSpace.single i (if i = 0 then -1 else 1) : EuclideanSpace ℝ (Fin 3))) ∧
    b.orientation ≠ orientation.toFun (atAngles 1 0) := by
  let d : Fin 3 → ℝ := fun i => if i = 0 then -1 else 1
  have hd : ∀ i, IsUnit (d i) := fun i => by
    simp only [d, isUnit_iff_ne_zero]; split_ifs <;> norm_num
  let e : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := (EuclideanSpace.basisFun
      (Fin 3) ℝ).toBasis.isUnitSMul hd
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3)
      (atAngles 1 0)) :=
    e.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : ∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
      (EuclideanSpace.single i (if i = 0 then -1 else 1) : EuclideanSpace ℝ (Fin 3)) := fun i => by
    change e.reindex _ (finCongr finrank_euclideanSpace_fin.symm i) = _
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.isUnitSMul_apply]
    ext j
    fin_cases i <;> fin_cases j <;> simp [d]
  refine ⟨b, hb, fun h => ?_⟩
  have h' := (orientation_eq_iff _ b).1 h
  have hX : coord (centre (atAngles 1 0)) (coe (atAngles 1 0)) = triple 0 0 0 := by
    rw [centre_centre, coe_atAngles (by norm_num)]
    simp [coord]
  have hcol : (fun i : Fin 3 => tangentCoords (coe (atAngles 1 0)).2
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe (atAngles 1 0)
        (b (i.cast finrank_euclideanSpace_fin.symm)))) =
      ![triple 0 1 0, triple 1 0 0, triple 0 0 1] := by
    funext i
    rw [hb, (hasMFDerivAt_coe _).1.mfderiv, hX, centre_centre, coe_atAngles (by norm_num)]
    change tangentCoords _ (fderiv ℝ (param (some 1, 1)) (triple 0 0 0) _) = _
    rw [fderiv_param]
    ext j
    fin_cases i <;> fin_cases j <;> simp [tangentCoords, triple]
  rw [hcol, Basis.det_apply, Matrix.det_fin_three] at h'
  simp [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, triple] at h'
  linarith

/-- **The solid torus is a bordered manifold** over the pointed matched circle of the torus. -/
theorem isBorderedManifold : IsBorderedManifold torusCircle orientation boundaryMap := by
  refine ⟨inferInstance, inferInstance, ⟨isEmbedding_boundaryMap, range_boundaryMap⟩, ?_⟩
  have h0 : boundaryMap (Surface.polar torusCircle 0 0) = atAngles 1 0 := by
    rw [boundaryMap_polar (by norm_num)]
    simp [toAngles, squareDir]
  unfold PreservesBoundaryOrientation
  dsimp only
  rw [h0]
  obtain ⟨b, hb, hbo⟩ := exists_negative_frame
  refine ⟨b, -1, hb, ⟨fun h => absurd h (by decide), fun h => absurd h hbo⟩, 1 / 2, by norm_num,
    fun r hr => ?_⟩
  have hval : ∀ t : ℝ, boundaryMap (Surface.polar torusCircle r t) =
      atAngles 1 (((2 * radius * r : ℝ) : ℂ) * exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I)) :=
          fun t => by
    rw [boundaryMap_polar ⟨hr.1.le, by linarith [hr.2]⟩]
    congr 1
    rw [toAngles, if_pos (by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2.le), squareDir, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I,
      mul_assoc, ← exp_add, ← mul_assoc, ← ofReal_mul]
    congr 2
    push_cast
    ring
  have hsmall : ∀ t : ℝ,
      ‖((2 * radius * r : ℝ) : ℂ) * exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I)‖ < 1 := fun t => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg
      (mul_nonneg (by linarith [radius_mem.1]) hr.1.le)]
    nlinarith [radius_mem.1, radius_mem.2, hr.1, hr.2]
  refine ⟨fun t => by rw [hval]; exact (chart_atAngles (hsmall t)).1,
    fun t => π / 4 - 2 * π * t, by fun_prop, by push_cast; ring, fun t _ => ?_⟩
  set v := extChartAt (𝓡∂ 3) (atAngles 1 0) (boundaryMap (Surface.polar torusCircle r t)) -
    extChartAt (𝓡∂ 3) (atAngles 1 0) (atAngles 1 0) with hvdef
  have hv : (⟨v 1, v 2⟩ : ℂ) =
      ((2 * radius * r : ℝ) : ℂ) * exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I) := by
    simp only [hvdef, hval, (chart_atAngles (hsmall t)).2,
      (chart_atAngles (z := 0) (by simp)).2]
    apply Complex.ext <;> simp [triple]
  have hpos : 0 < 2 * radius * r := mul_pos (by linarith [radius_mem.1]) hr.1
  refine ⟨by rw [hv]; exact mul_ne_zero (ofReal_ne_zero.2 hpos.ne') (exp_ne_zero _), ?_⟩
  rw [hv, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hpos.le]

end BorderedFloer.SolidModel
