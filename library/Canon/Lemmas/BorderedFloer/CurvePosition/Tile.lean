/-
A smooth map of the square onto the ideal square of the Klein model.
-/
import Canon.BorderedFloer.IntersectionFloer
import Canon.Lemmas.BorderedFloer.CurvePosition.Lorentz
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Straightening the seams of the ideal square

In the coordinates `(u, v) ∈ [-1, 1]²` of a square of the punctured torus the identity maps the
square onto the ideal square of the Klein model, but it does not fit smoothly with the
translates at the sides.  Near each side we push along the rays from its midpoint; the result
`straighten` is smooth, has positive Jacobian, is a bijection of the square without its corners
that is the identity on the boundary, and satisfies the gluing law with the boost of that side.

## Main definitions

* `BorderedFloer.CurvePosition.act`: the action of the free group in the Klein model.
* `BorderedFloer.CurvePosition.straighten`: the map of the square.

## Main results

* `BorderedFloer.CurvePosition.straighten_glue_right`,
  `BorderedFloer.CurvePosition.straighten_glue_top`: the gluing laws.
* `BorderedFloer.CurvePosition.straighten_bijOn`: bijectivity.
* `BorderedFloer.CurvePosition.exists_hasFDerivAt_straighten`: positive Jacobian.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

/-- The point of the affine chart with the given vector. -/
def pr (x : Space) : ℝ × ℝ :=
  x.1⁻¹ • x.2

/-- The action of the free group on the Klein model. -/
def act (g : FreeGroup (Fin 2)) (p : ℝ × ℝ) : ℝ × ℝ :=
  pr (boost g (1, p))

/-- The Klein model: the open disc of radius `√2`. -/
def disc : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 < 2}

/-- A point lies in the disc exactly when its vector is timelike. -/
theorem mem_disc_iff {p : ℝ × ℝ} : p ∈ disc ↔ Timelike (1, p) := by
  simp only [disc, mem_ofPred_eq, Timelike, form]
  constructor
  · intro h; exact ⟨one_pos, by nlinarith⟩
  · rintro ⟨-, h⟩; nlinarith

/-- The projection does not see positive multiples. -/
theorem pr_smul {a : ℝ} (ha : a ≠ 0) (x : Space) : pr (a • x) = pr x := by
  simp only [pr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
  congr 1
  field_simp

/-- A vector with positive time is a multiple of its projection. -/
theorem smul_pr {x : Space} (hx : x.1 ≠ 0) : x.1 • ((1, pr x) : Space) = x := by
  simp [pr, Prod.smul_mk, smul_smul, hx]

/-- The projection of a timelike vector is in the disc. -/
theorem pr_mem_disc {x : Space} (hx : Timelike x) : pr x ∈ disc := by
  rw [mem_disc_iff]
  refine ⟨one_pos, ?_⟩
  have h := hx.2
  rw [← smul_pr hx.1.ne', form_smul_left, form_smul_right, ← mul_assoc] at h
  exact pos_of_mul_pos_right h (mul_self_nonneg _)

/-- The disc is preserved. -/
theorem act_mem_disc (g : FreeGroup (Fin 2)) {p : ℝ × ℝ} (hp : p ∈ disc) : act g p ∈ disc :=
  pr_mem_disc (timelike_boost g (mem_disc_iff.1 hp))

/-- The neutral element acts trivially. -/
@[simp] theorem act_one (p : ℝ × ℝ) : act 1 p = p := by simp [act, pr]

/-- The projection commutes with the action. -/
theorem act_pr {g : FreeGroup (Fin 2)} {x : Space} (hx : x.1 ≠ 0) :
    act g (pr x) = pr (boost g x) := by
  conv_rhs => rw [← smul_pr hx, map_smul, pr_smul hx]
  rfl

/-- The action composes. -/
theorem act_mul (g h : FreeGroup (Fin 2)) {p : ℝ × ℝ} (hp : p ∈ disc) :
    act (g * h) p = act g (act h p) := by
  have ht := timelike_boost h (mem_disc_iff.1 hp)
  rw [show act g (act h p) = act g (pr (boost h (1, p))) from rfl, act_pr ht.1.ne',
    ← boost_mul_apply]
  rfl

/-- The boost of the right side in the Klein model. -/
theorem act_of_zero (p : ℝ × ℝ) :
    act (FreeGroup.of 0) p = ((4 + 3 * p.1) / (3 + 2 * p.1), p.2 / (3 + 2 * p.1)) := by
  simp [act, boost, pr, gen_zero_apply, div_eq_inv_mul, mul_add, mul_comm]

/-- The boost of the top side in the Klein model. -/
theorem act_of_one (p : ℝ × ℝ) :
    act (FreeGroup.of 1) p = (p.1 / (3 + 2 * p.2), (4 + 3 * p.2) / (3 + 2 * p.2)) := by
  simp [act, boost, pr, gen_one_apply, div_eq_inv_mul, mul_add, mul_comm]

/-! ### The profile of the band -/

/-- The profile: one up to `-1`, zero from `1` on. -/
def fade (z : ℝ) : ℝ :=
  smoothTransition ((1 - z) / 2)

/-- The profile vanishes from one on. -/
theorem fade_eq_zero {z : ℝ} (h : 1 ≤ z) : fade z = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The profile is one up to minus one. -/
theorem fade_eq_one {z : ℝ} (h : z ≤ -1) : fade z = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The profile lies between zero and one. -/
theorem fade_mem_Icc (z : ℝ) : fade z ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The profile is symmetric about its middle. -/
theorem fade_neg (z : ℝ) : fade (-z) = 1 - fade z := by
  have e : (1 - -z) / 2 = 1 - (1 - z) / 2 := by ring
  rw [fade, fade, e, smoothTransition, smoothTransition, sub_sub_cancel,
    eq_sub_iff_add_eq, add_comm (expNegInvGlue (1 - (1 - z) / 2)), ← add_div,
    add_comm (expNegInvGlue (1 - (1 - z) / 2)), div_self]
  exact (smoothTransition.pos_denom _).ne'

/-- The profile is smooth. -/
theorem contDiff_fade : ContDiff ℝ ∞ fade :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2)

/-- Outside `[-1, 1]` the slope of the profile vanishes. -/
theorem deriv_fade_eq_zero {z : ℝ} (h : 1 < |z|) : deriv fade z = 0 := by
  rcases lt_abs.1 h with h | h
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      ((eventually_gt_nhds h).mono fun y hy => fade_eq_zero hy.le), deriv_const]
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
      ((eventually_lt_nhds (show z < -1 by linarith)).mono fun y hy => fade_eq_one hy.le),
      deriv_const]

/-- A bound for the slope of the profile. -/
theorem exists_bound_deriv_fade : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |deriv fade z| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_fade.continuous_deriv (by norm_num)).continuousOn (s := Icc (-1 : ℝ) 1)
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  rcases le_or_gt |z| 1 with h | h
  · exact le_max_of_le_left (by simpa using hM z (abs_le.1 h))
  · simp [deriv_fade_eq_zero h]

/-- The chosen bound for the slope of the profile. -/
def slopeBound : ℝ :=
  exists_bound_deriv_fade.choose

/-- The width of a band in the middle of a side. -/
def widthScale : ℝ :=
  1 / (8 * (slopeBound + 1))

/-- The width of the band. -/
def width (v : ℝ) : ℝ :=
  widthScale * (1 - v ^ 2)

/-- The scale of the width is positive and small. -/
theorem widthScale_pos : 0 < widthScale ∧ widthScale ≤ 1 / 8 ∧
    ∀ z, widthScale * |deriv fade z| ≤ 1 / 8 := by
  obtain ⟨h0, hM⟩ := exists_bound_deriv_fade.choose_spec
  have h1 : 0 < slopeBound + 1 := by
    have : 0 ≤ slopeBound := h0
    linarith
  refine ⟨by unfold widthScale; positivity, ?_, fun z => ?_⟩
  · unfold widthScale
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show 0 ≤ slopeBound from h0]
  · unfold widthScale
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith [show |deriv fade z| ≤ slopeBound from hM z]

/-- The width is positive between the corners. -/
theorem width_pos {v : ℝ} (h : |v| < 1) : 0 < width v :=
  mul_pos widthScale_pos.1 (by nlinarith [abs_lt.1 h, (abs_lt.1 h).1, (abs_lt.1 h).2])

/-- The width is small against the distance to the corners. -/
theorem width_lt {v : ℝ} (h : |v| < 1) : width v < 1 - |v| := by
  obtain ⟨h0, h1, -⟩ := widthScale_pos
  have h2 : 0 ≤ |v| := abs_nonneg v
  rw [width, ← sq_abs v]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 - |v| ^ 2 by nlinarith)]

/-- The push in the band at signed distance `d` from a side and position `v` along it. -/
def band (d v : ℝ) : ℝ :=
  if |v| < 1 then d * fade (d / width v) else 0

/-- The band is empty far from the side. -/
theorem band_eq_zero {d v : ℝ} (h : |v| < 1 → width v ≤ d) : band d v = 0 := by
  unfold band
  split_ifs with hv
  · rw [fade_eq_zero (by rw [le_div_iff₀ (width_pos hv)]; linarith [h hv]), mul_zero]
  · rfl

/-- The push is at most an eighth. -/
theorem band_le (d v : ℝ) : band d v ≤ 1 / 8 := by
  unfold band
  split_ifs with hv
  · obtain ⟨h0, h1⟩ := fade_mem_Icc (d / width v)
    rcases le_or_gt (width v) d with h | h
    · rw [fade_eq_zero (by rw [le_div_iff₀ (width_pos hv)]; linarith)]; norm_num
    · have hw : width v ≤ 1 / 8 := by
        obtain ⟨a, b, -⟩ := widthScale_pos
        unfold width
        nlinarith [sq_nonneg v]
      rcases le_or_gt d 0 with h' | h'
      · nlinarith
      · nlinarith
  · norm_num

/-- The factor of the push. -/
def stretch (d v : ℝ) : ℝ :=
  (1 - 2 * band d v)⁻¹

/-- The factor is positive. -/
theorem stretch_pos (d v : ℝ) : 0 < stretch d v :=
  inv_pos.2 (by linarith [band_le d v])

/-- The push is smooth between the lines through the corners. -/
theorem contDiffAt_band {d v : ℝ} (h : |v| < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => band p.1 p.2) (d, v) := by
  have hev : (fun p : ℝ × ℝ => band p.1 p.2) =ᶠ[𝓝 (d, v)]
      fun p => p.1 * fade (p.1 / width p.2) := by
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (show (d, v) ∈ {p : ℝ × ℝ | |p.2| < 1} from h)] with p hp
    rw [band, if_pos hp]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => width p.2 := by unfold width; fun_prop
  exact contDiffAt_fst.mul
    (contDiff_fade.contDiffAt.comp _ (contDiffAt_fst.div hw.contDiffAt (width_pos h).ne'))

/-- The numerator of the derivative of the pushed radius. -/
def radialNum (d v : ℝ) : ℝ :=
  1 + 2 * d * deriv fade (d / width v) * (d / width v) * ((1 + v ^ 2) / (1 - v ^ 2))

/-- The pushed radius increases. -/
theorem radialNum_pos {d v : ℝ} (h : |v| < 1) : 0 < radialNum d v := by
  set z := d / width v with hz
  rcases le_or_gt |z| 1 with hz1 | hz1
  · have hw := width_pos h
    have hd : |d| ≤ width v := by
      rw [hz, abs_div, abs_of_pos hw, div_le_one hw] at hz1
      exact hz1
    have hv2 : 0 < 1 - v ^ 2 := by nlinarith [(abs_lt.1 h).1, (abs_lt.1 h).2]
    have key : |d * deriv fade z * z * ((1 + v ^ 2) / (1 - v ^ 2))| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < (1 + v ^ 2) / (1 - v ^ 2) by positivity)]
      calc |d| * |deriv fade z| * |z| * ((1 + v ^ 2) / (1 - v ^ 2))
          ≤ width v * |deriv fade z| * 1 * ((1 + v ^ 2) / (1 - v ^ 2)) := by gcongr
        _ = widthScale * |deriv fade z| * (1 + v ^ 2) := by
            rw [width]; field_simp
        _ ≤ 1 / 8 * 2 := by
            gcongr
            · exact widthScale_pos.2.2 z
            · nlinarith [(abs_lt.1 h).1, (abs_lt.1 h).2]
        _ = 1 / 4 := by norm_num
    rw [radialNum]
    have := (abs_le.1 key).1
    nlinarith
  · rw [radialNum, deriv_fade_eq_zero hz1]
    norm_num

/-- The derivative of the pushed radius along a ray from the midpoint of a side. -/
theorem hasDerivAt_ray (d v : ℝ) {s : ℝ} (h : |s * v| < 1) :
    HasDerivAt (fun s => s * stretch (s * d) (s * v))
      (radialNum (s * d) (s * v) * stretch (s * d) (s * v) ^ 2) s := by
  have hv2 : 0 < 1 - (s * v) ^ 2 := by nlinarith [(abs_lt.1 h).1, (abs_lt.1 h).2]
  have hw : width (s * v) ≠ 0 := (width_pos h).ne'
  have h0 : widthScale ≠ 0 := widthScale_pos.1.ne'
  have hD : HasDerivAt (fun x : ℝ => x * d) d s := by simpa using (hasDerivAt_id s).mul_const d
  have hW : HasDerivAt (fun x : ℝ => width (x * v)) (-2 * widthScale * (s * v) * v) s := by
    have := ((((hasDerivAt_id s).mul_const v).fun_pow 2).const_sub 1).const_mul widthScale
    simpa [width, mul_comm, mul_left_comm, mul_assoc] using this
  have hZ := hD.fun_div hW hw
  have hF := ((contDiff_fade.differentiable (by norm_num)) (s * d / width (s * v))).hasDerivAt
  have hB : HasDerivAt (fun x : ℝ => x * d * fade (x * d / width (x * v)))
      (d * fade (s * d / width (s * v)) + d * deriv fade (s * d / width (s * v)) *
        (s * d / width (s * v)) * ((1 + (s * v) ^ 2) / (1 - (s * v) ^ 2))) s := by
    refine (hD.mul (hF.comp s hZ)).congr_deriv ?_
    simp only [Function.comp_def, width]
    field_simp
    ring
  have hev : (fun x => x * stretch (x * d) (x * v)) =ᶠ[𝓝 s]
      fun x => x * (1 - 2 * (x * d * fade (x * d / width (x * v))))⁻¹ := by
    filter_upwards [(isOpen_lt (continuous_id.mul continuous_const).abs continuous_const).mem_nhds
      (show s ∈ {x : ℝ | |x * v| < 1} from h)] with x hx
    rw [stretch, band, if_pos (show |x * v| < 1 from hx)]
  have hb : band (s * d) (s * v) = s * d * fade (s * d / width (s * v)) := if_pos h
  have hne : 1 - 2 * (s * d * fade (s * d / width (s * v))) ≠ 0 := by
    rw [← hb]
    linarith [band_le (s * d) (s * v)]
  refine (((hasDerivAt_id s).mul ((hB.const_mul 2).const_sub 1 |>.fun_inv hne)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [stretch, hb, radialNum]
  simp only [id]
  generalize deriv fade (s * d / width (s * v)) = f'
  generalize fade (s * d / width (s * v)) = f at hne ⊢
  generalize (1 + (s * v) ^ 2) / (1 - (s * v) ^ 2) = r
  generalize s * d / width (s * v) = z
  generalize hE : 1 - 2 * (s * d * f) = E at hne ⊢
  field_simp
  rw [← hE]
  ring

/-! ### The rhombus of the right side -/

/-- The rhombus around the right side. -/
def rhombus : Set (ℝ × ℝ) :=
  {p | |1 - p.1| + |p.2| < 1}

/-- The push along the rays from the midpoint of the right side. -/
def sidePush (p : ℝ × ℝ) : ℝ × ℝ :=
  (stretch (1 - p.1) p.2 - 1) • (p - (1, 0))

/-- The map near the right side. -/
def sideMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 + stretch (1 - p.1) p.2 * (p.1 - 1), stretch (1 - p.1) p.2 * p.2)

/-- The map near the side is the identity plus the push. -/
theorem add_sidePush (p : ℝ × ℝ) : p + sidePush p = sideMap p := by
  obtain ⟨a, b⟩ := p
  simp [sidePush, sideMap, Prod.ext_iff]
  constructor <;> ring

/-- The rhombus is open. -/
theorem isOpen_rhombus : IsOpen rhombus :=
  isOpen_lt ((continuous_const.sub continuous_fst).abs.add continuous_snd.abs) continuous_const

/-- The rotation of the square by a quarter turn. -/
def rot (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, p.1)

/-- The map of the square. -/
def straighten (p : ℝ × ℝ) : ℝ × ℝ :=
  p + sidePush p + rot (sidePush (rot (rot (rot p)))) + rot (rot (sidePush (rot (rot p)))) +
    rot (rot (rot (sidePush (rot p))))

/-- The map commutes with the quarter turn. -/
theorem straighten_rot (p : ℝ × ℝ) : straighten (rot p) = rot (straighten p) := by
  obtain ⟨a, b⟩ := p
  simp [straighten, rot, Prod.ext_iff]
  constructor <;> ring

/-- The map commutes with every power of the quarter turn. -/
theorem straighten_iterate_rot (n : ℕ) (p : ℝ × ℝ) :
    straighten (rot^[n] p) = rot^[n] (straighten p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', straighten_rot, ih]

/-- Four quarter turns are the identity. -/
theorem iterate_rot_four (p : ℝ × ℝ) : rot^[4] p = p := by
  simp [rot]

/-- Near the right side only the push of that side acts. -/
theorem straighten_of_mem_rhombus {p : ℝ × ℝ} (hp : p ∈ rhombus) : straighten p = sideMap p := by
  obtain ⟨a, b⟩ := p
  simp only [rhombus, mem_ofPred_eq] at hp
  have ha := abs_nonneg (1 - a)
  have hb := abs_nonneg b
  have h1 : band (1 + b) a = 0 := band_eq_zero fun h => by
    have := width_lt h
    linarith [le_abs_self (1 - a), neg_abs_le b, le_abs_self a]
  have h2 : band (1 - b) (-a) = 0 := band_eq_zero fun h => by
    have := width_lt h
    rw [abs_neg] at this
    linarith [le_abs_self (1 - a), le_abs_self b, le_abs_self a]
  have h3 : band (1 + a) (-b) = 0 := band_eq_zero fun h => by
    have := width_lt h
    rw [abs_neg] at this
    linarith [le_abs_self (1 - a)]
  rw [← add_sidePush]
  simp [straighten, sidePush, rot, stretch, h1, h2, h3]

/-- The factor is smooth near the side. -/
theorem contDiffAt_stretch {p : ℝ × ℝ} (hp : |p.2| < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => stretch (1 - p.1) p.2) p := by
  have h := (contDiffAt_band (d := 1 - p.1) hp).comp p
    ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd)
  exact ((contDiffAt_const.sub (contDiffAt_const.mul h)).inv
    (by simp only [Function.comp_apply]; linarith [band_le (1 - p.1) p.2]))

/-- The map is smooth near the side. -/
theorem contDiffAt_sideMap {p : ℝ × ℝ} (hp : |p.2| < 1) : ContDiffAt ℝ ∞ sideMap p :=
  (contDiffAt_const.add ((contDiffAt_stretch hp).mul (contDiffAt_fst.sub contDiffAt_const))).prodMk
    ((contDiffAt_stretch hp).mul contDiffAt_snd)

/-- Linear maps of the plane multiply the determinant. -/
theorem cross_map (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v w : ℝ × ℝ) :
    cross (L v) (L w) = cross (L (1, 0)) (L (0, 1)) * cross v w := by
  have e : ∀ u : ℝ × ℝ, L u = u.1 • L (1, 0) + u.2 • L (0, 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [e v, e w]
  simp [cross]
  ring

/-- The map has positive Jacobian near the side. -/
theorem exists_hasFDerivAt_sideMap {p : ℝ × ℝ} (hp : |p.2| < 1) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt sideMap L p ∧ 0 < cross (L (1, 0)) (L (0, 1)) := by
  have hc := ((contDiffAt_stretch hp).differentiableAt (by norm_num)).hasFDerivAt
  set D := fderiv ℝ (fun p : ℝ × ℝ => stretch (1 - p.1) p.2) p
  have hA := (hc.mul ((hasFDerivAt_fst (p := p)).sub_const 1)).const_add 1
  have hB := hc.mul (hasFDerivAt_snd (p := p))
  refine ⟨_, hA.prodMk hB, ?_⟩
  have h₁ : HasDerivAt (fun s : ℝ => s * (1 - p.1)) (1 - p.1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (1 - p.1)
  have h₂ : HasDerivAt (fun s : ℝ => s * p.2) p.2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const p.2
  have hline : HasDerivAt (fun s : ℝ => ((1 : ℝ) - s * (1 - p.1), s * p.2))
      (-(1 - p.1), p.2) 1 :=
    (h₁.const_sub 1).prodMk h₂
  have hp1 : (fun s : ℝ => ((1 : ℝ) - s * (1 - p.1), s * p.2)) 1 = p := by simp
  have hcs := (hasDerivAt_id (1 : ℝ)).mul ((hp1.symm ▸ hc).comp_hasDerivAt 1 hline)
  have hray := hasDerivAt_ray (1 - p.1) p.2 (s := 1) (by simpa using hp)
  have e := hray.unique (hcs.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp [sub_sub_cancel]))
  have hsplit : D (-(1 - p.1), p.2) = (p.1 - 1) * D (1, 0) + p.2 * D (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  simp only [id, Function.comp_apply, one_mul, sub_sub_cancel, hsplit] at e
  have hpos : 0 < stretch (1 - p.1) p.2 * (radialNum (1 - p.1) p.2 * stretch (1 - p.1) p.2 ^ 2) :=
    mul_pos (stretch_pos _ _) (mul_pos (radialNum_pos hp) (pow_pos (stretch_pos _ _) 2))
  rw [e] at hpos
  simp [cross]
  linarith

/-- On the closed half of the rhombus inside the square the push moves along rays outwards, as a
bijection that fixes the side. -/
theorem sideMap_bijOn :
    BijOn sideMap (rhombus ∩ {p | p.1 ≤ 1}) (rhombus ∩ {p | p.1 ≤ 1}) ∧
      ∀ v, sideMap (1, v) = (1, v) := by
  have hfix : ∀ v, sideMap (1, v) = (1, v) := fun v => by
    simp [sideMap, stretch, band]
  refine ⟨?_, hfix⟩
  have hmono : ∀ d v : ℝ, 0 < d → d + |v| = 1 →
      StrictMonoOn (fun s => s * stretch (s * d) (s * v)) (Icc 0 1) ∧
        ContinuousOn (fun s => s * stretch (s * d) (s * v)) (Icc 0 1) ∧ stretch d v = 1 := by
    intro d v hd hdv
    have hs : ∀ s ∈ Icc (0 : ℝ) 1, |s * v| < 1 := fun s hs => by
      rw [abs_mul, abs_of_nonneg hs.1]
      nlinarith [abs_nonneg v, hs.2]
    have hcont : ContinuousOn (fun s => s * stretch (s * d) (s * v)) (Icc 0 1) := fun s h =>
      (hasDerivAt_ray d v (hs s h)).continuousAt.continuousWithinAt
    refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont fun s h => ?_, hcont, ?_⟩
    · have h' := hs s (interior_subset h)
      rw [(hasDerivAt_ray d v h').deriv]
      exact mul_pos (radialNum_pos h') (pow_pos (stretch_pos _ _) 2)
    · have hv : |v| < 1 := by linarith
      rw [stretch, band_eq_zero fun _ => by linarith [width_lt hv]]
      simp
  have hnorm : ∀ p ∈ rhombus ∩ {p : ℝ × ℝ | p.1 ≤ 1}, p.1 = 1 ∨ ∃ r d v : ℝ, r ∈ Ioo 0 1 ∧
      0 < d ∧ d + |v| = 1 ∧ p = (1 - r * d, r * v) := by
    rintro ⟨a, b⟩ ⟨hp, ha⟩
    simp only [rhombus, mem_ofPred_eq] at hp ha
    rcases ha.eq_or_lt with rfl | ha
    · exact Or.inl rfl
    · rw [abs_of_pos (sub_pos.2 ha)] at hp
      set r := 1 - a + |b|
      have hr : 0 < r := by
        have := abs_nonneg b
        simp only [r]
        linarith
      refine Or.inr ⟨r, (1 - a) / r, b / r, ⟨hr, hp⟩, div_pos (by linarith) hr, ?_, ?_⟩
      · rw [abs_div, abs_of_pos hr, ← add_div, div_self hr.ne']
      · rw [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne', sub_sub_cancel]
  have hmap : ∀ r d v : ℝ, sideMap (1 - r * d, r * v) =
      (1 - r * stretch (r * d) (r * v) * d, r * stretch (r * d) (r * v) * v) := fun r d v => by
    simp [sideMap]
    constructor <;> ring
  have hin : ∀ r d v : ℝ, r ∈ Ioo 0 1 → 0 < d → d + |v| = 1 →
      sideMap (1 - r * d, r * v) ∈ rhombus ∩ {p : ℝ × ℝ | p.1 ≤ 1} := by
    intro r d v hr hd hdv
    obtain ⟨hm, -, h1⟩ := hmono d v hd hdv
    have hlt := hm (Ioo_subset_Icc_self hr) (right_mem_Icc.2 zero_le_one) hr.2
    simp [h1] at hlt
    have hpos : 0 < r * stretch (r * d) (r * v) := mul_pos hr.1 (stretch_pos _ _)
    rw [hmap]
    refine ⟨?_, ?_⟩
    · simp only [rhombus, mem_ofPred_eq, sub_sub_cancel]
      rw [abs_of_pos (mul_pos hpos hd), abs_mul, abs_of_pos hpos]
      nlinarith
    · simp only [mem_ofPred_eq]
      nlinarith
  refine ⟨fun p hp => ?_, fun p hp q hq e => ?_, fun q hq => ?_⟩
  · rcases hnorm p hp with h | ⟨r, d, v, hr, hd, hdv, rfl⟩
    · obtain ⟨a, b⟩ := p
      obtain rfl : a = 1 := h
      rwa [hfix]
    · exact hin r d v hr hd hdv
  · rcases hnorm p hp with h | ⟨r, d, v, hr, hd, hdv, rfl⟩ <;>
      rcases hnorm q hq with h' | ⟨r', d', v', hr', hd', hdv', rfl⟩
    · obtain ⟨a, b⟩ := p
      obtain ⟨a', b'⟩ := q
      obtain rfl : a = 1 := h
      obtain rfl : a' = 1 := h'
      rwa [hfix, hfix] at e
    · exfalso
      obtain ⟨a, b⟩ := p
      obtain rfl : a = 1 := h
      rw [hfix, hmap, Prod.ext_iff] at e
      have := mul_pos (mul_pos hr'.1 (stretch_pos (r' * d') (r' * v'))) hd'
      linarith [e.1]
    · exfalso
      obtain ⟨a', b'⟩ := q
      obtain rfl : a' = 1 := h'
      rw [hfix, hmap, Prod.ext_iff] at e
      have := mul_pos (mul_pos hr.1 (stretch_pos (r * d) (r * v))) hd
      linarith [e.1]
    · rw [hmap, hmap, Prod.ext_iff] at e
      simp only at e
      set a := r * stretch (r * d) (r * v)
      set a' := r' * stretch (r' * d') (r' * v')
      have ha : 0 < a := mul_pos hr.1 (stretch_pos _ _)
      have ha' : 0 < a' := mul_pos hr'.1 (stretch_pos _ _)
      have e1 : a * d = a' * d' := by linarith [e.1]
      have e2 : a * |v| = a' * |v'| := by
        rw [← abs_of_pos ha, ← abs_mul, ← abs_of_pos ha', ← abs_mul]
        exact congrArg _ e.2
      have eaa : a = a' := by
        calc a = a * d + a * |v| := by rw [← mul_add, hdv, mul_one]
          _ = a' * d' + a' * |v'| := by rw [e1, e2]
          _ = a' := by rw [← mul_add, hdv', mul_one]
      obtain rfl : d = d' := mul_left_cancel₀ ha.ne' (by rw [e1, eaa])
      obtain rfl : v = v' := mul_left_cancel₀ ha.ne' (by rw [e.2, eaa])
      obtain rfl : r = r' := (hmono d v hd hdv).1.injOn (Ioo_subset_Icc_self hr)
        (Ioo_subset_Icc_self hr') eaa
      rfl
  · rcases hnorm q hq with h | ⟨r, d, v, hr, hd, hdv, rfl⟩
    · obtain ⟨a, b⟩ := q
      obtain rfl : a = 1 := h
      exact ⟨(1, b), hq, hfix b⟩
    · obtain ⟨hm, hcont, h1⟩ := hmono d v hd hdv
      obtain ⟨r₀, hr₀, e⟩ := intermediate_value_Ioo zero_le_one hcont
        (show r ∈ Ioo ((0 : ℝ) * stretch (0 * d) (0 * v)) (1 * stretch (1 * d) (1 * v)) by
          simpa [h1] using hr)
      refine ⟨(1 - r₀ * d, r₀ * v), ⟨?_, ?_⟩, by rw [hmap, show r₀ * stretch (r₀ * d) (r₀ * v) = r
        from e]⟩
      · simp only [rhombus, mem_ofPred_eq, sub_sub_cancel]
        rw [abs_of_pos (mul_pos hr₀.1 hd), abs_mul, abs_of_pos hr₀.1]
        nlinarith [hr₀.2]
      · simp only [mem_ofPred_eq]
        nlinarith [hr₀.1]

/-! ### The square -/

/-- The quarter turn intertwines the two boosts. -/
theorem rot_act_of_zero (p : ℝ × ℝ) :
    rot (act (FreeGroup.of 0) p) = act (FreeGroup.of 1) (rot p) := by
  simp [act_of_zero, act_of_one, rot, neg_div]

/-- The gluing law at the right side. -/
theorem straighten_glue_right {p : ℝ × ℝ} (hp : p ∈ rhombus) :
    straighten p = act (FreeGroup.of 0) (straighten (p - (2, 0))) := by
  obtain ⟨a, b⟩ := p
  have hp' := hp
  simp only [rhombus, mem_ofPred_eq] at hp'
  have hq : rot (rot ((a, b) - (2, 0))) ∈ rhombus := by
    simp only [rhombus, rot, mem_ofPred_eq, Prod.mk_sub_mk]
    rw [show (1 : ℝ) - -(a - 2) = -(1 - a) by ring, abs_neg, abs_neg, sub_zero]
    exact hp'
  have h2 : straighten ((a, b) - (2, 0)) = rot (rot (sideMap (rot (rot ((a, b) - (2, 0)))))) := by
    rw [← straighten_of_mem_rhombus hq, straighten_rot, straighten_rot]
    simp [rot]
  have hb : |b| < 1 := by linarith [abs_nonneg (1 - a)]
  have hw : width (-b) = width b := by simp [width]
  set K := fade ((1 - a) / width b) with hK
  have e1 : band (1 - a) b = (1 - a) * K := if_pos hb
  have e2 : band (a - 1) (-b) = (a - 1) * (1 - K) := by
    rw [band, if_pos (by rwa [abs_neg]), hw, hK, ← fade_neg]
    congr 2
    ring
  rw [straighten_of_mem_rhombus hp, h2, act_of_zero]
  simp only [sideMap, rot, Prod.mk_sub_mk, sub_zero]
  rw [show (1 : ℝ) - -(a - 2) = a - 1 by ring]
  simp only [stretch, e1, e2]
  have hne1 : 1 - 2 * ((1 - a) * K) ≠ 0 := by linarith [band_le (1 - a) b]
  have hne2 : 1 - 2 * ((a - 1) * (1 - K)) ≠ 0 := by linarith [band_le (a - 1) (-b)]
  have hne3 : 3 + 2 * -(1 + (1 - 2 * ((a - 1) * (1 - K)))⁻¹ * (-(a - 2) - 1)) =
      (1 - 2 * ((1 - a) * K)) / (1 - 2 * ((a - 1) * (1 - K))) := by
    rw [eq_div_iff hne2]
    have := inv_mul_cancel₀ hne2
    linear_combination (-2 * (-(a - 2) - 1)) * this
  rw [hne3, Prod.ext_iff]
  constructor
  all_goals
    dsimp only
    generalize hA : 1 - 2 * ((1 - a) * K) = A at hne1 hne3 ⊢
    generalize hB : 1 - 2 * ((a - 1) * (1 - K)) = B at hne2 hne3 ⊢
    field_simp
    try (rw [← hA, ← hB]; ring)

/-- The gluing law at the top side. -/
theorem straighten_glue_top {p : ℝ × ℝ} (hp : rot^[3] p ∈ rhombus) :
    straighten p = act (FreeGroup.of 1) (straighten (p - (0, 2))) := by
  have h := straighten_glue_right hp
  have e : rot^[3] p - (2, 0) = rot^[3] (p - (0, 2)) := by simp [rot]
  rw [e] at h
  have h' := congrArg rot h
  rw [rot_act_of_zero, straighten_iterate_rot, straighten_iterate_rot,
    ← Function.iterate_succ_apply' rot, ← Function.iterate_succ_apply' rot, iterate_rot_four,
    iterate_rot_four] at h'
  exact h'

/-- Away from all four bands the map is the identity. -/
theorem straighten_eq_self {p : ℝ × ℝ}
    (h : ∀ n : Fin 4, |(rot^[n] p).2| < 1 → width (rot^[n] p).2 ≤ 1 - (rot^[n] p).1) :
    straighten p = p := by
  obtain ⟨a, b⟩ := p
  have h0 := band_eq_zero (h 0)
  have h1 := band_eq_zero (h 1)
  have h2 := band_eq_zero (h 2)
  have h3 := band_eq_zero (h 3)
  simp [rot] at h0 h1 h2 h3
  simp [straighten, sidePush, rot, stretch, h0, h1, h2, h3]

/-- The domain on which the map is used: the open square and the rhombi of its sides. -/
def smoothDomain : Set (ℝ × ℝ) :=
  {p | (|p.1| < 1 ∧ |p.2| < 1) ∨ ∃ n : ℕ, rot^[n] p ∈ rhombus}

/-- Points of the open square outside a rhombus are outside its band. -/
theorem width_lt_of_notMem_rhombus {q : ℝ × ℝ} (h1 : |q.1| ≤ 1) (h2 : |q.2| < 1)
    (hq : q ∉ rhombus) : width q.2 < 1 - q.1 := by
  simp only [rhombus, mem_ofPred_eq, not_lt] at hq
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 - q.1 by linarith [(abs_le.1 h1).2])] at hq
  linarith [width_lt h2]

/-- The quarter turn permutes the two absolute coordinates. -/
theorem abs_iterate_rot (n : ℕ) (p : ℝ × ℝ) :
    (|(rot^[n] p).1| = |p.1| ∧ |(rot^[n] p).2| = |p.2|) ∨
      (|(rot^[n] p).1| = |p.2| ∧ |(rot^[n] p).2| = |p.1|) := by
  induction n with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by simp [rot, h2], by simp [rot, h1]⟩
    · exact Or.inl ⟨by simp [rot, h2], by simp [rot, h1]⟩

/-- The quarter turn as a linear map. -/
def rotL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The map is smooth with positive Jacobian on its domain. -/
theorem exists_hasFDerivAt_straighten {p : ℝ × ℝ} (hp : p ∈ smoothDomain) :
    ContDiffAt ℝ ∞ straighten p ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt straighten L p ∧ 0 < cross (L (1, 0)) (L (0, 1)) := by
  suffices h : ∀ (n : ℕ) (p : ℝ × ℝ), rot^[n] p ∈ rhombus → ContDiffAt ℝ ∞ straighten p ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt straighten L p ∧ 0 < cross (L (1, 0)) (L (0, 1)) by
    by_cases hr : ∃ n : ℕ, rot^[n] p ∈ rhombus
    · obtain ⟨n, hn⟩ := hr
      exact h n p hn
    · obtain ⟨ha, hb⟩ := hp.resolve_right hr
      have hev : straighten =ᶠ[𝓝 p] id := by
        have h' : ∀ n : Fin 4, ∀ᶠ q in 𝓝 p,
            width (rot^[n] q).2 ≤ 1 - (rot^[n] q).1 := fun n => by
          have hlt : width (rot^[n] p).2 < 1 - (rot^[n] p).1 := by
            rcases abs_iterate_rot n p with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
              exact width_lt_of_notMem_rhombus (by rw [e1]; linarith) (by rw [e2]; assumption)
                fun hc => hr ⟨n, hc⟩
          have hc : Continuous (rot^[n]) := Continuous.iterate (by unfold rot; fun_prop) _
          refine Filter.mem_of_superset ((isOpen_lt (f := fun q => width (rot^[n] q).2)
            (g := fun q => 1 - (rot^[n] q).1) ?_ ?_).mem_nhds hlt) fun q hq => (show width (rot^[n] q).2 < 1 - (rot^[n] q).1 from hq).le
          · unfold width
            fun_prop
          · fun_prop
        filter_upwards [eventually_all.2 h'] with q hq
        exact straighten_eq_self fun n _ => hq n
      exact ⟨contDiffAt_id.congr_of_eventuallyEq hev, _, (hasFDerivAt_id p).congr_of_eventuallyEq hev,
        by simp [cross]⟩
  intro n
  induction n with
  | zero =>
    intro p hp
    have hev : straighten =ᶠ[𝓝 p] sideMap := by
      filter_upwards [isOpen_rhombus.mem_nhds hp] with q hq
      exact straighten_of_mem_rhombus hq
    have hp2 : |p.2| < 1 := by
      simp only [Function.iterate_zero, id, rhombus, mem_ofPred_eq] at hp
      linarith [abs_nonneg (1 - p.1)]
    obtain ⟨L, hL, hpos⟩ := exists_hasFDerivAt_sideMap hp2
    exact ⟨(contDiffAt_sideMap hp2).congr_of_eventuallyEq hev, L,
      hL.congr_of_eventuallyEq hev, hpos⟩
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply] at hp
    obtain ⟨hs, L, hL, hpos⟩ := ih (rot p) hp
    have hrot : HasFDerivAt (fun q => rotL q) rotL p := rotL.hasFDerivAt
    have e : straighten = fun q => rotL (rotL (rotL (straighten (rotL q)))) := funext fun q => by
      show straighten q = rot (rot (rot (straighten (rot q))))
      rw [straighten_rot]
      simp [rot]
    refine ⟨?_, rotL.comp (rotL.comp (rotL.comp (L.comp rotL))), ?_, ?_⟩
    · rw [e]
      exact rotL.contDiff.contDiffAt.comp p (rotL.contDiff.contDiffAt.comp p
        (rotL.contDiff.contDiffAt.comp p (hs.comp p rotL.contDiff.contDiffAt)))
    · rw [e]
      exact rotL.hasFDerivAt.comp p (rotL.hasFDerivAt.comp p (rotL.hasFDerivAt.comp p
        (hL.comp p hrot)))
    · have hc : ∀ v w, cross (rotL v) (rotL w) = cross v w := fun v w => by
        simp [rotL, cross]; ring
      simp only [ContinuousLinearMap.comp_apply, hc]
      rw [cross_map, hc]
      simpa [cross] using hpos

/-- The closed square without its corners. -/
def closedSquare : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ ¬ (|p.1| = 1 ∧ |p.2| = 1)}

/-- The quarter turn preserves the square. -/
theorem iterate_rot_mem_closedSquare (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ closedSquare) :
    rot^[n] p ∈ closedSquare := by
  obtain ⟨h1, h2, h3⟩ := hp
  rcases abs_iterate_rot n p with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp only [closedSquare, mem_ofPred_eq, e1, e2]
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h2, h1, fun h => h3 h.symm⟩

/-- Only multiples of a full turn keep a point of a rhombus within it. -/
theorem iterate_rot_eq_of_mem_rhombus {x : ℝ × ℝ} (hx : x ∈ rhombus) (hx1 : x ∈ closedSquare)
    {k : ℕ} (hk : rot^[k] x ∈ rhombus) (y : ℝ × ℝ) : rot^[k] y = y := by
  have e : ∀ y, rot^[k] y = rot^[k % 4] y := fun y => by
    conv_lhs => rw [← Nat.mod_add_div k 4, Function.iterate_add_apply, Function.iterate_mul]
    rw [Function.iterate_fixed (f := rot^[4]) (iterate_rot_four y)]
  rw [e] at hk ⊢
  obtain ⟨a, b⟩ := x
  obtain ⟨ha, hb, -⟩ := hx1
  have := Nat.mod_lt k (show 4 > 0 by norm_num)
  simp only [rhombus, mem_ofPred_eq] at hx hk
  generalize k % 4 = m at this hk ⊢
  interval_cases m
  · rfl
  all_goals
    exfalso
    simp [rot] at hk
    linarith [le_abs_self (1 - a), neg_abs_le (1 - a), le_abs_self b, neg_abs_le b, le_abs_self a,
      neg_abs_le a, le_abs_self (1 - b), neg_abs_le (1 - b), le_abs_self (1 + b),
      le_abs_self (1 + a)]

/-- Boundary points are fixed. -/
theorem straighten_eq_self_of_boundary {p : ℝ × ℝ} (hp : p ∈ closedSquare)
    (h : |p.1| = 1 ∨ |p.2| = 1) : straighten p = p := by
  obtain ⟨n, q, hq, rfl⟩ : ∃ (n : ℕ) (q : ℝ × ℝ), q.1 = 1 ∧ p = rot^[n] q := by
    obtain ⟨a, b⟩ := p
    rcases h with h | h <;> rcases (abs_eq zero_le_one).1 h with h' | h' <;> simp only at h' <;>
      subst h'
    · exact ⟨0, (1, b), rfl, rfl⟩
    · exact ⟨2, (1, -b), rfl, by simp [rot]⟩
    · exact ⟨1, (1, -a), rfl, by simp [rot]⟩
    · exact ⟨3, (1, a), rfl, by simp [rot]⟩
  obtain ⟨u, v⟩ := q
  subst hq
  have hv : |v| < 1 := by
    obtain ⟨h1, h2, h3⟩ := hp
    rcases abs_iterate_rot n (1, v) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      simp only [e1, e2, abs_one, true_and, and_true] at h1 h2 h3
    · exact lt_of_le_of_ne h2 h3
    · exact lt_of_le_of_ne h1 h3
  rw [straighten_iterate_rot, straighten_of_mem_rhombus (by simpa [rhombus] using hv),
    sideMap_bijOn.2]

/-- The map is a bijection of the closed square without corners. -/
theorem straighten_bijOn_closedSquare : BijOn straighten closedSquare closedSquare := by
  have h4 : ∀ (n : ℕ) (q : ℝ × ℝ), rot^[3 * n] (rot^[n] q) = q := fun n q => by
    rw [← Function.iterate_add_apply, show 3 * n + n = 4 * n by ring, Function.iterate_mul]
    exact Function.iterate_fixed (iterate_rot_four q) n
  have hT : ∀ p ∈ closedSquare, ∀ n : ℕ, rot^[n] p ∈ rhombus →
      rot^[n] (straighten p) = sideMap (rot^[n] p) ∧ straighten p ∈ closedSquare ∧
        rot^[n] (straighten p) ∈ rhombus := fun p hp n hn => by
    have hsq := iterate_rot_mem_closedSquare n hp
    have e : rot^[n] (straighten p) = sideMap (rot^[n] p) := by
      rw [← straighten_iterate_rot, straighten_of_mem_rhombus hn]
    obtain ⟨hm, hle⟩ := sideMap_bijOn.1.mapsTo ⟨hn, (abs_le.1 hsq.1).2⟩
    refine ⟨e, ?_, e ▸ hm⟩
    rw [← h4 n (straighten p), e]
    refine iterate_rot_mem_closedSquare _ ?_
    simp only [rhombus, mem_ofPred_eq] at hm hle
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at hm
    have := abs_nonneg (sideMap (rot^[n] p)).2
    exact ⟨abs_le.2 ⟨by linarith, hle⟩, by linarith,
      fun h => by linarith [h.2, hle]⟩
  have hI : ∀ p ∈ closedSquare, (¬ ∃ n : ℕ, rot^[n] p ∈ rhombus) → straighten p = p :=
    fun p hp hr => straighten_eq_self fun n hn =>
      (width_lt_of_notMem_rhombus (iterate_rot_mem_closedSquare n hp).1 hn
        fun hc => hr ⟨n, hc⟩).le
  refine ⟨fun p hp => ?_, fun p hp q hq e => ?_, fun q hq => ?_⟩
  · by_cases hr : ∃ n : ℕ, rot^[n] p ∈ rhombus
    · obtain ⟨n, hn⟩ := hr
      exact (hT p hp n hn).2.1
    · rwa [hI p hp hr]
  · have key : ∀ p ∈ closedSquare, ∀ q ∈ closedSquare, straighten p = straighten q →
        ∀ n : ℕ, rot^[n] p ∈ rhombus → rot^[n] q ∈ rhombus := by
      intro p hp q hq e n hn
      by_cases hr : ∃ m : ℕ, rot^[m] q ∈ rhombus
      · obtain ⟨m, hm⟩ := hr
        obtain ⟨-, hs, hz⟩ := hT p hp n hn
        have hz' : rot^[m + 3 * n] (rot^[n] (straighten p)) ∈ rhombus := by
          rw [Function.iterate_add_apply, h4, e]
          exact (hT q hq m hm).2.2
        have := iterate_rot_eq_of_mem_rhombus hz (iterate_rot_mem_closedSquare n hs) hz'
          (rot^[n] q)
        rw [Function.iterate_add_apply, h4] at this
        rwa [← this]
      · rw [← hI q hq fun h => hr h, ← e]
        exact (hT p hp n hn).2.2
    by_cases hr : ∃ n : ℕ, rot^[n] p ∈ rhombus
    · obtain ⟨n, hn⟩ := hr
      have hn' := key p hp q hq e n hn
      have := sideMap_bijOn.1.injOn ⟨hn, (abs_le.1 (iterate_rot_mem_closedSquare n hp).1).2⟩
        ⟨hn', (abs_le.1 (iterate_rot_mem_closedSquare n hq).1).2⟩
        (by rw [← (hT p hp n hn).1, ← (hT q hq n hn').1, e])
      rw [← h4 n p, this, h4]
    · have hr' : ¬ ∃ n : ℕ, rot^[n] q ∈ rhombus := fun ⟨n, hn⟩ =>
        hr ⟨n, key q hq p hp e.symm n hn⟩
      rwa [hI p hp hr, hI q hq hr'] at e
  · by_cases hr : ∃ n : ℕ, rot^[n] q ∈ rhombus
    · obtain ⟨n, hn⟩ := hr
      obtain ⟨x, ⟨hx, hx1⟩, hxe⟩ := sideMap_bijOn.1.surjOn
        ⟨hn, (abs_le.1 (iterate_rot_mem_closedSquare n hq).1).2⟩
      have hxsq : x ∈ closedSquare := by
        simp only [rhombus, mem_ofPred_eq] at hx hx1
        rw [abs_of_nonneg (sub_nonneg.2 hx1)] at hx
        have := abs_nonneg x.2
        exact ⟨abs_le.2 ⟨by linarith, hx1⟩, by linarith, fun h => by linarith [h.2, hx1]⟩
      refine ⟨rot^[3 * n] x, iterate_rot_mem_closedSquare _ hxsq, ?_⟩
      rw [straighten_iterate_rot, straighten_of_mem_rhombus hx, hxe, h4]
    · exact ⟨q, hq, hI q hq hr⟩

/-- The square, closed on the right and on the top only, in the Klein model. -/
def halfSquare : Set (ℝ × ℝ) :=
  {p | p ∈ closedSquare ∧ p.1 ≠ -1 ∧ p.2 ≠ -1}

/-- The map is a bijection of the half-open square. -/
theorem straighten_bijOn : BijOn straighten halfSquare halfSquare := by
  have key : ∀ p ∈ closedSquare, (p.1 = -1 ∨ p.2 = -1 ↔
      (straighten p).1 = -1 ∨ (straighten p).2 = -1) := fun p hp => by
    have hb : ∀ q : ℝ × ℝ, q.1 = -1 ∨ q.2 = -1 → |q.1| = 1 ∨ |q.2| = 1 := fun q h => by
      rcases h with h | h <;> rw [h] <;> norm_num
    refine ⟨fun h => by rwa [straighten_eq_self_of_boundary hp (hb p h)], fun h => ?_⟩
    have hq := straighten_bijOn_closedSquare.mapsTo hp
    rwa [straighten_bijOn_closedSquare.injOn hq hp
      (straighten_eq_self_of_boundary hq (hb _ h))] at h
  refine ⟨fun p hp => ⟨straighten_bijOn_closedSquare.mapsTo hp.1, ?_⟩,
    straighten_bijOn_closedSquare.injOn.mono fun p hp => hp.1, fun q hq => ?_⟩
  · exact not_or.1 fun h => not_or.2 hp.2 ((key p hp.1).2 h)
  · obtain ⟨p, hp, rfl⟩ := straighten_bijOn_closedSquare.surjOn hq.1
    exact ⟨p, ⟨hp, not_or.1 fun h => not_or.2 hq.2 ((key p hp).1 h)⟩, rfl⟩

/-- The half-open square is the trace of the square of the light cone on the Klein model. -/
theorem mem_halfSquare_iff {p : ℝ × ℝ} : p ∈ halfSquare ↔ ((1, p) : Space) ∈ square := by
  simp only [halfSquare, closedSquare, square, ← mem_disc_iff, mem_ofPred_eq, disc, abs_le]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩
    refine ⟨?_, lt_of_le_of_ne h1 (Ne.symm h6), h2, lt_of_le_of_ne h3 (Ne.symm h7), h4⟩
    by_contra hc
    exact h5 ⟨(abs_eq zero_le_one).2 (sq_eq_one_iff.1 (by nlinarith)),
      (abs_eq zero_le_one).2 (sq_eq_one_iff.1 (by nlinarith))⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1.le, h2⟩, ⟨h3.le, h4⟩, fun h => ?_⟩, h1.ne', h3.ne'⟩
    rw [← sq_abs p.1, ← sq_abs p.2, h.1, h.2] at h0
    norm_num at h0

end BorderedFloer.CurvePosition
