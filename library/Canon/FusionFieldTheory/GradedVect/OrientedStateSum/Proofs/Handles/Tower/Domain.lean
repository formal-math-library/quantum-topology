/-
The height whose levels cut the upper bridges of the standard handlebody one by one.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Profile
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The tower of the standard handlebody

Let `P` be the profile of the standard handlebody of genus `g`, so that it is `z² ≤ P(x, y)`.
Dividing `z² - P` by `1 + ∑ λᵢ χᵢ(x) θ(y)`, with bumps `χᵢ` of the slabs and a cutoff `θ` which is
one on the upper bridges, gives a height which is at most zero exactly on the handlebody. For
geometrically separated `λᵢ` and levels, the sublevel at the level `k` has exactly the upper
bridges from the `k`-th on cut, and on either half of a cut bridge the coordinate `x` has one
critical point, a minimum towards the middle.

## Main results

* `FusionFieldTheory.Handles.Tower.height`: the height.
* `FusionFieldTheory.Handles.Tower.exists_levels`: **the levels of the tower.**
-/

open Set Filter Surface.StandardModel
open scoped Topology ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ}

/-- The bump of the slab `i`. -/
def bump (g : ℕ) (i : Fin g) (x : ℝ) : ℝ :=
  expNegInvGlue (halfWidth g ^ 2 - (x - centre g i) ^ 2)

/-- The cutoff: zero below the axis, one on the upper bridges over the slabs. -/
def cutoff (g : ℕ) (y : ℝ) : ℝ := Real.smoothTransition (y / halfWidth g)

/-- The weight which makes the height rise steeply on the upper bridges. -/
def weight (g : ℕ) (lam : Fin g → ℝ) (x y : ℝ) : ℝ :=
  1 + ∑ i, lam i * (bump g i x * cutoff g y)

/-- The height of the tower. -/
def height (g : ℕ) (lam : Fin g → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q 2 ^ 2 - profile g (q 0) (q 1)) / weight g lam (q 0) (q 1)

/-- A bump is at most one. -/
theorem bump_le_one (i : Fin g) (x : ℝ) : bump g i x ≤ 1 := by
  unfold bump expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

/-- A bump is zero outside its slab. -/
theorem bump_eq_zero {i : Fin g} {x : ℝ} (h : halfWidth g ≤ |x - centre g i|) :
    bump g i x = 0 := by
  refine expNegInvGlue.zero_of_nonpos ?_
  rw [sub_nonpos, ← sq_abs (x - centre g i)]
  exact pow_le_pow_left₀ (halfWidth_pos i).le h 2

/-- The cutoff is zero below the axis. -/
theorem cutoff_eq_zero (i : Fin g) {y : ℝ} (h : y ≤ 0) : cutoff g y = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h (halfWidth_pos i).le)

/-- The cutoff is one above the half width. -/
theorem cutoff_eq_one (i : Fin g) {y : ℝ} (h : halfWidth g ≤ y) : cutoff g y = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (halfWidth_pos i)).2 h)

/-- The derivative of a bump inside its slab. -/
theorem hasDerivAt_bump {i : Fin g} {x : ℝ} (h : |x - centre g i| < halfWidth g) :
    HasDerivAt (bump g i)
      (-(2 * (x - centre g i)) * bump g i x /
        (halfWidth g ^ 2 - (x - centre g i) ^ 2) ^ 2) x := by
  have hu : 0 < halfWidth g ^ 2 - (x - centre g i) ^ 2 := by
    rw [← sq_abs (x - centre g i)]
    nlinarith [abs_nonneg (x - centre g i)]
  have hexp : HasDerivAt expNegInvGlue
      (expNegInvGlue (halfWidth g ^ 2 - (x - centre g i) ^ 2) /
        (halfWidth g ^ 2 - (x - centre g i) ^ 2) ^ 2)
      (halfWidth g ^ 2 - (x - centre g i) ^ 2) := by
    refine (((hasDerivAt_inv hu.ne').neg.exp).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hu] with y hy
      simp [expNegInvGlue, hy.not_ge]
    · simp [expNegInvGlue, hu.not_ge, div_eq_mul_inv]
  refine (hexp.comp x ((((hasDerivAt_id x).sub_const (centre g i)).pow 2).const_sub
    (halfWidth g ^ 2))).congr_deriv ?_
  simp [bump]
  ring

/-- The weight is at least one. -/
theorem one_le_weight {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) (x y : ℝ) :
    1 ≤ weight g lam x y :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (hlam i)
    (mul_nonneg (expNegInvGlue.nonneg _) (Real.smoothTransition.nonneg _)))

/-- In a slab only its bump is felt. -/
theorem weight_eq_of_slab (lam : Fin g → ℝ) {i : Fin g} {x : ℝ}
    (hx : |x - centre g i| ≤ halfWidth g) (y : ℝ) :
    weight g lam x y = 1 + lam i * (bump g i x * cutoff g y) := by
  refine congrArg (1 + ·) (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp))
  rw [bump_eq_zero (by linarith [lt_abs_sub_centre (Ne.symm hj) hx, halfWidth_pos i]), zero_mul,
    mul_zero]

/-- The weight is smooth. -/
theorem contDiff_weight (g : ℕ) (lam : Fin g → ℝ) {n : ℕ∞} :
    ContDiff ℝ n fun p : ℝ × ℝ => weight g lam p.1 p.2 := by
  have hb : ∀ i : Fin g, ContDiff ℝ n fun p : ℝ × ℝ => bump g i p.1 := fun i =>
    expNegInvGlue.contDiff.comp (by fun_prop)
  have hc : ContDiff ℝ n fun p : ℝ × ℝ => cutoff g p.2 :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.div_const _)
  exact contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul ((hb i).mul hc))

/-- The height is smooth. -/
theorem contDiff_height {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    ContDiff ℝ ∞ (height g lam) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff
  have hq : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => (q 0, q 1) := (hc 0).prodMk (hc 1)
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => weight g lam p.1 p.2 := contDiff_weight g lam
  have h2 : ContDiff ℝ ∞ (planeProfile g) := contDiff_planeProfile
  have hw := h1.comp hq
  have hP := h2.comp hq
  simp only [Function.comp_def, planeProfile] at hP hw
  exact (((hc 2).pow 2).sub hP).div hw
    fun q => (zero_lt_one.trans_le (one_le_weight hlam _ _)).ne'

/-- The height is at most zero exactly on the standard handlebody. -/
theorem height_le_zero_iff {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (q : EuclideanSpace ℝ (Fin 3)) :
    height g lam q ≤ 0 ↔ q ∈ Manifold3.smoothHandlebody g := by
  rw [height, div_le_iff₀ (zero_lt_one.trans_le (one_le_weight hlam _ _)), zero_mul, sub_nonpos]
  rfl

/-- The non-positive sublevels are compact. -/
theorem isCompact_sublevel {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : t ≤ 0) :
    IsCompact {q | height g lam q ≤ t} :=
  (Manifold3.isCompact_smoothHandlebody g).of_isClosed_subset
    (isClosed_le (contDiff_height hlam).continuous continuous_const)
    fun q hq => (height_le_zero_iff hlam q).1 (le_trans hq ht)

/-- In a non-positive sublevel `z² ≤ P + t ρ`, with `ρ` the weight; so `P` is not negative. -/
theorem nonneg_of_height_le {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : t ≤ 0)
    {q : EuclideanSpace ℝ (Fin 3)} (h : height g lam q ≤ t) :
    q 2 ^ 2 ≤ profile g (q 0) (q 1) + t * weight g lam (q 0) (q 1) ∧
      0 ≤ profile g (q 0) (q 1) := by
  rw [height, div_le_iff₀ (zero_lt_one.trans_le (one_le_weight hlam _ _))] at h
  have : t * weight g lam (q 0) (q 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg ht (zero_le_one.trans (one_le_weight hlam _ _))
  exact ⟨by linarith, by linarith [sq_nonneg (q 2)]⟩

/-- **The derivative of the height along a line**, given that of the weight. -/
theorem fderiv_height_apply {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (q v : EuclideanSpace ℝ (Fin 3)) {w : ℝ}
    (hw : HasDerivAt (fun t => weight g lam (q 0 + t * v 0) (q 1 + t * v 1)) w 0) :
    fderiv ℝ (height g lam) q v * weight g lam (q 0) (q 1) =
      2 * q 2 * v 2 - fderiv ℝ (planeProfile g) (q 0, q 1) (v 0, v 1) - height g lam q * w := by
  have hline : HasDerivAt (fun t : ℝ => height g lam (q + t • v))
      (fderiv ℝ (height g lam) q v) 0 :=
    ((contDiff_height hlam).differentiable (by simp) q).hasFDerivAt.hasLineDerivAt v
  have hpos : ∀ x y, weight g lam x y ≠ 0 := fun x y =>
    (zero_lt_one.trans_le (one_le_weight hlam x y)).ne'
  have hN : HasDerivAt (fun t : ℝ => (q 2 + t * v 2) ^ 2 -
      profile g (q 0 + t * v 0) (q 1 + t * v 1))
      (2 * q 2 * v 2 - fderiv ℝ (planeProfile g) (q 0, q 1) (v 0, v 1)) 0 := by
    refine (((((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (q 2)).pow 2).sub
      (hasDerivAt_planeProfile g _ _ _ _)).congr_deriv ?_
    simp
  have heq : (fun t : ℝ => height g lam (q + t • v) * weight g lam (q 0 + t * v 0) (q 1 + t * v 1))
      = fun t : ℝ => (q 2 + t * v 2) ^ 2 - profile g (q 0 + t * v 0) (q 1 + t * v 1) := by
    funext t
    simp [height, div_mul_cancel₀ _ (hpos _ _)]
  have h : HasDerivAt
      (fun t : ℝ => height g lam (q + t • v) * weight g lam (q 0 + t * v 0) (q 1 + t * v 1))
      _ 0 := hline.mul hw
  rw [heq] at h
  have e := h.unique hN
  simp only [zero_mul, add_zero, zero_smul] at e
  linarith

/-- Where the bumps are not felt the weight is stationary. -/
theorem hasDerivAt_weight_zero {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {x y : ℝ}
    (h : weight g lam x y = 1) (u v : ℝ) :
    HasDerivAt (fun t => weight g lam (x + t * u) (y + t * v)) 0 0 := by
  have hd : DifferentiableAt ℝ (fun t => weight g lam (x + t * u) (y + t * v)) 0 :=
    (((contDiff_weight g lam (n := 1)).differentiable one_ne_zero).comp
      (f := fun t : ℝ => (x + t * u, y + t * v)) (by fun_prop)) 0
  have hmin : IsLocalMin (fun t => weight g lam (x + t * u) (y + t * v)) 0 :=
    Filter.Eventually.of_forall fun t => by
      simpa [h] using one_le_weight hlam (x + t * u) (y + t * v)
  have h0 := hd.hasDerivAt
  rwa [hmin.hasDerivAt_eq_zero h0] at h0

/-- On an upper bridge the weight changes only with `x`. -/
theorem hasDerivAt_weight_bridge (lam : Fin g → ℝ) {i : Fin g} {x y : ℝ}
    (hx : |x - centre g i| < halfWidth g) (hy : halfWidth g < y) (u v : ℝ) :
    HasDerivAt (fun t => weight g lam (x + t * u) (y + t * v))
      (lam i * ((-(2 * (x - centre g i)) * bump g i x /
        (halfWidth g ^ 2 - (x - centre g i) ^ 2) ^ 2) * u)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t * u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add x
  have hb := (((hasDerivAt_bump hx).comp_of_eq (0 : ℝ) hl (by simp)).const_mul (lam i)).const_add 1
  refine hb.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |x + t * u - centre g i| < halfWidth g :=
    (by fun_prop : Continuous fun t : ℝ => |x + t * u - centre g i|).continuousAt.eventually_lt
      continuousAt_const (by simpa using hx)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), halfWidth g < y + t * v :=
    continuousAt_const.eventually_lt (by fun_prop : Continuous fun t : ℝ => y + t * v).continuousAt
      (by simpa using hy)
  filter_upwards [h1, h2] with t ht ht'
  rw [weight_eq_of_slab lam ht.le, cutoff_eq_one i ht'.le, mul_one]
  rfl

/-- For fixed `x` in a slab some point of the upper bridge is a critical maximum. -/
theorem exists_maximum {i : Fin g} {x : ℝ} (hx : |x - centre g i| ≤ halfWidth g) :
    ∃ y, halfWidth g < y ∧ y ≤ 1 ∧ HasDerivAt (profile g x) 0 y ∧
      ∀ y', 0 ≤ y' → 0 ≤ profile g x y' → profile g x y' ≤ profile g x y := by
  have ha := halfWidth_pos i
  have h3 := profile_pos_mid i hx
  have hb := bridge_of_profile_nonneg hx h3.le
  rw [abs_of_pos (by linarith : 0 < 3 * halfWidth g)] at hb
  have hc : Continuous (profile g x) :=
    (contDiff_planeProfile (n := 0)).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y, hy, hmax⟩ := (isCompact_Icc (a := halfWidth g) (b := 1)).exists_isMaxOn
    ⟨3 * halfWidth g, by linarith, hb.2⟩ hc.continuousOn
  have hpos : 0 < profile g x y := h3.trans_le (hmax ⟨by linarith, hb.2⟩)
  have hlt : halfWidth g < y := by
    have := (bridge_of_profile_nonneg hx hpos.le).1
    rwa [abs_of_pos (ha.trans_le hy.1)] at this
  have hlt1 : y < 1 := by
    refine hy.2.lt_of_ne fun h => ?_
    have := (factors_pos hx hpos).1
    rw [h] at this
    nlinarith [sq_nonneg x]
  have hd : DifferentiableAt ℝ (profile g x) y :=
    (((contDiff_planeProfile (n := 1)).differentiable one_ne_zero).comp
      (f := fun s : ℝ => (x, s)) (by fun_prop)) y
  refine ⟨y, hlt, hy.2, ?_, fun y' hy' h => hmax ?_⟩
  · have h0 := (hmax.isLocalMax (Icc_mem_nhds hlt hlt1)).hasDerivAt_eq_zero hd.hasDerivAt
    exact h0 ▸ hd.hasDerivAt
  · have := bridge_of_profile_nonneg hx h
    rw [abs_of_nonneg hy'] at this
    exact ⟨this.1.le, this.2⟩

/-- The derivative of the profile in `y`. -/
theorem hasDerivAt_profile_fderiv (g : ℕ) (x y : ℝ) :
    HasDerivAt (profile g x) (fderiv ℝ (planeProfile g) (x, y) (0, 1)) y :=
  ((contDiff_planeProfile (n := 1)).differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt
    y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

/-- The derivative of the profile along a line through a centre. -/
theorem hasDerivAt_profile_fst (g : ℕ) (c e y d : ℝ) :
    HasDerivAt (fun s => profile g (c + e * s) y)
      (e * fderiv ℝ (planeProfile g) (c + e * d, y) (1, 0)) d := by
  have h := ((contDiff_planeProfile (g := g) (n := 1)).differentiable one_ne_zero
    (c + e * d, y)).hasFDerivAt.comp_hasDerivAt d
      ((((hasDerivAt_id d).const_mul e).const_add c).prodMk (hasDerivAt_const d y))
  refine h.congr_deriv ?_
  rw [show ((e * 1, (0 : ℝ)) : ℝ × ℝ) = e • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul]

/-- A point of a slab by its distance from the middle. -/
theorem slab_point (i : Fin g) {e d : ℝ} (he : e = 1 ∨ e = -1) (h0 : 0 ≤ d) :
    |centre g i + e * d - centre g i| = d := by
  rcases he with rfl | rfl <;> simp [abs_of_nonneg h0]

/-- The bump at a distance `d` from the middle. -/
theorem bump_slab (i : Fin g) {e : ℝ} (he : e = 1 ∨ e = -1) (d : ℝ) :
    bump g i (centre g i + e * d) = expNegInvGlue (halfWidth g ^ 2 - d ^ 2) := by
  rcases he with rfl | rfl <;> simp [bump]

/-- The constants of a deep part of the slabs. -/
structure Bounds (g : ℕ) where
  /-- The least maximum on a bridge. -/
  low : ℝ
  /-- The bound of the derivative in `x`. -/
  slope : ℝ
  /-- The distance from the middle from which the bumps fall steeply. -/
  deep : ℝ
  /-- The greatest small level. -/
  small : ℝ
  /-- The weight which cuts. -/
  cut : ℝ
  low_pos : 0 < low
  slope_pos : 0 < slope
  small_pos : 0 < small
  small_le : small ≤ low / 4
  low_le_cut : low / 4 ≤ cut
  low_le : ∀ (i : Fin g) x, |x - centre g i| ≤ halfWidth g → low ≤ profile g x (3 * halfWidth g)
  slope_le : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → |fderiv ℝ (planeProfile g) (x, y) (1, 0)| ≤ slope
  regular : ∀ x y, profile g x y ∈ Icc 0 small → fderiv ℝ (planeProfile g) (x, y) ≠ 0
  deep_lt : ∀ _i : Fin g, halfWidth g / 2 ≤ deep ∧ deep < halfWidth g
  shift : slope * (halfWidth g - deep) ≤ low / 2
  steep : ∀ (_i : Fin g) d, deep ≤ d → d < halfWidth g →
    slope < low / 4 * (2 * d / (halfWidth g ^ 2 - d ^ 2) ^ 2)
  profile_lt : ∀ (_i : Fin g) x y d, 0 ≤ d → d ≤ deep →
    profile g x y < cut * expNegInvGlue (halfWidth g ^ 2 - d ^ 2)

/-- The constants exist. -/
theorem nonempty_bounds (g : ℕ) : Nonempty (Bounds g) := by
  obtain ⟨μ, K, M, ε, hμ, hK, hM, hε, hlow, hslope, hle, hreg⟩ := exists_profile_bounds g
  let δ := min (halfWidth g / 2) (μ / (9 * K))
  let β := expNegInvGlue (halfWidth g ^ 2 - (halfWidth g - δ) ^ 2)
  have hβ : 0 ≤ β := expNegInvGlue.nonneg _
  refine ⟨⟨μ, K, halfWidth g - δ, min ε (μ / 4), (M + 1) / β + μ / 4, hμ, hK,
    lt_min hε (by positivity), min_le_right _ _, le_add_of_nonneg_left (by positivity), hlow,
    hslope, fun x y h => hreg x y ⟨h.1, h.2.trans (min_le_left _ _)⟩, fun i => ?_, ?_,
    fun i d hd hd' => ?_, fun i x y d hd hd' => ?_⟩⟩
  · have ha := halfWidth_pos i
    have : 0 < δ := lt_min (by linarith) (by positivity)
    have : δ ≤ halfWidth g / 2 := min_le_left _ _
    constructor <;> linarith
  · rw [sub_sub_cancel]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hK hμ]
  · have ha := halfWidth_pos i
    have h1 : δ ≤ μ / (9 * K) := min_le_right _ _
    have h2 : δ ≤ halfWidth g / 2 := min_le_left _ _
    have h3 : halfWidth g ≤ 1 / 6 := by
      have hg : (1 : ℝ) ≤ g := Nat.one_le_cast.2 (Fin.pos i)
      unfold halfWidth radius
      rw [div_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hu : 0 < halfWidth g ^ 2 - d ^ 2 := by nlinarith
    have hu1 : halfWidth g ^ 2 - d ^ 2 ≤ 2 * halfWidth g * δ := by nlinarith
    have hu2 : (halfWidth g ^ 2 - d ^ 2) ^ 2 ≤ 2 * halfWidth g * δ :=
      (pow_le_of_le_one hu.le (by nlinarith) two_ne_zero).trans hu1
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
    calc K * (halfWidth g ^ 2 - d ^ 2) ^ 2 ≤ K * (2 * halfWidth g * δ) :=
          mul_le_mul_of_nonneg_left hu2 hK.le
      _ ≤ 2 * halfWidth g * (μ / 9) := by
          have : K * δ ≤ μ / 9 := by
            rw [le_div_iff₀ (by positivity)] at h1
            linarith
          nlinarith
      _ < μ / 4 * (2 * d) := by nlinarith
  · have ha := halfWidth_pos i
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    have hβ' : 0 < β := expNegInvGlue.pos_of_pos (by
      have : δ ≤ halfWidth g / 2 := min_le_left _ _
      nlinarith)
    have hmono : β ≤ expNegInvGlue (halfWidth g ^ 2 - d ^ 2) :=
      expNegInvGlue.monotone (by nlinarith)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hmono (by positivity))
    rw [add_mul, div_mul_cancel₀ _ hβ'.ne']
    have : 0 ≤ μ / 4 * β := by positivity
    rcases hle x y with h | h <;> linarith

namespace Bounds

variable (B : Bounds g)

/-- The cutting weight is positive. -/
theorem cut_pos : 0 < B.cut := lt_of_lt_of_le (by linarith [B.low_pos]) B.low_le_cut

/-- The slabs lie in the box of the slope. -/
theorem abs_le_one_of_slab {i : Fin g} {x : ℝ} (hx : |x - centre g i| ≤ halfWidth g) :
    |x| ≤ 1 := by
  have := disc_pos_of_slab i hx (y := 0) (by simpa using (halfWidth_pos i).le)
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

/-- **Monotonicity.** Towards the rim of a cut slab the excess over the cut grows. -/
theorem excess_pos {i : Fin g} {e : ℝ} (he : e = 1 ∨ e = -1) {d d' y ε s : ℝ} (hd : B.deep ≤ d)
    (hdd : d < d') (hd' : d' ≤ halfWidth g) (hy : |y| ≤ 1) (hε : ε ≤ B.small)
    (hP : B.low ≤ profile g (centre g i + e * d) y)
    (h : s * expNegInvGlue (halfWidth g ^ 2 - d ^ 2) ≤ profile g (centre g i + e * d) y - ε) :
    s * expNegInvGlue (halfWidth g ^ 2 - d' ^ 2) < profile g (centre g i + e * d') y - ε := by
  have ha := halfWidth_pos i
  have hd0 : 0 < d := lt_of_lt_of_le (by linarith [(B.deep_lt i).1]) hd
  let f (t : ℝ) : ℝ := profile g (centre g i + e * t) y
  let f' (t : ℝ) : ℝ := e * fderiv ℝ (planeProfile g) (centre g i + e * t, y) (1, 0)
  have hslope : ∀ t ∈ Icc d (halfWidth g), |f' t| ≤ B.slope := fun t ht => by
    have h1 : |e| = 1 := by rcases he with rfl | rfl <;> simp
    rw [abs_mul, h1, one_mul]
    exact B.slope_le _ _ (abs_le_one_of_slab (i := i)
      (by rw [slab_point i he (hd0.le.trans ht.1)]; exact ht.2)) hy
  have hlow : ∀ t ∈ Icc d (halfWidth g), B.low / 2 ≤ f t := fun t ht => by
    have hmv := (convex_Icc d (halfWidth g)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (fun s _ => (hasDerivAt_profile_fst g _ e y s).hasDerivWithinAt)
      hslope (left_mem_Icc.2 (hdd.le.trans hd')) ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - d)] at hmv
    have := mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - d ≤ halfWidth g - B.deep)
      B.slope_pos.le
    linarith [(abs_le.1 hmv).1, B.shift]
  have hgap : ∀ t ∈ Icc d (halfWidth g), B.low / 4 ≤ f t - ε := fun t ht => by
    linarith [hlow t ht, B.small_le]
  rcases hd'.eq_or_lt with rfl | hlt
  · rw [sub_self, expNegInvGlue.zero, mul_zero]
    linarith [hgap _ ⟨hdd.le, le_rfl⟩, B.low_pos]
  have hu : ∀ t, 0 ≤ t → t < halfWidth g → 0 < halfWidth g ^ 2 - t ^ 2 := fun t h0 h1 => by
    nlinarith
  let b (t : ℝ) : ℝ := bump g i (centre g i + e * t)
  have hb : ∀ t ∈ Icc d d', HasDerivAt b
      (-(2 * t) / (halfWidth g ^ 2 - t ^ 2) ^ 2 * b t) t := fun t ht => by
    have habs := slab_point i he (hd0.le.trans ht.1)
    refine ((hasDerivAt_bump (x := centre g i + e * t)
      (by rw [habs]; linarith [ht.2])).comp t
      (((hasDerivAt_id t).const_mul e).const_add _)).congr_deriv ?_
    rcases he with rfl | rfl <;> simp [b] <;> ring
  have hbpos : ∀ t ∈ Icc d d', 0 < b t := fun t ht => by
    simp only [b]
    rw [bump_slab i he]
    exact expNegInvGlue.pos_of_pos (hu t (hd0.le.trans ht.1) (ht.2.trans_lt hlt))
  have hφ : ∀ t ∈ Icc d d', HasDerivAt (fun t => (f t - ε) / b t)
      ((f' t * b t - (f t - ε) * (-(2 * t) / (halfWidth g ^ 2 - t ^ 2) ^ 2 * b t)) / b t ^ 2) t :=
    fun t ht => ((hasDerivAt_profile_fst g _ e y t).sub_const ε).div (hb t ht) (hbpos t ht).ne'
  have hmono : StrictMonoOn (fun t => (f t - ε) / b t) (Icc d d') := by
    refine strictMonoOn_of_deriv_pos (convex_Icc d d')
      (fun t ht => (hφ t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hφ t ht').deriv]
    have hmem : t ∈ Icc d (halfWidth g) := ⟨ht'.1, ht'.2.trans hd'⟩
    have h1 := B.steep i t (hd.trans ht'.1) (ht'.2.trans_lt hlt)
    have h2 : B.low / 4 * (2 * t / (halfWidth g ^ 2 - t ^ 2) ^ 2) ≤
        (f t - ε) * (2 * t / (halfWidth g ^ 2 - t ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_right (hgap t hmem)
        (div_nonneg (by linarith [ht'.1]) (sq_nonneg _))
    have h3 := (abs_le.1 (hslope t hmem)).1
    refine div_pos ?_ (pow_pos (hbpos t ht') 2)
    rw [neg_div, neg_mul, mul_neg, sub_neg_eq_add, ← mul_assoc, ← add_mul]
    exact mul_pos (by linarith) (hbpos t ht')
  have hlt' := hmono (left_mem_Icc.2 hdd.le) (right_mem_Icc.2 hdd.le) hdd
  have hle : s ≤ (f d - ε) / b d := by
    rw [le_div_iff₀ (hbpos d (left_mem_Icc.2 hdd.le))]
    simpa [b, bump_slab i he] using h
  have := (lt_div_iff₀ (hbpos d' (right_mem_Icc.2 hdd.le))).1 (hle.trans_lt hlt')
  simpa [b, bump_slab i he] using this

variable {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i)

include hlam in
/-- **Regular levels.** A small level is regular at a point where the felt bump is either too
small to cut or cuts. -/
theorem fderiv_height_ne_zero {q : EuclideanSpace ℝ (Fin 3)}
    (ht : height g lam q ∈ Icc (-B.small) 0)
    (h : ∀ i : Fin g, |q 0 - centre g i| < halfWidth g → 0 < q 1 →
      -height g lam q * lam i ≤ B.low / 4 ∨ B.cut ≤ -height g lam q * lam i) :
    fderiv ℝ (height g lam) q ≠ 0 := by
  intro h0
  have hD : 1 ≤ weight g lam (q 0) (q 1) := one_le_weight hlam _ _
  obtain ⟨hz2, hP⟩ := nonneg_of_height_le hlam ht.2 le_rfl
  have happ : ∀ (v : EuclideanSpace ℝ (Fin 3)) {w : ℝ},
      HasDerivAt (fun t => weight g lam (q 0 + t * v 0) (q 1 + t * v 1)) w 0 →
      2 * q 2 * v 2 - fderiv ℝ (planeProfile g) (q 0, q 1) (v 0, v 1) -
        height g lam q * w = 0 := fun v w hw => by
    rw [← fderiv_height_apply hlam q v hw, h0]
    simp
  have hz : q 2 = 0 := by
    have := happ !₂[0, 0, 1] (w := 0) (by simpa using hasDerivAt_const (0 : ℝ) _)
    simpa [Prod.mk_zero_zero] using this
  have hPv : profile g (q 0) (q 1) = -height g lam q * weight g lam (q 0) (q 1) := by
    rw [height, hz, neg_mul, div_mul_cancel₀ _ (by linarith)]
    ring
  by_cases hone : weight g lam (q 0) (q 1) = 1
  · refine B.regular (q 0) (q 1)
      ⟨hP, by rw [hPv, hone]; linarith [ht.1]⟩ (ContinuousLinearMap.ext fun uv => ?_)
    have := happ !₂[uv.1, uv.2, 0] (hasDerivAt_weight_zero hlam hone _ _)
    simpa using this
  -- a felt bump
  obtain ⟨i, hi⟩ : ∃ i, lam i * (bump g i (q 0) * cutoff g (q 1)) ≠ 0 := by
    by_contra! hall
    exact hone (by simp [weight, hall])
  have hx : |q 0 - centre g i| < halfWidth g := not_le.1 fun hle => hi (by simp [bump_eq_zero hle])
  have hy0 : 0 < q 1 := not_le.1 fun hle => hi (by simp [cutoff_eq_zero i hle])
  have hy : halfWidth g < q 1 ∧ q 1 ≤ 1 := by
    simpa [abs_of_pos hy0] using bridge_of_profile_nonneg hx.le hP
  have ha := halfWidth_pos i
  by_cases ht0 : height g lam q = 0
  · refine B.regular (q 0) (q 1)
      ⟨hP, by rw [hPv, ht0, neg_zero, zero_mul]; exact B.small_pos.le⟩
      (ContinuousLinearMap.ext fun uv => ?_)
    have := happ !₂[uv.1, uv.2, 0] (hasDerivAt_weight_bridge lam hx hy.1 _ _)
    simpa [ht0, hz] using this
  have hpos : 0 < profile g (q 0) (q 1) := by
    rw [hPv]
    exact mul_pos (neg_pos.2 (lt_of_le_of_ne ht.2 ht0)) (by linarith)
  have hPy : HasDerivAt (profile g (q 0)) 0 (q 1) := by
    have h2 := happ !₂[0, 1, 0] (hasDerivAt_weight_bridge lam hx hy.1 _ _)
    have h3 : fderiv ℝ (planeProfile g) (q 0, q 1) (0, 1) = 0 := by simpa [hz] using h2
    exact h3 ▸ hasDerivAt_profile_fderiv g (q 0) (q 1)
  have hlowP : B.low ≤ profile g (q 0) (q 1) := by
    refine (B.low_le i (q 0) hx.le).trans ?_
    by_cases he : (3 * halfWidth g) ^ 2 = q 1 ^ 2
    · rw [(sq_eq_sq₀ (by linarith) hy0.le).1 he]
    · exact (profile_lt_of_critical hx.le hpos hPy he).le
  have hw : weight g lam (q 0) (q 1) = 1 + lam i * bump g i (q 0) := by
    rw [weight_eq_of_slab lam hx.le, cutoff_eq_one i hy.1.le, mul_one]
  rw [hw, mul_add, mul_one] at hPv
  rcases h i hx hy0 with hsmall | hcut
  · have h1 : -height g lam q * lam i * bump g i (q 0) ≤ B.low / 4 * 1 :=
      mul_le_mul hsmall (bump_le_one i _) (expNegInvGlue.nonneg _) (by linarith [B.low_pos])
    linarith [B.small_le, ht.1, B.low_pos]
  -- a cutting bump is steep
  obtain ⟨e, he, hd⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ q 0 - centre g i = e * |q 0 - centre g i| := by
    rcases le_total 0 (q 0 - centre g i) with h1 | h1
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h1, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h1]; ring⟩
  let d := |q 0 - centre g i|
  have hdeep : B.deep ≤ d := le_of_not_ge fun hle => by
    have h1 := B.profile_lt i (q 0) (q 1) d (abs_nonneg _) hle
    rw [show d ^ 2 = (q 0 - centre g i) ^ 2 from sq_abs _] at h1
    have h2 := mul_le_mul_of_nonneg_right hcut (expNegInvGlue.nonneg
      (halfWidth g ^ 2 - (q 0 - centre g i) ^ 2))
    have h3 : -height g lam q * lam i * bump g i (q 0) ≤ profile g (q 0) (q 1) := by
      linarith [ht.2]
    exact absurd (h1.trans_le (h2.trans h3)) (lt_irrefl _)
  have hxe := happ !₂[e, 0, 0] (hasDerivAt_weight_bridge lam hx hy.1 _ _)
  simp [hz] at hxe
  rw [show ((e, (0 : ℝ)) : ℝ × ℝ) = e • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul] at hxe
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> ring
  have hsq : (q 0 - centre g i) ^ 2 = d ^ 2 := (sq_abs _).symm
  have hde : (q 0 - centre g i) * e = d := by rw [hd, mul_right_comm, hee, one_mul]
  have e1 : lam i * (-(2 * (q 0 - centre g i)) * bump g i (q 0) /
      (halfWidth g ^ 2 - (q 0 - centre g i) ^ 2) ^ 2 * e) * height g lam q =
      (-height g lam q * lam i * bump g i (q 0)) * (2 * d / (halfWidth g ^ 2 - d ^ 2) ^ 2) := by
    rw [hsq, ← hde]
    ring
  have h4 := B.steep i d hdeep hx
  have h5 : B.low / 4 * (2 * d / (halfWidth g ^ 2 - d ^ 2) ^ 2) ≤
      (-height g lam q * lam i * bump g i (q 0)) * (2 * d / (halfWidth g ^ 2 - d ^ 2) ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by positivity) (sq_nonneg _))
    linarith [B.small_le, ht.1, B.low_pos]
  have h6 := (abs_le.1 (B.slope_le (q 0) (q 1) (abs_le_one_of_slab hx.le)
    (abs_le.2 ⟨by linarith, hy.2⟩)))
  have hF : -(e * fderiv ℝ (planeProfile g) (q 0, q 1) (1, 0)) =
      (-height g lam q * lam i * bump g i (q 0)) * (2 * d / (halfWidth g ^ 2 - d ^ 2) ^ 2) := by
    rw [← e1]
    linear_combination hxe
  rcases he with rfl | rfl <;> linarith [h6.1, h6.2]

include hlam in
/-- **Slices.** At the ends of a slab small levels are transversal in the slice. -/
theorem fderiv_height_slice {q : EuclideanSpace ℝ (Fin 3)} {i : Fin g}
    (hx : |q 0 - centre g i| = halfWidth g) (ht : height g lam q ∈ Icc (-B.small) 0) :
    fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
      fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0 := by
  by_contra! h
  obtain ⟨hz2, hP⟩ := nonneg_of_height_le hlam ht.2 le_rfl
  have hw1 : weight g lam (q 0) (q 1) = 1 := by
    rw [weight_eq_of_slab lam hx.le, bump_eq_zero hx.ge]
    simp
  have ey := fderiv_height_apply hlam q (EuclideanSpace.single 1 1)
    (hasDerivAt_weight_zero hlam hw1 _ _)
  have ez := fderiv_height_apply hlam q (EuclideanSpace.single 2 1)
    (hasDerivAt_weight_zero hlam hw1 _ _)
  rw [h.1] at ey
  rw [h.2] at ez
  simp [hw1, Prod.mk_zero_zero] at ey ez
  have hPt : profile g (q 0) (q 1) = -height g lam q := by
    simp [height, ez, hw1]
  by_cases hP0 : profile g (q 0) (q 1) = 0
  · refine B.regular (q 0) (q 1) ⟨hP0.ge, hP0.le.trans B.small_pos.le⟩ ?_
    obtain ⟨hb, -⟩ := bridge_of_profile_nonneg hx.le hP
    have hy : q 1 ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hb
      linarith [halfWidth_pos i]
    rcases profile_eq_zero_iff.1 hP0 with hu | ⟨j, hj⟩
    · have hd := hasDerivAt_profile_fderiv g (q 0) (q 1)
      rw [ey] at hd
      have hA : HasDerivAt (fun s => 1 - q 0 ^ 2 - s ^ 2) (-(2 * q 1)) (q 1) := by
        simpa using ((hasDerivAt_id (q 1)).pow 2).const_sub (1 - q 0 ^ 2)
      have hpr : DifferentiableAt ℝ (fun s => ∏ l : Fin g, hole g l (q 0) s) (q 1) := by
        unfold hole
        fun_prop
      have he := (hA.mul hpr.hasDerivAt).unique hd
      simp [hu, hy] at he
      obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 he
      linarith [disc_pos_of_hole_nonpos hl.le]
    · have hd := hasDerivAt_profile_fderiv g (q 0) (q 1)
      rw [ey] at hd
      have hpr : DifferentiableAt ℝ
          (fun s => (1 - q 0 ^ 2 - s ^ 2) * ∏ l ∈ Finset.univ.erase j, hole g l (q 0) s)
          (q 1) := by
        unfold hole
        fun_prop
      have heq : profile g (q 0) = fun s => hole g j (q 0) s *
          ((1 - q 0 ^ 2 - s ^ 2) * ∏ l ∈ Finset.univ.erase j, hole g l (q 0) s) := by
        funext s
        rw [profile_eq, ← Finset.mul_prod_erase _ (fun l => hole g l (q 0) s) (Finset.mem_univ j)]
        ring
      rw [heq] at hd
      have he := ((hasDerivAt_hole j (q 0) (q 1)).mul hpr.hasDerivAt).unique hd
      simp [hj, hy] at he
      rcases he with he | he
      · linarith [disc_pos_of_hole_nonpos hj.le]
      · obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.1 he
        exact absurd hl0 (hole_pos_of_hole_nonpos (Finset.ne_of_mem_erase hl).symm hj.le).ne'
  have hpos : 0 < profile g (q 0) (q 1) := lt_of_le_of_ne hP (Ne.symm hP0)
  have hPy : HasDerivAt (profile g (q 0)) 0 (q 1) := ey ▸ hasDerivAt_profile_fderiv g (q 0) (q 1)
  have h1 := B.low_le i (q 0) hx.le
  by_cases he : (3 * halfWidth g) ^ 2 = q 1 ^ 2
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 he with he | he
    · rw [he] at h1
      linarith [B.small_le, ht.1, B.low_pos]
    · rw [he, profile_neg] at h1
      linarith [B.small_le, ht.1, B.low_pos]
  · linarith [profile_lt_of_critical hx.le hpos hPy he, B.small_le, ht.1, B.low_pos]

include hlam in
/-- A cutting bump leaves nothing near the middle of an upper bridge. -/
theorem not_pos_of_cut {q : EuclideanSpace ℝ (Fin 3)} {i : Fin g} {t : ℝ} (ht : t ≤ 0)
    (hcut : B.cut ≤ -t * lam i) (hx : |q 0 - centre g i| ≤ B.deep) (h : height g lam q ≤ t) :
    q 1 ≤ 0 := by
  by_contra! hy
  obtain ⟨hz, hP⟩ := nonneg_of_height_le hlam ht h
  have hxa : |q 0 - centre g i| ≤ halfWidth g := hx.trans (B.deep_lt i).2.le
  have hb : halfWidth g < q 1 := by
    simpa [abs_of_pos hy] using (bridge_of_profile_nonneg hxa hP).1
  rw [weight_eq_of_slab lam hxa, cutoff_eq_one i hb.le, mul_one] at hz
  have h1 := B.profile_lt i (q 0) (q 1) _ (abs_nonneg _) hx
  rw [sq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_right hcut (expNegInvGlue.nonneg
    (halfWidth g ^ 2 - (q 0 - centre g i) ^ 2))
  unfold bump at hz
  nlinarith [sq_nonneg (q 2)]

include hlam in
/-- Where the bump is too small to cut the bridge stays open. -/
theorem height_lt_of_small {i : Fin g} {t x : ℝ} (ht : t ∈ Icc (-B.small) 0)
    (hs : -t * lam i ≤ B.low / 4) (hx : |x - centre g i| ≤ halfWidth g) :
    height g lam !₂[x, 3 * halfWidth g, 0] < t := by
  have ha := halfWidth_pos i
  rw [height, div_lt_iff₀ (zero_lt_one.trans_le (one_le_weight hlam _ _))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
  rw [weight_eq_of_slab lam hx, cutoff_eq_one i (by linarith), mul_one]
  have h1 : -t * lam i * bump g i x ≤ B.low / 4 * 1 :=
    mul_le_mul hs (bump_le_one i _) (expNegInvGlue.nonneg _) (by linarith [B.low_pos])
  linarith [B.low_le i x hx, B.small_le, ht.1, B.low_pos]

include hlam in
/-- **Half discs.** On either half of a cut upper bridge the level has one critical point of `x`,
a nondegenerate minimum towards the middle, and no point of the sublevel is nearer to it. -/
theorem exists_half_disc {i : Fin g} {t : ℝ} (ht : t ∈ Ico (-B.small) 0)
    (hcut : B.cut ≤ -t * lam i) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ x₀ y₀, e * (x₀ - centre g i) ∈ Ioo 0 (halfWidth g) ∧ halfWidth g < y₀ ∧
      height g lam !₂[x₀, y₀, 0] = t ∧
      fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 1 1) = 0 ∧
      fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 2 1) = 0 ∧
      e * fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 0 1) < 0 ∧
      0 < deriv (deriv fun s => height g lam !₂[x₀, s, 0]) y₀ ∧
      ∀ q : EuclideanSpace ℝ (Fin 3), e * (q 0 - centre g i) ∈ Icc 0 (halfWidth g) → 0 < q 1 →
        (height g lam q ≤ t → e * x₀ ≤ e * q 0) ∧
        (height g lam q = t → fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) = 0 →
          fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) = 0 →
            q = !₂[x₀, y₀, 0]) := by
  have ha := halfWidth_pos i
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> ring
  let s := -t * lam i
  have hs : 0 ≤ s := mul_nonneg (by linarith [ht.2]) (hlam i)
  let G (p : ℝ × ℝ) : ℝ := profile g (centre g i + e * p.1) p.2 - -t -
    s * expNegInvGlue (halfWidth g ^ 2 - p.1 ^ 2)
  have hG : Continuous G := by
    have : Continuous expNegInvGlue := expNegInvGlue.contDiff (n := 0) |>.continuous
    have h1 : Continuous fun p : ℝ × ℝ => profile g (centre g i + e * p.1) p.2 :=
      (contDiff_planeProfile (n := 0)).continuous.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ => (centre g i + e * p.1, p.2))
    exact (h1.sub continuous_const).sub (continuous_const.mul (this.comp (by fun_prop)))
  -- the height on an upper bridge in these terms
  have hheight : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0 - centre g i| ≤ halfWidth g →
      halfWidth g ≤ q 1 → ∀ d, q 0 = centre g i + e * d →
      (height g lam q ≤ t ↔ q 2 ^ 2 ≤ G (d, q 1)) ∧ (height g lam q = t ↔ q 2 ^ 2 = G (d, q 1)) :=
    fun q hx hy d hd => by
      have hpos := zero_lt_one.trans_le (one_le_weight hlam (q 0) (q 1))
      have e1 : G (d, q 1) = profile g (q 0) (q 1) + t * weight g lam (q 0) (q 1) := by
        rw [weight_eq_of_slab lam hx, cutoff_eq_one i hy, hd, bump_slab i he]
        simp only [G, s]
        ring
      rw [height, div_le_iff₀ hpos, div_eq_iff hpos.ne', e1]
      constructor <;> constructor <;> intro h <;> linarith
  -- the nearest point to the middle
  let Z := (Icc 0 (halfWidth g) ×ˢ Icc (halfWidth g) 1) ∩ G ⁻¹' Ici 0
  have hZ : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_Ici.preimage hG)
  have hsl : ∀ d ∈ Icc 0 (halfWidth g), |centre g i + e * d - centre g i| ≤ halfWidth g :=
    fun d hd => by rw [slab_point i he hd.1]; exact hd.2
  have hne : Z.Nonempty := by
    refine ⟨(halfWidth g, 3 * halfWidth g), ⟨⟨ha.le, le_rfl⟩, by linarith, ?_⟩, ?_⟩
    · have hm := (profile_pos_mid i (hsl _ ⟨ha.le, le_rfl⟩))
      have := (bridge_of_profile_nonneg (hsl _ ⟨ha.le, le_rfl⟩) hm.le).2
      rwa [abs_of_pos (by linarith)] at this
    · simp only [G, mem_preimage, mem_Ici, sub_self, expNegInvGlue.zero, mul_zero, sub_zero]
      linarith [B.low_le i _ (hsl _ ⟨ha.le, le_rfl⟩), ht.1, B.small_le, B.low_pos]
  obtain ⟨⟨d₀, y₁⟩, hp, hmin⟩ := hZ.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨⟨hd₀, hy₁⟩, hG₁⟩ := hp
  have hdeep : B.deep < d₀ := not_le.1 fun hle => by
    have h1 := B.profile_lt i (centre g i + e * d₀) y₁ d₀ hd₀.1 hle
    have h2 := mul_le_mul_of_nonneg_right hcut (expNegInvGlue.nonneg (halfWidth g ^ 2 - d₀ ^ 2))
    simp only [G, s, mem_preimage, mem_Ici] at hG₁
    linarith [ht.2]
  have hd₀pos : 0 < d₀ := by linarith [(B.deep_lt i).1]
  obtain ⟨y₀, hy₀, hy₀1, hcrit, hmax⟩ := exists_maximum (hsl d₀ hd₀)
  have hP₁ : 0 ≤ profile g (centre g i + e * d₀) y₁ := by
    simp only [G, mem_preimage, mem_Ici] at hG₁
    linarith [mul_nonneg hs (expNegInvGlue.nonneg (halfWidth g ^ 2 - d₀ ^ 2)), ht.2]
  have hG₀ : G (d₀, y₀) = 0 := by
    have h1 : 0 ≤ G (d₀, y₀) := le_trans (mem_Ici.1 hG₁)
      (by simp only [G]; linarith [hmax y₁ (by linarith [hy₁.1]) hP₁])
    refine le_antisymm (le_of_not_gt fun hgt => ?_) h1
    have hev : ∀ᶠ d in 𝓝 d₀, 0 < G (d, y₀) ∧ 0 < d :=
      (continuousAt_const.eventually_lt
        (hG.comp (continuous_id.prodMk continuous_const)).continuousAt hgt).and
        (eventually_gt_nhds hd₀pos)
    obtain ⟨d, ⟨hd1, hd2⟩, hd3⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
        ∀ᶠ d in 𝓝[<] d₀, _).exists
    have hmem : (d, y₀) ∈ Z :=
      ⟨⟨⟨hd2.le, (le_of_lt hd3).trans hd₀.2⟩, hy₀.le, hy₀1⟩, mem_Ici.2 hd1.le⟩
    exact absurd (hmin hmem) (not_le.2 hd3)
  have hlt : d₀ < halfWidth g := hd₀.2.lt_of_ne fun h => by
    subst h
    simp only [G, sub_self, expNegInvGlue.zero, mul_zero, sub_zero] at hG₀
    linarith [B.low_le i _ (hsl _ hd₀), hmax _ (by linarith)
      (profile_pos_mid i (hsl _ hd₀)).le, ht.1, B.small_le, B.low_pos]
  have hd₀' : e * (centre g i + e * d₀ - centre g i) = d₀ := by
    rw [add_sub_cancel_left, ← mul_assoc, hee, one_mul]
  have hx₀ : |centre g i + e * d₀ - centre g i| < halfWidth g := by
    rwa [slab_point i he hd₀pos.le]
  refine ⟨centre g i + e * d₀, y₀, by rw [hd₀']; exact ⟨hd₀pos, hlt⟩, hy₀, ?_, ?_, ?_, ?_, ?_,
    fun q hq hqy => ?_⟩
  · refine (hheight _ (by simpa using hx₀.le) (by simpa using hy₀.le) d₀ (by simp)).2.2 ?_
    simp [hG₀]
  · have h := fderiv_height_apply hlam !₂[centre g i + e * d₀, y₀, 0] (EuclideanSpace.single 1 1)
      (hasDerivAt_weight_bridge lam (i := i) (x := centre g i + e * d₀) (y := y₀) hx₀ hy₀ _ _)
    simp [(hasDerivAt_profile_fderiv g _ _).unique hcrit] at h
    exact h.resolve_right (zero_lt_one.trans_le (one_le_weight hlam _ _)).ne'
  · have h := fderiv_height_apply hlam !₂[centre g i + e * d₀, y₀, 0] (EuclideanSpace.single 2 1)
      (hasDerivAt_weight_bridge lam (i := i) (x := centre g i + e * d₀) (y := y₀) hx₀ hy₀ _ _)
    simp [Prod.mk_zero_zero] at h
    exact h.resolve_right (zero_lt_one.trans_le (one_le_weight hlam _ _)).ne'
  · have h := fderiv_height_apply hlam !₂[centre g i + e * d₀, y₀, 0] (EuclideanSpace.single 0 1)
      (hasDerivAt_weight_bridge lam (i := i) (x := centre g i + e * d₀) (y := y₀) hx₀ hy₀ _ _)
    have hval : height g lam !₂[centre g i + e * d₀, y₀, 0] = t :=
      (hheight _ (by simpa using hx₀.le) (by simpa using hy₀.le) d₀ (by simp)).2.2 (by simp [hG₀])
    rw [hval] at h
    simp at h
    rw [bump_slab i he, mul_pow, show e ^ 2 = 1 by rw [sq, hee], one_mul] at h
    have hPd : s * expNegInvGlue (halfWidth g ^ 2 - d₀ ^ 2) =
        profile g (centre g i + e * d₀) y₀ - -t := by simp only [G] at hG₀; linarith
    have h4 := B.steep i d₀ hdeep.le hlt
    have h5 : B.low / 4 * (2 * d₀ / (halfWidth g ^ 2 - d₀ ^ 2) ^ 2) ≤
        s * expNegInvGlue (halfWidth g ^ 2 - d₀ ^ 2) *
          (2 * d₀ / (halfWidth g ^ 2 - d₀ ^ 2) ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by positivity) (sq_nonneg _))
      rw [hPd]
      linarith [B.low_le i _ hx₀.le, hmax _ (by linarith) (profile_pos_mid i hx₀.le).le,
        ht.1, B.small_le, B.low_pos]
    have h6 := abs_le.1 (B.slope_le (centre g i + e * d₀) y₀ (abs_le_one_of_slab hx₀.le)
      (abs_le.2 ⟨by linarith, hy₀1⟩))
    have hD := zero_lt_one.trans_le (one_le_weight hlam (centre g i + e * d₀) y₀)
    have hk : e * fderiv ℝ (height g lam) !₂[centre g i + e * d₀, y₀, 0]
          (EuclideanSpace.single 0 1) * weight g lam (centre g i + e * d₀) y₀ =
        -(e * fderiv ℝ (planeProfile g) (centre g i + e * d₀, y₀) (1, 0)) -
          s * expNegInvGlue (halfWidth g ^ 2 - d₀ ^ 2) *
            (2 * d₀ / (halfWidth g ^ 2 - d₀ ^ 2) ^ 2) := by
      simp only [s]
      linear_combination e * h + (t * lam i * expNegInvGlue (halfWidth g ^ 2 - d₀ ^ 2) *
        (2 * d₀ / (halfWidth g ^ 2 - d₀ ^ 2) ^ 2)) * hee
    refine not_le.1 fun hle => ?_
    have := mul_nonneg hle hD.le
    rcases he with rfl | rfl <;> linarith [h6.1, h6.2]
  · have hev : (fun s => height g lam !₂[centre g i + e * d₀, s, 0]) =ᶠ[𝓝 y₀]
        fun s => -(1 + lam i * bump g i (centre g i + e * d₀))⁻¹ *
          profile g (centre g i + e * d₀) s := by
      filter_upwards [eventually_gt_nhds hy₀] with s hs
      simp [height, weight_eq_of_slab lam hx₀.le, cutoff_eq_one i hs.le, div_eq_mul_inv, mul_comm]
    rw [hev.deriv.deriv_eq]
    simp only [deriv_const_mul_field', deriv_const_mul_field]
    refine mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.2 ?_))
      (deriv_deriv_profile_neg hx₀.le ?_ hcrit)
    · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hlam i) (expNegInvGlue.nonneg _))
    · exact (profile_pos_mid i hx₀.le).trans_le (hmax _ (by linarith) (profile_pos_mid i hx₀.le).le)
  -- nothing nearer, nothing else critical
  obtain ⟨d, hd, hqd⟩ : ∃ d ∈ Icc 0 (halfWidth g), q 0 = centre g i + e * d :=
    ⟨_, hq, by rw [← mul_assoc, hee, one_mul, add_sub_cancel]⟩
  have hxq : |q 0 - centre g i| ≤ halfWidth g := hqd ▸ hsl d hd
  have hkey : height g lam q ≤ t → halfWidth g < q 1 ∧ q 1 ≤ 1 ∧ d₀ ≤ d ∧ 0 ≤ G (d, q 1) :=
    fun h => by
      obtain ⟨-, hP⟩ := nonneg_of_height_le hlam ht.2.le h
      have hb := bridge_of_profile_nonneg hxq hP
      rw [abs_of_pos hqy] at hb
      have hGq := (sq_nonneg (q 2)).trans ((hheight q hxq hb.1.le d hqd).1.1 h)
      exact ⟨hb.1, hb.2, hmin (⟨⟨hd, hb.1.le, hb.2⟩, hGq⟩ : (d, q 1) ∈ Z), hGq⟩
  refine ⟨fun h => ?_, fun h h1 h2 => ?_⟩
  · obtain ⟨-, -, hle, -⟩ := hkey h
    rw [hqd, mul_add, mul_add, ← mul_assoc, ← mul_assoc, hee, one_mul, one_mul]
    linarith
  obtain ⟨hb, hb1, hle, hGq⟩ := hkey h.le
  obtain ⟨hP⟩ : Nonempty (PLift (0 ≤ profile g (q 0) (q 1))) :=
    ⟨⟨(nonneg_of_height_le hlam ht.2.le h.le).2⟩⟩
  have hwpos := zero_lt_one.trans_le (one_le_weight hlam (q 0) (q 1))
  have hw : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
      HasDerivAt (fun t => weight g lam (q 0 + t * v 0) (q 1 + t * v 1)) 0 0 := fun v hv => by
    refine (hasDerivAt_const (0 : ℝ) (1 + lam i * bump g i (q 0))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt
      (by fun_prop : Continuous fun t : ℝ => q 1 + t * v 1).continuousAt
      (by simpa using hb : halfWidth g < q 1 + (0 : ℝ) * v 1)] with t ht
    rw [hv, mul_zero, add_zero, weight_eq_of_slab lam hxq, cutoff_eq_one i ht.le, mul_one]
  have ey := fderiv_height_apply hlam q (EuclideanSpace.single 1 1) (hw _ (by simp))
  have ez := fderiv_height_apply hlam q (EuclideanSpace.single 2 1) (hw _ (by simp))
  rw [h1] at ey
  rw [h2] at ez
  simp [Prod.mk_zero_zero] at ey ez
  have hPy : HasDerivAt (profile g (q 0)) 0 (q 1) := ey ▸ hasDerivAt_profile_fderiv g (q 0) (q 1)
  have hG' : G (d, q 1) = 0 := by
    rw [← (hheight q hxq hb.le d hqd).2.1 h, ez]
    norm_num
  have hPpos : 0 < profile g (q 0) (q 1) := by
    simp only [G, ← hqd] at hG'
    linarith [mul_nonneg hs (expNegInvGlue.nonneg (halfWidth g ^ 2 - d ^ 2)), ht.2]
  have hmaxq : ∀ y' : ℝ, profile g (q 0) y' ≤ profile g (q 0) (q 1) := fun y' => by
    by_cases hy' : y' ^ 2 = q 1 ^ 2
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy' with h | h <;> simp [h, profile_neg]
    · exact (profile_lt_of_critical hxq hPpos hPy hy').le
  have hdd : d = d₀ := by
    refine le_antisymm (le_of_not_gt fun hgt => ?_) hle
    have hex := B.excess_pos he hdeep.le hgt hd.2 (abs_le.2 ⟨by linarith, hy₀1⟩)
      (by linarith [ht.1] : -t ≤ B.small)
      ((B.low_le i _ hx₀.le).trans (hmax _ (by linarith) (profile_pos_mid i hx₀.le).le))
      (s := s) (by simp only [G] at hG₀; linarith)
    have := hmaxq y₀
    rw [hqd] at this
    simp only [G] at hG'
    linarith
  subst hdd
  have hy : q 1 = y₀ := by
    by_contra hne
    have hne' : q 1 ^ 2 ≠ y₀ ^ 2 := fun h => hne ((sq_eq_sq₀ hqy.le (by linarith)).1 h)
    have := profile_lt_of_critical hx₀.le ((profile_pos_mid i hx₀.le).trans_le
      (hmax _ (by linarith) (profile_pos_mid i hx₀.le).le)) hcrit hne'
    have h' := hmaxq y₀
    rw [hqd] at h'
    linarith
  ext j
  fin_cases j
  · exact hqd
  · exact hy
  · exact ez

end Bounds

/-- **The levels of the tower.** For an order `σ` of the bridges, weights and increasing levels
ending at zero, such that: the levels are regular; between two of them all is regular off the
bridge between; at the ends of the slabs the levels in this range are transversal; at the level
`k` the upper bridges from the `k`-th on are cut and the others open; each half of a cut bridge
is a disc with one minimum of `x` towards the middle. -/
theorem exists_levels (g : ℕ) (σ : Equiv.Perm (Fin g)) :
    ∃ (lam : Fin g → ℝ) (c : Fin (g + 1) → ℝ), (∀ i, 0 < lam i) ∧ StrictMono c ∧
      c (Fin.last g) = 0 ∧
      (∀ k q, height g lam q = c k → fderiv ℝ (height g lam) q ≠ 0) ∧
      (∀ (i : Fin g) q, height g lam q ∈ Icc (c (σ i).castSucc) (c (σ i).succ) →
        (halfWidth g ≤ |q 0 - centre g i| ∨ q 1 ≤ 0) → fderiv ℝ (height g lam) q ≠ 0) ∧
      (∀ (i : Fin g) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - centre g i| ≤ halfWidth g →
        height g lam q ≤ 0 → halfWidth g < |q 1| ∧ |q 1| ≤ 1) ∧
      (∀ (i : Fin g) q, |q 0 - centre g i| = halfWidth g → height g lam q ∈ Icc (c 0) 0 →
        fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
          fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0) ∧
      (∀ (i : Fin g) (k : Fin (g + 1)) q, (k : ℕ) ≤ σ i → q 0 = centre g i →
        height g lam q ≤ c k → q 1 ≤ 0) ∧
      (∀ (i : Fin g) (k : Fin (g + 1)) x, (σ i : ℕ) < k → |x - centre g i| ≤ halfWidth g →
        height g lam !₂[x, 3 * halfWidth g, 0] < c k) ∧
      ∀ (i : Fin g) (k : Fin (g + 1)), (k : ℕ) ≤ σ i → ∀ e : ℝ, e = 1 ∨ e = -1 →
        ∃ x₀ y₀, e * (x₀ - centre g i) ∈ Ioo 0 (halfWidth g) ∧ halfWidth g < y₀ ∧
          height g lam !₂[x₀, y₀, 0] = c k ∧
          fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 1 1) = 0 ∧
          fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 2 1) = 0 ∧
          e * fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 0 1) < 0 ∧
          0 < deriv (deriv fun s => height g lam !₂[x₀, s, 0]) y₀ ∧
          ∀ q : EuclideanSpace ℝ (Fin 3),
            e * (q 0 - centre g i) ∈ Icc 0 (halfWidth g) → 0 < q 1 →
            (height g lam q ≤ c k → e * x₀ ≤ e * q 0) ∧
            (height g lam q = c k →
              fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) = 0 →
              fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) = 0 →
                q = !₂[x₀, y₀, 0]) := by
  obtain ⟨B⟩ := nonempty_bounds g
  have hS := B.cut_pos
  have hε := B.small_pos
  have hL := B.low_pos
  let Q := B.cut / (B.low / 4) + 1
  have hQ : 1 < Q := lt_add_of_pos_left 1 (by positivity)
  let lam : Fin g → ℝ := fun i => B.cut * Q ^ (σ i : ℕ) / B.small
  let c : Fin (g + 1) → ℝ := fun k => if (k : ℕ) < g then -(B.small / Q ^ (k : ℕ)) else 0
  have hlam : ∀ i, 0 < lam i := fun i => by positivity
  have hmem : ∀ k, c k ∈ Icc (-B.small) 0 := fun k => by
    simp only [c]
    split_ifs
    · refine ⟨neg_le_neg (div_le_self hε.le (one_le_pow₀ hQ.le)), neg_nonpos.2 ?_⟩
      positivity
    · exact ⟨neg_nonpos.2 hε.le, le_rfl⟩
  have hlow : ∀ (i : Fin g) (k : Fin (g + 1)) t, (k : ℕ) ≤ σ i → t ≤ c k →
      B.cut ≤ -t * lam i := fun i k t hki ht => by
    have hk : (k : ℕ) < g := hki.trans_lt (σ i).2
    have h1 : B.small / Q ^ (k : ℕ) ≤ -t := by
      simp only [c, hk, if_true] at ht
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (hlam i).le)
    have e : B.small / Q ^ (k : ℕ) * lam i = B.cut * Q ^ ((σ i : ℕ) - k) := by
      simp only [lam]
      rw [pow_sub₀ Q (by positivity) hki]
      field_simp
    rw [e]
    exact le_mul_of_one_le_right hS.le (one_le_pow₀ hQ.le)
  have hhigh : ∀ (i : Fin g) (k : Fin (g + 1)) t, (σ i : ℕ) < k → c k ≤ t →
      -t * lam i ≤ B.low / 4 := fun i k t hik ht => by
    refine (mul_le_mul_of_nonneg_right (neg_le_neg ht) (hlam i).le).trans ?_
    simp only [c]
    split_ifs with hk
    · rw [neg_neg]
      have e : B.small / Q ^ (k : ℕ) * lam i = B.cut / Q ^ ((k : ℕ) - σ i) := by
        simp only [lam]
        rw [pow_sub₀ Q (by positivity) hik.le]
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_self_pow₀ hQ.le (Nat.sub_ne_zero_of_lt hik)) (by positivity))
      simp only [Q, mul_add, mul_div_cancel₀ _ (by positivity : B.low / 4 ≠ 0)]
      linarith
    · simp only [neg_zero, zero_mul]
      positivity
  have hmono : StrictMono c := Fin.strictMono_iff_lt_succ.2 fun k => by
    simp only [c, Fin.val_castSucc, Fin.val_succ, k.2, if_true]
    split_ifs
    · exact neg_lt_neg (div_lt_div_of_pos_left hε (by positivity) (pow_lt_pow_right₀ hQ (by omega)))
    · exact neg_neg_of_pos (by positivity)
  refine ⟨lam, c, hlam, hmono, by simp [c], fun k q hq => ?_, fun j q hq hoff => ?_,
    fun i q hx hq => bridge_of_profile_nonneg hx
      (nonneg_of_height_le (fun i => (hlam i).le) le_rfl hq).2,
    fun i q hx hq => B.fderiv_height_slice (fun i => (hlam i).le) hx
      ⟨(hmem 0).1.trans hq.1, hq.2⟩,
    fun i k q hki hx hq => B.not_pos_of_cut (fun i => (hlam i).le) (hmem k).2
      (hlow i k _ hki le_rfl)
      (by rw [hx, sub_self, abs_zero]; linarith [(B.deep_lt i).1, halfWidth_pos i]) hq,
    fun i k x hik hx => B.height_lt_of_small (fun i => (hlam i).le) (hmem k)
      (hhigh i k _ hik le_rfl) hx,
    fun i k hki e he => B.exists_half_disc (fun i => (hlam i).le)
      ⟨(hmem k).1, ?_⟩ (hlow i k _ hki le_rfl) he⟩
  · refine B.fderiv_height_ne_zero (fun i => (hlam i).le) (hq ▸ hmem k) fun i _ _ => ?_
    rcases le_or_gt (k : ℕ) (σ i) with h | h
    · exact Or.inr (hlow i k _ h hq.le)
    · exact Or.inl (hhigh i k _ h hq.ge)
  · refine B.fderiv_height_ne_zero (fun i => (hlam i).le)
      ⟨(hmem _).1.trans hq.1, hq.2.trans (hmem _).2⟩ fun i hx hy => ?_
    have hij : i ≠ j := by
      rintro rfl
      rcases hoff with h | h <;> linarith
    rcases lt_or_gt_of_ne (fun h => hij (σ.injective (Fin.ext h)) : (σ i : ℕ) ≠ σ j) with h | h
    · exact Or.inl (hhigh i (σ j).castSucc _ (by simpa using h) hq.1)
    · exact Or.inr (hlow i (σ j).succ _ (by simpa using h) hq.2)
  · simp only [c, hki.trans_lt (σ i).2, if_true]
    exact neg_neg_of_pos (by positivity)

end FusionFieldTheory.Handles.Tower
