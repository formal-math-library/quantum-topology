/-
A diffeomorphism of the disc which makes the radii near a pole parallel.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Polar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The shear at a pole

Along each curve parallel to the circle in the direction of the diameter through a pole, a small
move carries the point of each radius to the point of the vertical through the end of that radius.
Cut off near the pole it is a diffeomorphism of the disc which fixes the circle and the diameter
and after which the radii near the pole are vertical.

## Main results

* `DefectTQFT.FRS.exists_poleShear`: the diffeomorphism.
-/

open Set Filter Manifold
open scoped ContDiff Manifold Topology Real
open MonotoneInterpolation (switch switch_of_le switch_of_ge switch_nonneg switch_le_one
  contDiff_switch)

noncomputable section

namespace DefectTQFT.FRS

open FlatDisc

namespace PoleShear

/-- The height of a point under the circle on the side `b`, along the vertical. -/
def edgeHeight (b : Bool) (p : ℝ × ℝ) : ℝ := √(1 - p.1 ^ 2) - side b * p.2

/-- The point over `x` at a height under the circle. -/
def edgePoint (b : Bool) (u x : ℝ) : ℝ × ℝ := (x, side b * (√(1 - x ^ 2) - u))

theorem edgePoint_edgeHeight (b : Bool) (p : ℝ × ℝ) :
    edgePoint b (edgeHeight b p) p.1 = p := by
  refine Prod.ext rfl ?_
  show side b * (√(1 - p.1 ^ 2) - (√(1 - p.1 ^ 2) - side b * p.2)) = p.2
  cases b <;> simp [side]

theorem edgeHeight_edgePoint (b : Bool) (u x : ℝ) : edgeHeight b (edgePoint b u x) = u := by
  show √(1 - x ^ 2) - side b * (side b * (√(1 - x ^ 2) - u)) = u
  cases b <;> simp [side]

/-- What the radius through a point falls short of `1`, relative to it. -/
def defect (p : ℝ × ℝ) : ℝ := 1 / √(p.2 ^ 2 + (√(1 - p.2 ^ 2) - p.1) ^ 2) - 1

theorem defect_zero {x : ℝ} (hx : |x| ≤ 1) : defect (0, x) = 0 := by
  have h : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  have h' : x ^ 2 + (√(1 - x ^ 2) - 0) ^ 2 = 1 := by
    rw [sub_zero, Real.sq_sqrt (by linarith)]
    ring
  show 1 / √(x ^ 2 + (√(1 - x ^ 2) - 0) ^ 2) - 1 = 0
  rw [h', Real.sqrt_one, div_one, sub_self]

theorem contDiffAt_defect {p : ℝ × ℝ} (hu : |p.1| < 1 / 4) (hx : |p.2| < 1 / 4) :
    ContDiffAt ℝ ∞ defect p := by
  have h1 : 0 < 1 - p.2 ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
  have h2 : 0 < √(1 - p.2 ^ 2) - p.1 := by
    have h3 : (1 / 4 : ℝ) < √(1 - p.2 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith [sq_abs p.2, abs_nonneg p.2]
    linarith [le_abs_self p.1]
  have h3 : 0 < p.2 ^ 2 + (√(1 - p.2 ^ 2) - p.1) ^ 2 := by positivity
  exact (contDiffAt_const.div (((contDiffAt_snd.pow 2).add
    ((((contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt h1.ne').sub contDiffAt_fst).pow 2)).sqrt
      h3.ne') (Real.sqrt_pos.2 h3).ne').sub contDiffAt_const

/-- A bump, `1` up to `1/2` and `0` from `1` on. -/
def bump (s : ℝ) : ℝ := 1 - switch (1 / 4) 1 (s ^ 2)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  contDiff_const.sub ((contDiff_switch _ _).comp (contDiff_id.pow 2))

theorem bump_mem (s : ℝ) : bump s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (switch_le_one _ _ _), sub_le_self _ (switch_nonneg _ _ _)⟩

theorem bump_of_le {s : ℝ} (h : |s| ≤ 1 / 2) : bump s = 1 := by
  rw [bump, switch_of_le (by norm_num) (by nlinarith [sq_abs s, abs_nonneg s]), sub_zero]

theorem bump_of_ge {s : ℝ} (h : 1 ≤ |s|) : bump s = 0 := by
  rw [bump, switch_of_ge (by norm_num) ((one_le_sq_iff_one_le_abs s).2 h), sub_self]

theorem exists_deriv_bump_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |s| ≤ 1 → |deriv bump s| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((contDiff_bump.continuous_deriv (by simp)).continuousOn)
  exact ⟨max M 0, le_max_right _ _, fun s hs =>
    (hM s (abs_le.1 hs)).trans (le_max_left _ _)⟩

/-- The horizontal move at a height. -/
def move (η : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 + bump (p.2 / η) * bump (p.1 / η) * (p.2 * defect p)

theorem move_of_ge {η : ℝ} (hη : 0 < η) {p : ℝ × ℝ} (h : η ≤ |p.1| ∨ η ≤ |p.2|) :
    move η p = p.2 := by
  have hd : ∀ s : ℝ, η ≤ |s| → bump (s / η) = 0 := fun s hs =>
    bump_of_ge (by rwa [abs_div, abs_of_pos hη, le_div_iff₀ hη, one_mul])
  rcases h with h | h
  · rw [move, hd _ h, mul_zero, zero_mul, add_zero]
  · rw [move, hd _ h, zero_mul, zero_mul, add_zero]

/-- **The move is a fibrewise diffeomorphism** when it is supported near enough to `0`. -/
theorem exists_good_width {θ : ℝ} (hθ : 0 < θ) :
    ∃ η ∈ Ioo (0 : ℝ) θ, η < 1 / 8 ∧ ContDiff ℝ ∞ (move η) ∧
      ∀ u x, 0 < deriv (fun y => move η (u, y)) x := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_bump_le
  set e : ℝ := 1 / (4 * (M + 1)) with he
  have he0 : 0 < e := by positivity
  have hU : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), |p.1| < 1 / 4 ∧ |p.2| < 1 / 4 ∧ |defect p| < e ∧
      |p.2 * fderiv ℝ defect p (0, 1)| < e := by
    have hd := contDiffAt_defect (p := 0) (by norm_num) (by norm_num)
    have h0 : defect (0 : ℝ × ℝ) = 0 := defect_zero (x := 0) (by norm_num)
    have h1 : ContinuousAt (fun p => p.2 * fderiv ℝ defect p (0, 1)) (0 : ℝ × ℝ) :=
      continuousAt_snd.mul ((hd.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact continuousAt_fst.abs.eventually_lt_const (by norm_num)
    · exact continuousAt_snd.abs.eventually_lt_const (by norm_num)
    · exact hd.continuousAt.abs.eventually_lt_const (by
        show |defect 0| < e
        rw [h0, abs_zero]
        exact he0)
    · exact h1.abs.eventually_lt_const (by simpa using he0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hU
  set η := min (min (ρ / 2) (θ / 2)) (1 / 16) with hη
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hηρ : η < ρ := by
    linarith [(min_le_left (min (ρ / 2) (θ / 2)) (1 / 16)).trans (min_le_left _ _)]
  have hbox : ∀ p : ℝ × ℝ, |p.1| ≤ η → |p.2| ≤ η → |p.1| < 1 / 4 ∧ |p.2| < 1 / 4 ∧
      |defect p| < e ∧ |p.2 * fderiv ℝ defect p (0, 1)| < e := fun p h1 h2 => hball (by
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (max_le h1 h2).trans_lt hηρ)
  have hev : ∀ p : ℝ × ℝ, η < |p.1| ∨ η < |p.2| → move η =ᶠ[𝓝 p] fun q => q.2 := fun p h => by
    rcases h with h | h
    · filter_upwards [continuous_fst.abs.continuousAt.eventually_const_lt h] with q hq using
        move_of_ge hη0 (Or.inl hq.le)
    · filter_upwards [continuous_snd.abs.continuousAt.eventually_const_lt h] with q hq using
        move_of_ge hη0 (Or.inr hq.le)
  have hηθ : η < θ := by
    have h1 : η ≤ θ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hη8 : η < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨η, ⟨hη0, hηθ⟩, hη8, contDiff_iff_contDiffAt.2 fun p => ?_, fun u x => ?_⟩
  · by_cases h : η < |p.1| ∨ η < |p.2|
    · exact contDiffAt_snd.congr_of_eventuallyEq (hev p h)
    · rw [not_or, not_lt, not_lt] at h
      obtain ⟨h1, h2, -⟩ := hbox p h.1 h.2
      exact contDiffAt_snd.add ((((contDiff_bump.comp (contDiff_snd.div_const η)).mul
        (contDiff_bump.comp (contDiff_fst.div_const η))).contDiffAt).mul
          (contDiffAt_snd.mul (contDiffAt_defect h1 h2)))
  · by_cases h : η ≤ |u| ∨ η < |x|
    · have hid : (fun y => move η (u, y)) =ᶠ[𝓝 x] fun y => y := by
        rcases h with h | h
        · exact Eventually.of_forall fun y => move_of_ge hη0 (Or.inl h)
        · filter_upwards [continuous_abs.continuousAt.eventually_const_lt h] with y hy using
            move_of_ge hη0 (Or.inr hy.le)
      rw [hid.deriv_eq, deriv_id'']
      exact one_pos
    rw [not_or, not_le, not_lt] at h
    obtain ⟨h1, h2, hd, hd'⟩ := hbox (u, x) h.1.le h.2
    set D : ℝ := fderiv ℝ defect (u, x) (0, 1) with hD
    have hdef : HasDerivAt (fun y => defect (u, y)) D x :=
      ((contDiffAt_defect h1 h2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x u).prodMk (hasDerivAt_id x))
    have hb : HasDerivAt (fun y => bump (y / η)) (deriv bump (x / η) * (1 / η)) x :=
      HasDerivAt.comp (h₂ := bump) x (contDiff_bump.differentiable (by simp) _).hasDerivAt
        ((hasDerivAt_id x).div_const η)
    have hder : HasDerivAt (fun y => move η (u, y))
        (1 + (deriv bump (x / η) * (1 / η) * bump (u / η) * (x * defect (u, x)) +
          bump (x / η) * bump (u / η) * (1 * defect (u, x) + x * D))) x :=
      (hasDerivAt_id x).add ((hb.mul_const (bump (u / η))).mul ((hasDerivAt_id x).mul hdef))
    rw [hder.deriv]
    have hxη : |x / η| ≤ 1 := by
      rw [abs_div, abs_of_pos hη0, div_le_one hη0]
      exact h.2
    obtain ⟨b0, b1⟩ := bump_mem (u / η)
    obtain ⟨c0, c1⟩ := bump_mem (x / η)
    have hA : |deriv bump (x / η) * (1 / η) * bump (u / η) * (x * defect (u, x))| ≤ M * e := by
      rw [show deriv bump (x / η) * (1 / η) * bump (u / η) * (x * defect (u, x)) =
        deriv bump (x / η) * (x / η) * (bump (u / η) * defect (u, x)) by ring, abs_mul,
        abs_mul (deriv bump (x / η)), abs_mul (bump (u / η)), abs_of_nonneg b0]
      exact mul_le_mul (by
          simpa using mul_le_mul (hM _ hxη) hxη (abs_nonneg _) hM0)
        (by simpa using mul_le_mul b1 hd.le (abs_nonneg _) zero_le_one) (by positivity) hM0
    have hB : |bump (x / η) * bump (u / η) * (1 * defect (u, x) + x * D)| ≤ 2 * e := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg c0 b0)]
      refine (mul_le_mul (mul_le_one₀ c1 b0 b1) ((abs_add_le _ _).trans
        (add_le_add (show |1 * defect (u, x)| ≤ e by rw [one_mul]; exact hd.le) hd'.le))
          (abs_nonneg _) zero_le_one).trans ?_
      linarith
    have hMe : M * e + 2 * e < 1 := by
      rw [he]
      field_simp
      nlinarith
    linarith [(abs_le.1 hA).1, (abs_le.1 hB).1]

/-- The map of the plane given by a horizontal map at each height. -/
def planeMap (b : Bool) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  edgePoint b (edgeHeight b p) (G (edgeHeight b p, p.1))

theorem planeMap_of_fixed {b : Bool} {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : G (edgeHeight b p, p.1) = p.1) : planeMap b G p = p := by
  rw [planeMap, h, edgePoint_edgeHeight]

variable {η : ℝ} {b : Bool} {G : ℝ × ℝ → ℝ}

theorem abs_lt_of_fixed (hi : ∀ u, Function.Injective fun x => G (u, x))
    (hfix : ∀ q : ℝ × ℝ, η ≤ |q.1| ∨ η ≤ |q.2| → G q = q.2) {u x : ℝ} (hx : |x| < η) :
    |G (u, x)| < η := by
  by_contra h
  have h1 : G (u, G (u, x)) = G (u, x) := hfix _ (Or.inr (not_lt.1 h))
  have h2 : G (u, x) = x := hi u h1
  exact h (h2.symm ▸ hx)

/-- The map is smooth. -/
theorem contDiff_planeMap (hη : η ∈ Ioo (0 : ℝ) (1 / 8)) (hG : ContDiff ℝ ∞ G)
    (hi : ∀ u, Function.Injective fun x => G (u, x))
    (hfix : ∀ q : ℝ × ℝ, η ≤ |q.1| ∨ η ≤ |q.2| → G q = q.2) :
    ContDiff ℝ ∞ (planeMap b G) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases h : η < |p.1|
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.abs.continuousAt.eventually_const_lt h] with q hq
    exact planeMap_of_fixed (hfix _ (Or.inr hq.le))
  have hs : ∀ {x : ℝ}, |x| < 1 → (1 : ℝ) - x ^ 2 ≠ 0 := fun hx => by
    nlinarith [sq_abs ‹ℝ›, abs_nonneg ‹ℝ›]
  have hp : |p.1| < 1 := by linarith [not_lt.1 h, hη.2]
  have hh : ContDiffAt ℝ ∞ (edgeHeight b) p :=
    ((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sqrt (hs hp)).sub
      (contDiffAt_const.mul contDiffAt_snd)
  have hx : ContDiffAt ℝ ∞ (fun q => G (edgeHeight b q, q.1)) p :=
    hG.contDiffAt.comp p (hh.prodMk contDiffAt_fst)
  have hG1 : |G (edgeHeight b p, p.1)| < 1 := by
    rcases (not_lt.1 h).lt_or_eq with h' | h'
    · linarith [abs_lt_of_fixed hi hfix (u := edgeHeight b p) h', hη.2]
    · rw [hfix _ (Or.inr h'.ge)]
      exact hp
  exact hx.prodMk (contDiffAt_const.mul
    (((contDiffAt_const.sub (hx.pow 2)).sqrt (hs hG1)).sub hh))

/-- A moved point of the disc is close to the pole, and so is its image. -/
theorem planeMap_cases (hη : η ∈ Ioo (0 : ℝ) (1 / 8))
    (hfix : ∀ q : ℝ × ℝ, η ≤ |q.1| ∨ η ≤ |q.2| → G q = q.2) {p : ℝ × ℝ} (hp : p ∈ disc) :
    planeMap b G p = p ∨
      |p.1| < η ∧ edgeHeight b p ∈ Ico 0 η ∧ 1 - 2 * η < side b * p.2 := by
  by_cases h : η ≤ |edgeHeight b p| ∨ η ≤ |p.1|
  · exact Or.inl (planeMap_of_fixed (hfix _ h))
  rw [not_or, not_le, not_le] at h
  have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
  have hy : side b * p.2 ≤ √(1 - p.1 ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, show side b ^ 2 = 1 by cases b <;> simp [side], one_mul]
    linarith
  have h1 : 1 - η ≤ √(1 - p.1 ^ 2) := by
    rw [Real.le_sqrt (by linarith [hη.2]) (by nlinarith [sq_abs p.1, abs_nonneg p.1])]
    nlinarith [sq_abs p.1, abs_nonneg p.1, hη.1, hη.2]
  exact Or.inr ⟨h.2, ⟨sub_nonneg.2 hy, (le_abs_self _).trans_lt h.1⟩, by
    have := (le_abs_self (edgeHeight b p)).trans_lt h.1
    rw [edgeHeight] at this
    linarith⟩

theorem planeMap_mem_disc (hη : η ∈ Ioo (0 : ℝ) (1 / 8))
    (hi : ∀ u, Function.Injective fun x => G (u, x))
    (hfix : ∀ q : ℝ × ℝ, η ≤ |q.1| ∨ η ≤ |q.2| → G q = q.2) {p : ℝ × ℝ} (hp : p ∈ disc) :
    planeMap b G p ∈ disc := by
  rcases planeMap_cases hη hfix (b := b) hp with h | ⟨hx, hu, -⟩
  · rwa [h]
  have hx' := abs_lt_of_fixed hi hfix (u := edgeHeight b p) hx
  set x := G (edgeHeight b p, p.1) with hxdef
  have hsq : x ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    linarith [hη.2]
  have hge : 1 / 4 ≤ √(1 - x ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith [sq_abs x, abs_nonneg x, hη.2]
  have hsq' := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - x ^ 2 by linarith)
  show x ^ 2 + (side b * (√(1 - x ^ 2) - edgeHeight b p)) ^ 2 ≤ 1
  rw [mul_pow, show side b ^ 2 = 1 by cases b <;> simp [side], one_mul]
  nlinarith [hu.1, hu.2, hη.2]

end PoleShear

open PoleShear in
/-- **The shear at a pole.**  Some diffeomorphism of the disc fixes what is `θ` away from the pole
of side `b`, the circle and the diameter through the pole, and carries the points of radii near
the pole onto the verticals through their ends on the circle. -/
theorem exists_poleShear (b : Bool) {θ : ℝ} (hθ : 0 < θ) :
    ∃ D : Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier,
      (∀ x, θ ≤ |(flatCoord x).1| ∨ side b * (flatCoord x).2 ≤ 1 - θ → D x = x) ∧
      (∀ x, (flatCoord x).1 = 0 → D x = x) ∧
      (∀ x, (flatCoord x).1 ^ 2 + (flatCoord x).2 ^ 2 = 1 → D x = x) ∧
      ∃ u₀ > (0 : ℝ), ∀ a ∈ Ioo (-u₀) u₀, ∀ u ∈ Ico 0 u₀, ∃ ρ ∈ Ioc (1 - θ) 1, ∃ φ ∈ Ioo 0 π,
        |φ - π / 2| < θ ∧ Real.cos φ = a ∧ Real.sin φ = √(1 - a ^ 2) ∧
        flatCoord (D (flatPt (capPolar b ρ φ))) = (a, side b * (√(1 - a ^ 2) - u)) := by
  obtain ⟨η, ⟨hη0, hηθ⟩, hη8, hsm, hd⟩ := exists_good_width (θ := θ / 2) (by linarith)
  have hη : η ∈ Ioo (0 : ℝ) (1 / 8) := ⟨hη0, hη8⟩
  have hfix : ∀ q : ℝ × ℝ, η ≤ |q.1| ∨ η ≤ |q.2| → move η q = q.2 := fun q hq => move_of_ge hη0 hq
  have hinj : ∀ u, Function.Injective fun x => move η (u, x) := fun u =>
    (strictMono_of_deriv_pos (hd u)).injective
  obtain ⟨G, hG, hG1, hG2⟩ := Real.exists_contDiff_fibrewise_inverse hsm hd fun u y => by
    by_cases hy : η ≤ |y|
    · exact ⟨y, hfix _ (Or.inr hy)⟩
    · have hends : move η (u, -η) = -η ∧ move η (u, η) = η :=
        ⟨hfix _ (Or.inr (by rw [abs_neg, abs_of_pos hη0])),
          hfix _ (Or.inr (by rw [abs_of_pos hη0]))⟩
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -η ≤ η by linarith)
        (hsm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (show y ∈ Icc (move η (u, -η)) (move η (u, η)) by
          rw [hends.1, hends.2]
          exact abs_le.1 (not_le.1 hy).le)
      exact ⟨x, hx⟩
  have hfix' : ∀ q : ℝ × ℝ, η ≤ |q.1| ∨ η ≤ |q.2| → G q = q.2 := fun q hq => by
    conv_lhs => rw [show q = (q.1, move η q) from Prod.ext rfl (hfix q hq).symm]
    exact hG1 q.1 q.2
  have hinj' : ∀ u, Function.Injective fun x => G (u, x) := fun u x y h => by
    have := congrArg (fun z => move η (u, z)) (show G (u, x) = G (u, y) from h)
    rwa [hG2, hG2] at this
  have hround : ∀ {F F' : ℝ × ℝ → ℝ}, (∀ u x, F' (u, F (u, x)) = x) →
      ∀ p, planeMap b F' (planeMap b F p) = p := fun {F F'} h p => by
    have h1 : edgeHeight b (planeMap b F p) = edgeHeight b p := edgeHeight_edgePoint b _ _
    show edgePoint b (edgeHeight b (planeMap b F p))
      (F' (edgeHeight b (planeMap b F p), F (edgeHeight b p, p.1))) = p
    rw [h1, h, edgePoint_edgeHeight]
  have hsmooth : ∀ {F : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ (planeMap b F) →
      (∀ p ∈ disc, planeMap b F p ∈ disc) →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x => flatPt (planeMap b F (flatCoord x)) :=
    fun hF hFd => contMDiffOn_flatPt.comp_contMDiff (hF.contMDiff.comp contMDiff_flatCoord)
      fun x => hFd _ (flatCoord_mem x)
  have hm : ∀ p ∈ disc, planeMap b (move η) p ∈ disc := fun p =>
    planeMap_mem_disc hη hinj hfix
  have hm' : ∀ p ∈ disc, planeMap b G p ∈ disc := fun p => planeMap_mem_disc hη hinj' hfix'
  let D : Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier :=
    { toFun := fun x => flatPt (planeMap b (move η) (flatCoord x))
      invFun := fun x => flatPt (planeMap b G (flatCoord x))
      left_inv := fun x => by
        show flatPt (planeMap b G (flatCoord (flatPt (planeMap b (move η) (flatCoord x))))) = x
        rw [flatCoord_flatPt (hm _ (flatCoord_mem x)), hround hG1, flatPt_flatCoord]
      right_inv := fun x => by
        show flatPt (planeMap b (move η) (flatCoord (flatPt (planeMap b G (flatCoord x))))) = x
        rw [flatCoord_flatPt (hm' _ (flatCoord_mem x)), hround hG2, flatPt_flatCoord]
      contMDiff_toFun := hsmooth (contDiff_planeMap hη hsm hinj hfix) hm
      contMDiff_invFun := hsmooth (contDiff_planeMap hη hG hinj' hfix') hm' }
  have hD : ∀ x, planeMap b (move η) (flatCoord x) = flatCoord x → D x = x := fun x h =>
    (congrArg flatPt h).trans (flatPt_flatCoord x)
  refine ⟨D, fun x hx => hD x ?_, fun x hx => hD x ?_, fun x hx => hD x ?_, ?_⟩
  · rcases planeMap_cases hη hfix (b := b) (flatCoord_mem x) with h | ⟨h1, -, h3⟩
    · exact h
    · exact absurd hx (by rw [not_or, not_le, not_le]; constructor <;> linarith)
  · exact planeMap_of_fixed (by simp [move, hx])
  · rcases planeMap_cases hη hfix (b := b) (flatCoord_mem x) with h | ⟨-, -, h3⟩
    · exact h
    · set p := flatCoord x
      have hy : 0 ≤ side b * p.2 := by linarith
      have h0 : edgeHeight b p = 0 := by
        rw [edgeHeight, show 1 - p.1 ^ 2 = (side b * p.2) ^ 2 by
          rw [mul_pow, show side b ^ 2 = 1 by cases b <;> simp [side], one_mul]
          linarith, Real.sqrt_sq hy, sub_self]
      refine planeMap_of_fixed ?_
      rw [h0, move]
      simp [defect_zero (x := p.1) (by nlinarith [sq_abs p.1, sq_nonneg p.2, abs_nonneg p.1])]
  -- near the pole the radii become vertical
  set R : ℝ × ℝ → ℝ := fun q => √(G q ^ 2 + (√(1 - G q ^ 2) - q.1) ^ 2) with hR
  have hG00 : G ((0 : ℝ), (0 : ℝ)) = 0 := by
    have h := hG1 0 0
    rwa [show move η ((0 : ℝ), (0 : ℝ)) = 0 by simp [move]] at h
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), |G q| < η / 2 ∧ |q.1| < η / 2 ∧ |q.2| < 1 ∧
      1 - θ < R q ∧ 0 < R q ∧ q.1 < √(1 - G q ^ 2) ∧ |Real.arccos q.2 - π / 2| < θ := by
    have hGc : ContinuousAt G ((0 : ℝ), (0 : ℝ)) := hG.continuous.continuousAt
    have hRc : ContinuousAt R ((0 : ℝ), (0 : ℝ)) := ((hG.continuous.pow 2).add
      (((continuous_const.sub (hG.continuous.pow 2)).sqrt.sub continuous_fst).pow
        2)).sqrt.continuousAt
    have hR0 : R ((0 : ℝ), (0 : ℝ)) = 1 := by simp [hR, hG00]
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)))))
    · exact hGc.abs.eventually_lt_const (by
        show |G (0, 0)| < η / 2
        rw [hG00, abs_zero]
        linarith)
    · exact continuousAt_fst.abs.eventually_lt_const (by simp [hη0])
    · exact continuousAt_snd.abs.eventually_lt_const (by simp)
    · exact hRc.eventually_const_lt (by rw [hR0]; linarith)
    · exact hRc.eventually_const_lt (by rw [hR0]; norm_num)
    · exact ((continuous_fst.continuousAt).eventually_lt
        ((continuous_const.sub (hG.continuous.pow 2)).sqrt.continuousAt) (by simp [hG00]))
    · exact ((Real.continuous_arccos.comp continuous_snd).sub
        continuous_const).abs.continuousAt.eventually_lt_const (by simp [hθ])
  obtain ⟨u₀, hu₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨u₀, hu₀, fun a ha u hu => ?_⟩
  obtain ⟨hx, hu', ha1, hρθ, hρ0, hy, harc⟩ := hball (y := (u, a)) (by
    rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    exact max_lt (by rw [abs_of_nonneg hu.1]; exact hu.2) (abs_lt.2 ha))
  set x₀ := G (u, a) with hx₀
  set ρ := R (u, a) with hρ
  have hsq : x₀ ^ 2 ≤ 1 := by nlinarith [sq_abs x₀, abs_nonneg x₀, hη8]
  have hρsq : ρ ^ 2 = x₀ ^ 2 + (√(1 - x₀ ^ 2) - u) ^ 2 := Real.sq_sqrt (by positivity)
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, hR, Real.sqrt_le_one]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 - x₀ ^ 2 by linarith), hu.1, hy]
  have hax : x₀ = ρ * a := by
    have h := hG2 u a
    rw [← hx₀, move, bump_of_le, bump_of_le] at h
    · have h' : x₀ / ρ = a := by
        rw [← h]
        show x₀ / ρ = x₀ + 1 * 1 * (x₀ * (1 / ρ - 1))
        ring
      rw [← h', mul_div_cancel₀ _ hρ0.ne']
    all_goals
      rw [abs_div, abs_of_pos hη0, div_le_iff₀ hη0]
      linarith
  have hsin : √(1 - x₀ ^ 2) - u = ρ * √(1 - a ^ 2) := by
    have h2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_abs a, abs_nonneg a, ha1])
    refine (sq_eq_sq₀ (sub_nonneg.2 hy.le) (mul_nonneg hρ0.le (Real.sqrt_nonneg _))).1 ?_
    rw [mul_pow, h2]
    have h3 : x₀ ^ 2 = ρ ^ 2 * a ^ 2 := by rw [hax, mul_pow]
    linarith
  obtain ⟨ha', ha''⟩ := abs_lt.1 ha1
  refine ⟨ρ, ⟨hρθ, hρ1⟩, Real.arccos a, ⟨Real.arccos_pos.2 ha'', ?_⟩, harc,
    Real.cos_arccos ha'.le ha''.le, Real.sin_arccos a, ?_⟩
  · exact (Real.arccos_le_pi a).lt_of_ne fun h => by
      have := Real.arccos_eq_pi.1 h
      linarith
  · have hp : capPolar b ρ (Real.arccos a) = edgePoint b u x₀ := by
      rw [capPolar, Real.cos_arccos ha'.le ha''.le, Real.sin_arccos, ← hax, ← hsin]
      rfl
    have hd' : capPolar b ρ (Real.arccos a) ∈ disc := capPolar_mem_disc b _ ⟨hρ0.le, hρ1⟩
    show flatCoord (flatPt (planeMap b (move η) (flatCoord (flatPt (capPolar b ρ
      (Real.arccos a)))))) = _
    rw [flatCoord_flatPt hd', flatCoord_flatPt (hm _ hd'), hp, planeMap, edgeHeight_edgePoint]
    show edgePoint b u (move η (u, G (u, a))) = _
    rw [hG2]
    rfl

end DefectTQFT.FRS

end
