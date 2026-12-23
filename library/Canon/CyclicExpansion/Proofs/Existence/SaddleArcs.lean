import Canon.CyclicExpansion.Proofs.Existence.ChartArcs
import Canon.CyclicExpansion.Proofs.Existence.SaddleProfile

/-!
# The arcs that join two strands, two turns and a crossing

In the product of a chart with the circle: the flat strands and turns, the strands tilted along
the circle, whose smoothing changes the pairing of the four ends, the crossing, and its two
smoothings with given angles. The graphs of functions of the ordinate are parametrised by it and
the turns by `u ↦ (turnAbscissa u, ± Y u)`.

## Main results

* `Canon.Saddle.isSlabArc_graphArc`, `Canon.Saddle.isSlabArc_turnArc`.
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff

namespace Canon.Saddle

open Skein (bend smoothingWidth)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {w : ℝ × ℝ → X}

/-- The weight of the middle: one near the axis and zero from `|u| = 2 / 5` on. -/
def middle (u : ℝ) : ℝ := 1 - sideStep (3 / 10) (2 / 5) u

/-- The length of the vectors: `1 / 16` near the axis and one outside. -/
def scaleWeight (u : ℝ) : ℝ := middle u / 16 + sideStep (3 / 10) (2 / 5) u

/-- The height of the upper line of the crossing, in turns. -/
def bump (u : ℝ) : ℝ := bend ((8 * u) ^ 2) / 16

/-- One turn in the middle and none outside. -/
def windowStep (u : ℝ) : ℝ := 1 - sideStep (21 / 50) (12 / 25) u

/-- One turn on one side and none far on the other. -/
def windStep (ε u : ℝ) : ℝ := 1 - ramp (21 / 50) (12 / 25) (ε * u)

/-- The arc over the graph `x = f y` with the angle `θ` and the vector `(a, 0, c)`. -/
abbrev graphArc (w : ℝ × ℝ → X) (f θ a c : ℝ → ℝ) :
    ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  chartBand w (fun u => (f u, u)) θ (fun u => (a u, 0)) c

/-- The arc along the turn of sign `ε` and height `Y` with the angle `θ` and a vector of length `c`
along the circle. -/
abbrev turnArc (w : ℝ × ℝ → X) (Y θ c : ℝ → ℝ) (ε : ℝ) :
    ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  chartBand w (fun u => (turnAbscissa u, ε * Y u)) θ (fun _ => 0) c

/-- The arc of the crossing or of a strand, on the line of sign `ε`. -/
abbrev lineArc (w : ℝ × ℝ → X) (θ : ℝ → ℝ) (ε : ℝ) :
    ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  graphArc w (fun u => ε * turnAbscissa u) θ (fun _ => 0) scaleWeight

/-- The abscissa of the tilted left strand. -/
def tiltLeft (u : ℝ) : ℝ :=
  -(middle u * (bend ((8 * u) ^ 2) / 64 + u ^ 2)) - sideStep (3 / 10) (2 / 5) u / 2

/-- The abscissa of the tilted right strand. -/
def tiltRight (u : ℝ) : ℝ := middle u * u ^ 2 + sideStep (3 / 10) (2 / 5) u / 2

/-- The abscissa of an arc of the smoothing of the tilted strands. -/
def pairedAbscissa (σ u : ℝ) : ℝ :=
  -(σ * (middle u * (u * smoothingWidth (8 * u) / 8) + signStep (3 / 10) (2 / 5) u / 2))

/-- The angle of the tilt. -/
def tiltAngle (σ u : ℝ) : ℝ := σ * (middle u * u / 2)

/-- The angle of an arc of the smoothing of the tilted strands. -/
def pairedAngle (σ u : ℝ) : ℝ := σ * (middle u * smoothingWidth (8 * u) / 16)

/-- The tilted left strand. -/
abbrev tiltedLeft (w : ℝ × ℝ → X) : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  graphArc w tiltLeft (tiltAngle 1) (fun u => -(middle u / 64)) (sideStep (3 / 10) (2 / 5))

/-- The tilted right strand. -/
abbrev tiltedRight (w : ℝ × ℝ → X) : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  graphArc w tiltRight (tiltAngle (-1)) (fun u => -(middle u / 64)) (sideStep (3 / 10) (2 / 5))

/-- An arc of the smoothing of the tilted strands. -/
abbrev pairedArc (w : ℝ × ℝ → X) (σ : ℝ) : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  graphArc w (pairedAbscissa σ) (pairedAngle σ) (fun u => -(middle u / 64))
    (sideStep (3 / 10) (2 / 5))

/-- A flat strand. -/
abbrev strandArc (w : ℝ × ℝ → X) (θ : ℝ → ℝ) (ε : ℝ) :
    ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  graphArc w (fun _ => ε / 2) θ (fun _ => 0) (fun _ => 1)

theorem contDiff_middle : ContDiff ℝ ∞ middle := contDiff_const.sub (contDiff_sideStep _ _)

theorem contDiff_scaleWeight : ContDiff ℝ ∞ scaleWeight :=
  (contDiff_middle.div_const 16).add (contDiff_sideStep _ _)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Skein.contDiff_bend.comp ((contDiff_const.mul contDiff_id).pow 2)).div_const 16

theorem contDiff_windowStep : ContDiff ℝ ∞ windowStep :=
  contDiff_const.sub (contDiff_sideStep _ _)

theorem contDiff_windStep (ε : ℝ) : ContDiff ℝ ∞ (windStep ε) :=
  contDiff_const.sub ((contDiff_ramp _ _).comp (contDiff_const.mul contDiff_id))

theorem middle_eq_one {u : ℝ} (hu : |u| ≤ 3 / 10) : middle u = 1 := by
  rw [middle, sideStep_eq_zero (by norm_num) hu, sub_zero]

theorem scaleWeight_pos (u : ℝ) : 0 < scaleWeight u := by
  obtain ⟨h0, h1⟩ := sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 2 / 5) u
  rw [scaleWeight, middle]
  linarith

theorem scaleWeight_of_le {u : ℝ} (hu : |u| ≤ 3 / 10) : scaleWeight u = 1 / 16 := by
  rw [scaleWeight, middle_eq_one hu, sideStep_eq_zero (by norm_num) hu, add_zero]

theorem bump_mem (u : ℝ) : bump u ∈ Icc (0 : ℝ) (1 / 256) := by
  rw [bump]
  exact ⟨div_nonneg (Skein.bend_nonneg _) (by norm_num), by linarith [Skein.bend_le ((8 * u) ^ 2)]⟩

theorem bump_zero : 0 < bump 0 := by
  rw [bump, mul_zero, zero_pow two_ne_zero]
  exact div_pos (Skein.bend_pos (by norm_num)) (by norm_num)

theorem bump_eq_zero {u : ℝ} (hu : 1 / 16 ≤ |u|) : bump u = 0 := by
  rw [bump, bend_eight_eq_zero hu, zero_div]

theorem windowStep_eq_one {u : ℝ} (hu : |u| ≤ 21 / 50) : windowStep u = 1 := by
  rw [windowStep, sideStep_eq_zero (by norm_num) hu, sub_zero]

theorem windowStep_eq_zero {u : ℝ} (hu : 12 / 25 ≤ |u|) : windowStep u = 0 := by
  rw [windowStep, sideStep_eq_one (by norm_num) (by norm_num) hu, sub_self]

theorem tiltLeft_neg_of (u : ℝ) : tiltLeft u < 0 := by
  have hb := Skein.bend_nonneg ((8 * u) ^ 2)
  obtain ⟨h0, h1⟩ := sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 2 / 5) u
  have hp : 0 < bend ((8 * u) ^ 2) / 64 + u ^ 2 := by
    nlinarith [Skein.sq_add_bend_pos (8 * u)]
  rw [tiltLeft, middle]
  rcases eq_or_lt_of_le h0 with e | e
  · rw [← e]; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) hp.le]

theorem tiltRight_nonneg (u : ℝ) : 0 ≤ tiltRight u := by
  obtain ⟨h0, h1⟩ := sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 2 / 5) u
  rw [tiltRight, middle]
  nlinarith [sq_nonneg u]

theorem middle_mul_le (u : ℝ) {q : ℝ → ℝ} (hq : |u| < 2 / 5 → |q u| ≤ 1 / 4) :
    |middle u * q u| ≤ middle u / 4 := by
  obtain ⟨h0, h1⟩ := sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 2 / 5) u
  rcases lt_or_ge |u| (2 / 5) with h | h
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ middle u by rw [middle]; linarith)]
    exact (mul_le_mul_of_nonneg_left (hq h) (by rw [middle]; linarith)).trans_eq (by ring)
  · rw [middle, sideStep_eq_one (by norm_num) (by norm_num) h]
    norm_num

theorem abs_tilt_lt (u : ℝ) : |tiltLeft u| < 1 ∧ |tiltRight u| < 1 ∧
    ∀ σ, |σ| = 1 → |pairedAbscissa σ u| < 1 := by
  obtain ⟨h0, h1⟩ := sideStep_mem_Icc (by norm_num : (0 : ℝ) ≤ 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 2 / 5) u
  have hm : middle u ≤ 1 := by rw [middle]; linarith
  refine ⟨?_, ?_, fun σ hσ => ?_⟩
  · have h := middle_mul_le u (q := fun u => bend ((8 * u) ^ 2) / 64 + u ^ 2) fun h => by
      rw [abs_of_nonneg (by nlinarith [Skein.bend_nonneg ((8 * u) ^ 2)])]
      nlinarith [Skein.bend_le ((8 * u) ^ 2), sq_abs u, abs_nonneg u]
    rw [tiltLeft, abs_lt]
    constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
  · have h := middle_mul_le u (q := fun u => u ^ 2) fun h => by
      rw [abs_of_nonneg (sq_nonneg u)]
      nlinarith [sq_abs u, abs_nonneg u]
    rw [tiltRight, abs_lt]
    constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
  · have h := middle_mul_le u (q := fun u => u * smoothingWidth (8 * u) / 8) fun h => by
      have hw0 := Skein.smoothingWidth_pos (8 * u)
      have hw : smoothingWidth (8 * u) < 4 := by
        rw [smoothingWidth, sqrt_lt' (by norm_num)]
        nlinarith [Skein.bend_le ((8 * u) ^ 2), sq_abs u, abs_nonneg u]
      rw [abs_div, abs_mul, abs_of_pos hw0, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith [abs_nonneg u]
    have hs : |signStep (3 / 10) (2 / 5) u| ≤ 1 := by
      rw [signStep, abs_le]
      constructor <;> linarith [ramp_nonneg (3 / 10) (2 / 5) u, ramp_le_one (3 / 10) (2 / 5) u,
        ramp_nonneg (3 / 10) (2 / 5) (-u), ramp_le_one (3 / 10) (2 / 5) (-u)]
    rw [pairedAbscissa, abs_neg, abs_mul, hσ, one_mul, abs_lt]
    constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2, (abs_le.1 hs).1, (abs_le.1 hs).2]

theorem contDiff_tilt : ContDiff ℝ ∞ tiltLeft ∧ ContDiff ℝ ∞ tiltRight ∧
    ∀ σ, ContDiff ℝ ∞ (pairedAbscissa σ) ∧ ContDiff ℝ ∞ (tiltAngle σ) ∧
      ContDiff ℝ ∞ (pairedAngle σ) := by
  have hm := contDiff_middle
  have hs := contDiff_sideStep (3 / 10) (2 / 5)
  have he := contDiff_signStep (3 / 10) (2 / 5)
  have hb : ContDiff ℝ ∞ fun u : ℝ => bend ((8 * u) ^ 2) :=
    Skein.contDiff_bend.comp ((contDiff_const.mul contDiff_id).pow 2)
  have hw : ContDiff ℝ ∞ fun u : ℝ => smoothingWidth (8 * u) :=
    Skein.contDiff_smoothingWidth.comp (contDiff_const.mul contDiff_id)
  unfold tiltLeft tiltRight pairedAbscissa tiltAngle pairedAngle
  exact ⟨by fun_prop, by fun_prop, fun σ => ⟨by fun_prop, by fun_prop, by fun_prop⟩⟩

theorem contDiff_tiltVector : ContDiff ℝ ∞ fun u => -(middle u / 64) :=
  (contDiff_middle.div_const 64).neg

theorem tiltVector_ne {u : ℝ} :
    -(middle u / 64) ≠ 0 ∨ sideStep (3 / 10) (2 / 5) u ≠ 0 := by
  by_cases h : sideStep (3 / 10) (2 / 5) u = 0
  · left
    rw [middle, h]
    norm_num
  · exact .inr h

variable [IsManifold (𝓡 2) ∞ X]

theorem isSlabArc_graphArc (hwo : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwi : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p)) {f θ a c : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hne : ∀ u, a u ≠ 0 ∨ c u ≠ 0) (hbound : ∀ u, |f u| < 1) :
    IsSlabArc w 2 (graphArc w f θ a c) := by
  refine isSlabArc_chartBand hwo hws hwi (hf.prodMk contDiff_id) hθ (ha.prodMk contDiff_const) hc
    (fun u _ x y e1 e2 => ?_) (fun u hu => ⟨hbound u, abs_lt.2 hu⟩) (fun u hu => hu.ge)
    fun s _ t _ e => congrArg Prod.snd e
  have hd : deriv (fun u => (f u, u)) u = (deriv f u, 1) :=
    (((hf.differentiable (by simp)) u).hasDerivAt.prodMk (hasDerivAt_id u)).deriv
  rw [hd] at e1
  have h2 := congrArg Prod.snd e1
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero,
    Prod.snd_zero] at h2
  subst h2
  refine ⟨rfl, ?_⟩
  have h1 := congrArg Prod.fst e1
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_mul, zero_add, Prod.fst_zero] at h1
  rw [zero_mul, zero_add] at e2
  rcases hne u with h | h
  exacts [(mul_eq_zero.1 h1).resolve_right h, (mul_eq_zero.1 e2).resolve_right h]

theorem deriv_turnAbscissa {u : ℝ} (hu : |u| ≤ 3 / 10) : deriv turnAbscissa u = 1 := by
  have hd := (contDiff_turnAbscissa.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
    (s := Icc (-(3 / 10)) (3 / 10))
  have hm : u ∈ Icc (-(3 / 10 : ℝ)) (3 / 10) := abs_le.1 hu
  exact (uniqueDiffOn_Icc (by norm_num) u hm).eq_deriv _ hd
    ((hasDerivWithinAt_id u _).congr (fun x hx => turnAbscissa_of_le (abs_le.2 hx))
      (turnAbscissa_of_le hu))

/-- A slope bound from one side bounds the derivative. -/
theorem le_deriv_of_slope {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c u : ℝ}
    (h : ∀ v, u < v → c * (v - u) ≤ f v - f u) : c ≤ deriv f u := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hf u).hasDerivAt).mono_left
    (nhdsGT_le_nhdsNE u)) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hv)]
  exact h v hv

/-- The height between a turn and the model arc. -/
def blendHeight (s u : ℝ) : ℝ :=
  (1 - smoothTransition s) * modelHeight u + smoothTransition s * turnHeight u

theorem contDiff_blendHeight (s : ℝ) : ContDiff ℝ ∞ (blendHeight s) :=
  (contDiff_const.mul contDiff_modelHeight).add (contDiff_const.mul contDiff_turnHeight)

theorem blendHeight_zero : blendHeight 0 = modelHeight := funext fun u => by
  rw [blendHeight, smoothTransition.zero_of_nonpos le_rfl]; ring

theorem blendHeight_one : blendHeight 1 = turnHeight := funext fun u => by
  rw [blendHeight, smoothTransition.one_of_one_le le_rfl]; ring

theorem blendHeight_neg (s u : ℝ) : blendHeight s (-u) = blendHeight s u := by
  rw [blendHeight, blendHeight, modelHeight_neg, turnHeight_neg]

theorem blendHeight_pos (s u : ℝ) : 0 < blendHeight s u := by
  have h0 := smoothTransition.nonneg s
  have h1 := smoothTransition.le_one s
  rw [blendHeight]
  rcases eq_or_lt_of_le h0 with e | e
  · rw [← e]; linarith [modelHeight_pos u]
  · nlinarith [mul_pos e (turnHeight_pos u), mul_nonneg (sub_nonneg.2 h1) (modelHeight_pos u).le]

theorem modelHeight_lt_modelHeight {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : 3 / 10 < v) :
    modelHeight u < modelHeight v := by
  have := sub_le_modelHeight_sub hu huv.le (by linarith)
  linarith [max_lt huv (show (1 / 10 : ℝ) < v by linarith)]

theorem turnHeight_lt_turnHeight {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : 3 / 10 < v) :
    turnHeight u < turnHeight v := by
  have hr := ramp_pos (show (3 / 10 : ℝ) < 2 / 5 by norm_num) hv
  rcases le_or_gt (3 / 10) u with h | h
  · nlinarith [mul_le_turnHeight_sub h huv.le]
  · nlinarith [mul_le_turnHeight_sub le_rfl hv.le,
      monotoneOn_turnHeight hu (by norm_num : (0 : ℝ) ≤ 3 / 10) h.le]

theorem blendHeight_lt {s u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : 3 / 10 < v) :
    blendHeight s u < blendHeight s v := by
  have hm := modelHeight_lt_modelHeight hu huv hv
  have ht := turnHeight_lt_turnHeight hu huv hv
  rw [blendHeight, blendHeight]
  rcases eq_or_lt_of_le (smoothTransition.nonneg s) with e | e
  · rw [← e]; linarith
  · nlinarith [mul_pos e (sub_pos.2 ht),
      mul_nonneg (sub_nonneg.2 (smoothTransition.le_one s)) (sub_nonneg.2 hm.le)]

theorem blendHeight_of_ge {u : ℝ} (hu : 9 / 10 ≤ |u|) (s : ℝ) :
    blendHeight s u = |u| + 9 / 20 := by
  rw [blendHeight, modelHeight_of_ge (by linarith),
    sideStep_eq_one (by norm_num) (by norm_num) hu, turnHeight_of_ge (by linarith)]
  ring

theorem deriv_blendHeight_ne {s u : ℝ} (hu : 3 / 10 < u) : deriv (blendHeight s) u ≠ 0 := by
  have hr := ramp_pos (show (3 / 10 : ℝ) < 2 / 5 by norm_num) hu
  refine (lt_of_lt_of_le (?_ : (0 : ℝ) < (1 - smoothTransition s) * 1 +
    smoothTransition s * ramp (3 / 10) (2 / 5) u) (le_deriv_of_slope
      ((contDiff_blendHeight s).differentiable (by simp)) fun v hv => ?_)).ne'
  · rcases eq_or_lt_of_le (smoothTransition.nonneg s) with e | e
    · rw [← e]; norm_num
    · nlinarith [mul_pos e hr, smoothTransition.le_one s]
  · have hm := sub_le_modelHeight_sub (u := u) (v := v) (by linarith) hv.le (by linarith)
    rw [max_eq_left (by linarith)] at hm
    have ht := mul_le_turnHeight_sub hu.le hv.le
    have hmono := monotone_ramp (show (3 / 10 : ℝ) < 2 / 5 by norm_num) hv.le
    have h1 := mul_le_mul_of_nonneg_right hmono (sub_nonneg.2 hv.le)
    rw [blendHeight, blendHeight]
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.2 (smoothTransition.le_one s)),
      mul_le_mul_of_nonneg_left (h1.trans ht) (smoothTransition.nonneg s)]

theorem isSlabArc_turnArc (hwo : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwi : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p)) (s : ℝ) {θ c : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hc : ContDiff ℝ ∞ c) (hne : ∀ u, c u ≠ 0) {ε : ℝ} (hε : |ε| = 1) :
    IsSlabArc w (31 / 20) (turnArc w (blendHeight s) θ c ε) := by
  have hε0 : ε ≠ 0 := fun e => by norm_num [e] at hε
  have hY := contDiff_blendHeight s
  have habs : ∀ u, blendHeight s |u| = blendHeight s u := fun u => by
    rcases abs_choice u with e | e <;> rw [e]
    exact blendHeight_neg s u
  refine isSlabArc_chartBand hwo hws hwi
    (contDiff_turnAbscissa.prodMk (contDiff_const.mul hY)) hθ contDiff_const hc
    (fun u _ x y e1 e2 => ?_) (fun u hu => ⟨?_, ?_⟩) (fun u hu => ?_) fun p hp q hq e => ?_
  · have hd : deriv (fun u => (turnAbscissa u, ε * blendHeight s u)) u =
        (deriv turnAbscissa u, ε * deriv (blendHeight s) u) :=
      ((contDiff_turnAbscissa.differentiable (by simp) u).hasDerivAt.prodMk
        ((hY.differentiable (by simp) u).hasDerivAt.const_mul ε)).deriv
    rw [hd] at e1
    have h1 := congrArg Prod.fst e1
    have h2 := congrArg Prod.snd e1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_zero,
      add_zero] at h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_zero,
      add_zero] at h2
    have hx : x = 0 := by
      rcases le_or_gt |u| (3 / 10) with h | h
      · rwa [deriv_turnAbscissa h, mul_one] at h1
      · have hd : deriv (blendHeight s) u ≠ 0 := by
          rcases le_total 0 u with h0 | h0
          · exact deriv_blendHeight_ne (by rwa [abs_of_nonneg h0] at h)
          · have e := deriv_comp_neg (f := blendHeight s) (x := u)
            rw [show (fun x => blendHeight s (-x)) = blendHeight s from
              funext (blendHeight_neg s)] at e
            rw [e, neg_ne_zero]
            exact deriv_blendHeight_ne (by rwa [abs_of_nonpos h0] at h)
        exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero hε0 hd)
    subst hx
    rw [zero_mul, zero_add] at e2
    exact ⟨rfl, (mul_eq_zero.1 e2).resolve_right (hne u)⟩
  · linarith [abs_turnAbscissa_le u]
  · change |ε * blendHeight s u| < 2
    rw [abs_mul, hε, one_mul, abs_of_pos (blendHeight_pos s u), ← habs]
    have := blendHeight_lt (s := s) (abs_nonneg u) (abs_lt.2 hu) (by norm_num)
    rwa [blendHeight_of_ge (u := 31 / 20) (by norm_num),
      abs_of_pos (show (0 : ℝ) < 31 / 20 by norm_num),
      show (31 / 20 : ℝ) + 9 / 20 = 2 by norm_num] at this
  · change 2 ≤ |ε * blendHeight s u|
    rw [abs_mul, hε, one_mul, abs_of_pos (blendHeight_pos s u),
      blendHeight_of_ge (by rw [hu]; norm_num), hu]
    norm_num
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e2' : blendHeight s |p| = blendHeight s |q| := by
      rw [habs, habs]; exact mul_left_cancel₀ hε0 e2
    have key : |p| = |q| := by
      by_contra hne'
      obtain ⟨a, b, ha, hab, hY', hg⟩ : ∃ a b, 0 ≤ a ∧ a < b ∧
          blendHeight s a = blendHeight s b ∧ turnAbscissa a ^ 2 = turnAbscissa b ^ 2 := by
        have hsq : ∀ x, turnAbscissa |x| ^ 2 = turnAbscissa x ^ 2 := fun x => by
          rcases abs_choice x with e | e <;> rw [e]
          rw [turnAbscissa_neg, neg_sq]
        rcases lt_or_gt_of_ne hne' with h | h
        · exact ⟨|p|, |q|, abs_nonneg p, h, e2', by rw [hsq, hsq, e1]⟩
        · exact ⟨|q|, |p|, abs_nonneg q, h, e2'.symm, by rw [hsq, hsq, e1]⟩
      rcases le_or_gt b (3 / 10) with hb | hb
      · rw [turnAbscissa_of_le (by rw [abs_of_nonneg ha]; linarith),
          turnAbscissa_of_le (by rwa [abs_of_nonneg (ha.trans hab.le)])] at hg
        nlinarith
      · exact (blendHeight_lt ha hab hb).ne hY'
    rcases abs_eq_abs.1 key with h | h
    · exact h
    · rw [h, turnAbscissa_neg] at e1
      have : turnAbscissa q = 0 := by linarith
      rw [h, turnAbscissa_eq_zero_iff.1 this, neg_zero]

end Canon.Saddle

end
