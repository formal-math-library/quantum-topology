/-
Coordinates in the frame of a level, joined to those of space.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HalfDiscFamily
import Canon.Lemmas.Bordism.Higher.StrProductInterval

/-!
# Coordinates in the frame of a half disc

With `f` the frame of a level for the covector `d`, a tangent vector `u` has the coordinates
`(⟨f 1, u⟩, ⟨f 0, u⟩)`; with a speed `τ` as the last one they are a structure on the product of
the level with an interval.  On the side `e = -1` the frame is that of `-d` with the second
coordinate negated, and the joining maps are followed by a half turn about the first axis.
For a vector `v` with `d v = ‖v‖²` these are joined to the coordinates of space of `u + τ v` by
injective maps: first to those in the frame of `-dx`, then through the frames of the covectors
between `-dx` and `d`, none of which points along `dx`.

## Main definitions

* `FusionFieldTheory.Handles.Tower.frameCoords`: the coordinates in the frame.
* `FusionFieldTheory.Handles.Tower.stageCoords`: the joining coordinates.
* `FusionFieldTheory.Handles.Tower.sideCoords`, `FusionFieldTheory.Handles.Tower.sideStage`: both
  on either side.

## Main results

* `FusionFieldTheory.Handles.Tower.eq_zero_of_inner_levelFrame`,
  `FusionFieldTheory.Handles.Tower.eq_zero_of_stageCoords`: **both are injective.**
-/

open HigherBord
open scoped RealInnerProductSpace

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The coordinates of a vector in the frame of a level, in the reversed order. -/
def frameCoords (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    (ContinuousLinearMap.pi ![innerSL ℝ (levelFrame 1 d 1), innerSL ℝ (levelFrame 1 d 0)])

/-- A parameter as a step from `0` at `k / 3` to `1` at `(k + 1) / 3`. -/
def thirdStep (k : ℕ) (s : ℝ) : ℝ :=
  max 0 (min 1 (3 * s - k))

/-- The covectors between `-dx` and `d`. -/
def mixedCovector (b : ℝ) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (1 - b) • -EuclideanSpace.proj (0 : Fin 3) + b • d

/-- The vector of space of a vector tangent to a level and a speed. -/
def speedVector (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.fst ℝ _ _ + (ContinuousLinearMap.snd ℝ _ _).smulRight v

/-- The coordinates joining those of space to the stabilised frame of a level: first to the frame
of `-dx` and the height, then to the frame of `d`, then the height is scaled to the speed. -/
def stageCoords (a b c : ℝ) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (1 - a) • speedVector v +
    a • ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (ContinuousLinearMap.pi
        ![(innerSL ℝ (levelFrame 1 (mixedCovector b d) 1)).comp (speedVector v),
          (innerSL ℝ (levelFrame 1 (mixedCovector b d) 0)).comp (speedVector v),
          (1 - c) • (mixedCovector b d).comp (speedVector v) +
            c • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ])

/-- A covector has the values of its coordinates. -/
theorem covector_apply (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    d w = ∑ j, w j * d (EuclideanSpace.single j 1) := by
  conv_lhs => rw [show w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) from by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]]
  simp [map_sum]

/-- Only zero is killed by a covector that does not point along `dx` and orthogonal to its
frame. -/
theorem eq_zero_of_inner_levelFrame {d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hd : d (EuclideanSpace.single 0 1) < √(∑ j, d (EuclideanSpace.single j 1) ^ 2))
    {w : EuclideanSpace ℝ (Fin 3)} (hw : d w = 0) (h : ∀ r, ⟪levelFrame 1 d r, w⟫ = 0) :
    w = 0 := by
  set n := √(∑ j, d (EuclideanSpace.single j 1) ^ 2) with hn
  set v₀ := d (EuclideanSpace.single 0 1) with hv
  have hn2 : n ^ 2 = ∑ j, d (EuclideanSpace.single j 1) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [covector_apply, Fin.sum_univ_three, ← hv] at hw
  rw [Fin.sum_univ_three, ← hv] at hn2
  have hr : ∀ r : Fin 2, (n ^ 2 - n * v₀) * w r.succ +
      d (EuclideanSpace.single r.succ 1) * (n * w 0) = 0 := fun r => by
    have h' := h r
    simp only [levelFrame, one_mul, ← hn, ← hv] at h'
    simp only [← hv, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.add_apply, PiLp.single_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      smul_eq_mul] at h'
    fin_cases r <;> simp at h' ⊢
    · linear_combination h' + d (EuclideanSpace.single 1 1) * hw
    · linear_combination h' + d (EuclideanSpace.single 2 1) * hw
  have hne : n - v₀ ≠ 0 := (sub_pos.2 hd).ne'
  have hn0 : n ≠ 0 := fun h0 => by
    have : v₀ ^ 2 ≤ 0 := by
      rw [h0] at hn2
      nlinarith [sq_nonneg (d (EuclideanSpace.single 1 1)),
        sq_nonneg (d (EuclideanSpace.single 2 1))]
    rw [h0, sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))] at hne
    simp at hne
  have hk : ∀ r : Fin 2, (n - v₀) * w r.succ = -(d (EuclideanSpace.single r.succ 1) * w 0) :=
    fun r => mul_left_cancel₀ hn0 (by linear_combination hr r)
  have h1 : (n - v₀) * w 1 = -(d (EuclideanSpace.single 1 1) * w 0) := hk 0
  have h2 : (n - v₀) * w 2 = -(d (EuclideanSpace.single 2 1) * w 0) := hk 1
  have hw0 : w 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : (n * (n - v₀)) * w 0 = 0)).resolve_left (mul_ne_zero hn0 hne)
    linear_combination -(n - v₀) * hw + d (EuclideanSpace.single 1 1) * h1 +
      d (EuclideanSpace.single 2 1) * h2 + w 0 * hn2
  rw [hw0, mul_zero, neg_zero] at h1 h2
  ext k
  fin_cases k
  exacts [hw0, (mul_eq_zero.1 h1).resolve_left hne, (mul_eq_zero.1 h2).resolve_left hne]

/-- The covectors between `-dx` and one that does not point along `dx` do not either. -/
theorem mixedCovector_lt {b : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) {d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hd : d (EuclideanSpace.single 0 1) < √(∑ j, d (EuclideanSpace.single j 1) ^ 2)) :
    mixedCovector b d (EuclideanSpace.single 0 1) <
      √(∑ j, mixedCovector b d (EuclideanSpace.single j 1) ^ 2) := by
  have h0 : mixedCovector b d (EuclideanSpace.single 0 1) =
      (1 - b) * -1 + b * d (EuclideanSpace.single 0 1) := by simp [mixedCovector]
  have hj : ∀ j : Fin 3, j ≠ 0 → mixedCovector b d (EuclideanSpace.single j 1) =
      b * d (EuclideanSpace.single j 1) := fun j hj => by simp [mixedCovector, hj.symm]
  by_cases h : b = 0 ∨
      d (EuclideanSpace.single 1 1) = 0 ∧ d (EuclideanSpace.single 2 1) = 0
  · refine lt_of_lt_of_le ?_ (Real.sqrt_nonneg _)
    rw [h0]
    rcases h with rfl | ⟨h1, h2⟩
    · norm_num
    · have : d (EuclideanSpace.single 0 1) < 0 := by
        rw [Fin.sum_univ_three, h1, h2] at hd
        by_contra hle
        simp [Real.sqrt_sq (not_lt.1 hle)] at hd
      rcases hb.1.lt_or_eq with hb0 | rfl
      · nlinarith [mul_neg_of_pos_of_neg hb0 this]
      · norm_num
  · push Not at h
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [Fin.sum_univ_three, hj 1 (by decide), hj 2 (by decide)]
    obtain ⟨hb0, h12⟩ := h
    by_cases h1 : d (EuclideanSpace.single 1 1) = 0
    · nlinarith [sq_pos_of_ne_zero (mul_ne_zero hb0 (h12 h1)),
        sq_nonneg (b * d (EuclideanSpace.single 1 1))]
    · nlinarith [sq_pos_of_ne_zero (mul_ne_zero hb0 h1),
        sq_nonneg (b * d (EuclideanSpace.single 2 1))]

/-- The steps of a parameter are between `0` and `1`, each complete before the next starts. -/
theorem thirdStep_spec (s : ℝ) :
    (∀ k, 0 ≤ thirdStep k s ∧ thirdStep k s ≤ 1) ∧
      (thirdStep 0 s < 1 → thirdStep 1 s = 0 ∧ thirdStep 2 s = 0) ∧
      (0 < thirdStep 2 s → thirdStep 1 s = 1) := by
  refine ⟨fun k => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun h => ?_,
    fun h => ?_⟩
  · simp only [thirdStep, max_lt_iff, min_lt_iff, lt_irrefl, false_or] at h
    constructor <;>
      exact max_eq_left ((min_le_right _ _).trans (by push_cast; norm_num at h ⊢; linarith))
  · simp only [thirdStep, lt_max_iff, lt_irrefl, false_or, lt_min_iff] at h
    have : (1 : ℝ) ≤ 3 * s - (1 : ℕ) := by push_cast at h ⊢; linarith [h.2]
    simp only [thirdStep, min_eq_left this, max_eq_right zero_le_one]

/-- **The joining coordinates are injective.** -/
theorem eq_zero_of_stageCoords {d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hd : d (EuclideanSpace.single 0 1) < √(∑ j, d (EuclideanSpace.single j 1) ^ 2))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : d v = ‖v‖ ^ 2) (hv0 : v ≠ 0) (s : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} {τ : ℝ} (hu : d u = 0)
    (h : stageCoords (thirdStep 0 s) (thirdStep 1 s) (thirdStep 2 s) d v (u, τ) = 0) :
    u = 0 ∧ τ = 0 := by
  obtain ⟨h01, hfirst, hlast⟩ := thirdStep_spec s
  set a := thirdStep 0 s
  set b := thirdStep 1 s
  set c := thirdStep 2 s
  set w := u + τ • v with hw
  have hdw : d w = τ * ‖v‖ ^ 2 := by rw [hw, map_add, map_smul, hu, hv, smul_eq_mul, zero_add]
  suffices w = 0 by
    have hτ : τ = 0 := by
      rw [this, map_zero] at hdw
      exact (mul_eq_zero.1 hdw.symm).resolve_right (by simpa using hv0)
    exact ⟨by simpa [hw, hτ] using this, hτ⟩
  have hsv : speedVector v (u, τ) = w := rfl
  have hc := fun k => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z k) h
  simp only [stageCoords, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hsv, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul] at hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp [hsv] at h0 h1 h2
  rcases (h01 0).2.lt_or_eq with ha | ha
  · obtain ⟨hb, hc'⟩ := hfirst ha
    have hm : mixedCovector b d = -EuclideanSpace.proj (0 : Fin 3) := by simp [mixedCovector, hb]
    have hf : ∀ r : Fin 2, levelFrame 1 (mixedCovector b d) r =
        (2 : ℝ) • EuclideanSpace.single r.succ 1 := fun r => by
      rw [hm]
      ext k
      fin_cases r <;> fin_cases k <;> simp [levelFrame] <;> norm_num
    rw [hf] at h0 h1
    simp only [hm, hc'] at h2
    simp [inner_smul_left, EuclideanSpace.inner_single_left] at h0 h1 h2
    have ha0 := (h01 0).1
    have hy : w 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : (1 + a) * w 1 = 0)).resolve_left (by positivity)
      linear_combination h1
    have hpos : 0 < (1 - a) ^ 2 + 2 * a ^ 2 := by nlinarith
    have hx : w 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : ((1 - a) ^ 2 + 2 * a ^ 2) * w 0 = 0)).resolve_left hpos.ne'
      linear_combination (1 - a) * h0 - 2 * a * h2
    have hz : w 2 = 0 := by
      rw [hx] at h2
      refine (mul_eq_zero.1 (?_ : (1 - a) * w 2 = 0)).resolve_left (sub_pos.2 ha).ne'
      linear_combination h2
    ext k
    fin_cases k
    exacts [hx, hy, hz]
  · replace ha : a = 1 := ha
    simp [ha] at h0 h1 h2
    have hdb : mixedCovector b d w = 0 := by
      rcases (h01 2).1.lt_or_eq with hc0 | hc0
      · have hb := hlast hc0
        have hm : mixedCovector b d = d := by simp [mixedCovector, hb]
        rw [hm, hdw] at h2
        have hpos : 0 < (1 - c) * ‖v‖ ^ 2 + c := by
          have : 0 ≤ (1 - c) * ‖v‖ ^ 2 := mul_nonneg (sub_nonneg.2 (h01 2).2) (sq_nonneg _)
          linarith
        have hτ : τ = 0 := (mul_eq_zero.1 (by linear_combination h2 :
          ((1 - c) * ‖v‖ ^ 2 + c) * τ = 0)).resolve_left hpos.ne'
        rw [hm, hdw, hτ, zero_mul]
      · simpa [show c = 0 from hc0.symm] using h2
    exact eq_zero_of_inner_levelFrame (mixedCovector_lt (h01 1) hd) hdb fun r => by
      fin_cases r
      exacts [h1, h0]

/-- At the ends the steps are all `0`, all `1`. -/
theorem thirdStep_ends :
    thirdStep 0 0 = 0 ∧ thirdStep 1 0 = 0 ∧ thirdStep 2 0 = 0 ∧
      thirdStep 0 1 = 1 ∧ thirdStep 1 1 = 1 ∧ thirdStep 2 1 = 1 := by
  norm_num [thirdStep]

/-- The joining coordinates at a vector. -/
theorem stageCoords_apply (a b c : ℝ) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    stageCoords a b c d v w = (1 - a) • (w.1 + w.2 • v) + a • !₂[
      ⟪levelFrame 1 (mixedCovector b d) 1, w.1 + w.2 • v⟫,
      ⟪levelFrame 1 (mixedCovector b d) 0, w.1 + w.2 • v⟫,
      (1 - c) * mixedCovector b d (w.1 + w.2 • v) + c * w.2] := by
  refine congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (1 - a) • (w.1 + w.2 • v) + a • z) ?_
  ext k
  fin_cases k <;> rfl

/-- At the start the coordinates are those of space. -/
theorem stageCoords_zero (b c : ℝ) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    stageCoords 0 b c d v w = w.1 + w.2 • v := by
  simp [stageCoords_apply]

/-- At the end the coordinates are those in the frame of the level, followed by the speed. -/
theorem stageCoords_one {d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {v u : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ r, ⟪levelFrame 1 d r, v⟫ = 0) (τ : ℝ) :
    stageCoords 1 1 1 d v (u, τ) = euclideanSnoc 2 (frameCoords d u, τ) := by
  have hm : mixedCovector 1 d = d := by simp [mixedCovector]
  rw [stageCoords_apply, hm, sub_self, zero_smul, zero_add, one_smul, map_add, map_smul]
  ext k
  fin_cases k <;>
    simp [frameCoords, euclideanSnoc, inner_add_right, inner_smul_right, hv, Fin.snoc]

/-- The joining coordinates are continuous in the parameter, the covector and the vectors. -/
theorem continuous_stageCoords {d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hd₀ : Continuous d)
    (hv : Continuous v) :
    Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      stageCoords (thirdStep 0 z.1.1) (thirdStep 1 z.1.1) (thirdStep 2 z.1.1) (d z.1.2) (v z.1.2)
        z.2 := by
  let step : ℕ → (ℝ × EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ :=
    fun k z => thirdStep k z.1.1
  have hstep : ∀ k, Continuous (step k) := fun k => by
    simp only [step, thirdStep]
    fun_prop
  have hd : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 3) × ℝ) => mixedCovector (step 1 z) (d z.1.2) :=
    (((continuous_const.sub (hstep 1)).smul continuous_const).add
      ((hstep 1).smul (hd₀.comp (continuous_snd.comp continuous_fst))))
  have hW : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 3) × ℝ) => speedVector (v z.1.2) z.2 :=
    (continuous_fst.comp continuous_snd).add ((continuous_snd.comp continuous_snd).smul
      (hv.comp (continuous_snd.comp continuous_fst)))
  have hfr := fun r : Fin 2 => (continuous_apply r).comp ((continuous_levelFrame 1).comp hd)
  refine ((continuous_const.sub (hstep 0)).smul hW).add ((hstep 0).smul
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)))
  fin_cases k
  · exact (hfr 1).inner hW
  · exact (hfr 0).inner hW
  · exact ((continuous_const.sub (hstep 2)).smul (hd.clm_apply hW)).add
      ((hstep 2).smul (continuous_snd.comp continuous_snd))

/-- The coordinates of the frame of a level on the side `e`: those of `e d`, the second one
times `e`. -/
def sideCoords (e : ℝ) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    (ContinuousLinearMap.pi ![(EuclideanSpace.proj 0).comp (frameCoords (e • d)),
      e • (EuclideanSpace.proj 1).comp (frameCoords (e • d))])

/-- The turn by an angle about the first axis. -/
def axisTurn (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0,
      Real.cos θ • EuclideanSpace.proj 1 - Real.sin θ • EuclideanSpace.proj 2,
      Real.sin θ • EuclideanSpace.proj 1 + Real.cos θ • EuclideanSpace.proj 2])

/-- The angle of the turn on the side `e` at a parameter: from `0` to `(1 - e) π / 2`. -/
def sideAngle (e s : ℝ) : ℝ :=
  (1 - e) / 2 * Real.pi * max 0 (min 1 s)

/-- The coordinates joining those of space to the stabilised frame of a level on the side `e`. -/
def sideStage (e s : ℝ) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (axisTurn (sideAngle e s)).comp
    ((stageCoords (thirdStep 0 s) (thirdStep 1 s) (thirdStep 2 s) (e • d) (e • v)).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
        (e • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)))

/-- The length of a covector is that of its negative. -/
theorem sum_sq_smul {e : ℝ} (he : e = 1 ∨ e = -1) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    ∑ j, (e • d) (EuclideanSpace.single j 1) ^ 2 = ∑ j, d (EuclideanSpace.single j 1) ^ 2 := by
  rcases he with rfl | rfl <;> simp

/-- **The coordinates of either side are injective** on the kernel of a covector that does not
point along `e dx`. -/
theorem eq_zero_of_sideCoords {e : ℝ} (he : e = 1 ∨ e = -1)
    {d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hd : e * d (EuclideanSpace.single 0 1) < √(∑ j, d (EuclideanSpace.single j 1) ^ 2))
    {w : EuclideanSpace ℝ (Fin 3)} (hw : d w = 0) (h : sideCoords e d w = 0) : w = 0 := by
  have hc := fun k => congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z k) h
  have h0 := hc 0
  have h1 := hc 1
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  simp [sideCoords, frameCoords, he0] at h0 h1
  refine eq_zero_of_inner_levelFrame (d := e • d) ?_ (by simp [hw]) fun r => ?_
  · rw [sum_sq_smul he]
    simpa using hd
  · fin_cases r
    exacts [h1, h0]

/-- The turn is undone by the opposite one. -/
theorem axisTurn_neg (θ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    axisTurn (-θ) (axisTurn θ w) = w := by
  ext k
  fin_cases k <;> simp [axisTurn]
  · linear_combination w 1 * Real.sin_sq_add_cos_sq θ
  · linear_combination w 2 * Real.sin_sq_add_cos_sq θ

/-- The turn by no angle is the identity. -/
theorem axisTurn_zero (w : EuclideanSpace ℝ (Fin 3)) : axisTurn 0 w = w := by
  ext k
  fin_cases k <;> simp [axisTurn]

/-- **The joining coordinates of either side are injective.** -/
theorem eq_zero_of_sideStage {e : ℝ} (he : e = 1 ∨ e = -1)
    {d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hd : e * d (EuclideanSpace.single 0 1) < √(∑ j, d (EuclideanSpace.single j 1) ^ 2))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : d v = ‖v‖ ^ 2) (hv0 : v ≠ 0) (s : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} {τ : ℝ} (hu : d u = 0) (h : sideStage e s d v (u, τ) = 0) :
    u = 0 ∧ τ = 0 := by
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have h' := congrArg (axisTurn (-sideAngle e s)) h
  simp only [sideStage, ContinuousLinearMap.comp_apply, axisTurn_neg, map_zero] at h'
  obtain ⟨h₁, h₂⟩ := eq_zero_of_stageCoords (d := e • d) (v := e • v)
    (by rw [sum_sq_smul he]; simpa using hd)
    (by rcases he with rfl | rfl <;> simp [hv])
    (smul_ne_zero he0 hv0) s (by simp [hu]) h'
  exact ⟨h₁, (mul_eq_zero.1 h₂).resolve_left he0⟩

/-- At the start the coordinates of either side are those of space. -/
theorem sideStage_zero {e : ℝ} (he : e = 1 ∨ e = -1) (d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    sideStage e 0 d v w = w.1 + w.2 • v := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  simp [sideStage, sideAngle, thirdStep_ends, stageCoords_zero, axisTurn_zero, smul_smul,
    mul_right_comm e _ e, hee]

/-- At the end they are those in the frame of the side, followed by the speed. -/
theorem sideStage_one {e : ℝ} (he : e = 1 ∨ e = -1) {d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {v u : EuclideanSpace ℝ (Fin 3)} (hv : ∀ w, d w = ⟪v, w⟫) (τ : ℝ) :
    sideStage e 1 d v (u, τ) = euclideanSnoc 2 (sideCoords e d u, τ) := by
  have h : ∀ r, ⟪levelFrame 1 (e • d) r, e • v⟫ = 0 := fun r => by
    have h := map_levelFrame 1 (e • d) r
    rw [smul_apply, hv, smul_eq_mul] at h
    rwa [real_inner_comm, inner_smul_left, conj_trivial]
  simp only [sideStage, thirdStep_ends, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.coe_snd', stageCoords_one h]
  rcases he with rfl | rfl <;> ext k <;> fin_cases k <;>
    simp [axisTurn, sideAngle, sideCoords, euclideanSnoc, Fin.snoc]

/-- The coordinates of either side are continuous in the covector and the vector. -/
theorem continuous_sideCoords (e : ℝ) :
    Continuous fun z : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin 3) =>
      sideCoords e z.1 z.2 := by
  have hd : Continuous fun z : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin 3) =>
      e • z.1 := continuous_fst.const_smul e
  have hf := fun r : Fin 2 =>
    Continuous.inner (𝕜 := ℝ) ((continuous_apply r).comp ((continuous_levelFrame 1).comp hd))
      continuous_snd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun r => ?_)
  fin_cases r
  · exact hf 1
  · exact (hf 0).const_smul e

/-- The joining coordinates of either side are continuous. -/
theorem continuous_sideStage (e : ℝ)
    {d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hd : Continuous d)
    (hv : Continuous v) :
    Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      sideStage e z.1.1 (d z.1.2) (v z.1.2) z.2 := by
  have hw := (continuous_stageCoords (hd.const_smul e) (hv.const_smul e)).comp
    ((continuous_fst (X := ℝ × EuclideanSpace ℝ (Fin 3)) (Y := EuclideanSpace ℝ (Fin 3) × ℝ)).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).const_smul e)))
  have hθ : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      sideAngle e z.1.1 := by
    unfold sideAngle
    fun_prop
  have hk := fun k : Fin 3 =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp hw
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
  fin_cases k
  · exact hk 0
  · exact ((Real.continuous_cos.comp hθ).mul (hk 1)).sub
      ((Real.continuous_sin.comp hθ).mul (hk 2))
  · exact ((Real.continuous_sin.comp hθ).mul (hk 1)).add
      ((Real.continuous_cos.comp hθ).mul (hk 2))

end FusionFieldTheory.Handles.Tower
