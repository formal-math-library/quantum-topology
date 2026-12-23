import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# The heights of a cup or cap against its direction

In the figure of a slice the arc, the crossing and the twist of a cup or cap against its direction
fill strips of heights of different scales. A strictly monotone smooth height of the level of the
plain arc matches all of them.

## Main definitions

* `RibbonSkein.OtherBridge.turnHeight`, `turnLevel`: the height of a level and the level of a
  height.
-/

noncomputable section

open Set Function RibbonGraphB
open scoped ContDiff Topology

namespace RibbonSkein.OtherBridge

/-- The height in a slice of the level `d`: rising for a cup, falling for a cap. -/
def turnHeight (top : Bool) (d : ℝ) : ℝ :=
  bif top then 21 / 32 + d / 32
  else 43 / 64 - d / 64 - smoothStep 0 (1 / 18) d * (d / 64) -
    smoothStep (1 / 2) (13 / 18) d * ((d - 1 / 2) / 32)

theorem contDiff_turnHeight (top : Bool) : ContDiff ℝ ∞ (turnHeight top) := by
  cases top
  · exact ((contDiff_const.sub (contDiff_id.div_const _)).sub
      ((contDiff_smoothStep _ _).mul (contDiff_id.div_const _))).sub
        ((contDiff_smoothStep _ _).mul ((contDiff_id.sub contDiff_const).div_const _))
  · exact contDiff_const.add (contDiff_id.div_const _)

theorem turnHeight_cap_of_le {d : ℝ} (h : d ≤ 0) : turnHeight false d = 43 / 64 - d / 64 := by
  simp only [turnHeight, cond_false, smoothStep_of_le (show (0 : ℝ) < 1 / 18 by norm_num) h,
    smoothStep_of_le (show (1 / 2 : ℝ) < 13 / 18 by norm_num) (show d ≤ 1 / 2 by linarith)]
  ring

theorem turnHeight_cap_of_mem {d : ℝ} (h : d ∈ Icc (1 / 18 : ℝ) (1 / 2)) :
    turnHeight false d = 43 / 64 - d / 32 := by
  simp only [turnHeight, cond_false, smoothStep_of_ge (show (0 : ℝ) < 1 / 18 by norm_num) h.1,
    smoothStep_of_le (show (1 / 2 : ℝ) < 13 / 18 by norm_num) h.2]
  ring

theorem turnHeight_cap_of_ge {d : ℝ} (h : 13 / 18 ≤ d) :
    turnHeight false d = 11 / 16 - d / 16 := by
  simp only [turnHeight, cond_false, smoothStep_of_ge (show (0 : ℝ) < 1 / 18 by norm_num)
      (show (1 / 18 : ℝ) ≤ d by linarith),
    smoothStep_of_ge (show (1 / 2 : ℝ) < 13 / 18 by norm_num) h]
  ring

/-- The height changes at least at the speed `1 / 64`, in the direction of the ends. -/
theorem outward_mul_deriv_turnHeight (top : Bool) (d : ℝ) :
    1 / 64 ≤ outward top * deriv (turnHeight top) d := by
  have hs : ∀ a b : ℝ, HasDerivAt (smoothStep a b) (deriv (smoothStep a b) d) d := fun a b =>
    ((contDiff_smoothStep a b).differentiable (by simp) d).hasDerivAt
  cases top
  · have h : HasDerivAt (turnHeight false) (-(1 / 64) -
        (deriv (smoothStep 0 (1 / 18)) d * (d / 64) + smoothStep 0 (1 / 18) d * (1 / 64)) -
        (deriv (smoothStep (1 / 2) (13 / 18)) d * ((d - 1 / 2) / 32) +
          smoothStep (1 / 2) (13 / 18) d * (1 / 32))) d := by
      have h1 := (hasDerivAt_id d).div_const (64 : ℝ)
      exact ((h1.const_sub (43 / 64)).sub ((hs 0 (1 / 18)).mul h1)).sub
        ((hs (1 / 2) (13 / 18)).mul (((hasDerivAt_id d).sub_const (1 / 2)).div_const 32))
    have key : ∀ a b : ℝ, a < b → 0 ≤ deriv (smoothStep a b) d * (d - a) := fun a b hab => by
      rcases lt_or_ge d a with hd | hd
      · rw [deriv_smoothStep_of_lt hab hd, zero_mul]
      · exact mul_nonneg (deriv_smoothStep_nonneg hab d) (sub_nonneg.2 hd)
    have h0 := key 0 (1 / 18) (by norm_num)
    have h2 := key (1 / 2) (13 / 18) (by norm_num)
    rw [h.deriv]
    simp only [outward, Bool.false_eq_true, if_false]
    linarith [smoothStep_nonneg 0 (1 / 18) d, smoothStep_nonneg (1 / 2) (13 / 18) d]
  · have h : HasDerivAt (turnHeight true) (1 / 32) d :=
      ((hasDerivAt_id d).div_const (32 : ℝ)).const_add (21 / 32)
    rw [h.deriv]
    norm_num [outward]

theorem deriv_turnHeight_ne_zero (top : Bool) (d : ℝ) : deriv (turnHeight top) d ≠ 0 := fun h => by
  have := outward_mul_deriv_turnHeight top d
  rw [h, mul_zero] at this
  norm_num at this

theorem outward_mul_turnHeight_lt {top : Bool} {d d' : ℝ} (h : d < d') :
    outward top * turnHeight top d < outward top * turnHeight top d' := by
  refine strictMono_of_deriv_pos (f := fun d => outward top * turnHeight top d) (fun x => ?_) h
  rw [deriv_const_mul _ ((contDiff_turnHeight top).differentiable (by simp) x)]
  linarith [outward_mul_deriv_turnHeight top x]

theorem outward_mul_turnHeight_le {top : Bool} {d d' : ℝ} (h : d ≤ d') :
    outward top * turnHeight top d ≤ outward top * turnHeight top d' := by
  rcases h.eq_or_lt with rfl | h
  exacts [le_rfl, (outward_mul_turnHeight_lt h).le]

theorem injective_turnHeight (top : Bool) : Injective (turnHeight top) := fun d d' h => by
  rcases lt_trichotomy d d' with hd | hd | hd
  · exact absurd (congrArg (outward top * ·) h) (outward_mul_turnHeight_lt hd).ne
  · exact hd
  · exact absurd (congrArg (outward top * ·) h) (outward_mul_turnHeight_lt hd).ne'

/-- The level as a smooth function of the height. -/
theorem exists_turnLevel (top : Bool) :
    ∃ ℓ : ℝ → ℝ, ContDiff ℝ ∞ ℓ ∧ ∀ d, ℓ (turnHeight top d) = d ∧
      turnHeight top (ℓ d) = d := by
  set g : ℝ → ℝ := fun d => outward top * turnHeight top d
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (contDiff_turnHeight top)
  have hd : ∀ d, HasDerivAt g (outward top * deriv (turnHeight top) d) d := fun d =>
    (((contDiff_turnHeight top).differentiable (by simp) d).hasDerivAt).const_mul _
  have hmono : StrictMono g := fun _ _ h => outward_mul_turnHeight_lt h
  have hsurj : Surjective g := by
    refine hg.continuous.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono' _ ?_
        ((Filter.tendsto_id.atTop_div_const (show (0 : ℝ) < 64 by norm_num)).atTop_add
          (tendsto_const_nhds (x := g 1 - 1 / 64)))
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with d hd1
      cases top <;> simp only [g, outward, Bool.false_eq_true, if_false, if_true, id_eq]
      · rw [turnHeight_cap_of_ge (d := d) (by linarith), turnHeight_cap_of_ge (by norm_num)]
        linarith
      · simp only [turnHeight, cond_true]
        linarith
    · refine Filter.tendsto_atBot_mono' _ ?_
        ((Filter.tendsto_id.atBot_div_const (show (0 : ℝ) < 64 by norm_num)).atBot_add
          (tendsto_const_nhds (x := g 0)))
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with d hd0
      cases top <;> simp only [g, outward, Bool.false_eq_true, if_false, if_true, id_eq]
      · rw [turnHeight_cap_of_le hd0, turnHeight_cap_of_le le_rfl]
        linarith
      · simp only [turnHeight, cond_true]
        linarith
  set e := (hmono.orderIsoOfSurjective g hsurj).toHomeomorph
  have he : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) := e.contDiff_symm_deriv
    (fun x => (lt_of_lt_of_le (by norm_num) (outward_mul_deriv_turnHeight top x)).ne')
    (fun x => hd x) hg
  refine ⟨fun h => e.symm (outward top * h), he.comp (contDiff_const.mul contDiff_id), fun d =>
    ⟨e.symm_apply_apply d, ?_⟩⟩
  have := e.apply_symm_apply (outward top * d)
  exact mul_left_cancel₀ (by cases top <;> simp [outward]) this

/-- The level of a height. -/
def turnLevel (top : Bool) : ℝ → ℝ := (exists_turnLevel top).choose

theorem contDiff_turnLevel (top : Bool) : ContDiff ℝ ∞ (turnLevel top) :=
  (exists_turnLevel top).choose_spec.1

@[simp]
theorem turnLevel_turnHeight (top : Bool) (d : ℝ) : turnLevel top (turnHeight top d) = d :=
  ((exists_turnLevel top).choose_spec.2 d).1

@[simp]
theorem turnHeight_turnLevel (top : Bool) (h : ℝ) : turnHeight top (turnLevel top h) = h :=
  ((exists_turnLevel top).choose_spec.2 h).2

/-- The levels of the move have heights in the middle of the slice. -/
theorem turnHeight_mem_middle (top : Bool) {d : ℝ} (h : d ∈ Icc (-2 : ℝ) (5 / 3)) :
    turnHeight top d ∈ Icc (7 / 12 : ℝ) (17 / 24) := by
  have h0 := outward_mul_turnHeight_le (top := top) h.1
  have h1 := outward_mul_turnHeight_le (top := top) h.2
  cases top <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h0 h1
  · rw [turnHeight_cap_of_le (show (-2 : ℝ) ≤ 0 by norm_num)] at h0
    rw [turnHeight_cap_of_ge (show (13 / 18 : ℝ) ≤ 5 / 3 by norm_num)] at h1
    constructor <;> linarith
  · simp only [turnHeight, cond_true] at h0 h1 ⊢
    constructor <;> linarith

end RibbonSkein.OtherBridge
