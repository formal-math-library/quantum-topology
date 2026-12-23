import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.MovingPoints
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Profiles of an arc against its direction

An arc drawn against its direction is a plain arc followed by a crossing of its two branches and a
full twist of one of them. Seen along the axis between the branches, the crossing is a complex
number for each height, the position of the one branch over its final one, and so is the twist,
the normal of that branch. Both have continuous logarithms. The plain arc, continued by vertical
branches, has a coordinate along it that is linear in each horizontal variable.

## Main definitions

* `RibbonSkein.OtherBridge.crossPoint`, `crossLog`, `twistPoint`, `twistLog`, `turnLog`.
* `RibbonSkein.OtherBridge.plainArc`, `arcCoord`, `arcParam`.
-/

noncomputable section

open Set Function Complex RibbonGraphB
open scoped ContDiff Topology ComplexConjugate

namespace RibbonSkein.OtherBridge

/-- The position of the front branch over its final one at the height `d`, crossing at the heights
`0` to `1 / 2`: the real part runs along the row and the imaginary part points to the viewer. -/
def crossPoint (d : ℝ) : ℂ :=
  ⟨2 * smoothStep (4 / 9) (5 / 9) (2 * d) - 1,
    smoothStep (1 / 9) (2 / 9) (2 * d) - smoothStep (7 / 9) (8 / 9) (2 * d)⟩

/-- The logarithm of the crossing. -/
def crossLog (d : ℝ) : ℂ := log (-I * crossPoint d) + (Real.pi / 2 : ℝ) * I

/-- The angle of the twist at the height `d`, twisting at the heights `1 / 2` to `1`. -/
def twistAngle (d : ℝ) : ℝ := 2 * Real.pi * smoothStep (4 / 9) (5 / 9) (2 * d - 1)

/-- The normal of the twisting branch, seen in its frame. -/
def twistPoint (d : ℝ) : ℂ := ⟨Real.cos (twistAngle d), -(Real.sin (twistAngle d) / 2)⟩

/-- The logarithm of the twist. -/
def twistLog (d : ℝ) : ℂ :=
  log (twistPoint d * exp ((twistAngle d : ℂ) * I)) - (twistAngle d : ℂ) * I

/-- The logarithm of the turn of the normal along the plain arc. -/
def turnLog (σ : ℝ) : ℂ :=
  crossLog (-σ) + conj (crossLog (σ - 1)) + twistLog (σ - 1) + (Real.pi : ℂ) * I

theorem crossPoint_ne_zero (d : ℝ) : crossPoint d ≠ 0 := by
  intro h
  have h1 : 2 * smoothStep (4 / 9) (5 / 9) (2 * d) - 1 = 0 := congrArg Complex.re h
  have h2 : smoothStep (1 / 9) (2 / 9) (2 * d) - smoothStep (7 / 9) (8 / 9) (2 * d) = 0 :=
    congrArg Complex.im h
  have ha : 4 / 9 < 2 * d := by
    by_contra hd
    rw [smoothStep_of_le (by norm_num) (not_lt.1 hd)] at h1
    norm_num at h1
  have hb : 2 * d < 5 / 9 := by
    by_contra hd
    rw [smoothStep_of_ge (by norm_num) (not_lt.1 hd)] at h1
    norm_num at h1
  rw [smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_le (by norm_num) (by linarith)]
    at h2
  norm_num at h2

theorem crossPoint_mul_mem_slitPlane (d : ℝ) : -I * crossPoint d ∈ slitPlane := by
  have hre : 0 ≤ (-I * crossPoint d).re := by
    have e : (-I * crossPoint d).re =
        smoothStep (1 / 9) (2 / 9) (2 * d) - smoothStep (7 / 9) (8 / 9) (2 * d) := by
      simp [crossPoint]
    rw [e, sub_nonneg]
    rcases le_or_gt (2 * d) (7 / 9) with h | h
    · rw [smoothStep_of_le (by norm_num) h]
      exact smoothStep_nonneg _ _ _
    · rw [smoothStep_of_ge (a := 1 / 9) (by norm_num) (by linarith)]
      exact smoothStep_le_one _ _ _
  rw [mem_slitPlane_iff]
  rcases hre.eq_or_lt with h | h
  · exact Or.inr fun hi => mul_ne_zero (neg_ne_zero.2 I_ne_zero) (crossPoint_ne_zero d)
      (Complex.ext h.symm hi)
  · exact Or.inl h

theorem exp_crossLog (d : ℝ) : exp (crossLog d) = crossPoint d := by
  rw [crossLog, exp_add, exp_log (slitPlane_ne_zero (crossPoint_mul_mem_slitPlane d)),
    exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [mul_comm, ← mul_assoc]

theorem crossPoint_of_le {d : ℝ} (h : d ≤ 1 / 18) : crossPoint d = -1 := by
  rw [crossPoint, Complex.ext_iff]
  simp only [smoothStep_of_le (show (1 : ℝ) / 9 < 2 / 9 by norm_num)
    (show 2 * d ≤ 1 / 9 by linarith), smoothStep_of_le (show (4 : ℝ) / 9 < 5 / 9 by norm_num)
    (show 2 * d ≤ 4 / 9 by linarith), smoothStep_of_le (show (7 : ℝ) / 9 < 8 / 9 by norm_num)
    (show 2 * d ≤ 7 / 9 by linarith)]
  simp

theorem crossPoint_of_ge {d : ℝ} (h : 4 / 9 ≤ d) : crossPoint d = 1 := by
  rw [crossPoint, Complex.ext_iff]
  simp only [smoothStep_of_ge (show (1 : ℝ) / 9 < 2 / 9 by norm_num)
    (show 2 / 9 ≤ 2 * d by linarith), smoothStep_of_ge (show (4 : ℝ) / 9 < 5 / 9 by norm_num)
    (show 5 / 9 ≤ 2 * d by linarith), smoothStep_of_ge (show (7 : ℝ) / 9 < 8 / 9 by norm_num)
    (show 8 / 9 ≤ 2 * d by linarith)]
  norm_num

theorem crossLog_of_le {d : ℝ} (h : d ≤ 1 / 18) : crossLog d = (Real.pi : ℂ) * I := by
  rw [crossLog, crossPoint_of_le h, neg_mul_neg, mul_one, log_I]
  push_cast
  ring

theorem crossLog_of_ge {d : ℝ} (h : 4 / 9 ≤ d) : crossLog d = 0 := by
  rw [crossLog, crossPoint_of_ge h, mul_one, log_neg_I]
  push_cast
  ring

theorem twistPoint_mul_mem_slitPlane (d : ℝ) :
    twistPoint d * exp ((twistAngle d : ℂ) * I) ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp [twistPoint, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq (twistAngle d), sq_nonneg (Real.cos (twistAngle d))]

theorem exp_twistLog (d : ℝ) : exp (twistLog d) = twistPoint d := by
  rw [twistLog, exp_sub, exp_log (slitPlane_ne_zero (twistPoint_mul_mem_slitPlane d)),
    mul_div_assoc, div_self (exp_ne_zero _), mul_one]

theorem twistLog_of_le {d : ℝ} (h : d ≤ 1 / 2) : twistLog d = 0 := by
  have e : twistAngle d = 0 := by
    rw [twistAngle, smoothStep_of_le (by norm_num) (by linarith), mul_zero]
  have hq : twistPoint d = 1 := by apply Complex.ext <;> simp [twistPoint, e]
  simp [twistLog, e, hq]

theorem twistLog_of_ge {d : ℝ} (h : 7 / 9 ≤ d) :
    twistLog d = -((2 * Real.pi : ℝ) : ℂ) * I := by
  have e : twistAngle d = 2 * Real.pi := by
    rw [twistAngle, smoothStep_of_ge (by norm_num) (by linarith), mul_one]
  have hq : twistPoint d = 1 := by apply Complex.ext <;> simp [twistPoint, e]
  rw [twistLog, e, hq, one_mul]
  push_cast
  rw [exp_two_pi_mul_I, log_one]
  ring

/-- On the first branch and the arc the turn is that of the crossing. -/
theorem turnLog_of_le {σ : ℝ} (h : σ ≤ 1) : turnLog σ = crossLog (-σ) := by
  rw [turnLog, crossLog_of_le (d := σ - 1) (by linarith), twistLog_of_le (by linarith)]
  simp [Complex.conj_ofReal]

/-- On the second branch the turn is that of the crossing backwards and of the twist. -/
theorem turnLog_of_ge {σ : ℝ} (h : 1 ≤ σ) :
    turnLog σ = conj (crossLog (σ - 1)) + twistLog (σ - 1) + ((2 * Real.pi : ℝ) : ℂ) * I := by
  rw [turnLog, crossLog_of_le (d := -σ) (by linarith)]
  push_cast
  ring

theorem exp_turnLog_of_ge {σ : ℝ} (h : 1 ≤ σ) :
    exp (turnLog σ) = conj (crossPoint (σ - 1)) * twistPoint (σ - 1) := by
  rw [turnLog_of_ge h, exp_add, exp_add, exp_conj, exp_crossLog, exp_twistLog]
  push_cast
  rw [exp_two_pi_mul_I, mul_one]

theorem turnLog_eq_zero {σ : ℝ} (h : σ ≤ -(4 / 9) ∨ 1 + 7 / 9 ≤ σ) : turnLog σ = 0 := by
  rcases h with h | h
  · rw [turnLog_of_le (by linarith), crossLog_of_ge (by linarith)]
  · rw [turnLog_of_ge (by linarith), crossLog_of_ge (by linarith), twistLog_of_ge (by linarith)]
    simp

theorem contDiff_crossLog : ContDiff ℝ ∞ crossLog := by
  have hz : ContDiff ℝ ∞ crossPoint := by
    have e : crossPoint = fun d => ((2 * smoothStep (4 / 9) (5 / 9) (2 * d) - 1 : ℝ) : ℂ) +
        ((smoothStep (1 / 9) (2 / 9) (2 * d) - smoothStep (7 / 9) (8 / 9) (2 * d) : ℝ) : ℂ) * I :=
      funext fun d => by apply Complex.ext <;> simp [crossPoint]
    have hs : ∀ a b : ℝ, ContDiff ℝ ∞ fun d : ℝ => smoothStep a b (2 * d) := fun a b =>
      (contDiff_smoothStep a b).comp (contDiff_const.mul contDiff_id)
    rw [e]
    exact (ofRealCLM.contDiff.comp ((contDiff_const.mul (hs _ _)).sub contDiff_const)).add
      ((ofRealCLM.contDiff.comp ((hs _ _).sub (hs _ _))).mul contDiff_const)
  refine contDiff_iff_contDiffAt.2 fun d => ?_
  exact (((contDiffAt_log (crossPoint_mul_mem_slitPlane d)).restrict_scalars ℝ).comp d
    (contDiff_const.mul hz).contDiffAt).add contDiffAt_const

theorem contDiff_twistLog : ContDiff ℝ ∞ twistLog := by
  have ha : ContDiff ℝ ∞ twistAngle := contDiff_const.mul
    ((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hi : ContDiff ℝ ∞ fun d => (twistAngle d : ℂ) * I :=
    (ofRealCLM.contDiff.comp ha).mul contDiff_const
  have hq : ContDiff ℝ ∞ twistPoint := by
    have e : twistPoint = fun d => ((Real.cos (twistAngle d) : ℝ) : ℂ) +
        ((-(Real.sin (twistAngle d) / 2) : ℝ) : ℂ) * I :=
      funext fun d => by
        apply Complex.ext <;> simp [twistPoint, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [e]
    exact (ofRealCLM.contDiff.comp (Real.contDiff_cos.comp ha)).add
      ((ofRealCLM.contDiff.comp ((Real.contDiff_sin.comp ha).div_const 2).neg).mul contDiff_const)
  refine contDiff_iff_contDiffAt.2 fun d => ?_
  exact (((contDiffAt_log (twistPoint_mul_mem_slitPlane d)).restrict_scalars ℝ).comp d
    (hq.mul (((contDiff_exp (𝕜 := ℝ) (n := ∞) : ContDiff ℝ ∞ Complex.exp)).comp hi)).contDiffAt).sub
        hi.contDiffAt

theorem contDiff_turnLog : ContDiff ℝ ∞ turnLog :=
  (((contDiff_crossLog.comp contDiff_neg).add
    (conjCLE.contDiff.comp (contDiff_crossLog.comp (contDiff_id.sub contDiff_const)))).add
      (contDiff_twistLog.comp (contDiff_id.sub contDiff_const))).add contDiff_const

/-! ### The plain arc -/

/-- The plain arc with the ends at `∓1 / 4` on the level `0`, continued by vertical branches: a
position along the row and a height. -/
def plainArc (σ : ℝ) : ℂ × ℝ :=
  (((-(1 / 4) + smoothStep (1 / 3) (2 / 3) σ / 2 : ℝ) : ℂ), -arcHeight σ)

/-- A coordinate of space that rises along the plain arc. -/
def arcCoord (ξ : ℂ × ℝ) : ℝ := 1 + 4 * ξ.1.re * (1 + ξ.2)

theorem contDiff_plainArc : ContDiff ℝ ∞ plainArc :=
  (ofRealCLM.contDiff.comp
    (contDiff_const.add ((contDiff_smoothStep _ _).div_const 2))).prodMk contDiff_arcHeight.neg

theorem hasDerivAt_plainArc (σ : ℝ) : HasDerivAt plainArc
    (((deriv (smoothStep (1 / 3) (2 / 3)) σ / 2 : ℝ) : ℂ), -deriv arcHeight σ) σ := by
  have hS := ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp) σ).hasDerivAt
  exact (((hS.div_const 2).const_add (-(1 / 4 : ℝ))).ofReal_comp).prodMk
    ((contDiff_arcHeight.differentiable (by simp) σ).hasDerivAt.neg)

theorem deriv_plainArc_ne_zero (σ : ℝ) :
    deriv (smoothStep (1 / 3) (2 / 3)) σ ≠ 0 ∨ deriv arcHeight σ ≠ 0 := by
  rcases lt_trichotomy σ (1 / 2) with h | h | h
  · exact Or.inr (deriv_arcHeight_pos h).ne'
  · exact Or.inl (deriv_smoothStep_pos (by norm_num) (h ▸ by norm_num)).ne'
  · exact Or.inr (deriv_arcHeight_neg h).ne

theorem plainArc_of_le {σ : ℝ} (h : σ ≤ 1 / 3) : plainArc σ = (((-(1 / 4) : ℝ) : ℂ), -σ) := by
  rw [plainArc, smoothStep_of_le (by norm_num) h, arcHeight_of_le h]
  simp

theorem plainArc_of_ge {σ : ℝ} (h : 2 / 3 ≤ σ) : plainArc σ = (((1 / 4 : ℝ) : ℂ), σ - 1) := by
  rw [plainArc, smoothStep_of_ge (by norm_num) h, arcHeight_of_ge h]
  refine Prod.ext ?_ (by ring)
  norm_num

theorem arcCoord_plainArc_deriv_pos (σ : ℝ) : ∃ c > 0, HasDerivAt (arcCoord ∘ plainArc) c σ := by
  set S := smoothStep (1 / 3) (2 / 3)
  have hS : HasDerivAt S (deriv S σ) σ :=
    ((contDiff_smoothStep _ _).differentiable (by simp) σ).hasDerivAt
  have hA : HasDerivAt arcHeight (deriv arcHeight σ) σ :=
    (contDiff_arcHeight.differentiable (by simp) σ).hasDerivAt
  have e : arcCoord ∘ plainArc = fun t => 1 + (-1 + 2 * S t) * (1 - arcHeight t) :=
      funext fun t => by
    simp [arcCoord, plainArc, S]
    ring
  refine ⟨2 * deriv S σ * (1 - arcHeight σ) + (1 - 2 * S σ) * deriv arcHeight σ, ?_, ?_⟩
  · have h0 := deriv_smoothStep_nonneg (a := 1 / 3) (b := 2 / 3) (by norm_num) σ
    have h1 := arcHeight_le_half σ
    rcases lt_trichotomy σ (1 / 2) with h | h | h
    · nlinarith [mul_pos (show 0 < 1 - 2 * S σ by linarith [smoothStep_third_lt_half h])
        (deriv_arcHeight_pos h)]
    · subst h
      rw [deriv_arcHeight_half, mul_zero, add_zero]
      exact mul_pos (mul_pos two_pos (deriv_smoothStep_pos (by norm_num) (by norm_num)))
        (by linarith)
    · nlinarith [mul_pos_of_neg_of_neg
        (show 1 - 2 * S σ < 0 by linarith [half_lt_smoothStep_third h]) (deriv_arcHeight_neg h)]
  · rw [e]
    exact ((((hS.const_mul 2).const_add (-1)).mul (hA.const_sub 1)).const_add 1).congr_deriv
      (by ring)

/-- The parameter of the plain arc as a smooth function of space. -/
theorem exists_arcParam : ∃ τ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ τ ∧ ∀ σ, τ (plainArc σ) = σ := by
  set g : ℝ → ℝ := arcCoord ∘ plainArc
  have hψ : ContDiff ℝ ∞ arcCoord :=
    contDiff_const.add ((contDiff_const.mul (reCLM.contDiff.comp contDiff_fst)).mul
      (contDiff_const.add contDiff_snd))
  have hg : ContDiff ℝ ∞ g := hψ.comp contDiff_plainArc
  choose c hc hcd using arcCoord_plainArc_deriv_pos
  have hmono : StrictMono g :=
    strictMono_of_deriv_pos fun σ => by rw [(hcd σ).deriv]; exact hc σ
  have hsurj : Surjective g := by
    refine hg.continuous.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono' _ ?_ Filter.tendsto_id
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with σ hσ
      show σ ≤ arcCoord (plainArc σ)
      rw [plainArc_of_ge (by linarith)]
      simp [arcCoord]
    · refine Filter.tendsto_atBot_mono' _ ?_ Filter.tendsto_id
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with σ hσ
      show arcCoord (plainArc σ) ≤ σ
      rw [plainArc_of_le (by linarith)]
      simp [arcCoord]
  set h := (hmono.orderIsoOfSurjective g hsurj).toHomeomorph
  have hh : ContDiff ℝ ∞ (h.symm : ℝ → ℝ) :=
    h.contDiff_symm_deriv (fun x => (hc x).ne') (fun x => hcd x) hg
  exact ⟨fun ξ => h.symm (arcCoord ξ), hh.comp hψ, fun σ => h.symm_apply_apply σ⟩

/-- The parameter of the plain arc. -/
def arcParam : ℂ × ℝ → ℝ := exists_arcParam.choose

theorem contDiff_arcParam : ContDiff ℝ ∞ arcParam := exists_arcParam.choose_spec.1

@[simp]
theorem arcParam_plainArc (σ : ℝ) : arcParam (plainArc σ) = σ :=
  exists_arcParam.choose_spec.2 σ

end RibbonSkein.OtherBridge
