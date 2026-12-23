/-
Squeezing the tube about the branch circle by the cube of the radius.
-/
import Canon.Lemmas.CassonGordon.Trefoil.LiftTube
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing the tube

In the logarithm of the radius the map `L ↦ L (3 - 2 s (L + 1))`, with `s` the smooth step, is a
diffeomorphism of the line which triples below `-1` and is the identity from `0` on.  It gives a
diffeomorphism of the cover off the branch circle which cubes the radius of the tube inside
`innerRadius`.

## Main definitions

* `Knot.CassonGordon.Hex.liftTube`: the tube as a partial diffeomorphism.
* `Knot.CassonGordon.Hex.radialMap`, `Knot.CassonGordon.Hex.tubeExtend`.

## Main results

* `Knot.CassonGordon.Hex.exists_squeeze`: the diffeomorphism.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The squeeze of the logarithm of the radius. -/
def logSqueeze (L : ℝ) : ℝ := L * (3 - 2 * Real.smoothTransition (L + 1))

theorem logSqueeze_of_le {L : ℝ} (h : L ≤ -1) : logSqueeze L = 3 * L := by
  rw [logSqueeze, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem logSqueeze_of_nonneg {L : ℝ} (h : 0 ≤ L) : logSqueeze L = L := by
  rw [logSqueeze, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem contDiff_logSqueeze : ContDiff ℝ ∞ logSqueeze :=
  contDiff_id.mul (contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))))

theorem deriv_logSqueeze_pos (L : ℝ) : 0 < deriv logSqueeze L := by
  set s := Real.smoothTransition
  have hs : HasDerivAt (fun x => s (x + 1)) (deriv s (L + 1)) L :=
    HasDerivAt.comp_add_const L 1
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
  have hd : HasDerivAt logSqueeze (3 - 2 * s (L + 1) + L * -(2 * deriv s (L + 1))) L := by
    exact ((hasDerivAt_id' L).fun_mul ((hs.const_mul 2).const_sub 3)).congr_deriv (by ring)
  rw [hd.deriv]
  have h1 := Real.smoothTransition.le_one (L + 1)
  rcases le_or_gt L 0 with hL | hL
  · have h2 : 0 ≤ deriv s (L + 1) := Real.smoothTransition.monotone.deriv_nonneg
    nlinarith
  · have h0 : deriv s (L + 1) = 0 := by
      have he : s =ᶠ[𝓝 (L + 1)] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (show (1 : ℝ) < L + 1 by linarith)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq, deriv_const]
    rw [h0]
    linarith

theorem strictMono_logSqueeze : StrictMono logSqueeze :=
  strictMono_of_deriv_pos deriv_logSqueeze_pos

theorem surjective_logSqueeze : Function.Surjective logSqueeze := fun y => by
  obtain ⟨L, -, hL⟩ := intermediate_value_Icc (a := -|y| - 1) (b := |y| + 1)
    (by linarith [abs_nonneg y]) contDiff_logSqueeze.continuous.continuousOn
    (show y ∈ Icc (logSqueeze (-|y| - 1)) (logSqueeze (|y| + 1)) by
      rw [logSqueeze_of_le (by linarith [abs_nonneg y]),
        logSqueeze_of_nonneg (by linarith [abs_nonneg y])]
      constructor <;> linarith [abs_nonneg y, neg_abs_le y, le_abs_self y])
  exact ⟨L, hL⟩

/-- The inverse of the squeeze of the logarithm. -/
def logUnsqueeze : ℝ → ℝ := Function.invFun logSqueeze

theorem logUnsqueeze_logSqueeze (L : ℝ) : logUnsqueeze (logSqueeze L) = L :=
  Function.leftInverse_invFun strictMono_logSqueeze.injective L

theorem logSqueeze_logUnsqueeze (y : ℝ) : logSqueeze (logUnsqueeze y) = y :=
  Function.invFun_eq (surjective_logSqueeze y)

theorem contDiff_logUnsqueeze : ContDiff ℝ ∞ logUnsqueeze := by
  let h : ℝ ≃ₜ ℝ :=
    (strictMono_logSqueeze.orderIsoOfSurjective _ surjective_logSqueeze).toHomeomorph
  have hh : (h : ℝ → ℝ) = logSqueeze := rfl
  have hsymm : (h.symm : ℝ → ℝ) = logUnsqueeze := funext fun y =>
    strictMono_logSqueeze.injective (by
      rw [logSqueeze_logUnsqueeze, ← congrFun hh, h.apply_symm_apply])
  rw [← hsymm]
  refine h.contDiff_symm_deriv (f' := deriv logSqueeze) (fun x => (deriv_logSqueeze_pos x).ne')
    (fun x => ?_) (hh ▸ contDiff_logSqueeze)
  rw [hh]
  exact (contDiff_logSqueeze.differentiable (by simp) x).hasDerivAt

theorem logUnsqueeze_of_nonneg {L : ℝ} (h : 0 ≤ L) : logUnsqueeze L = L := by
  conv_lhs => rw [← logSqueeze_of_nonneg h]
  exact logUnsqueeze_logSqueeze L

theorem logUnsqueeze_nonpos {L : ℝ} (h : L ≤ 0) : logUnsqueeze L ≤ 0 := by
  by_contra! hL
  have := strictMono_logSqueeze hL
  rw [logSqueeze_logUnsqueeze, logSqueeze_of_nonneg le_rfl] at this
  linarith

theorem logSqueeze_nonpos {L : ℝ} (h : L ≤ 0) : logSqueeze L ≤ 0 :=
  (strictMono_logSqueeze.monotone h).trans (logSqueeze_of_nonneg le_rfl).le

/-- The radial map of the plane given in the logarithm of the radius. -/
def radialMap (f : ℝ → ℝ) (c : ℂ) : ℂ := (Real.exp (f (Real.log ‖c‖)) / ‖c‖) • c

theorem norm_radialMap (f : ℝ → ℝ) {c : ℂ} (hc : c ≠ 0) :
    ‖radialMap f c‖ = Real.exp (f (Real.log ‖c‖)) := by
  rw [radialMap, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hc)]

theorem radialMap_zero (f : ℝ → ℝ) : radialMap f 0 = 0 := smul_zero _

theorem radialMap_ne_zero (f : ℝ → ℝ) {c : ℂ} (hc : c ≠ 0) : radialMap f c ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_radialMap f hc]; exact (Real.exp_pos _).ne')

theorem radialMap_radialMap (f g : ℝ → ℝ) (h : ∀ L, f (g L) = L) (c : ℂ) :
    radialMap f (radialMap g c) = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [radialMap_zero]
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  rw [radialMap, norm_radialMap g hc, Real.log_exp, h, radialMap, smul_smul,
    Real.exp_log (norm_pos_iff.2 hc)]
  convert one_smul ℝ c
  field_simp

theorem radialMap_eq_self (f : ℝ → ℝ) {c : ℂ} (h : f (Real.log ‖c‖) = Real.log ‖c‖) :
    radialMap f c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact radialMap_zero f
  rw [radialMap, h, Real.exp_log (norm_pos_iff.2 hc), div_self (norm_ne_zero_iff.2 hc), one_smul]

theorem contDiffAt_radialMap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℂ} (hc : c ≠ 0) :
    ContDiffAt ℝ ∞ (radialMap f) c := by
  have hn : ContDiffAt ℝ ∞ (fun c : ℂ => ‖c‖) c := (contDiffAt_id).norm ℝ hc
  have hl : ContDiffAt ℝ ∞ (fun c : ℂ => Real.log ‖c‖) c := hn.log (norm_ne_zero_iff.2 hc)
  exact (((hf.contDiffAt.comp c hl).exp).div hn (norm_ne_zero_iff.2 hc)).smul contDiffAt_id

theorem norm_radialMap_le_one {f : ℝ → ℝ} (hf : ∀ L ≤ 0, f L ≤ 0) {c : ℂ} (h : ‖c‖ ≤ 1) :
    ‖radialMap f c‖ ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [radialMap_zero]
  rw [norm_radialMap f hc]
  exact Real.exp_le_one_iff.2 (hf _ (Real.log_nonpos (norm_nonneg c) h))

theorem norm_radialMap_lt_two {f : ℝ → ℝ} (hf : ∀ L ≤ 0, f L ≤ 0) (hf' : ∀ L, 0 ≤ L → f L = L)
    {c : ℂ} (h : ‖c‖ < 2) : ‖radialMap f c‖ < 2 := by
  rcases le_or_gt ‖c‖ 1 with h1 | h1
  · exact (norm_radialMap_le_one hf h1).trans_lt one_lt_two
  · rwa [radialMap_eq_self f (hf' _ (Real.log_nonneg h1.le))]

/-- The tube as a partial diffeomorphism. -/
def liftTube : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) Cover ∞ :=
  exists_liftPartialDiffeomorph.choose

theorem liftTube_source : liftTube.source = (univ : Set Circle) ×ˢ ball (0 : ℂ) 2 :=
  exists_liftPartialDiffeomorph.choose_spec.1

theorem coe_liftTube : (liftTube : Circle × ℂ → Cover) = liftPoint :=
  exists_liftPartialDiffeomorph.choose_spec.2.2

theorem mem_liftTube_source {q : Circle × ℂ} (hq : ‖q.2‖ < 2) : q ∈ liftTube.source := by
  rw [liftTube_source]
  exact ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩

theorem liftPoint_mem_target {q : Circle × ℂ} (hq : ‖q.2‖ < 2) :
    liftPoint q ∈ liftTube.target := by
  rw [← coe_liftTube]
  exact liftTube.map_source (mem_liftTube_source hq)

theorem liftTube_symm_liftPoint {q : Circle × ℂ} (hq : ‖q.2‖ < 2) :
    liftTube.symm (liftPoint q) = q := by
  rw [← coe_liftTube]
  exact liftTube.left_inv (mem_liftTube_source hq)

theorem exists_eq_liftPoint {x : Cover} (hx : x ∈ liftTube.target) :
    ∃ q : Circle × ℂ, ‖q.2‖ < 2 ∧ liftPoint q = x := by
  refine ⟨liftTube.symm x, ?_, ?_⟩
  · have := liftTube.map_target hx
    rw [liftTube_source] at this
    exact mem_ball_zero_iff.1 this.2
  · rw [← coe_liftTube]
    exact liftTube.right_inv hx

open Classical in
/-- A radial map in the tube, extended by the identity. -/
def tubeExtend (f : ℝ → ℝ) (x : Cover) : Cover :=
  if x ∈ liftTube.target ∧ ‖(liftTube.symm x).2‖ ≤ 1 then
    liftPoint ((liftTube.symm x).1, radialMap f (liftTube.symm x).2)
  else x

theorem tubeExtend_liftPoint {f : ℝ → ℝ} (hf : ∀ L, 0 ≤ L → f L = L) {q : Circle × ℂ}
    (hq : ‖q.2‖ < 2) : tubeExtend f (liftPoint q) = liftPoint (q.1, radialMap f q.2) := by
  rcases le_or_gt ‖q.2‖ 1 with h | h
  · rw [tubeExtend, liftTube_symm_liftPoint hq, if_pos ⟨liftPoint_mem_target hq, h⟩]
  · rw [tubeExtend, liftTube_symm_liftPoint hq, if_neg fun h' => h.not_ge h'.2,
      radialMap_eq_self f (hf _ (Real.log_nonneg h.le))]

theorem tubeExtend_of_notMem {f : ℝ → ℝ} {x : Cover} (hx : x ∉ liftTube.target) :
    tubeExtend f x = x := if_neg fun h => hx h.1

theorem tubeExtend_snd_ne_zero {f : ℝ → ℝ} (hf : ∀ L ≤ 0, f L ≤ 0)
    (hf' : ∀ L, 0 ≤ L → f L = L) {x : Cover}
    (hx : (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0) :
    (tubeExtend f x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0 := by
  by_cases ht : x ∈ liftTube.target
  · obtain ⟨q, hq, rfl⟩ := exists_eq_liftPoint ht
    rw [tubeExtend_liftPoint hf' hq, Ne,
      liftPoint_snd_eq_zero_iff (q := (q.1, radialMap f q.2)) (norm_radialMap_lt_two hf hf' hq)]
    exact radialMap_ne_zero f fun h => hx ((liftPoint_snd_eq_zero_iff hq).2 h)
  · rwa [tubeExtend_of_notMem ht]

theorem tubeExtend_tubeExtend {f g : ℝ → ℝ} (h : ∀ L, f (g L) = L)
    (hg : ∀ L ≤ 0, g L ≤ 0) (hg' : ∀ L, 0 ≤ L → g L = L) (hf' : ∀ L, 0 ≤ L → f L = L)
    (x : Cover) : tubeExtend f (tubeExtend g x) = x := by
  by_cases ht : x ∈ liftTube.target
  · obtain ⟨q, hq, rfl⟩ := exists_eq_liftPoint ht
    rw [tubeExtend_liftPoint hg' hq,
      tubeExtend_liftPoint hf' (q := (q.1, radialMap g q.2)) (norm_radialMap_lt_two hg hg' hq),
      radialMap_radialMap f g h]
  · rw [tubeExtend_of_notMem ht, tubeExtend_of_notMem ht]

theorem contMDiffAt_tubeExtend {f : ℝ → ℝ} (hfs : ContDiff ℝ ∞ f) (hf : ∀ L ≤ 0, f L ≤ 0)
    (hf' : ∀ L, 0 ≤ L → f L = L) {x : Cover}
    (hx : (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (tubeExtend f) x := by
  by_cases ht : x ∈ liftTube.target
  · obtain ⟨q, hq, rfl⟩ := exists_eq_liftPoint ht
    have hc : q.2 ≠ 0 := fun h => hx ((liftPoint_snd_eq_zero_iff hq).2 h)
    have hev : tubeExtend f =ᶠ[𝓝 (liftPoint q)]
        liftTube ∘ Prod.map id (radialMap f) ∘ liftTube.symm := by
      filter_upwards [liftTube.open_target.mem_nhds (liftPoint_mem_target hq)] with y hy
      obtain ⟨q', hq', rfl⟩ := exists_eq_liftPoint hy
      rw [tubeExtend_liftPoint hf' hq', Function.comp_apply, Function.comp_apply,
        liftTube_symm_liftPoint hq', coe_liftTube]
      rfl
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ liftTube.symm (liftPoint q) :=
      liftTube.contMDiffOn_invFun.contMDiffAt
        (liftTube.open_target.mem_nhds (liftPoint_mem_target hq))
    have h2 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (Prod.map id (radialMap f)) (liftTube.symm (liftPoint q)) := by
      rw [liftTube_symm_liftPoint hq]
      exact contMDiffAt_id.prodMap (x := q.1) (y := q.2) (contDiffAt_radialMap hfs hc).contMDiffAt
    have h3 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ liftTube
        (Prod.map id (radialMap f) (liftTube.symm (liftPoint q))) := by
      refine liftTube.contMDiffOn_toFun.contMDiffAt (liftTube.open_source.mem_nhds ?_)
      rw [liftTube_symm_liftPoint hq]
      exact mem_liftTube_source (q := Prod.map id (radialMap f) q)
        (norm_radialMap_lt_two hf hf' hq)
    exact h3.comp (liftPoint q) (h2.comp (liftPoint q) h1)
  · have hK : IsClosed (liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)) := by
      refine ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn ?_).isClosed
      rw [← coe_liftTube]
      exact liftTube.contMDiffOn_toFun.continuousOn.mono fun q hq =>
        mem_liftTube_source ((mem_closedBall_zero_iff.1 hq.2).trans_lt one_lt_two)
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨q, hq, he⟩ => ht (he ▸ liftPoint_mem_target
      ((mem_closedBall_zero_iff.1 hq.2).trans_lt one_lt_two))] with y hy
    refine if_neg fun h => hy ⟨liftTube.symm y, ⟨mem_univ _, mem_closedBall_zero_iff.2 h.2⟩, ?_⟩
    rw [← coe_liftTube]
    exact liftTube.right_inv h.1

/-- **The squeeze.** -/
theorem exists_squeeze : ∃ R : PartialDiffeomorph (𝓡 3) (𝓡 3) Cover Cover ∞,
    R.source = {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0} ∧
      R.target = {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0} ∧
        (∀ (u : Circle) (c : ℂ), ‖c‖ ≤ innerRadius →
          R (liftPoint (u, c)) = liftPoint (u, ‖c‖ ^ 2 • c)) ∧
        ∀ x ∉ liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1), R x = x := by
  have hs : ∀ L, 0 ≤ L → logSqueeze L = L := fun L => logSqueeze_of_nonneg
  have hu : ∀ L, 0 ≤ L → logUnsqueeze L = L := fun L => logUnsqueeze_of_nonneg
  refine ⟨{ toFun := tubeExtend logSqueeze
            invFun := tubeExtend logUnsqueeze
            source := {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0}
            target := {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0}
            map_source' := fun x hx => tubeExtend_snd_ne_zero (fun L => logSqueeze_nonpos) hs hx
            map_target' := fun x hx => tubeExtend_snd_ne_zero (fun L => logUnsqueeze_nonpos) hu hx
            left_inv' := fun x _ => tubeExtend_tubeExtend logUnsqueeze_logSqueeze
              (fun L => logSqueeze_nonpos) hs hu x
            right_inv' := fun x _ => tubeExtend_tubeExtend logSqueeze_logUnsqueeze
              (fun L => logUnsqueeze_nonpos) hu hs x
            open_source := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
            open_target := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
            contMDiffOn_toFun := fun x hx => (contMDiffAt_tubeExtend contDiff_logSqueeze
              (fun L => logSqueeze_nonpos) hs hx).contMDiffWithinAt
            contMDiffOn_invFun := fun x hx => (contMDiffAt_tubeExtend contDiff_logUnsqueeze
              (fun L => logUnsqueeze_nonpos) hu hx).contMDiffWithinAt }, rfl, rfl,
    fun u c hc => ?_, fun x hx => if_neg fun h => hx
      ⟨liftTube.symm x, ⟨mem_univ _, mem_closedBall_zero_iff.2 h.2⟩, ?_⟩⟩
  show tubeExtend logSqueeze _ = _
  rw [tubeExtend_liftPoint hs (q := (u, c))
    ((hc.trans_lt innerRadius_lt_one).trans one_lt_two)]
  refine congrArg (fun z => liftPoint (u, z)) ?_
  rcases eq_or_ne c 0 with rfl | h0
  · simp [radialMap_zero]
  have hn : 0 < ‖c‖ := norm_pos_iff.2 h0
  have hl : Real.log ‖c‖ ≤ -1 := (Real.log_le_iff_le_exp hn).2 hc
  rw [radialMap, logSqueeze_of_le hl,
    show 3 * Real.log ‖c‖ = ((3 : ℕ) : ℝ) * Real.log ‖c‖ by simp,
    Real.exp_nat_mul, Real.exp_log hn]
  · congr 1
    field_simp
  · rw [← coe_liftTube]
    exact liftTube.right_inv h.1

end Knot.CassonGordon.Hex

end
