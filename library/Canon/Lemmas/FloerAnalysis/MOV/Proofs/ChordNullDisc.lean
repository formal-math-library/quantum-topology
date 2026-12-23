/-
A twist of the tube which makes the loop under the chord bound a disc off the circle.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ChordModel
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.BranchLogRoot

/-!
# A disc under the chord off the circle

A singular disc bounded by the part of the circle below a lower chord and by that chord, and
otherwise off the circle, winds some number of times about the circle near its rim.  After a twist
of the tube about the bottom of the circle the winding vanishes, and then the rim can be pushed to
the standard loop inside the circle and under the chord.

## Main results

* `FloerAnalysis.MOV.exists_twist_nullDisc`: the twist and the disc.
-/

noncomputable section

open Set Filter Function Metric Topology Complex
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MOV

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The direction of the axial coordinates. -/
private def tubeDir (p : E3) : ℂ :=
  ⟨p 0 / √(p 0 ^ 2 + p 1 ^ 2), p 1 / √(p 0 ^ 2 + p 1 ^ 2)⟩

/-- The point over the direction `d` with position `v` in the meridian disc. -/
private def tubePoint (d v : ℂ) : E3 :=
  !₂[(1 - v.re) * d.re, (1 - v.re) * d.im, -v.im]

/-- The rotation of the meridian disc over the direction `d`: `n` turns across the bottom. -/
private def twistFactor (n : ℤ) (d : ℂ) : ℂ :=
  if d.im < 0 then exp ((2 * π * n * Real.smoothTransition (d.re + 1 / 2) : ℝ) * I) else 1

/-- The twist of the tube. -/
private def twistMap (n : ℤ) (p : E3) : E3 :=
  tubePoint (tubeDir p) (twistFactor n (tubeDir p) * tubeVec p)

/-- The retraction of the line onto `[-1, 1]`. -/
private def clampOne (x : ℝ) : ℝ :=
  max (-1) (min 1 x)

/-- The retraction of the line onto `[0, 1]`. -/
private def clampUnit (x : ℝ) : ℝ :=
  max 0 (min 1 x)

/-- The parameter in the trimmed rectangle of a point of the disc. -/
private def rimParam (κ : ℝ) (ξ : ℂ) : ℝ × ℝ :=
  ((1 - κ) * clampOne (2 * ξ.re), κ + (1 - κ) * ((clampOne (2 * ξ.im) + 1) / 2))

private theorem sq_re_add_sq_im {d : ℂ} (hd : ‖d‖ = 1) : d.re ^ 2 + d.im ^ 2 = 1 := by
  have h := Complex.sq_norm d
  rw [hd, Complex.normSq_apply] at h
  nlinarith

private theorem norm_tubeDir {p : E3} (hp : 0 < √(p 0 ^ 2 + p 1 ^ 2)) : ‖tubeDir p‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
  simp only [tubeDir]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

private theorem tubePoint_tubeDir {p : E3} (hp : 0 < √(p 0 ^ 2 + p 1 ^ 2)) :
    tubePoint (tubeDir p) (tubeVec p) = p := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [tubePoint, tubeDir, tubeVec, mul_div_cancel₀ _ hp.ne']

private theorem axis_tubePoint {d v : ℂ} (hd : ‖d‖ = 1) (hv : v.re ≤ 1) :
    √(tubePoint d v 0 ^ 2 + tubePoint d v 1 ^ 2) = 1 - v.re := by
  have h : ((1 - v.re) * d.re) ^ 2 + ((1 - v.re) * d.im) ^ 2 = (1 - v.re) ^ 2 := by
    linear_combination (1 - v.re) ^ 2 * sq_re_add_sq_im hd
  simp [tubePoint, h, Real.sqrt_sq (sub_nonneg.2 hv)]

private theorem tubeVec_tubePoint {d v : ℂ} (hd : ‖d‖ = 1) (hv : v.re ≤ 1) :
    tubeVec (tubePoint d v) = v := by
  apply Complex.ext
  · simp [tubeVec, axis_tubePoint hd hv]
  · simp [tubeVec, tubePoint]

private theorem tubeDir_tubePoint {d v : ℂ} (hd : ‖d‖ = 1) (hv : v.re < 1) :
    tubeDir (tubePoint d v) = d := by
  have h : 1 - v.re ≠ 0 := by linarith
  apply Complex.ext <;> simp only [tubeDir, axis_tubePoint hd hv.le] <;>
    simp [tubePoint, mul_div_cancel_left₀ _ h]

private theorem contDiff_tubePoint : ContDiff ℝ ∞ fun q : ℂ × ℂ => tubePoint q.1 q.2 := by
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℂ => 1 - q.2.re :=
    contDiff_const.sub (Complex.reCLM.contDiff.comp contDiff_snd)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [tubePoint]
  · exact hre.mul (Complex.reCLM.contDiff.comp contDiff_fst)
  · exact hre.mul (Complex.imCLM.contDiff.comp contDiff_fst)
  · exact (Complex.imCLM.contDiff.comp contDiff_snd).neg

private theorem contDiffAt_tubeDir {p : E3} (hp : 0 < √(p 0 ^ 2 + p 1 ^ 2)) :
    ContDiffAt ℝ ∞ tubeDir p := by
  have hi : ∀ i, ContDiffAt ℝ ∞ (fun q : E3 => q i) p := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun q : E3 => √(q 0 ^ 2 + q 1 ^ 2)) p :=
    (((hi 0).pow 2).add ((hi 1).pow 2)).sqrt (Real.sqrt_pos.1 hp).ne'
  exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
    (((hi 0).div ha hp.ne').prodMk ((hi 1).div ha hp.ne')) :)

private theorem transition_cases {d : ℂ} (hd : ‖d‖ = 1) (h : |d.im| ≤ 1 / 2) :
    (d.re ≤ -(1 / 2) ∧ Real.smoothTransition (d.re + 1 / 2) = 0) ∨
      (1 / 2 ≤ d.re ∧ Real.smoothTransition (d.re + 1 / 2) = 1) := by
  have h1 := sq_re_add_sq_im hd
  have h2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  rcases le_total d.re 0 with h3 | h3
  · have h4 : d.re ≤ -(1 / 2) := by nlinarith
    exact Or.inl ⟨h4, Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  · have h4 : 1 / 2 ≤ d.re := by nlinarith
    exact Or.inr ⟨h4, Real.smoothTransition.one_of_one_le (by linarith)⟩

private theorem exp_turns_eq_one (n : ℤ) : exp ((2 * π * n : ℝ) * I) = 1 :=
  Complex.exp_eq_one_iff.2 ⟨n, by push_cast; ring⟩

private theorem twistFactor_eq {n : ℤ} {d : ℂ} (hd : ‖d‖ = 1) (h : d.im ≤ 1 / 2) :
    twistFactor n d = exp ((2 * π * n * Real.smoothTransition (d.re + 1 / 2) : ℝ) * I) := by
  unfold twistFactor
  split_ifs with h0
  · rfl
  · rcases transition_cases hd (abs_le.2 ⟨by linarith, h⟩) with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1]; simp
    · rw [h1, mul_one, exp_turns_eq_one]

private theorem twistFactor_eq_one {n : ℤ} {d : ℂ} (hd : ‖d‖ = 1) (h : -(1 / 2) ≤ d.im) :
    twistFactor n d = 1 := by
  unfold twistFactor
  split_ifs with h0
  · rcases transition_cases hd (abs_le.2 ⟨by linarith, by linarith⟩) with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1]; simp
    · rw [h1, mul_one, exp_turns_eq_one]
  · rfl

private theorem norm_twistFactor (n : ℤ) (d : ℂ) : ‖twistFactor n d‖ = 1 := by
  unfold twistFactor
  split_ifs
  · exact Complex.norm_exp_ofReal_mul_I _
  · exact norm_one

private theorem twistFactor_neg_mul (n : ℤ) (d : ℂ) :
    twistFactor (-n) d * twistFactor n d = 1 := by
  unfold twistFactor
  split_ifs
  · rw [← exp_add, ← exp_zero]
    congr 1
    push_cast
    ring
  · exact one_mul 1

private theorem isOpen_chordDomain (τ : ℝ) : IsOpen (chordDomain τ) := by
  have hi : ∀ i, Continuous fun p : E3 => p i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_tubeVec.norm continuous_const).union
    ((isOpen_lt (hi 0).abs continuous_const).inter
      ((isOpen_Ioo.preimage (hi 1)).inter (isOpen_lt (hi 2).abs continuous_const)))

private theorem axis_pos_of_mem {τ : ℝ} (hτ : τ ≤ 1) {p : E3} (hp : p ∈ chordDomain τ) :
    0 < √(p 0 ^ 2 + p 1 ^ 2) := by
  rcases hp with hp | ⟨-, hp, -⟩
  · exact axis_pos (lt_of_lt_of_le hp hτ)
  · exact Real.sqrt_pos.2 (by nlinarith [hp.1])

private theorem twistFactor_tubeDir_eq_one {τ : ℝ} (hτ : τ ≤ 1 / 8) {n : ℤ} {p : E3}
    (hp : p ∈ chordDomain τ) (h : -(1 / 4) ≤ p 1) : twistFactor n (tubeDir p) = 1 := by
  have ha := axis_pos_of_mem (by linarith) hp
  refine twistFactor_eq_one (norm_tubeDir ha) ?_
  show -(1 / 2) ≤ p 1 / √(p 0 ^ 2 + p 1 ^ 2)
  rw [le_div_iff₀ ha]
  rcases hp with hp | ⟨-, hp, -⟩
  · have hp' : ‖tubeVec p‖ < τ := hp
    have := (Complex.re_le_norm (tubeVec p)).trans_lt hp'
    simp only [tubeVec] at this
    linarith
  · linarith [hp.1]

private theorem twistMap_eq_self {p : E3} {n : ℤ} (ha : 0 < √(p 0 ^ 2 + p 1 ^ 2))
    (h : twistFactor n (tubeDir p) = 1) : twistMap n p = p := by
  rw [twistMap, h, one_mul, tubePoint_tubeDir ha]

private theorem twistMap_spec {τ : ℝ} (hτ : τ ≤ 1 / 8) (n : ℤ) {p : E3}
    (hp : p ∈ chordDomain τ) :
    twistMap n p ∈ chordDomain τ ∧ tubeDir (twistMap n p) = tubeDir p ∧
      tubeVec (twistMap n p) = twistFactor n (tubeDir p) * tubeVec p := by
  have ha := axis_pos_of_mem (by linarith) hp
  by_cases ht : ‖tubeVec p‖ < τ
  · have hn : ‖twistFactor n (tubeDir p) * tubeVec p‖ < τ := by
      rwa [norm_mul, norm_twistFactor, one_mul]
    have hre : (twistFactor n (tubeDir p) * tubeVec p).re < 1 :=
      ((Complex.re_le_norm _).trans_lt hn).trans_le (by linarith)
    have hv := tubeVec_tubePoint (norm_tubeDir ha) hre.le
    refine ⟨Or.inl ?_, tubeDir_tubePoint (norm_tubeDir ha) hre, hv⟩
    show ‖tubeVec (twistMap n p)‖ < τ
    rwa [twistMap, hv]
  · have hb : p 1 ∈ Ioo (0 : ℝ) 2 := (hp.resolve_left ht).2.1
    have h1 := twistFactor_tubeDir_eq_one hτ (n := n) hp (by linarith [hb.1])
    rw [twistMap_eq_self ha h1, h1, one_mul]
    exact ⟨hp, rfl, rfl⟩

private theorem twistMap_neg_twistMap {τ : ℝ} (hτ : τ ≤ 1 / 8) (n : ℤ) {p : E3}
    (hp : p ∈ chordDomain τ) : twistMap (-n) (twistMap n p) = p := by
  obtain ⟨-, hd, hv⟩ := twistMap_spec hτ n hp
  rw [twistMap, hd, hv, ← mul_assoc, twistFactor_neg_mul, one_mul,
    tubePoint_tubeDir (axis_pos_of_mem (by linarith) hp)]

private theorem contDiffOn_twistMap {τ : ℝ} (hτ : τ ≤ 1) (n : ℤ) :
    ContDiffOn ℝ ∞ (twistMap n) (chordDomain τ) := fun p hp => by
  have ha := axis_pos_of_mem hτ hp
  have hd := contDiffAt_tubeDir ha
  have hev : ∀ᶠ q : E3 in 𝓝 p, 0 < √(q 0 ^ 2 + q 1 ^ 2) :=
    continuousAt_const.eventually_lt (by fun_prop) ha
  have him : ContinuousAt (fun q => (tubeDir q).im) p :=
    Complex.continuous_im.continuousAt.comp hd.continuousAt
  have hf : ContDiffAt ℝ ∞ (fun q => twistFactor n (tubeDir q)) p := by
    by_cases h0 : (tubeDir p).im < 0
    · have hsm : ContDiff ℝ ∞ fun d : ℂ =>
          exp ((2 * π * n * Real.smoothTransition (d.re + 1 / 2) : ℝ) * I) :=
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp
          (Complex.reCLM.contDiff.add contDiff_const)))).mul contDiff_const).cexp
      refine (hsm.contDiffAt.comp p hd).congr_of_eventuallyEq ?_
      filter_upwards [him.eventually_lt continuousAt_const h0] with q hq
      simp only [twistFactor, if_pos hq, comp_apply]
    · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hev, continuousAt_const.eventually_lt him
        (show -(1 / 2) < (tubeDir p).im by linarith [not_lt.1 h0])] with q hq hq'
      exact twistFactor_eq_one (norm_tubeDir hq) hq'.le
  exact (contDiff_tubePoint.contDiffAt.comp p
    (hd.prodMk (hf.mul (contDiffAt_tubeVec ha)))).contDiffWithinAt

/-- The twist as a partial homeomorphism. -/
private theorem exists_twist {τ : ℝ} (hτ : τ ≤ 1 / 8) (n : ℤ) :
    ∃ R : OpenPartialHomeomorph E3 E3, R.source = chordDomain τ ∧ R.target = chordDomain τ ∧
      (∀ p, R p = twistMap n p) ∧ ContDiffOn ℝ ∞ R R.source ∧
        ContDiffOn ℝ ∞ R.symm R.target :=
  ⟨{ toFun := twistMap n, invFun := twistMap (-n), source := chordDomain τ
     target := chordDomain τ
     map_source' := fun p hp => (twistMap_spec hτ n hp).1
     map_target' := fun p hp => (twistMap_spec hτ (-n) hp).1
     left_inv' := fun p hp => twistMap_neg_twistMap hτ n hp
     right_inv' := fun p hp => by simpa using twistMap_neg_twistMap hτ (-n) hp
     open_source := isOpen_chordDomain τ, open_target := isOpen_chordDomain τ
     continuousOn_toFun := (contDiffOn_twistMap (by linarith) n).continuousOn
     continuousOn_invFun := (contDiffOn_twistMap (by linarith) (-n)).continuousOn },
    rfl, rfl, fun _ => rfl, contDiffOn_twistMap (by linarith) n,
      contDiffOn_twistMap (by linarith) (-n)⟩

/-- A continuous map of a compact set sends a neighbourhood of the zeros of a function into any
open set which contains their images. -/
private theorem exists_margin {X M : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace M]
    {Q : Set X} (hQ : IsCompact Q) {G : X → M} (hG : ContinuousOn G Q) {U : Set M}
    (hU : IsOpen U) {f : X → ℝ} (hf : Continuous f) (h0 : ∀ q ∈ Q, f q ≤ 0 → G q ∈ U) :
    ∃ κ > 0, ∀ q ∈ Q, f q ≤ κ → G q ∈ U := by
  have hB : IsCompact (Q ∩ G ⁻¹' Uᶜ) :=
    hQ.of_isClosed_subset (hG.preimage_isClosed_of_isClosed hQ.isClosed hU.isClosed_compl)
      inter_subset_left
  obtain ⟨a, ha, hle⟩ := hB.exists_forall_le' hf.continuousOn (a := 0)
    fun q hq => not_le.1 fun h => hq.2 (h0 q hq.1 h)
  refine ⟨a / 2, by positivity, fun q hq hfq => by_contra fun h => ?_⟩
  linarith [hle q ⟨hq, h⟩]

private theorem clampOne_mem (x : ℝ) : clampOne x ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clampOne_of_ge {x : ℝ} (h : 1 ≤ x) : clampOne x = 1 := by
  rw [clampOne, min_eq_left h, max_eq_right (by norm_num)]

private theorem clampOne_of_le {x : ℝ} (h : x ≤ -1) : clampOne x = -1 := by
  rw [clampOne, min_eq_right (h.trans (by norm_num)), max_eq_left h]

private theorem continuous_rimParam (κ : ℝ) : Continuous (rimParam κ) := by
  unfold rimParam clampOne
  fun_prop

private theorem rimParam_mem {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1) (ξ : ℂ) :
    rimParam κ ξ ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (rimParam κ ξ).1 ∈ Ioo (-1 : ℝ) 1 ∧
      (rimParam κ ξ).2 ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := clampOne_mem (2 * ξ.re)
  obtain ⟨h3, h4⟩ := clampOne_mem (2 * ξ.im)
  have hx : (rimParam κ ξ).1 ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> simp only [rimParam] <;> nlinarith
  have ht : (rimParam κ ξ).2 ∈ Ioc (0 : ℝ) 1 := by
    constructor <;> simp only [rimParam] <;> nlinarith
  exact ⟨⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self ht⟩, hx, ht⟩

/-- Below the height one half the angle of the rim is the winding of the twist. -/
private theorem exists_angle {d v : ℂ → ℂ} (hd : ContinuousOn d (sphere 0 1))
    (hv : ContinuousOn v (sphere 0 1)) (hd1 : ∀ ξ : ℂ, ‖ξ‖ = 1 → ‖d ξ‖ = 1)
    (hv0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → v ξ ≠ 0)
    (htop : ∀ ξ : ℂ, ‖ξ‖ = 1 → 1 / 2 ≤ ξ.im → v ξ = (‖v ξ‖ : ℂ) ∧ 0 ≤ (d ξ).im)
    (hmid : ∀ ξ : ℂ, ‖ξ‖ = 1 → ξ.im ≤ 1 / 2 → (d ξ).im ≤ 1 / 2 ∧
      (1 / 2 ≤ ξ.re → 0 < (d ξ).re) ∧ (ξ.re ≤ -(1 / 2) → (d ξ).re < 0)) :
    ∃ (n : ℤ) (Θ : ℂ → ℝ), ContinuousOn Θ (sphere 0 1) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 → 1 / 2 ≤ ξ.im → Θ ξ = 0) ∧
      ∀ ξ : ℂ, ‖ξ‖ = 1 → twistFactor (-n) (d ξ) * v ξ = (‖v ξ‖ : ℂ) * exp ((Θ ξ : ℝ) * I) := by
  set a : ℝ := 2 * π / 3 with ha
  have haπ : 0 < a ∧ a < π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos : Real.cos a = -(1 / 2) := by
    rw [ha, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : 1 / 2 ≤ Real.sin a := by
    rw [ha, show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    linarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 3 by norm_num)]
  set w : ℝ → ℂ := fun t => -I * exp ((t : ℂ) * I) with hwdef
  have hw : ∀ t, ‖w t‖ = 1 := fun t => by simp [w]
  have hwre : ∀ t, (w t).re = Real.sin t := fun t => by simp [w, exp_ofReal_mul_I_im]
  have hwim : ∀ t, (w t).im = -Real.cos t := fun t => by simp [w, exp_ofReal_mul_I_re]
  have hwc : Continuous w := by fun_prop
  set cl : ℝ → ℝ := fun t => max (-a) (min a t) with hcl
  have hclmem : ∀ t, cl t ∈ Icc (-a) a := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclc : Continuous cl := by fun_prop
  have hclid : ∀ t ∈ Icc (-a) a, cl t = t := fun t ht => by
    simp only [cl, min_eq_right ht.2, max_eq_right ht.1]
  have hmem : ∀ t, w t ∈ sphere (0 : ℂ) 1 := fun t => mem_sphere_zero_iff_norm.2 (hw t)
  have hvc : Continuous fun t => v (w (cl t)) :=
    hv.comp_continuous (hwc.comp hclc) fun t => hmem _
  obtain ⟨L, hL', hexp'⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℝ))
    (g := fun t => v (w (cl t)))
    (haveI := (convex_univ : Convex ℝ (univ : Set ℝ)).contractibleSpace univ_nonempty
     SimplyConnectedSpace.ofContractible _) isOpen_univ hvc.continuousOn
    (by rintro ⟨t, -, h⟩; exact hv0 _ (hw _) h)
  have hexp : ∀ t, exp (L t) = v (w (cl t)) := fun t => hexp' (mem_univ t)
  have hL : Continuous L := continuousOn_univ.1 hL'
  have hpolar : ∀ t, v (w (cl t)) =
      (‖v (w (cl t))‖ : ℂ) * exp (((L t).im : ℂ) * I) := fun t => by
    rw [← hexp, Complex.norm_exp, Complex.ofReal_exp, ← exp_add, re_add_im]
  have hend : ∀ t ∈ ({-a, a} : Set ℝ), exp (((L t).im : ℂ) * I) = 1 := fun t ht => by
    have ht' : cl t = t ∧ 1 / 2 ≤ (w t).im := by
      rcases ht with rfl | rfl
      · exact ⟨hclid _ ⟨le_rfl, by linarith⟩, by rw [hwim, Real.cos_neg, hcos]; norm_num⟩
      · exact ⟨hclid _ ⟨by linarith, le_rfl⟩, by rw [hwim, hcos]; norm_num⟩
    have h := hpolar t
    rw [ht'.1] at h
    nth_rw 1 [(htop _ (hw t) ht'.2).1] at h
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hv0 _ (hw t))))
      (by rw [mul_one]; exact h.symm)
  set Θ₀ : ℝ → ℝ := fun t => (L t).im - (L (-a)).im with hΘ₀
  have hΘexp : ∀ t, exp ((Θ₀ t : ℂ) * I) = exp (((L t).im : ℂ) * I) := fun t => by
    simp only [Θ₀, ofReal_sub, sub_mul, exp_sub]
    rw [hend (-a) (Or.inl rfl), div_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ((hΘexp a).trans (hend a (Or.inr rfl)))
  have hn' : Θ₀ a = n * (2 * π) := by simpa using congrArg Complex.im hn
  set H : ℝ → ℝ := fun t =>
    Θ₀ t - 2 * π * n * Real.smoothTransition ((d (w t)).re + 1 / 2) with hH
  have hHc : Continuous H :=
    ((Complex.continuous_im.comp hL).sub continuous_const).sub (continuous_const.mul
      (Real.smoothTransition.continuous.comp ((Complex.continuous_re.comp
        (hd.comp_continuous hwc hmem)).add continuous_const)))
  have hH0 : ∀ t ∈ ({-a, a} : Set ℝ), H t = 0 := fun t ht => by
    rcases ht with rfl | rfl
    · obtain ⟨him, -, hneg⟩ := hmid _ (hw (-a)) (by rw [hwim, Real.cos_neg, hcos]; norm_num)
      have hpos := (htop _ (hw (-a)) (by rw [hwim, Real.cos_neg, hcos]; norm_num)).2
      have hre := hneg (by rw [hwre, Real.sin_neg]; linarith)
      rcases transition_cases (hd1 _ (hw (-a))) (abs_le.2 ⟨by linarith, him⟩) with h | h
      · simp only [H, Θ₀]; rw [h.2]; ring
      · linarith [h.1]
    · obtain ⟨him, hpo, -⟩ := hmid _ (hw a) (by rw [hwim, hcos]; norm_num)
      have hpos := (htop _ (hw a) (by rw [hwim, hcos]; norm_num)).2
      have hre := hpo (by rw [hwre]; linarith)
      rcases transition_cases (hd1 _ (hw a)) (abs_le.2 ⟨by linarith, him⟩) with h | h
      · linarith [h.1]
      · simp only [H]; rw [h.2, hn']; ring
  set Θ : ℂ → ℝ := fun ξ => H (cl (I * ξ).arg) with hΘ
  have hξ : ∀ ξ : ℂ, ‖ξ‖ = 1 → w (I * ξ).arg = ξ := fun ξ h => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (I * ξ)
    rw [norm_mul, norm_I, one_mul, h, ofReal_one, one_mul] at h1
    simp only [w, h1, ← mul_assoc]
    simp
  have hlow : ∀ ξ : ℂ, ‖ξ‖ = 1 → ξ.im ≤ 1 / 2 → (I * ξ).arg ∈ Icc (-a) a := fun ξ h him => by
    have h1 : -Real.cos |(I * ξ).arg| ≤ 1 / 2 := by
      rw [Real.cos_abs, ← hwim, hξ ξ h]; exact him
    have h2 : |(I * ξ).arg| ≤ a := by
      by_contra hlt
      push Not at hlt
      have := Real.strictAntiOn_cos ⟨haπ.1.le, haπ.2.le⟩
        ⟨abs_nonneg _, abs_le.2 ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩⟩ hlt
      linarith
    exact abs_le.1 h2
  have hhigh : ∀ ξ : ℂ, ‖ξ‖ = 1 → 1 / 2 ≤ ξ.im → Θ ξ = 0 := fun ξ h him => by
    have h1 : 1 / 2 ≤ -Real.cos |(I * ξ).arg| := by
      rw [Real.cos_abs, ← hwim, hξ ξ h]; exact him
    have h2 : a ≤ |(I * ξ).arg| := by
      by_contra hlt
      push Not at hlt
      have := Real.strictAntiOn_cos
        ⟨abs_nonneg _, abs_le.2 ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩⟩ ⟨haπ.1.le, haπ.2.le⟩ hlt
      linarith
    apply hH0
    rcases le_abs.1 h2 with h3 | h3
    · exact Or.inr (show cl (I * ξ).arg = a by simp [cl, min_eq_left h3, haπ.1.le])
    · refine Or.inl (show cl (I * ξ).arg = -a from ?_)
      simp only [cl, min_eq_right (by linarith : (I * ξ).arg ≤ a)]
      exact max_eq_left (by linarith)
  refine ⟨n, Θ, fun ξ hmξ => ?_, hhigh, fun ξ h => ?_⟩
  · by_cases hs : I * ξ ∈ slitPlane
    · exact ((hHc.comp hclc).continuousAt.comp
        ((continuousAt_arg hs).comp (by fun_prop))).continuousWithinAt
    · have h := mem_sphere_zero_iff_norm.1 hmξ
      have him : 1 / 2 < ξ.im := by
        rw [mem_slitPlane_iff] at hs
        push Not at hs
        simp only [mul_re, mul_im, I_re, I_im] at hs
        nlinarith [sq_re_add_sq_im h, hs.1, hs.2]
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (hhigh ξ h him.le)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)] with y hy hy'
      exact hhigh y (mem_sphere_zero_iff_norm.1 hy) (le_of_lt hy')
  · rcases le_total (1 / 2) ξ.im with him | him
    · obtain ⟨hreal, hpos⟩ := htop ξ h him
      rw [twistFactor_eq_one (hd1 ξ h) (by linarith), hhigh ξ h him, one_mul]
      simpa using hreal
    · have hcl' := hclid _ (hlow ξ h him)
      have hp := hpolar (I * ξ).arg
      rw [hcl', hξ ξ h, ← hΘexp] at hp
      have hΘval : Θ ξ = Θ₀ (I * ξ).arg -
          2 * π * n * Real.smoothTransition ((d ξ).re + 1 / 2) := by
        simp only [Θ, H, hcl', hξ ξ h]
      rw [twistFactor_eq (hd1 ξ h) (hmid ξ h him).1, hΘval]
      conv_lhs => rw [hp]
      rw [mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring

private theorem continuous_innerRadius {τ s : ℝ} (hs : 0 < s) : Continuous (innerRadius τ s) := by
  unfold innerRadius
  refine continuous_const.min (continuous_const.div (continuous_const.mul
    (Complex.continuous_im.max continuous_const)) fun z => ?_)
  have : 0 < max z.im (s / 4) := lt_max_of_lt_right (by positivity)
  positivity

private theorem innerRadius_spec {τ s : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hs : 0 < s) (z : ℂ) :
    0 < innerRadius τ s z ∧ innerRadius τ s z < 1 ∧ innerRadius τ s z * z.im < s ∧
      (z.im ≤ 0 → 1 - τ < innerRadius τ s z) := by
  have hm : 0 < max z.im (s / 4) := lt_max_of_lt_right (by positivity)
  have h1 : innerRadius τ s z ≤ 1 - τ / 2 := min_le_left _ _
  have h0 : 0 < innerRadius τ s z := lt_min (by linarith) (by positivity)
  refine ⟨h0, by linarith, ?_, fun him => ?_⟩
  · rcases le_total z.im 0 with him | him
    · nlinarith
    · calc innerRadius τ s z * z.im
          ≤ s / (2 * max z.im (s / 4)) * max z.im (s / 4) :=
            mul_le_mul (min_le_right _ _) (le_max_left _ _) him (by positivity)
        _ = s / 2 := by field_simp
        _ < s := by linarith
  · rw [innerRadius, max_eq_right (by linarith), show s / (2 * (s / 4)) = 2 by field_simp; ring,
      min_eq_left (by linarith)]
    linarith

/-- The points of the domain under the chord and off the circle. -/
private def lowPunctured (τ s : ℝ) : Set E3 :=
  {p | p ∈ chordDomain τ ∧ p 1 < s ∧ tubeVec p ≠ 0}

private theorem tubePoint_planar_mem {τ s r : ℝ} (hτ0 : 0 < τ) (hs : s ≤ 1) {d : ℂ} (hd : ‖d‖ = 1)
    (hr : 0 < r) (hr1 : r < 1) (hrs : r * d.im < s) (h : d.im ≤ 0 → 1 - τ < r) :
    tubePoint d ((1 - r : ℝ) : ℂ) ∈ lowPunctured τ s := by
  have hv : tubeVec (tubePoint d ((1 - r : ℝ) : ℂ)) = ((1 - r : ℝ) : ℂ) :=
    tubeVec_tubePoint hd (by simp; linarith)
  refine ⟨?_, by simpa [tubePoint] using hrs, by
    rw [hv, Ne, ofReal_eq_zero]; linarith⟩
  rcases le_or_gt d.im 0 with him | him
  · refine Or.inl ?_
    show ‖tubeVec _‖ < τ
    rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith [h him]
  · have hre : |d.re| ≤ 1 := hd ▸ Complex.abs_re_le_norm d
    refine Or.inr ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> simp [tubePoint]
    · rw [abs_of_pos hr]
      nlinarith [abs_nonneg d.re]
    · exact mul_pos hr him
    · linarith
    · exact hτ0

/-- The homotopy of the twisted rim to the loop inside the circle and under the chord. -/
private theorem exists_rimHomotopy {τ s σ δ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 8) (hs : 0 < s)
    (hs' : s ≤ 1) (hδ : δ ≤ τ) (hσ : (1 + δ) * σ < s) (hσ0 : 0 ≤ σ) {d v : ℂ → ℂ}
    {Θ : ℂ → ℝ} (hd : ContinuousOn d (sphere 0 1)) (hv : ContinuousOn v (sphere 0 1))
    (hΘ : ContinuousOn Θ (sphere 0 1)) (hd1 : ∀ ξ : ℂ, ‖ξ‖ = 1 → ‖d ξ‖ = 1)
    (hne : ∀ ξ : ℂ, ‖ξ‖ = 1 → d ξ ≠ -ξ) (hv0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → v ξ ≠ 0)
    (hcase : ∀ ξ : ℂ, ‖ξ‖ = 1 → (Θ ξ = 0 ∧ 0 < (d ξ).im ∧ ‖v ξ‖ < 1 ∧
      (1 - ‖v ξ‖) * (d ξ).im < s) ∨ (‖v ξ‖ < δ ∧ (d ξ).im ≤ σ)) :
    ∃ P : ℂ × ℝ → E3, ContinuousOn P (sphere 0 1 ×ˢ Icc 0 3) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ u ∈ Icc (0 : ℝ) 3, P (ξ, u) ∈ lowPunctured τ s) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 →
        P (ξ, 0) = tubePoint (d ξ) ((‖v ξ‖ : ℂ) * exp ((Θ ξ : ℝ) * I)) ∧
          P (ξ, 3) = planePoint (innerRadius τ s ξ • ξ)) := by
  set z : ℂ × ℝ → ℂ := fun q => (1 - clampUnit (q.2 - 2)) • d q.1 + clampUnit (q.2 - 2) • q.1
  set D : ℂ × ℝ → ℂ := fun q => ‖z q‖⁻¹ • z q
  set V : ℂ × ℝ → ℂ := fun q =>
    ((1 - clampUnit (q.2 - 1)) * ‖v q.1‖ : ℝ) *
        exp (((1 - clampUnit q.2) * Θ q.1 : ℝ) * I) +
      ((clampUnit (q.2 - 1) * (1 - innerRadius τ s (D q)) : ℝ) : ℂ)
  have hcu : ∀ x, clampUnit x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcu0 : ∀ x ≤ 0, clampUnit x = 0 := fun x h => by
    rw [clampUnit, min_eq_right (h.trans zero_le_one), max_eq_left h]
  have hcu1 : ∀ x, 1 ≤ x → clampUnit x = 1 := fun x h => by
    rw [clampUnit, min_eq_left h, max_eq_right zero_le_one]
  have hz0 : ∀ q : ℂ × ℝ, ‖q.1‖ = 1 → z q ≠ 0 := by
    rintro ⟨ξ, u⟩ hξ h0
    set c := clampUnit (u - 2)
    obtain ⟨hc0, hc1⟩ := hcu (u - 2)
    have h1 : (1 - c) • d ξ = -(c • ξ) := eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg norm h1
    rw [norm_neg, norm_smul, norm_smul, hd1 ξ hξ, hξ, Real.norm_of_nonneg (sub_nonneg.2 hc1),
      Real.norm_of_nonneg hc0, mul_one, mul_one] at h2
    have hc : c = 1 / 2 := by linarith
    rw [hc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_neg] at h1
    exact hne ξ hξ (smul_right_injective ℂ (show (1 / 2 : ℝ) ≠ 0 by norm_num) h1)
  have hD1 : ∀ q : ℂ × ℝ, ‖q.1‖ = 1 → ‖D q‖ = 1 := fun q hq => by
    simp only [D]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz0 q hq))]
  have hDd : ∀ q : ℂ × ℝ, ‖q.1‖ = 1 → q.2 ≤ 2 → D q = d q.1 := fun q hq h => by
    simp [D, z, hcu0 (q.2 - 2) (by linarith), hd1 _ hq]
  have hfst : MapsTo Prod.fst (sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 3) (sphere 0 1) := fun q hq => hq.1
  have hc : ∀ k : ℝ, ContinuousOn (fun q : ℂ × ℝ => clampUnit (q.2 - k))
      (sphere 0 1 ×ˢ Icc 0 3) := fun k => by
    unfold clampUnit
    fun_prop
  have hdc := hd.comp continuousOn_fst hfst
  have hzc : ContinuousOn z (sphere 0 1 ×ˢ Icc 0 3) :=
    ((continuousOn_const.sub (hc 2)).smul hdc).add ((hc 2).smul continuousOn_fst)
  have hDc : ContinuousOn D (sphere 0 1 ×ˢ Icc 0 3) :=
    (hzc.norm.inv₀ fun q hq => norm_ne_zero_iff.2 (hz0 q (mem_sphere_zero_iff_norm.1 hq.1))).smul
      hzc
  have hc' : ContinuousOn (fun q : ℂ × ℝ => clampUnit q.2) (sphere 0 1 ×ˢ Icc 0 3) := by
    simpa using hc 0
  have hVc : ContinuousOn V (sphere 0 1 ×ˢ Icc 0 3) :=
    ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub (hc 1)).mul
      (hv.comp continuousOn_fst hfst).norm)).mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub hc').mul
          (hΘ.comp continuousOn_fst hfst))).mul continuousOn_const))).add
      (Complex.continuous_ofReal.comp_continuousOn ((hc 1).mul
        (continuousOn_const.sub ((continuous_innerRadius hs).comp_continuousOn hDc))))
  refine ⟨fun q => tubePoint (D q) (V q),
    contDiff_tubePoint.continuous.comp_continuousOn (hDc.prodMk hVc), fun ξ hξ u hu => ?_,
    fun ξ hξ => ⟨?_, ?_⟩⟩
  · obtain ⟨hc0, hc1⟩ := hcu (u - 1)
    rcases le_or_gt u 1 with hu1 | hu1
    · have hVeq : V (ξ, u) = (‖v ξ‖ : ℂ) * exp (((1 - clampUnit u) * Θ ξ : ℝ) * I) := by
        simp [V, hcu0 (u - 1) (by linarith)]
      have hDeq : D (ξ, u) = d ξ := hDd (ξ, u) hξ (show u ≤ 2 by linarith)
      show tubePoint (D (ξ, u)) (V (ξ, u)) ∈ _
      rw [hDeq, hVeq]
      rcases hcase ξ hξ with ⟨h0, him, hn, hp⟩ | ⟨hn, him⟩
      · rw [h0, mul_zero, ofReal_zero, zero_mul, exp_zero, mul_one,
          show (‖v ξ‖ : ℝ) = 1 - (1 - ‖v ξ‖) by ring]
        exact tubePoint_planar_mem hτ hs' (hd1 ξ hξ) (by linarith)
          (by linarith [norm_pos_iff.2 (hv0 ξ hξ)]) hp fun h => by linarith
      · set W := (‖v ξ‖ : ℂ) * exp (((1 - clampUnit u) * Θ ξ : ℝ) * I)
        have hW : ‖W‖ = ‖v ξ‖ := by
          simp only [W]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
        have hre := abs_le.1 ((Complex.abs_re_le_norm W).trans_eq hW)
        have hWv := tubeVec_tubePoint (hd1 ξ hξ) (v := W) (by linarith)
        refine ⟨Or.inl ?_, ?_, ?_⟩
        · show ‖tubeVec _‖ < τ
          rw [hWv, hW]
          linarith
        · show (1 - W.re) * (d ξ).im < s
          rcases le_total (d ξ).im 0 with h | h
          · have : (1 - W.re) * (d ξ).im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
            linarith
          · calc (1 - W.re) * (d ξ).im ≤ (1 + δ) * σ :=
                mul_le_mul (by linarith) him h (by linarith [norm_nonneg (v ξ)])
              _ < s := hσ
        · rw [hWv, ← norm_ne_zero_iff, hW]
          exact norm_ne_zero_iff.2 (hv0 ξ hξ)
    · set ρ := innerRadius τ s (D (ξ, u))
      obtain ⟨hρ0, hρ1, hρs, hρτ⟩ := innerRadius_spec hτ (by linarith) hs (D (ξ, u))
      set r := (1 - clampUnit (u - 1)) * (1 - ‖v ξ‖) + clampUnit (u - 1) * ρ
      have hVeq : V (ξ, u) = ((1 - r : ℝ) : ℂ) := by
        simp only [V, hcu1 u hu1.le, sub_self, zero_mul, ofReal_zero, exp_zero, mul_one,
          ← ofReal_add]
        congr 1
        simp only [r, ρ]
        ring
      show tubePoint (D (ξ, u)) (V (ξ, u)) ∈ _
      rw [hVeq]
      rcases le_or_gt 2 u with hu2 | hu2
      · have hr : r = ρ := by simp [r, hcu1 (u - 1) (by linarith)]
        rw [hr]
        exact tubePoint_planar_mem hτ hs' (hD1 _ hξ) hρ0 hρ1 hρs hρτ
      · have hDeq : D (ξ, u) = d ξ := hDd (ξ, u) hξ (show u ≤ 2 from hu2.le)
        rw [hDeq]
        have hρd : ρ = innerRadius τ s (d ξ) := by simp only [ρ, hDeq]
        rw [hDeq, ← hρd] at hρs hρτ
        have hn : ‖v ξ‖ < 1 ∧ (1 - ‖v ξ‖) * (d ξ).im < s ∧
            ((d ξ).im ≤ 0 → 1 - τ < 1 - ‖v ξ‖) := by
          rcases hcase ξ hξ with ⟨-, him, hn, hp⟩ | ⟨hn, him⟩
          · exact ⟨hn, hp, fun h => by linarith⟩
          · refine ⟨by linarith, ?_, fun _ => by linarith⟩
            nlinarith [norm_nonneg (v ξ)]
        have hvp := norm_pos_iff.2 (hv0 ξ hξ)
        have hconv : ∀ a b c : ℝ, a < c → b < c →
            (1 - clampUnit (u - 1)) * a + clampUnit (u - 1) * b < c := fun a b c ha hb => by
          rcases hc0.eq_or_lt with h0 | h0
          · rw [← h0]; linarith
          · nlinarith [mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 hc1),
              mul_lt_mul_of_pos_left hb h0]
        refine tubePoint_planar_mem hτ hs' (hd1 ξ hξ) ?_ (hconv _ _ _ (by linarith) hρ1) ?_
          fun h => ?_
        · have := hconv (-(1 - ‖v ξ‖)) (-ρ) 0 (by linarith [hn.1]) (by linarith)
          simp only [r]
          linarith
        · rw [show r * (d ξ).im = (1 - clampUnit (u - 1)) * ((1 - ‖v ξ‖) * (d ξ).im) +
            clampUnit (u - 1) * (ρ * (d ξ).im) by simp only [r]; ring]
          exact hconv _ _ _ hn.2.1 hρs
        · have := hconv (-(1 - ‖v ξ‖)) (-ρ) (-(1 - τ)) (by linarith [hn.2.2 h])
            (by linarith [hρτ h])
          simp only [r]
          linarith
  · show tubePoint (D (ξ, 0)) (V (ξ, 0)) = _
    rw [hDd (ξ, 0) hξ (by norm_num)]
    simp [V, hcu0]
  · show tubePoint (D (ξ, 3)) (V (ξ, 3)) = _
    have h3 : D (ξ, 3) = ξ := by
      simp [D, z, hcu1 ((3 : ℝ) - 2) (by norm_num), hξ]
    have hV3 : V (ξ, 3) = ((1 - innerRadius τ s ξ : ℝ) : ℂ) := by
      simp only [V, h3, hcu1 ((3 : ℝ) - 1) (by norm_num), sub_self, zero_mul, one_mul, ofReal_zero,
        zero_add]
    rw [h3, hV3]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [tubePoint, planePoint]

/-- The trimmed rim in the coordinates of the tube. -/
private theorem exists_rim {M : Type*} [TopologicalSpace M] {g : OpenPartialHomeomorph E3 M}
    {τ s s' δ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 8) (hs : 0 < s) (hs4 : s ≤ 1 / 4)
    (hsub : chordDomain τ ⊆ g.source) (hs'0 : 0 < s') (hs' : s' < s) (hδ : 0 < δ)
    (hδτ : δ ≤ τ / 2) (hδs : δ ≤ (s - s') / 4)
    {G : ℝ × ℝ → M} (hG : ContinuousOn G (Icc (-1) 1 ×ˢ Icc 0 1))
    (hbot : ∀ x ∈ Icc (-1 : ℝ) 1, G (x, 0) = g (planePoint (exp (((1 - x) / 2 *
      (π - Real.arcsin s') + (1 + x) / 2 * (2 * π + Real.arcsin s') : ℝ) * I))))
    (htop : ∀ x ∈ Icc (-1 : ℝ) 1, G (x, 1) = g (planePoint (x * √(1 - s' ^ 2) + s' * I)))
    (hleft : ∀ t ∈ Icc (0 : ℝ) 1, G (-1, t) = G (-1, 0))
    (hright : ∀ t ∈ Icc (0 : ℝ) 1, G (1, t) = G (1, 0))
    (hoff : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      G (x, t) ≠ g (planePoint z)) :
    ∃ (κ : ℝ) (P : ℂ → E3), 0 < κ ∧ κ < 1 ∧ ContinuousOn P (sphere 0 1) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 → P ξ ∈ chordDomain τ ∧ g (P ξ) = G (rimParam κ ξ) ∧
        tubeVec (P ξ) ≠ 0 ∧ tubeDir (P ξ) ≠ -ξ) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 → 1 / 2 ≤ ξ.im → tubeVec (P ξ) = (‖tubeVec (P ξ)‖ : ℂ) ∧
        0 < (tubeDir (P ξ)).im ∧ ‖tubeVec (P ξ)‖ < 1 ∧
        (1 - ‖tubeVec (P ξ)‖) * (tubeDir (P ξ)).im = s') ∧
      ∀ ξ : ℂ, ‖ξ‖ = 1 → ξ.im ≤ 1 / 2 → ‖tubeVec (P ξ)‖ < δ ∧
        (tubeDir (P ξ)).im ≤ s' + δ ∧ (1 / 2 ≤ ξ.re → 0 < (tubeDir (P ξ)).re) ∧
        (ξ.re ≤ -(1 / 2) → (tubeDir (P ξ)).re < 0) := by
  have hτ1 : τ ≤ 1 := by linarith
  set α := Real.arcsin s' with hα
  have hsinα : Real.sin α = s' := Real.sin_arcsin (by linarith) (by linarith)
  have hcosα : Real.cos α = √(1 - s' ^ 2) := Real.cos_arcsin s'
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.2 hs'0.le
  have hα2 : α ≤ π / 2 := Real.arcsin_le_pi_div_two s'
  have hcpos : 0 < √(1 - s' ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hi : ∀ i, Continuous fun p : E3 => p i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous
  have hax : Continuous fun p : E3 => √(p 0 ^ 2 + p 1 ^ 2) :=
    (((hi 0).pow 2).add ((hi 1).pow 2)).sqrt
  -- the neighbourhoods of the bottom and of the two sides
  set A : Set E3 := {p | ‖tubeVec p‖ < δ ∧ p 1 < (s' + δ) * √(p 0 ^ 2 + p 1 ^ 2)} with hA
  have hAo : IsOpen A := (isOpen_lt continuous_tubeVec.norm continuous_const).inter
    (isOpen_lt (hi 1) (continuous_const.mul hax))
  have hAτ : A ⊆ chordDomain τ := fun p hp => Or.inl (show ‖tubeVec p‖ < τ by linarith [hp.1])
  have hAsrc : A ⊆ g.source := hAτ.trans hsub
  have himg : ∀ B : Set E3, IsOpen B → IsOpen (g '' (A ∩ B)) := fun B hB =>
    g.isOpen_image_of_subset_source (hAo.inter hB) (inter_subset_left.trans hAsrc)
  have hlow : ∀ θ : ℝ, Real.sin θ ≤ s' → planePoint (exp ((θ : ℂ) * I)) ∈ A := fun θ hθ => by
    have hn : ‖exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    refine ⟨by rw [norm_tubeVec_planePoint, hn]; simpa using hδ, ?_⟩
    simp [planePoint, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re]
    linarith
  have hsinθ : ∀ x ∈ Icc (-1 : ℝ) 1, Real.sin ((1 - x) / 2 * (π - α) +
      (1 + x) / 2 * (2 * π + α)) ≤ s' := fun x hx => by
    rw [show (1 - x) / 2 * (π - α) + (1 + x) / 2 * (2 * π + α) =
      x * (π / 2 + α) + π / 2 + π by ring, Real.sin_add_pi, Real.sin_add_pi_div_two,
      ← Real.cos_abs]
    have hb : |x * (π / 2 + α)| ≤ π / 2 + α := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < π / 2 + α by linarith [Real.pi_pos])]
      exact mul_le_of_le_one_left (by linarith [Real.pi_pos]) (abs_le.2 hx)
    have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hb
    have hc : Real.cos (π / 2 + α) = -s' := by rw [add_comm, Real.cos_add_pi_div_two, hsinα]
    linarith
  have hQ : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨κ₀, hκ₀, hnb⟩ := exists_margin hQ hG (himg univ isOpen_univ) continuous_snd
    fun q hq h => by
      obtain ⟨x, t⟩ := q
      obtain rfl : t = 0 := le_antisymm h hq.2.1
      rw [hbot x hq.1]
      exact mem_image_of_mem g ⟨hlow _ (hsinθ x hq.1), mem_univ _⟩
  obtain ⟨κ₁, hκ₁, hnr⟩ := exists_margin hQ hG (himg {p | 0 < p 0}
    (isOpen_lt continuous_const (hi 0))) (f := fun q => 1 - q.1)
    (continuous_const.sub continuous_fst) fun q hq h => by
      obtain ⟨x, t⟩ := q
      obtain rfl : x = 1 := le_antisymm hq.1.2 (by linarith [h])
      rw [hright t hq.2, hbot 1 (by simp)]
      refine mem_image_of_mem g ⟨hlow _ (hsinθ 1 (by simp)), ?_⟩
      have e : (1 - 1) / 2 * (π - α) + (1 + 1) / 2 * (2 * π + α) = α + 2 * π := by ring
      show 0 < planePoint _ 0
      simp only [planePoint, Matrix.cons_val_zero, exp_ofReal_mul_I_re, e, Real.cos_add_two_pi]
      rw [hcosα]
      exact hcpos
  obtain ⟨κ₂, hκ₂, hnl⟩ := exists_margin hQ hG (himg {p | p 0 < 0}
    (isOpen_lt (hi 0) continuous_const)) (f := fun q => 1 + q.1)
    (continuous_const.add continuous_fst) fun q hq h => by
      obtain ⟨x, t⟩ := q
      obtain rfl : x = -1 := le_antisymm (by linarith [h]) hq.1.1
      rw [hleft t hq.2, hbot (-1) (by simp)]
      refine mem_image_of_mem g ⟨hlow _ (hsinθ (-1) (by simp)), ?_⟩
      have e : (1 - -1) / 2 * (π - α) + (1 + -1) / 2 * (2 * π + α) = π - α := by ring
      show planePoint _ 0 < 0
      simp only [planePoint, Matrix.cons_val_zero, exp_ofReal_mul_I_re, e, Real.cos_pi_sub]
      rw [hcosα]
      linarith
  set κ := min (min κ₀ (1 / 2)) (min κ₁ κ₂) with hκdef
  have hκ : 0 < κ := lt_min (lt_min hκ₀ (by norm_num)) (lt_min hκ₁ hκ₂)
  have hκ1 : κ < 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hk₀ : κ ≤ κ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hk₁ : κ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hk₂ : κ ≤ κ₂ := (min_le_right _ _).trans (min_le_right _ _)
  -- the rim
  set P : ℂ → E3 := fun ξ => g.symm (G (rimParam κ ξ)) with hP
  have hrim : ∀ ξ : ℂ, ‖ξ‖ = 1 → P ξ ∈ chordDomain τ ∧ g (P ξ) = G (rimParam κ ξ) ∧
      tubeVec (P ξ) ≠ 0 ∧
      (1 / 2 ≤ ξ.im → ∃ x : ℝ, |x| < 1 ∧ P ξ = planePoint (x * √(1 - s' ^ 2) + s' * I)) ∧
      (ξ.im ≤ 1 / 2 → P ξ ∈ A ∧ (1 / 2 ≤ ξ.re → 0 < P ξ 0) ∧
        (ξ.re ≤ -(1 / 2) → P ξ 0 < 0)) := by
    intro ξ hξ
    obtain ⟨hq, hx, ht⟩ := rimParam_mem hκ hκ1 ξ
    have hgrab : ∀ B : Set E3, B ⊆ g.source → G (rimParam κ ξ) ∈ g '' B →
        P ξ ∈ B ∧ g (P ξ) = G (rimParam κ ξ) := fun B hB ⟨p, hp, hpe⟩ => by
      have : P ξ = p := by simp only [P]; rw [← hpe, g.left_inv (hB hp)]
      exact ⟨this ▸ hp, this ▸ hpe⟩
    have htopc : 1 / 2 ≤ ξ.im → ∃ x : ℝ, |x| < 1 ∧
        P ξ = planePoint (x * √(1 - s' ^ 2) + s' * I) ∧ P ξ ∈ chordDomain τ ∧
        g (P ξ) = G (rimParam κ ξ) := fun him => by
      have h1 : (rimParam κ ξ).2 = 1 := by
        simp only [rimParam, clampOne_of_ge (show 1 ≤ 2 * ξ.im by linarith)]
        ring
      set x := (rimParam κ ξ).1
      have hGeq : G (rimParam κ ξ) = g (planePoint (x * √(1 - s' ^ 2) + s' * I)) := by
        rw [← htop x (Ioo_subset_Icc_self hx), ← h1]
      have hmem : planePoint (x * √(1 - s' ^ 2) + s' * I) ∈ chordDomain τ := by
        refine Or.inr ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> simp [planePoint]
        · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          nlinarith [abs_lt.2 ⟨hx.1, hx.2⟩, abs_nonneg x, Real.sqrt_le_one.2
            (show 1 - s' ^ 2 ≤ 1 by nlinarith), Real.sqrt_nonneg (1 - s' ^ 2)]
        · exact hs'0
        · linarith
        · exact hτ
      obtain ⟨h2, h3⟩ := hgrab _ (singleton_subset_iff.2 (hsub hmem))
        ⟨_, rfl, hGeq.symm⟩
      exact ⟨x, abs_lt.2 ⟨hx.1, hx.2⟩, h2, (mem_singleton_iff.1 h2).symm ▸ hmem, h3⟩
    have hmid : ξ.im ≤ 1 / 2 → P ξ ∈ A ∧ g (P ξ) = G (rimParam κ ξ) ∧
        (1 / 2 ≤ ξ.re → 0 < P ξ 0) ∧ (ξ.re ≤ -(1 / 2) → P ξ 0 < 0) := fun him => by
      have hR : 1 / 2 ≤ ξ.re → P ξ ∈ A ∩ {p | 0 < p 0} ∧ g (P ξ) = G (rimParam κ ξ) :=
        fun h => hgrab _ (inter_subset_left.trans hAsrc) (hnr _ hq (by
          simp only [rimParam, clampOne_of_ge (show 1 ≤ 2 * ξ.re by linarith)]
          linarith))
      have hL : ξ.re ≤ -(1 / 2) → P ξ ∈ A ∩ {p | p 0 < 0} ∧ g (P ξ) = G (rimParam κ ξ) :=
        fun h => hgrab _ (inter_subset_left.trans hAsrc) (hnl _ hq (by
          simp only [rimParam, clampOne_of_le (show 2 * ξ.re ≤ -1 by linarith)]
          linarith))
      have hall : P ξ ∈ A ∧ g (P ξ) = G (rimParam κ ξ) := by
        rcases le_or_gt (1 / 2) ξ.re with h | h
        · exact ⟨(hR h).1.1, (hR h).2⟩
        rcases le_or_gt ξ.re (-(1 / 2)) with h' | h'
        · exact ⟨(hL h').1.1, (hL h').2⟩
        have him' : ξ.im ≤ -(1 / 2) := by nlinarith [sq_re_add_sq_im hξ]
        obtain ⟨h1, h2⟩ := hgrab _ (inter_subset_left.trans hAsrc) (hnb _ hq (by
          simp only [rimParam, clampOne_of_le (show 2 * ξ.im ≤ -1 by linarith)]
          linarith))
        exact ⟨h1.1, h2⟩
      exact ⟨hall.1, hall.2, fun h => (hR h).1.2, fun h => (hL h).1.2⟩
    have hboth : P ξ ∈ chordDomain τ ∧ g (P ξ) = G (rimParam κ ξ) := by
      rcases le_total (1 / 2) ξ.im with h | h
      · obtain ⟨x, -, -, h2, h3⟩ := htopc h
        exact ⟨h2, h3⟩
      · exact ⟨hAτ (hmid h).1, (hmid h).2.1⟩
    refine ⟨hboth.1, hboth.2, fun h0 => ?_, fun h => ?_,
      fun h => ⟨(hmid h).1, (hmid h).2.2.1, (hmid h).2.2.2⟩⟩
    · have ha := axis_pos_of_mem hτ1 hboth.1
      refine hoff _ hx _ ht (tubeDir (P ξ)) (norm_tubeDir ha) ?_
      rw [← hboth.2]
      congr 1
      nth_rw 1 [← tubePoint_tubeDir ha]
      rw [h0]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [tubePoint, planePoint]
    · obtain ⟨x, hx1, hx2, -⟩ := htopc h
      exact ⟨x, hx1, hx2⟩
  have hPc : ContinuousOn P (sphere 0 1) := fun ξ hξ => by
    obtain ⟨h1, h2, -⟩ := hrim ξ (mem_sphere_zero_iff_norm.1 hξ)
    exact (g.continuousAt_symm (h2 ▸ g.map_source (hsub h1))).comp_continuousWithinAt
      ((hG.comp (continuous_rimParam κ).continuousOn fun ξ _ => (rimParam_mem hκ hκ1 ξ).1) ξ hξ)
  set d : ℂ → ℂ := fun ξ => tubeDir (P ξ) with hd
  set v : ℂ → ℂ := fun ξ => tubeVec (P ξ) with hv
  have haxis : ∀ ξ : ℂ, ‖ξ‖ = 1 → 0 < √(P ξ 0 ^ 2 + P ξ 1 ^ 2) := fun ξ h =>
    axis_pos_of_mem hτ1 (hrim ξ h).1
  have hdc : ContinuousOn d (sphere 0 1) := fun ξ hξ =>
    (contDiffAt_tubeDir (haxis ξ (mem_sphere_zero_iff_norm.1 hξ))).continuousAt
      |>.comp_continuousWithinAt (hPc ξ hξ)
  have hvc : ContinuousOn v (sphere 0 1) := continuous_tubeVec.comp_continuousOn hPc
  have hd1 : ∀ ξ : ℂ, ‖ξ‖ = 1 → ‖d ξ‖ = 1 := fun ξ h => norm_tubeDir (haxis ξ h)
  have hv0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → v ξ ≠ 0 := fun ξ h => (hrim ξ h).2.2.1
  have hT : ∀ ξ : ℂ, ‖ξ‖ = 1 → 1 / 2 ≤ ξ.im → v ξ = (‖v ξ‖ : ℂ) ∧ 0 < (d ξ).im ∧
      ‖v ξ‖ < 1 ∧ (1 - ‖v ξ‖) * (d ξ).im = s' := fun ξ h him => by
    obtain ⟨x, hx, hPx⟩ := (hrim ξ h).2.2.2.1 him
    set w : ℂ := x * √(1 - s' ^ 2) + s' * I
    have hwim : w.im = s' := by simp [w]
    have hw1 : ‖w‖ < 1 := by
      rw [← abs_norm, ← sq_lt_one_iff_abs_lt_one, Complex.sq_norm, Complex.normSq_apply]
      simp [w]
      have := Real.sq_sqrt (show 0 ≤ 1 - s' ^ 2 by nlinarith)
      have hx2 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 hx
      nlinarith [mul_pos (sub_pos.2 hx2) (pow_pos hcpos 2)]
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => by rw [h0] at hwim; simp at hwim; linarith
    have hveq : v ξ = ((1 - ‖w‖ : ℝ) : ℂ) := by simp only [v, hPx, tubeVec_planePoint]
    have hn : ‖v ξ‖ = 1 - ‖w‖ := by
      rw [hveq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hdim : (d ξ).im = s' / ‖w‖ := by
      simp only [d, tubeDir, hPx]
      rw [Complex.norm_def, Complex.normSq_apply, ← hwim]
      simp [planePoint, sq]
    refine ⟨by rw [hn, hveq], by rw [hdim]; positivity, by linarith, ?_⟩
    rw [hn, hdim]
    field_simp
    ring
  have hM : ∀ ξ : ℂ, ‖ξ‖ = 1 → ξ.im ≤ 1 / 2 → ‖v ξ‖ < δ ∧ (d ξ).im ≤ s' + δ ∧
      (1 / 2 ≤ ξ.re → 0 < (d ξ).re) ∧ (ξ.re ≤ -(1 / 2) → (d ξ).re < 0) := fun ξ h him => by
    obtain ⟨hA', hp, hn⟩ := (hrim ξ h).2.2.2.2 him
    exact ⟨hA'.1, ((div_le_iff₀ (haxis ξ h)).2 hA'.2.le),
      fun hre => div_pos (hp hre) (haxis ξ h),
      fun hre => div_neg_of_neg_of_pos (hn hre) (haxis ξ h)⟩
  have hne : ∀ ξ : ℂ, ‖ξ‖ = 1 → d ξ ≠ -ξ := fun ξ h he => by
    rcases le_total (1 / 2) ξ.im with him | him
    · have := (hT ξ h him).2.1
      rw [he, neg_im] at this
      linarith
    · obtain ⟨-, hσ, hp, hn⟩ := hM ξ h him
      rw [he, neg_im] at hσ
      rw [he, neg_re] at hp hn
      rcases le_or_gt (1 / 2) ξ.re with h1 | h1
      · linarith [hp h1]
      rcases le_or_gt ξ.re (-(1 / 2)) with h2 | h2
      · linarith [hn h2]
      nlinarith [sq_re_add_sq_im h]
  exact ⟨κ, P, hκ, hκ1, hPc, fun ξ h => ⟨(hrim ξ h).1, (hrim ξ h).2.1, (hrim ξ h).2.2.1,
    hne ξ h⟩, hT, hM⟩

/-- A disc glued from a disc and a homotopy of its rim. -/
private theorem continuousOn_glue {M : Type*} [TopologicalSpace M] {A : ℂ → M} {B : ℂ × ℝ → M}
    (hA : Continuous A) (hB : ContinuousOn B (sphere 0 1 ×ˢ Icc 0 3))
    (h : ∀ ξ : ℂ, ‖ξ‖ = 1 → B (ξ, 0) = A ξ) :
    ContinuousOn (fun w => if ‖w‖ ≤ 1 / 2 then A ((2 : ℝ) • w)
      else B (‖w‖⁻¹ • w, 6 * ‖w‖ - 3)) (closedBall 0 1) := by
  refine ContinuousOn.if ?_ (hA.comp (continuous_const_smul _)).continuousOn ?_
  · rintro w ⟨-, hw⟩
    have hn : ‖w‖ = 1 / 2 := frontier_le_subset_eq continuous_norm continuous_const hw
    rw [show ‖w‖⁻¹ • w = (2 : ℝ) • w by rw [hn]; norm_num, hn,
      show 6 * (1 / 2 : ℝ) - 3 = 0 by norm_num, h _ (by simp [hn])]
  · have hm : ∀ w ∈ closedBall (0 : ℂ) 1 ∩ closure {a | ¬‖a‖ ≤ 1 / 2},
        1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1 := fun w hw =>
      ⟨closure_minimal (t := {a : ℂ | 1 / 2 ≤ ‖a‖}) (fun a ha => (not_le.1 ha).le)
        (isClosed_le continuous_const continuous_norm) hw.2, mem_closedBall_zero_iff.1 hw.1⟩
    refine hB.comp (ContinuousOn.prodMk
      ((continuous_norm.continuousOn.inv₀ fun w hw => ?_).smul continuousOn_id)
      (by fun_prop)) fun w hw => ⟨mem_sphere_zero_iff_norm.2 ?_, ?_, ?_⟩
    · linarith [(hm w hw).1]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [(hm w hw).1])]
    · linarith [(hm w hw).1]
    · linarith [(hm w hw).2]

/-- **A twist and a disc off the circle.** If the part of the circle below a lower chord and that
chord bound a singular disc under the chord which is otherwise off the circle, then after a twist
about the bottom of the circle the loop inside the circle and under the chord bounds a disc off
the circle. -/
theorem exists_twist_nullDisc {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {g : OpenPartialHomeomorph E3 M} {τ s : ℝ} (hτ : 0 < τ)
    (hτ' : τ < 1 / 8) (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hsub : chordDomain τ ⊆ g.source)
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source)
    (hg' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target) {D : M → ℝ}
    (hDg : ∀ p ∈ chordDomain τ, 0 < D (g p) ↔ p 1 < s) {s' : ℝ} (hs'0 : 0 < s') (hs' : s' < s)
    {G : ℝ × ℝ → M} (hG : ContinuousOn G (Icc (-1) 1 ×ˢ Icc 0 1))
    (hGD : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < D (G q))
    (hbot : ∀ x ∈ Icc (-1 : ℝ) 1, G (x, 0) = g (planePoint (exp (((1 - x) / 2 *
      (π - Real.arcsin s') + (1 + x) / 2 * (2 * π + Real.arcsin s') : ℝ) * I))))
    (htop : ∀ x ∈ Icc (-1 : ℝ) 1, G (x, 1) = g (planePoint (x * √(1 - s' ^ 2) + s' * I)))
    (hleft : ∀ t ∈ Icc (0 : ℝ) 1, G (-1, t) = G (-1, 0))
    (hright : ∀ t ∈ Icc (0 : ℝ) 1, G (1, t) = G (1, 0))
    (hoff : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      G (x, t) ≠ g (planePoint z)) :
    ∃ (g' : OpenPartialHomeomorph E3 M) (τ' : ℝ) (F : ℂ → M), 0 < τ' ∧ τ' ≤ τ ∧
      chordDomain τ' ⊆ g'.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ g' g'.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ g'.symm g'.target ∧
      (∀ p ∈ chordDomain τ', -(1 / 4) ≤ p 1 → g' p = g p) ∧
      (∀ z : ℂ, ‖z‖ = 1 → g' (planePoint z) = g (planePoint z)) ∧
      (∀ p ∈ chordDomain τ', 0 < D (g' p) ↔ p 1 < s) ∧
      (∀ p ∈ chordDomain τ', ∃ q ∈ chordDomain τ, g' p = g q ∧ (q = p ∨ q 1 < 0)) ∧
      ContinuousOn F (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, 0 < D (F w) ∧
        ∀ z : ℂ, ‖z‖ = 1 → F w ≠ g (planePoint z)) ∧
      ∀ w : ℂ, ‖w‖ = 1 → F w = g' (planePoint (innerRadius τ' s w • w)) := by
  have hτ1 : τ ≤ 1 := by linarith
  set δ := min (τ / 2) ((s - s') / 4) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδτ : δ ≤ τ / 2 := min_le_left _ _
  have hδs : δ ≤ (s - s') / 4 := min_le_right _ _
  obtain ⟨κ, P, hκ, hκ1, hPc, hrim, hT, hM⟩ :=
    exists_rim hτ hτ' hs hs4 hsub hs'0 hs' hδ hδτ hδs hG hbot htop hleft hright hoff
  have haxis : ∀ ξ : ℂ, ‖ξ‖ = 1 → 0 < √(P ξ 0 ^ 2 + P ξ 1 ^ 2) := fun ξ h =>
    axis_pos_of_mem hτ1 (hrim ξ h).1
  set d : ℂ → ℂ := fun ξ => tubeDir (P ξ) with hd
  set v : ℂ → ℂ := fun ξ => tubeVec (P ξ) with hv
  have hdc : ContinuousOn d (sphere 0 1) := fun ξ hξ =>
    (contDiffAt_tubeDir (haxis ξ (mem_sphere_zero_iff_norm.1 hξ))).continuousAt
      |>.comp_continuousWithinAt (hPc ξ hξ)
  have hvc : ContinuousOn v (sphere 0 1) := continuous_tubeVec.comp_continuousOn hPc
  have hd1 : ∀ ξ : ℂ, ‖ξ‖ = 1 → ‖d ξ‖ = 1 := fun ξ h => norm_tubeDir (haxis ξ h)
  have hv0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → v ξ ≠ 0 := fun ξ h => (hrim ξ h).2.2.1
  have hne : ∀ ξ : ℂ, ‖ξ‖ = 1 → d ξ ≠ -ξ := fun ξ h => (hrim ξ h).2.2.2
  obtain ⟨n, Θ, hΘc, hΘ0, hΘeq⟩ := exists_angle hdc hvc hd1 hv0
    (fun ξ h him => ⟨(hT ξ h him).1, (hT ξ h him).2.1.le⟩)
    (fun ξ h him => ⟨by linarith [(hM ξ h him).2.1], (hM ξ h him).2.2⟩)
  obtain ⟨H, hHc, hHmem, hHend⟩ := exists_rimHomotopy (σ := s' + δ) hτ hτ'.le hs (by linarith)
    (by linarith : δ ≤ τ) (by nlinarith) (by linarith) hdc hvc hΘc hd1 hne hv0 fun ξ h => by
      rcases le_total (1 / 2) ξ.im with him | him
      · obtain ⟨-, h1, h2, h3⟩ := hT ξ h him
        exact Or.inl ⟨hΘ0 ξ h him, h1, h2, h3 ▸ hs'⟩
      · exact Or.inr ⟨(hM ξ h him).1, (hM ξ h him).2.1⟩
  obtain ⟨R, hRsrc, hRtgt, hRval, hRs, hRs'⟩ := exists_twist hτ'.le n
  set g' := R.trans g with hg'def
  have hval : ∀ p, g' p = g (twistMap n p) := fun p => by
    simp [g', hRval]
  have hsrc : chordDomain τ ⊆ g'.source := fun p hp => by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hRsrc ▸ hp, hsub (hRval p ▸ (twistMap_spec hτ'.le n hp).1)⟩
  have hkeep : ∀ p ∈ chordDomain τ, -(1 / 4) ≤ p 1 → g' p = g p := fun p hp h => by
    rw [hval, twistMap_eq_self (axis_pos_of_mem hτ1 hp) (twistFactor_tubeDir_eq_one hτ'.le hp h)]
  have hmove : ∀ p ∈ chordDomain τ,
      ∃ q ∈ chordDomain τ, g' p = g q ∧ (q = p ∨ q 1 < 0 ∧ p 1 < 0) := fun p hp => by
    by_cases h : -(1 / 4) ≤ p 1
    · exact ⟨p, hp, hkeep p hp h, Or.inl rfl⟩
    · obtain ⟨h1, h2, -⟩ := twistMap_spec hτ'.le n hp
      have h3 : (tubeDir (twistMap n p)).im < 0 := by
        rw [h2]
        exact div_neg_of_neg_of_pos (by linarith) (axis_pos_of_mem hτ1 hp)
      exact ⟨_, h1, hval p, Or.inr ⟨((div_neg_iff.1 h3).resolve_left fun hh =>
        absurd hh.2 (not_lt.2 (Real.sqrt_nonneg _))).1, by linarith⟩⟩
  have hDg' : ∀ p ∈ chordDomain τ, 0 < D (g' p) ↔ p 1 < s := fun p hp => by
    obtain ⟨q, hq, hval', rfl | ⟨hq0, hp0⟩⟩ := hmove p hp <;> rw [hval', hDg _ hq]
    exact iff_of_true (by linarith) (by linarith)
  set F : ℂ → M := fun w => if ‖w‖ ≤ 1 / 2 then G (rimParam κ ((2 : ℝ) • w))
    else g' (H (‖w‖⁻¹ • w, 6 * ‖w‖ - 3)) with hF
  have hout : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 1 →
      ‖‖w‖⁻¹ • w‖ = 1 ∧ 6 * ‖w‖ - 3 ∈ Icc (0 : ℝ) 3 := fun w h1 h2 => by
    refine ⟨?_, by constructor <;> linarith⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
  refine ⟨g', τ, F, hτ, le_rfl, hsrc, fun p hp => ?_, fun x hx => ?_, hkeep, fun z hz => ?_,
    hDg', fun p hp => (hmove p hp).imp fun q hq => ⟨hq.1, hq.2.1, hq.2.2.imp_right And.left⟩,
    ?_, fun w hw => ?_, fun w hw => ?_⟩
  · exact ((hg.contMDiffAt (g.open_source.mem_nhds hp.2)).comp p
      (hRs.contDiffAt (R.open_source.mem_nhds hp.1)).contMDiffAt).contMDiffWithinAt
  · exact ((hRs'.contDiffAt (R.open_target.mem_nhds hx.2)).contMDiffAt.comp x
      (hg'.contMDiffAt (g.open_target.mem_nhds hx.1))).contMDiffWithinAt
  · have h0 : tubeVec (planePoint z) = 0 := by simp [tubeVec_planePoint, hz]
    have ha : 0 < √(planePoint z 0 ^ 2 + planePoint z 1 ^ 2) := axis_pos (by rw [h0]; simp)
    have h1 := tubePoint_tubeDir ha
    rw [h0] at h1
    rw [hval, twistMap, h0, mul_zero, h1]
  · refine continuousOn_glue (A := fun ξ => G (rimParam κ ξ)) (B := fun q => g' (H q))
      (hG.comp_continuous (continuous_rimParam κ) fun ξ => (rimParam_mem hκ hκ1 ξ).1)
      (g'.continuousOn.comp hHc fun q hq =>
        hsrc (hHmem _ (mem_sphere_zero_iff_norm.1 hq.1) _ hq.2).1) fun ξ hξ => ?_
    rw [(hHend ξ hξ).1, ← hΘeq ξ hξ, hval]
    have h : tubePoint (d ξ) (twistFactor (-n) (d ξ) * v ξ) = twistMap (-n) (P ξ) := rfl
    have h' := twistMap_neg_twistMap hτ'.le (-n) (hrim ξ hξ).1
    rw [neg_neg] at h'
    rw [h, h', (hrim ξ hξ).2.1]
  · by_cases h : ‖w‖ ≤ 1 / 2
    · obtain ⟨h1, h2, h3⟩ := rimParam_mem hκ hκ1 ((2 : ℝ) • w)
      simp only [F, if_pos h]
      exact ⟨hGD _ h1, hoff _ h2 _ h3⟩
    · obtain ⟨h1, h2⟩ := hout w (not_le.1 h).le (mem_closedBall_zero_iff.1 hw)
      obtain ⟨h3, h4, h5⟩ := hHmem _ h1 _ h2
      simp only [F, if_neg h]
      refine ⟨(hDg' _ h3).2 h4, fun z hz he => ?_⟩
      rw [hval] at he
      obtain ⟨h6, -, h7⟩ := twistMap_spec hτ'.le n h3
      have h0 : tubeVec (planePoint z) = 0 := by simp [tubeVec_planePoint, hz]
      have heq := g.injOn (hsub h6)
        (hsub (Or.inl (show ‖tubeVec (planePoint z)‖ < τ by rw [h0, norm_zero]; exact hτ))) he
      rw [heq, h0, eq_comm, mul_eq_zero] at h7
      rcases h7 with h7 | h7
      · exact absurd h7 (norm_ne_zero_iff.1 (by rw [norm_twistFactor]; norm_num))
      · exact h5 h7
  · simp only [F, if_neg (show ¬‖w‖ ≤ 1 / 2 by rw [hw]; norm_num)]
    rw [hw, inv_one, one_smul, show (6 : ℝ) * 1 - 3 = 3 by norm_num, (hHend w hw).2]

end FloerAnalysis.MOV

end
