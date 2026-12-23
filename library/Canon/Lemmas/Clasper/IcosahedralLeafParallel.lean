/-
The value of the cocycle of the six cores on the twisted parallels of the cores at the leaves.
-/
import Canon.Lemmas.Clasper.IcosahedralNodeParallel
import Canon.Lemmas.Clasper.TwistedY

/-!
# The twisted parallels at the leaves

The parallel of the core at a leaf of the Y-clasper with twisted leaves passes under the node
core of its slot and, on the arc opposite to the band, turns once around its own core.  The
cocycle of `Clasper.exists_isCocycleOn_coreComplement` is trivial on it: the value on the turn is
computed by a homotopy inside the half planes about the axis of the leaf, onto a meridian circle
of the core.

## Main results

* `Clasper.rayPoint`: the point with given half plane, distance from the core and angle about it.
* `Clasper.segOn_leafParallel`: the value on the twisted parallel of a core at a leaf is `1`.
-/

open Set
open scoped Real

noncomputable section

namespace Clasper

/-! ### Points of the half planes about the axis of a leaf -/

/-- In the chart of a leaf, the point of the half plane through the point of parameter `t` of the
parallel at the distance `ρ` from the core and the angle `α` about it. -/
def rayPoint (x : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (rayHeight (planeDirection (stdTube (x.1, (1 : ℂ))).2) + x.2.1 * Real.sin x.2.2,
    ((rayRadius (planeDirection (stdTube (x.1, (1 : ℂ))).2) + x.2.1 * Real.cos x.2.2 : ℝ) : ℂ) *
      planeDirection (stdTube (x.1, (1 : ℂ))).2)

/-- The parameters of the half planes which point away from the band. -/
def rayDomain : Set (ℝ × ℝ × ℝ) := Icc (2 * π / 3) (4 * π / 3) ×ˢ (Ioo 0 (7 / 10) ×ˢ univ)

/-- The parameters form a convex set. -/
theorem convex_rayDomain : Convex ℝ rayDomain :=
  (convex_Icc _ _).prod ((convex_Ioo _ _).prod convex_univ)

/-- On the arc opposite to the band the parallel is over the half away from it. -/
theorem parallel_re_neg {t : ℝ} (h : t ∈ Icc (2 * π / 3) (4 * π / 3)) :
    (stdTube (t, (1 : ℂ))).2.re < 0 := by
  obtain ⟨-, h2, -⟩ := parallel_coords t
  rw [h2]
  have hc : Real.cos t ≤ -(1 / 2) := by
    rcases le_total t π with ht | ht
    · exact (cos_sin_arc_three ⟨h.1, ht⟩).1
    · exact (cos_sin_arc_four ⟨ht, h.2⟩).1
  linarith

/-- A point of the parallel is off the axis of the leaf. -/
theorem parallel_ne_zero (t : ℝ) : (stdTube (t, (1 : ℂ))).2 ≠ 0 :=
  snd_ne_zero_of_mem_leafDomain (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1

/-- The radius on the rays is more than `7/10`. -/
theorem rayRadius_gt {e : ℂ} (he : ‖e‖ = 1) : 7 / 10 < rayRadius e := by
  have h1 := re_sq_add_im_sq he
  have hs := Real.sq_sqrt (show 0 ≤ 4 - e.im ^ 2 by nlinarith)
  have hs0 := Real.sqrt_nonneg (4 - e.im ^ 2)
  have h2 : -1 ≤ e.re := by nlinarith
  have h3 : 173 / 100 ≤ Real.sqrt (4 - e.im ^ 2) := by nlinarith
  unfold rayRadius
  linarith

/-- The points of the half planes stay over the half away from the band. -/
theorem rayPoint_re_neg {x : ℝ × ℝ × ℝ} (hx : x ∈ rayDomain) : (rayPoint x).2.re < 0 := by
  obtain ⟨ht, ⟨hρ0, hρ⟩, -⟩ := hx
  have hne := parallel_ne_zero x.1
  have hR := rayRadius_gt (norm_planeDirection hne)
  have hc := Real.neg_one_le_cos x.2.2
  show (((_ : ℝ) : ℂ) * planeDirection (stdTube (x.1, (1 : ℂ))).2).re < 0
  rw [Complex.re_ofReal_mul, planeDirection_re]
  exact mul_neg_of_pos_of_neg (by nlinarith)
    (div_neg_of_neg_of_pos (parallel_re_neg ht) (norm_pos_iff.2 hne))

/-- The level of the leaf at a point of a half plane: the sign of the real part is that of the
cosine, and where the cosine vanishes the imaginary part is `ρ sin α`. -/
theorem coreLevel_rayPoint {x : ℝ × ℝ × ℝ} (hx : x ∈ rayDomain) :
    (Real.cos x.2.2 < 0 → (coreLevel (rayPoint x)).re < 0) ∧
      (0 < Real.cos x.2.2 → 0 < (coreLevel (rayPoint x)).re) ∧
      (Real.cos x.2.2 = 0 → (coreLevel (rayPoint x)).re = 0 ∧
        (coreLevel (rayPoint x)).im = x.2.1 * Real.sin x.2.2) := by
  obtain ⟨ht, ⟨hρ0, hρ⟩, -⟩ := hx
  set e := planeDirection (stdTube (x.1, (1 : ℂ))).2 with he
  have he1 : ‖e‖ = 1 := norm_planeDirection (parallel_ne_zero x.1)
  have h1 := re_sq_add_im_sq he1
  set y := x.2.1 * Real.cos x.2.2 with hy
  have hs := Real.sq_sqrt (show 0 ≤ 4 - e.im ^ 2 by nlinarith)
  have hs3 : 173 / 100 ≤ Real.sqrt (4 - e.im ^ 2) := by
    nlinarith [Real.sqrt_nonneg (4 - e.im ^ 2)]
  have hy1 : |y| ≤ 7 / 10 := by
    rw [hy, abs_mul, abs_of_pos hρ0]
    exact (mul_le_of_le_one_right hρ0.le (Real.abs_cos_le_one _)).trans hρ.le
  obtain ⟨hy2, hy3⟩ := abs_le.1 hy1
  set z : ℂ := ((rayRadius e + y : ℝ) : ℂ) * e - 1 with hz
  have hre : (coreLevel (rayPoint x)).re = ‖z‖ - 2 := rfl
  have hsq : z.re * z.re + z.im * z.im = 4 + y * (2 * Real.sqrt (4 - e.im ^ 2) + y) := by
    rw [hz, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.one_re, Complex.one_im, rayRadius]
    linear_combination ((e.re + Real.sqrt (4 - e.im ^ 2) + y) ^ 2 - 1) * h1 + hs
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [hre]
    refine sub_two_neg_of_sq ?_
    have : y < 0 := mul_neg_of_pos_of_neg hρ0 hc
    nlinarith
  · rw [hre]
    refine sub_two_pos_of_sq ?_
    have : 0 < y := mul_pos hρ0 hc
    nlinarith
  · have hy0 : y = 0 := by rw [hy, hc, mul_zero]
    constructor
    · rw [hre, hz, hy0, add_zero, norm_rayRadius_mul_sub_one he1, sub_self]
    · show rayHeight e + x.2.1 * Real.sin x.2.2 + (z ^ 3).im / 32 = _
      rw [hz, hy0, add_zero, rayHeight]
      ring

/-! ### The levels of the other cores -/

/-- Near the leaf of the slot `0`, or beyond its centre, the other slots are far. -/
theorem re_otherLevels_pos {q : ℝ × ℂ} {n : Fin 3} (hn : n ≠ 0)
    (h : ‖q.2 - 21 / 5‖ ≤ 41 / 20 ∨ 26 / 5 ≤ q.2.re) :
    0 < (wallLevel (n, false) q).re ∧ 0 < (wallLevel (n, true) q).re := by
  have hre := slotDir_re_of_ne_zero hn
  have h1 : (slotDir n).re ^ 2 + (slotDir n).im ^ 2 = 1 := re_sq_add_im_sq (by
    unfold slotDir
    exact Complex.norm_exp_ofReal_mul_I _)
  rw [re_wallLevel_false, re_wallLevel_true]
  rcases h with h | h
  · have d1 : 9 / 2 ≤ ‖(21 / 5 : ℂ) - slotDir n‖ := by
      have h2 := Complex.sq_norm ((21 / 5 : ℂ) - slotDir n)
      rw [Complex.normSq_apply] at h2
      simp [hre] at h2
      nlinarith [norm_nonneg ((21 / 5 : ℂ) - slotDir n)]
    have d2 : 6 ≤ ‖(21 / 5 : ℂ) - slotDir n * (21 / 5)‖ := by
      have h2 := Complex.abs_re_le_norm ((21 / 5 : ℂ) - slotDir n * (21 / 5))
      simp [hre] at h2
      norm_num at h2
      linarith
    have t1 := norm_sub_le_norm_sub_add_norm_sub (21 / 5 : ℂ) q.2 (slotDir n)
    have t2 := norm_sub_le_norm_sub_add_norm_sub (21 / 5 : ℂ) q.2 (slotDir n * (21 / 5))
    rw [norm_sub_rev (21 / 5 : ℂ) q.2] at t1 t2
    constructor <;> linarith
  · have t1 := Complex.re_le_norm (q.2 - slotDir n)
    have t2 := Complex.re_le_norm (q.2 - slotDir n * (21 / 5))
    simp [hre] at t1 t2
    constructor <;> linarith

/-- Beyond the centre of a leaf the core of its slot at the node is far. -/
theorem re_nodeLevel_pos {q : ℝ × ℂ} (h : 26 / 5 ≤ q.2.re) :
    0 < (wallLevel (0, false) q).re := by
  rw [re_wallLevel_false, slotDir_zero]
  have t1 := Complex.re_le_norm (q.2 - 1)
  rw [Complex.sub_re, Complex.one_re] at t1
  linarith

variable {Ψ : ∀ a b : ℝ × ℂ, Path a b → Equiv.Perm (Fin 5)}

/-- The real part after the half turn of the band. -/
theorem stdFlip_false_snd_re (q : ℝ × ℂ) : (stdFlip false q).2.re = 26 / 5 - q.2.re := by
  simp [stdFlip]

/-- The value on the turn of a twisted parallel: the element of the leaf. -/
theorem segOn_leafTurn (hΨ : VanKampen.IsCocycleOn {p | ∀ x, wallLevel x p ≠ 0} Ψ)
    (hP : ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ patchSet i) →
      Ψ _ _ γ = (patchValue i a)⁻¹ * patchValue i b) (k : Fin 3) :
    VanKampen.segOn Ψ (fun t => slotRot k (stdFlip false (leafTwist (stdTube (t, 1)))))
      (2 * π / 3) (4 * π / 3) = arcLetter k := by
  have hp := Real.pi_pos
  set g : ℝ × ℝ × ℝ → ℝ × ℂ := fun x => slotRot k (stdFlip false (rayPoint x)) with hg
  -- the levels at a point of the half planes
  have hinv : ∀ q : ℝ × ℂ, stdFlip false (stdFlip false q) = q := fun q => by simp [stdFlip]
  have hown : ∀ x : ℝ × ℝ × ℝ, wallLevel (0, true) (stdFlip false (rayPoint x)) =
      coreLevel (rayPoint x) := fun x => by rw [wallLevel_zero_true, hinv]
  have hothers : ∀ x ∈ rayDomain, ∀ n b, (n, b) ≠ ((0 : Fin 3), true) →
      (wallLevel (n, b) (stdFlip false (rayPoint x))).re ≠ 0 := by
    intro x hx n b hnb
    have hre : 26 / 5 ≤ (stdFlip false (rayPoint x)).2.re := by
      rw [stdFlip_false_snd_re]
      linarith [rayPoint_re_neg hx]
    rcases eq_or_ne n 0 with rfl | hn
    · cases b
      · exact (re_nodeLevel_pos hre).ne'
      · exact absurd rfl hnb
    · cases b
      · exact (re_otherLevels_pos hn (Or.inr hre)).1.ne'
      · exact (re_otherLevels_pos hn (Or.inr hre)).2.ne'
  -- regions in the half planes
  have hfree : ∀ x ∈ rayDomain, (Real.cos x.2.2 = 0 → 0 < Real.sin x.2.2) →
      g x ∈ patchSet .free := by
    intro x hx hsin
    refine slotRot_mem_patchSet (fun n b h => by simp [Patch.support] at h) (fun n b _ => ?_)
      trivial
    by_cases hnb : (n, b) = ((0 : Fin 3), true)
    · rw [hnb]
      refine not_onWall_of_im_pos fun h => ?_
      rw [hown] at h ⊢
      obtain ⟨h1, h2, h3⟩ := coreLevel_rayPoint hx
      have hc : Real.cos x.2.2 = 0 := by
        rcases lt_trichotomy (Real.cos x.2.2) 0 with hc | hc | hc
        · exact absurd h (h1 hc).ne
        · exact hc
        · exact absurd h (h2 hc).ne'
      rw [(h3 hc).2]
      exact mul_pos hx.2.1.1 (hsin hc)
    · exact not_onWall_of_re_ne_zero (hothers x hx n b hnb)
  have hwall : ∀ x ∈ rayDomain, (Real.cos x.2.2 = 0 → Real.sin x.2.2 < 0) →
      g x ∈ patchSet (.wall (k, true)) := by
    intro x hx hsin
    refine slotRot_mem_patchSet (fun n b h => ?_) (fun n b h => ?_) trivial
    · simp [Patch.support] at h
      obtain ⟨rfl, rfl⟩ := h
      refine isUnder_of_im_neg fun h => ?_
      rw [hown] at h ⊢
      obtain ⟨h1, h2, h3⟩ := coreLevel_rayPoint hx
      have hc : Real.cos x.2.2 = 0 := by
        rcases lt_trichotomy (Real.cos x.2.2) 0 with hc | hc | hc
        · exact absurd h (h1 hc).ne
        · exact hc
        · exact absurd h (h2 hc).ne'
      rw [(h3 hc).2]
      exact mul_neg_of_pos_of_neg hx.2.1.1 (hsin hc)
    · refine not_onWall_of_re_ne_zero (hothers x hx n b fun hnb => h ?_)
      simp only [Prod.mk.injEq] at hnb
      simp [Patch.support, hnb.1, hnb.2]
  have hcompl : MapsTo g rayDomain {p | ∀ x, wallLevel x p ≠ 0} := by
    intro x hx
    rw [← iUnion_patchSet, mem_iUnion]
    rcases le_or_gt 0 (Real.sin x.2.2) with h | h
    · refine ⟨_, hfree x hx fun hc => h.lt_of_ne fun hs => ?_⟩
      have := Real.sin_sq_add_cos_sq x.2.2
      rw [hc, ← hs] at this
      norm_num at this
    · exact ⟨_, hwall x hx fun _ => h⟩
  -- continuity
  have hdir : ContinuousOn (fun x : ℝ × ℝ × ℝ => planeDirection (stdTube (x.1, (1 : ℂ))).2)
      rayDomain := by
    have h1 : Continuous fun x : ℝ × ℝ × ℝ => (stdTube (x.1, (1 : ℂ))).2 :=
      continuous_snd.comp (contDiff_stdTube.continuous.comp
          (continuous_fst.prodMk continuous_const))
    exact h1.continuousOn.div (Complex.continuous_ofReal.comp h1.norm).continuousOn
      fun x _ => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (parallel_ne_zero x.1))
  have hR : Continuous rayRadius := by
    unfold rayRadius
    fun_prop
  have hK : Continuous rayHeight := by
    unfold rayHeight
    fun_prop
  have hgc : ContinuousOn g rayDomain := by
    have hflip : Continuous (stdFlip false) := by
      have h : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) := by
        funext p
        simp [stdFlip]
      rw [h]
      fun_prop
    refine ((contDiff_slotRot k).continuous.comp hflip).comp_continuousOn ?_
    refine ((hK.comp_continuousOn hdir).add ?_).prodMk
      ((Complex.continuous_ofReal.comp_continuousOn ((hR.comp_continuousOn hdir).add ?_)).mul hdir)
    · exact (Continuous.continuousOn (by fun_prop))
    · exact (Continuous.continuousOn (by fun_prop))
  -- the twisted parallel in these coordinates
  set D : ℝ → ℂ := fun t => rayDisplacement (stdTube (t, 1)) with hD
  set sn : ℝ → ℝ := fun t => (planeDirection (stdTube (t, (1 : ℂ))).2).im with hsn
  have hDre : ∀ t ∈ Icc (2 * π / 3) (4 * π / 3), 0 < (D t).re ∧ ‖D t‖ < 7 / 10 := by
    intro t ht
    set p := stdTube (t, (1 : ℂ)) with hp'
    set e := planeDirection p.2 with he
    have hp0 : p.2 ≠ 0 := parallel_ne_zero t
    have he1 : ‖e‖ = 1 := norm_planeDirection hp0
    have h1 := re_sq_add_im_sq he1
    have hneg : e.re < 0 := by
      rw [he, planeDirection_re]
      exact div_neg_of_neg_of_pos (parallel_re_neg ht) (norm_pos_iff.2 hp0)
    obtain ⟨c1, c2, c3⟩ := parallel_coords t
    have e4 := congrArg Complex.re (norm_mul_planeDirection hp0)
    have e5 := congrArg Complex.im (norm_mul_planeDirection hp0)
    rw [Complex.re_ofReal_mul, ← he] at e4
    rw [Complex.im_ofReal_mul, ← he] at e5
    rw [← hp'] at c1 c2 c3
    have hs := Real.sq_sqrt (show 0 ≤ 4 - e.im ^ 2 by nlinarith)
    have hs0 := Real.sqrt_nonneg (4 - e.im ^ 2)
    have hs3 : 173 / 100 ≤ Real.sqrt (4 - e.im ^ 2) := by nlinarith
    have hq : (‖p.2‖ - e.re) ^ 2 = 1681 / 400 - e.im ^ 2 := by
      have hcs := cos_mul_self_add_sin_mul_self t
      have e6 : ‖p.2‖ * e.re - 1 = 41 / 20 * Real.cos t := by linarith
      have e7 : ‖p.2‖ * e.im = 41 / 20 * Real.sin t := by linarith
      have e8 : (‖p.2‖ * e.re - 1) ^ 2 + (‖p.2‖ * e.im) ^ 2 = 1681 / 400 := by
        rw [e6, e7]
        linear_combination (1681 / 400) * hcs
      linear_combination e8 - (‖p.2‖ ^ 2 - 1) * h1
    have hn := norm_nonneg p.2
    have hd1 : (D t).re = ‖p.2‖ - e.re - Real.sqrt (4 - e.im ^ 2) := by
      show ‖p.2‖ - rayRadius e = _
      rw [rayRadius]
      ring
    have hlo : 0 < (D t).re := by
      rw [hd1]
      nlinarith
    have hhi : (D t).re ≤ 3 / 50 := by
      rw [hd1]
      nlinarith
    have him : |(D t).im| ≤ 1 / 2 := by
      show |p.1 - rayHeight e| ≤ 1 / 2
      have h2 : |p.1| ≤ 1 / 4 := by
        rw [hp']
        show |-(Real.sin (3 * t) / 4) - (1 : ℂ).im / 20| ≤ 1 / 4
        rw [Complex.one_im, zero_div, sub_zero, abs_neg, abs_div, abs_of_pos (by norm_num :
          (0 : ℝ) < 4)]
        linarith [Real.abs_sin_le_one (3 * t)]
      have h3 := abs_rayHeight_le he1
      have := abs_sub p.1 (rayHeight e)
      linarith
    refine ⟨hlo, (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
    rw [abs_of_pos hlo]
    linarith
  set c₁ : ℝ → ℝ × ℝ × ℝ := fun t =>
    (t, twistFactor (sn t) * ‖D t‖, twistAngle (sn t) + Complex.arg (D t)) with hc₁
  have hm₁ : MapsTo c₁ (Icc (2 * π / 3) (4 * π / 3)) rayDomain := by
    intro t ht
    obtain ⟨h1, h2⟩ := hDre t ht
    obtain ⟨l1, l2⟩ := twistFactor_mem (sn t)
    have h3 : 0 < ‖D t‖ := norm_pos_iff.2 fun h => by simp [h] at h1
    exact ⟨ht, ⟨mul_pos (by linarith) h3,
      (mul_le_of_le_one_left h3.le l2).trans_lt h2⟩, trivial⟩
  have hDc : ContinuousOn D (Icc (2 * π / 3) (4 * π / 3)) ∧
      ContinuousOn sn (Icc (2 * π / 3) (4 * π / 3)) := by
    have h1 : Continuous fun t : ℝ => stdTube (t, (1 : ℂ)) :=
      contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun t : ℝ => planeDirection (stdTube (t, (1 : ℂ))).2 :=
      h1.snd.div (Complex.continuous_ofReal.comp h1.snd.norm)
        fun t => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (parallel_ne_zero t))
    refine ⟨Continuous.continuousOn ?_, (Complex.continuous_im.comp h2).continuousOn⟩
    have h3 : D = fun t => ((‖(stdTube (t, (1 : ℂ))).2‖ -
        rayRadius (planeDirection (stdTube (t, (1 : ℂ))).2) : ℝ) : ℂ) +
        (((stdTube (t, (1 : ℂ))).1 - rayHeight (planeDirection (stdTube (t, (1 : ℂ))).2) : ℝ) : ℂ) *
          Complex.I := by
      funext t
      exact Complex.mk_eq_add_mul_I _ _
    rw [h3]
    exact (Complex.continuous_ofReal.comp (h1.snd.norm.sub (hR.comp h2))).add
      ((Complex.continuous_ofReal.comp (h1.fst.sub (hK.comp h2))).mul continuous_const)
  have hcc₁ : ContinuousOn c₁ (Icc (2 * π / 3) (4 * π / 3)) := by
    have hl : Continuous twistFactor := by
      unfold twistFactor
      exact continuous_const.add (continuous_const.mul
        (Real.smoothTransition.continuous.comp (by fun_prop)))
    have ha : Continuous twistAngle := by
      unfold twistAngle
      exact continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop))
    refine continuousOn_id.prodMk (((hl.comp_continuousOn hDc.2).mul hDc.1.norm).prodMk
      ((ha.comp_continuousOn hDc.2).add fun t ht => ?_))
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
        (Or.inl (hDre t ht).1))).comp_continuousWithinAt
      (f := D) (hDc.1 t ht)
  have heq : EqOn (fun t => slotRot k (stdFlip false (leafTwist (stdTube (t, 1)))))
      (fun t => g (c₁ t)) (uIcc (2 * π / 3) (4 * π / 3)) := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    show slotRot k (stdFlip false (leafTwist (stdTube (t, 1)))) = g (c₁ t)
    congr 2
    have hz : twistMultiplier (sn t) * D t =
        ((twistFactor (sn t) * ‖D t‖ : ℝ) : ℂ) *
          Complex.exp (((twistAngle (sn t) + Complex.arg (D t) : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (D t)]
      rw [twistMultiplier, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [leafTwist, if_pos (parallel_re_neg ht), fibrewiseMul]
    show (_ + (twistMultiplier (sn t) * D t).im,
      ((_ + (twistMultiplier (sn t) * D t).re : ℝ) : ℂ) * _) = _
    rw [hz, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re]
    rfl
  rw [VanKampen.segOn_congr Ψ heq]
  -- the ends of the turn
  have hsin : ∀ t, sn t = 41 / 20 * Real.sin t / ‖(stdTube (t, (1 : ℂ))).2‖ := fun t => by
    show (planeDirection (stdTube (t, (1 : ℂ))).2).im = _
    rw [planeDirection_im, (parallel_coords t).2.2]
  have hnorm : ∀ t, ‖(stdTube (t, (1 : ℂ))).2‖ ≤ 61 / 20 := fun t => by
    have h := norm_add_le ((1 : ℂ)) ((stdTube (t, (1 : ℂ))).2 - 1)
    rw [stdTube_snd_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one,
      Complex.norm_real, ← stdTube_snd_sub_one, add_sub_cancel] at h
    norm_num at h ⊢
    linarith
  have hsqrt : 173 / 100 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hend : twistAngle (sn (2 * π / 3)) = 0 ∧ twistAngle (sn (4 * π / 3)) = -(2 * π) := by
    have s1 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    have s2 : Real.sin (4 * π / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
    constructor
    · rw [twistAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
      have h1 : 1 / 4 ≤ sn (2 * π / 3) := by
        rw [hsin, s1, le_div_iff₀ (norm_pos_iff.2 (parallel_ne_zero _))]
        nlinarith [hnorm (2 * π / 3)]
      linarith
    · rw [twistAngle, Real.smoothTransition.one_of_one_le, mul_one]
      have h1 : sn (4 * π / 3) ≤ -(1 / 4) := by
        rw [hsin, s2, div_le_iff₀ (norm_pos_iff.2 (parallel_ne_zero _))]
        nlinarith [hnorm (4 * π / 3)]
      linarith
  have hJ0 : (2 * π / 3) ∈ Icc (2 * π / 3) (4 * π / 3) := ⟨le_rfl, by linarith⟩
  have hJ1 : (4 * π / 3) ∈ Icc (2 * π / 3) (4 * π / 3) := ⟨by linarith, le_rfl⟩
  set a := c₁ (2 * π / 3) with ha
  set d := c₁ (4 * π / 3) with hd
  set V : ℝ → ℝ × ℝ × ℝ := fun α => (π, 1 / 20, α) with hV
  have haK : a ∈ rayDomain := hm₁ hJ0
  have hdK : d ∈ rayDomain := hm₁ hJ1
  have hVK : ∀ α, V α ∈ rayDomain := fun α =>
    ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, trivial⟩
  have hline : ∀ (u v : ℝ × ℝ × ℝ), u ∈ rayDomain → v ∈ rayDomain →
      MapsTo (fun s : ℝ => AffineMap.lineMap u v s) (uIcc 0 1) rayDomain := fun u v hu hv s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    exact convex_rayDomain.lineMap_mem hu hv hs
  have hlc : ∀ (u v : ℝ × ℝ × ℝ), ContinuousOn (fun s : ℝ => AffineMap.lineMap u v s)
      (uIcc (0 : ℝ) 1) := fun u v => AffineMap.lineMap_continuous.continuousOn
  have hVc : ∀ x y, ContinuousOn V (uIcc x y) := fun x y => Continuous.continuousOn (by fun_prop)
  have hVm : ∀ x y, MapsTo V (uIcc x y) rayDomain := fun x y α _ => hVK α
  -- the first and the last leg keep the angle within a right angle of a multiple of `2π`
  have hleg : ∀ (u v : ℝ × ℝ × ℝ), u ∈ rayDomain → v ∈ rayDomain → ∀ (m : ℤ),
      |u.2.2 - m * (2 * π)| < π / 2 → |v.2.2 - m * (2 * π)| < π / 2 →
      VanKampen.segOn Ψ (fun s => g (AffineMap.lineMap u v s)) 0 1 = 1 := by
    intro u v hu hv m hum hvm
    have hcl : ContinuousOn (fun s : ℝ => g (AffineMap.lineMap u v s)) (uIcc 0 1) :=
      hgc.comp (hlc u v) (hline u v hu hv)
    rw [segOn_patch hP .free hcl ?_]
    · simp [patchValue]
    · intro s hs
      refine hfree _ (hline u v hu hv hs) fun hc => absurd hc ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hα : (AffineMap.lineMap u v s : ℝ × ℝ × ℝ).2.2 = (1 - s) * u.2.2 + s * v.2.2 := by
        simp [AffineMap.lineMap_apply_module]
      rw [abs_lt] at hum hvm
      have hb : |(1 - s) * u.2.2 + s * v.2.2 - m * (2 * π)| < π / 2 := by
        rw [abs_lt]
        have h := (convex_Ioo (-(π / 2)) (π / 2)).lineMap_mem
            (show u.2.2 - m * (2 * π) ∈ _ from hum)
          (show v.2.2 - m * (2 * π) ∈ _ from hvm) hs
        rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul] at h
        constructor <;> linarith [h.1, h.2]
      rw [hα, ← Real.cos_sub_int_mul_two_pi _ m]
      exact (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hb).1, (abs_lt.1 hb).2⟩).ne'
  have hang : ∀ t ∈ Icc (2 * π / 3) (4 * π / 3), |Complex.arg (D t)| < π / 2 := fun t ht =>
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hDre t ht).1)
  have hLa : VanKampen.segOn Ψ (fun s => g (AffineMap.lineMap a (V 0) s)) 0 1 = 1 := by
    refine hleg a (V 0) haK (hVK 0) 0 ?_ ?_
    · rw [ha, hc₁]
      simp only [Int.cast_zero, zero_mul, sub_zero, hend.1, zero_add]
      exact hang _ hJ0
    · simp [hV, hp]
  have hLd : VanKampen.segOn Ψ (fun s => g (AffineMap.lineMap (V (-(2 * π))) d s)) 0 1 = 1 := by
    refine hleg (V (-(2 * π))) d (hVK _) hdK (-1) ?_ ?_
    · simp [hV, hp]
    · rw [hd, hc₁]
      simp only [Int.cast_neg, Int.cast_one, hend.2]
      rw [show -(2 * π) + Complex.arg (D (4 * π / 3)) - -1 * (2 * π) =
        Complex.arg (D (4 * π / 3)) by ring]
      exact hang _ hJ1
  -- the meridian
  have hgV : ContinuousOn (fun α => g (V α)) (univ : Set ℝ) :=
    hgc.comp (Continuous.continuousOn (by fun_prop)) fun α _ => hVK α
  have hside : ∀ α, (Real.cos α < 0 → side (k, true) (g (V α)) = true) ∧
      (0 < Real.cos α → side (k, true) (g (V α)) = false) := fun α => by
    obtain ⟨h1, h2, -⟩ := coreLevel_rayPoint (hVK α)
    rw [hg, side_self_slotRot]
    constructor
    · intro h
      refine side_of_neg ?_
      rw [hown]
      exact h1 h
    · intro h
      refine side_of_nonneg ?_
      rw [hown]
      exact (h2 h).le
  have hVval : VanKampen.segOn Ψ (fun α => g (V α)) 0 (-(2 * π)) = arcLetter k := by
    rw [← hΨ.segOn_mul_segOn ordConnected_univ hgV (fun α _ => hcompl (hVK α)) (a := 0) (b := -π)
      (c := -(2 * π)) trivial trivial trivial,
      segOn_patch hP (.wall (k, true)) (hgV.mono (subset_univ _)) ?_,
      segOn_patch hP .free (hgV.mono (subset_univ _)) ?_]
    · simp only [patchValue, (hside 0).2 (by rw [Real.cos_zero]; norm_num),
        (hside (-π)).1 (by rw [Real.cos_neg, Real.cos_pi]; norm_num), cond_true, cond_false,
        inv_one, one_mul, mul_one]
    · intro α hα
      rw [uIcc_of_ge (by linarith)] at hα
      refine hfree _ (hVK α) fun hc => ?_
      have hs : 0 ≤ Real.sin α := by
        rw [← Real.sin_add_two_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1]) (by linarith [hα.2])
      refine hs.lt_of_ne fun h0 => ?_
      have := Real.sin_sq_add_cos_sq α
      rw [show Real.sin α = 0 from h0.symm, show Real.cos α = 0 from hc] at this
      norm_num at this
    · intro α hα
      rw [uIcc_of_ge (by linarith)] at hα
      refine hwall _ (hVK α) fun hc => ?_
      have hs : Real.sin α ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hα.2 hα.1
      refine hs.lt_of_ne fun h0 => ?_
      have := Real.sin_sq_add_cos_sq α
      rw [show Real.sin α = 0 from h0, show Real.cos α = 0 from hc] at this
      norm_num at this
  -- the homotopy
  have t1 := hΨ.segOn_comp_mul_segOn_comp convex_rayDomain hgc hcompl
    (c₁ := fun s : ℝ => AffineMap.lineMap a (V 0) s) (c₂ := V)
    (c₃ := fun s : ℝ => AffineMap.lineMap a (V (-(2 * π))) s) (a₁ := 0) (b₁ := 1) (a₂ := 0)
    (b₂ := -(2 * π)) (a₃ := 0) (b₃ := 1) (hlc _ _) (hVc _ _) (hlc _ _)
    (hline _ _ haK (hVK 0)) (hVm _ _) (hline _ _ haK (hVK _)) (by simp) (by simp) (by simp)
  have t2 := hΨ.segOn_comp_mul_segOn_comp convex_rayDomain hgc hcompl
    (c₁ := fun s : ℝ => AffineMap.lineMap a (V (-(2 * π))) s)
    (c₂ := fun s : ℝ => AffineMap.lineMap (V (-(2 * π))) d s) (c₃ := c₁) (a₁ := 0) (b₁ := 1)
    (a₂ := 0) (b₂ := 1) (a₃ := 2 * π / 3) (b₃ := 4 * π / 3) (hlc _ _) (hlc _ _)
    (by rw [uIcc_of_le (by linarith)]; exact hcc₁)
    (hline _ _ haK (hVK _)) (hline _ _ (hVK _) hdK)
    (by rw [uIcc_of_le (by linarith)]; exact hm₁) (by simp) (by simp [ha]) (by simp [hd])
  rw [← t2, ← t1, hLa, hLd, hVval, one_mul, mul_one]

/-- **The twisted parallel of a core at a leaf.**  The cocycle is trivial on it. -/
theorem segOn_leafParallel (hΨ : VanKampen.IsCocycleOn {p | ∀ x, wallLevel x p ≠ 0} Ψ)
    (hP : ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ patchSet i) →
      Ψ _ _ γ = (patchValue i a)⁻¹ * patchValue i b) (k : Fin 3)
    (hFU : ∀ t, ∀ x, wallLevel x
      (slotRot k (stdFlip false (leafTwist (stdTube (t, 1))))) ≠ 0) :
    VanKampen.segOn Ψ (fun t => slotRot k (stdFlip false (leafTwist (stdTube (t, 1))))) 0
      (2 * π) = 1 := by
  have hp := Real.pi_pos
  set F : ℝ → ℝ × ℂ := fun t => slotRot k (stdFlip false (leafTwist (stdTube (t, 1)))) with hFdef
  have hF : Continuous F := by
    have hflip : Continuous (stdFlip false) := by
      have h : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) := by
        funext p
        simp [stdFlip]
      rw [h]
      fun_prop
    exact ((contDiff_slotRot k).continuous.comp hflip).comp
      (contMDiffOn_leafTwist.continuousOn.comp_continuous
        (contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const)) fun t =>
          (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1)
  have hch : ∀ x y z, VanKampen.segOn Ψ F x y * VanKampen.segOn Ψ F y z =
      VanKampen.segOn Ψ F x z := fun x y z =>
    hΨ.segOn_mul_segOn ordConnected_univ hF.continuousOn (fun t _ => hFU t) trivial trivial
      trivial
  have hinv : ∀ q : ℝ × ℂ, stdFlip false (stdFlip false q) = q := fun q => by simp [stdFlip]
  -- where the twist is the identity
  have hid : ∀ t, (1 / 2 ≤ Real.cos t ∨ |Real.cos t| ≤ 1 / 2) →
      leafTwist (stdTube (t, 1)) = stdTube (t, 1) := by
    intro t h
    obtain ⟨-, h2, h3⟩ := parallel_coords t
    rcases h with h | h
    · exact leafTwist_of_re_nonneg (by rw [h2]; linarith)
    · refine leafTwist_of_norm_le (parallel_ne_zero t) ?_
      rw [h3, abs_mul]
      have hS : 866 / 1000 ≤ |Real.sin t| := by
        have := cos_mul_self_add_sin_mul_self t
        obtain ⟨c1, c2⟩ := abs_le.1 h
        nlinarith [sq_abs (Real.sin t), abs_nonneg (Real.sin t)]
      have hn := norm_add_le (1 : ℂ) ((stdTube (t, (1 : ℂ))).2 - 1)
      rw [stdTube_snd_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one,
        Complex.norm_real, ← stdTube_snd_sub_one, add_sub_cancel] at hn
      norm_num at hn ⊢
      linarith
  have hfar : ∀ t (n : Fin 3), n ≠ 0 →
      0 < (wallLevel (n, false) (stdFlip false (stdTube (t, 1)))).re ∧
        0 < (wallLevel (n, true) (stdFlip false (stdTube (t, 1)))).re := fun t n hn => by
    refine re_otherLevels_pos hn (Or.inl (le_of_eq ?_))
    have e : (stdFlip false (stdTube (t, (1 : ℂ)))).2 - 21 / 5 =
        -((stdTube (t, (1 : ℂ))).2 - 1) := by
      simp [stdFlip]
      ring
    rw [e, norm_neg, stdTube_snd_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real]
    norm_num
  have hown : ∀ t, (wallLevel (0, true) (stdFlip false (stdTube (t, 1)))).re ≠ 0 := fun t => by
    rw [wallLevel_zero_true, hinv, re_coreLevel_parallel]
    norm_num
  have hFid : ∀ t, (1 / 2 ≤ Real.cos t ∨ |Real.cos t| ≤ 1 / 2) →
      F t = slotRot k (stdFlip false (stdTube (t, 1))) := fun t h => by
    rw [hFdef]
    simp only [hid t h]
  have hfree : ∀ t, (1 / 2 ≤ Real.cos t ∨ |Real.cos t| ≤ 1 / 2) →
      ¬ OnWall (0, false) (stdFlip false (stdTube (t, 1))) → F t ∈ patchSet .free := by
    intro t h h0
    rw [hFid t h]
    refine slotRot_mem_patchSet (fun n b h => by simp [Patch.support] at h) (fun n b _ => ?_)
      trivial
    rcases eq_or_ne n 0 with rfl | hn
    · cases b
      · exact h0
      · exact not_onWall_of_re_ne_zero (hown t)
    · cases b
      · exact not_onWall_of_re_ne_zero (hfar t n hn).1.ne'
      · exact not_onWall_of_re_ne_zero (hfar t n hn).2.ne'
  have hpos : ∀ {t : ℝ}, Real.cos t ≤ 1 / 2 →
      ¬ OnWall (0, false) (stdFlip false (stdTube (t, 1))) := fun h =>
    not_onWall_of_re_ne_zero (by rw [wallLevel_zero_false]; exact (re_flipLevel_pos h).ne')
  -- the first arc: under the core at the node
  have v1 : VanKampen.segOn Ψ F 0 (π / 3) = (arcLetter k)⁻¹ := by
    rw [segOn_patch hP (.wall (k, false)) hF.continuousOn ?_]
    · have e0 : side (k, false) (F 0) = true := by
        rw [hFid 0 (Or.inl (by rw [Real.cos_zero]; norm_num)), side_self_slotRot]
        refine side_of_neg ?_
        rw [wallLevel_zero_false]
        exact re_flipLevel_neg Real.cos_zero
      have e1 : side (k, false) (F (π / 3)) = false := by
        rw [hFid _ (Or.inl Real.cos_pi_div_three.ge), side_self_slotRot]
        refine side_of_nonneg ?_
        rw [wallLevel_zero_false]
        exact (re_flipLevel_pos Real.cos_pi_div_three.le).le
      have e2 : side (k - 1, false) (F 0) = false := by
        rw [hFid 0 (Or.inl (by rw [Real.cos_zero]; norm_num)),
          show k - 1 = k + (-1) from sub_eq_add_neg k 1, side_add_slotRot]
        exact side_of_nonneg (hfar 0 _ (by decide)).1.le
      simp only [patchValue, nodeLetter, e0, e1, e2, cond_true, cond_false, mul_one]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_one ht
      rw [hFid t (Or.inl hc)]
      refine slotRot_mem_patchSet (fun n b h => ?_) (fun n b h => ?_) ?_
      · simp [Patch.support] at h
        obtain ⟨rfl, rfl⟩ := h
        refine isUnder_of_im_neg ?_
        rw [wallLevel_zero_false]
        exact im_flipLevel_neg hc hs
      · rcases eq_or_ne n 0 with rfl | hn
        · cases b
          · exact absurd (by simp [Patch.support]) h
          · exact not_onWall_of_re_ne_zero (hown t)
        · cases b
          · exact not_onWall_of_re_ne_zero (hfar t n hn).1.ne'
          · exact not_onWall_of_re_ne_zero (hfar t n hn).2.ne'
      · show (wallLevel (k - 1, false) _).re ≠ 0
        rw [show k - 1 = k + (-1) from sub_eq_add_neg k 1, wallLevel_add_slotRot]
        exact (hfar t _ (by decide)).1.ne'
  have v2 : VanKampen.segOn Ψ F (π / 3) (2 * π / 3) = 1 := by
    rw [segOn_patch hP .free hF.continuousOn ?_]
    · simp [patchValue]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, -⟩ := cos_sin_arc_two ht
      exact hfree t (Or.inr hc) (hpos (abs_le.1 hc).2)
  have v3 : VanKampen.segOn Ψ F (2 * π / 3) (4 * π / 3) = arcLetter k := segOn_leafTurn hΨ hP k
  have v4 : VanKampen.segOn Ψ F (4 * π / 3) (5 * π / 3) = 1 := by
    rw [segOn_patch hP .free hF.continuousOn ?_]
    · simp [patchValue]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, -⟩ := cos_sin_arc_five ht
      exact hfree t (Or.inr hc) (hpos (abs_le.1 hc).2)
  have v5 : VanKampen.segOn Ψ F (5 * π / 3) (2 * π) = 1 := by
    rw [segOn_patch hP .free hF.continuousOn ?_]
    · simp [patchValue]
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_six ht
      refine hfree t (Or.inl hc) (not_onWall_of_im_pos ?_)
      rw [wallLevel_zero_false]
      exact im_flipLevel_pos hc hs
  rw [← hch 0 (5 * π / 3) (2 * π), ← hch 0 (4 * π / 3) (5 * π / 3),
    ← hch 0 (2 * π / 3) (4 * π / 3), ← hch 0 (π / 3) (2 * π / 3), v1, v2, v3, v4, v5, mul_one,
    mul_one, mul_one, inv_mul_cancel]

end Clasper
