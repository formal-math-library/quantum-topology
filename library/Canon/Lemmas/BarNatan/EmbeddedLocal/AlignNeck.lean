/-
Every neck is a tube between the last two planes of a line window.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.CapsPlanes
import Canon.Lemmas.BarNatan.EmbeddedLocal.Implants
import Canon.Lemmas.BarNatan.EmbeddedLocal.Prolong
import Canon.Lemmas.BarNatan.EmbeddedLocal.ThinWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeSurface

/-!
# Aligning a neck with a line

Let two caps of a surface face each other in a window, and join them by a neck.  Then there is a
line that begins on any given component of the surface, crosses the two caps at its end, and is such
that the neck is a thin round tube about its last piece.  So the relations for tubes along lines
hold for all necks, however long and knotted they are.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_lineWindow_tube`: the line of a tube between two sheets.
* `RefinedNotions.EmbeddedLocal.exists_lineWindow_neck`: the line of a neck.
-/

open Set Function FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {e g : ℂ × ℝ → ℂ × ℝ} {y : ℂ × ℝ}

/-- Two windows put in the same set if they agree where the models differ from the surface. -/
theorem implant_eq_implant {f g : ℂ × ℝ → ℂ × ℝ} (hf : Injective f) (hg : Injective g)
    {M N K : Set (ℂ × ℝ)} {φ ψ : ℂ × ℝ → ℂ × ℝ} (h : ∀ q ∈ K, f (φ q) = g (ψ q))
    (hM : ∀ q ∉ φ '' K, q ∈ M ↔ f q ∈ U) (hN : ∀ q ∉ ψ '' K, q ∈ N ↔ g q ∈ U)
    (hMN : ∀ q ∈ K, φ q ∈ M ↔ ψ q ∈ N) : implant f U M = implant g U N := by
  have key : ∀ {f : ℂ × ℝ → ℂ × ℝ} {M : Set (ℂ × ℝ)} {φ : ℂ × ℝ → ℂ × ℝ}, Injective f →
      (∀ q ∉ φ '' K, q ∈ M ↔ f q ∈ U) → ∀ p ∉ f '' (φ '' K), p ∈ implant f U M ↔ p ∈ U := by
    intro f M φ hf hM p hp
    by_cases hpf : p ∈ range f
    · obtain ⟨q, rfl⟩ := hpf
      rw [mem_implant hf, hM q fun hq => hp (mem_image_of_mem f hq)]
    · exact mem_implant_of_notMem hpf
  have himg : f '' (φ '' K) = g '' (ψ '' K) := by
    simp only [image_image]
    exact image_congr h
  ext p
  by_cases hp : p ∈ f '' (φ '' K)
  · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hp
    rw [mem_implant hf, hMN q hq, h q hq, mem_implant hg]
  · rw [key hf hM p hp, key hg hN p (himg ▸ hp)]

/-- The squeezing towards the axis is smooth in all variables. -/
theorem contDiff_towardsAxis {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => towardsAxis (c p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => (p.2.1.re : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => (p.2.1.im : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => (c p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hc.comp contDiff_fst)
  exact (h1.add ((h3.mul h2).mul contDiff_const)).prodMk
    ((hc.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))

/-- A tube may be made as thin as one likes. -/
theorem isotopicIn_thinTube {δ : ℝ} (hδ : 0 < δ) :
    IsotopicIn univ tube (towardsAxis δ ⁻¹' tube) := by
  let c : ℝ → ℝ := fun s => 1 + Real.smoothTransition s * (δ - 1)
  have hc : ContDiff ℝ ∞ c :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hm : 0 < min 1 δ := lt_min one_pos hδ
  have hcδ : ∀ s, min 1 δ ≤ c s := fun s => by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    rcases le_total 1 δ with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  have hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, tubeFn (towardsAxis (c s) q) = 0 →
      q ∈ Metric.closedBall (0 : ℂ × ℝ) (2 + (min 1 δ)⁻¹) ∨
        ∀ r, tubeFn (towardsAxis (c r) q) = 0 := fun s _ q hq => by
    refine or_iff_not_imp_left.2 fun hqC => ?_
    have h1 := re_mem_Icc_of_mem_tube (show towardsAxis (c s) q ∈ tube from hq)
    rw [towardsAxis_re] at h1
    have h2 : (min 1 δ)⁻¹ ^ 2 ≤ q.1.im ^ 2 + q.2 ^ 2 := by
      by_contra! h2
      have h3 := abs_lt_of_sq_lt_sq (a := q.1.im) (b := (min 1 δ)⁻¹)
        (by nlinarith [sq_nonneg q.2]) (by positivity)
      have h4 := abs_lt_of_sq_lt_sq (a := q.2) (b := (min 1 δ)⁻¹)
        (by nlinarith [sq_nonneg q.1.im]) (by positivity)
      refine hqC ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs]
      refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, by linarith⟩
      rw [abs_of_nonneg (by linarith [h1.1])]
      linarith [h1.2]
    have h3 : ∀ r, towardsAxis (c r) q ∈ tube ↔ q.1.re = 1 ∨ q.1.re = 2 := fun r => by
      rw [mem_tube_of_ge, towardsAxis_re]
      have h4 : 1 = min 1 δ ^ 2 * (min 1 δ)⁻¹ ^ 2 := by
        rw [← mul_pow, mul_inv_cancel₀ hm.ne', one_pow]
      have h5 : min 1 δ ^ 2 ≤ c r ^ 2 := pow_le_pow_left₀ hm.le (hcδ r) 2
      calc 1 = min 1 δ ^ 2 * (min 1 δ)⁻¹ ^ 2 := h4
        _ ≤ c r ^ 2 * (q.1.im ^ 2 + q.2 ^ 2) := mul_le_mul h5 h2 (by positivity) (by positivity)
        _ = _ := by
          rw [towardsAxis_im, towardsAxis]
          ring
    exact fun r => (h3 r).2 ((h3 s).1 hq)
  obtain ⟨Θ, hΘ, h⟩ := FurtherNotions.exists_isSupportedFamily_of_regular
    (G := fun s q => tubeFn (towardsAxis (c s) q)) (contDiff_tubeFn.comp (contDiff_towardsAxis hc))
    isOpen_univ (isCompact_closedBall (0 : ℂ × ℝ) _) (subset_univ _) hfix fun s _ q _ hq h0 => by
      have h1 : ∀ {a b : ℝ}, a * b = 1 → ∀ q, towardsAxis a (towardsAxis b q) = q :=
        fun h q => by rw [towardsAxis_towardsAxis, h, towardsAxis_one]
      have hcs : c s ≠ 0 := (hm.trans_le (hcδ s)).ne'
      have h2 : ∀ a, ContDiff ℝ ∞ (towardsAxis a) := fun a =>
        (contDiff_towardsAxis (c := fun _ => a) contDiff_const).comp
          (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
      refine fderiv_tubeFn_ne_zero hq ?_
      have h3 : tubeFn = (fun q => tubeFn (towardsAxis (c s) q)) ∘ towardsAxis (c s)⁻¹ :=
        funext fun q => by rw [comp_apply, h1 (mul_inv_cancel₀ hcs)]
      rw [h3, fderiv_comp, h1 (inv_mul_cancel₀ hcs), h0, ContinuousLinearMap.zero_comp]
      · exact (contDiff_tubeFn.comp (h2 _)).differentiable (by simp) _
      · exact (h2 _).differentiable (by simp) _
  refine ⟨Θ, hΘ, fun q => ?_⟩
  have h1 : c 1 = δ := by simp [c]
  have h2 : c 0 = 1 := by simp [c]
  have := h q
  rw [h1, h2, towardsAxis_one] at this
  exact this


/-- The part of the model in which the planes are joined by the tube. -/
def tubePart : Set (ℂ × ℝ) := {q | q.1.re ∈ Icc (1 : ℝ) 2 ∧ q.1.im ^ 2 + q.2 ^ 2 ≤ 1}

theorem mem_tube_iff_of_notMem {q : ℂ × ℝ} (h : q ∉ tubePart) :
    q ∈ tube ↔ q.1.re = 1 ∨ q.1.re = 2 := by
  rcases le_or_gt 1 (q.1.im ^ 2 + q.2 ^ 2) with h1 | h1
  · exact mem_tube_of_ge h1
  · have h2 : q.1.re ∉ Icc (1 : ℝ) 2 := fun h2 => h ⟨h2, h1.le⟩
    refine iff_of_false (fun h3 => h2 (re_mem_Icc_of_mem_tube h3)) ?_
    rintro (h3 | h3) <;> exact h2 (by rw [h3]; norm_num)

/-- **A tube between two sheets is a tube at the end of a line.**  Let `U` be two planes in the
window `g`, and let `y` be a point of `U` inside `Ω`.  In a suitable line window the first plane
lies on the component of `y`, the last two planes cross the axis where those of `g` do, and the
tubes between these two are the same, up to isotopy. -/
theorem exists_lineWindow_tube (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hU : IsClosed U)
    (hs : ∀ p ∈ U ∩ Ω, IsSurfaceAt U p) (hg : IsWindow Ω g) (hgU : g ⁻¹' U = planes 2)
    (hy : y ∈ U ∩ Ω) :
    ∃ (m : ℕ) (f : ℂ × ℝ → ℂ × ℝ), IsWindow Ω f ∧ f ⁻¹' U = planes (m + 3) ∧
      f (1, 0) ∈ connectedComponentIn (U ∩ Ω) y ∧ f (m + 2, 0) = g (1, 0) ∧
      f (m + 3, 0) = g (2, 0) ∧
      IsotopicIn Ω (implant g U tube) (implant f U (tubedPlanes (m + 3) (m + 1))) := by
  have hgm : ∀ q, g q ∈ U ↔ q.1.re = 1 ∨ q.1.re = 2 := fun q => by
    rw [← mem_preimage, hgU, planes, mem_ofPred_eq, Fin.exists_fin_two]
    norm_num
  obtain ⟨j, δ, f, hδ, hf, hj, hfU, hf1, hfg⟩ :=
    exists_longerWindow hΩ hc hU hs hg one_le_two hgU hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hj)
  have hend : ∀ x ∈ Icc (1 : ℝ) 2, f ((x : ℂ) + (m + 1 : ℕ), 0) = g (x, 0) := fun x hx => by
    rw [hfg ((x : ℂ), (0 : ℝ)) (by simpa using hx) (by simp)]
    simp
  refine ⟨m, f, hf, hfU, hf1, ?_, ?_, ?_⟩
  · have h1 := hend 1 (by norm_num)
    push_cast at h1
    rw [← h1]
    ring_nf
  · have h1 := hend 2 (by norm_num)
    push_cast at h1
    rw [← h1]
    ring_nf
  have h1 := IsotopicIn.implant (U := U) hg (isotopicIn_thinTube (inv_pos.2 hδ))
  have h2 : implant g U (towardsAxis δ⁻¹ ⁻¹' tube) =
      implant f U (tubedPlanes (m + 3) (m + 1)) := by
    refine implant_eq_implant hg.injective hf.injective (K := tubePart) (φ := towardsAxis δ)
      (ψ := fun q => (q.1 + (m + 1 : ℕ), q.2)) (fun q hq => ?_)
      (fun q hq => ?_) (fun q hq => ?_) fun q hq => ?_
    · rw [hfg q hq.1 (by linarith [hq.2])]
      simp [towardsAxis]
    · have h3 : towardsAxis δ⁻¹ q ∉ tubePart := fun h3 => hq ⟨_, h3, by
        rw [towardsAxis_towardsAxis, mul_inv_cancel₀ hδ.ne', towardsAxis_one]⟩
      rw [mem_preimage, mem_tube_iff_of_notMem h3, hgm, towardsAxis_re]
    · have h3 : (q.1 - (m + 1 : ℕ), q.2) ∉ tubePart := fun h3 => hq ⟨_, h3, by simp⟩
      have h4 : f q ∈ U ↔ q ∈ planes (m + 3) := by
        rw [← mem_preimage, hfU]
        rfl
      rw [h4, tubedPlanes, mem_ofPred_eq, mem_tube_iff_of_notMem h3]
      have h5 : (q.1 - (m + 1 : ℕ)).re = q.1.re - (m + 1) := by simp
      simp only [h5, planes, mem_ofPred_eq]
      constructor
      · rintro (⟨j, -, -, h⟩ | h | h)
        · exact ⟨j, h⟩
        · exact ⟨⟨m + 1, by omega⟩, by push_cast; linarith⟩
        · exact ⟨⟨m + 2, by omega⟩, by push_cast; linarith⟩
      · rintro ⟨j, h⟩
        rcases eq_or_ne (j : ℕ) (m + 1) with h6 | h6
        · refine Or.inr (Or.inl ?_)
          rw [h, h6]
          push_cast
          ring
        rcases eq_or_ne (j : ℕ) (m + 2) with h7 | h7
        · refine Or.inr (Or.inr ?_)
          rw [h, h7]
          push_cast
          ring
        exact Or.inl ⟨j, h6, h7, h⟩
    · have h3 : towardsAxis δ⁻¹ (towardsAxis δ q) = q := by
        rw [towardsAxis_towardsAxis, inv_mul_cancel₀ hδ.ne', towardsAxis_one]
      rw [mem_preimage, h3, tubedPlanes, mem_ofPred_eq, add_sub_cancel_right, Prod.mk.eta,
        or_iff_right]
      rintro ⟨j, h4, h5, h6⟩
      have h7 : q.1.re + (m + 1) = j + 1 := by simpa using h6
      have h8 : m < (j : ℕ) := by exact_mod_cast (by linarith [hq.1.1] : (m : ℝ) < j)
      have h9 : (j : ℕ) < m + 3 := by exact_mod_cast (by linarith [hq.1.2] : (j : ℝ) < m + 3)
      omega
  rwa [h2] at h1

/-- The neck is the tube between two planes. -/
theorem isotopicIn_neck_tube : IsotopicIn univ neck (implant capsWindow caps tube) := by
  refine isotopicIn_neck (c := fun x => handleCut x / 2) (R := 1) (contDiff_handleCut.div_const _)
    (fun x => div_nonneg (handleCut_nonneg _) zero_le_two) (fun x x' h => ?_) (fun x hx => ?_) ?_
    fun x hx => ?_
  · have h1 := Real.smoothTransition.monotone (show 2 * x - 1 ≤ 2 * x' - 1 by linarith)
    simp only [handleCut]
    linarith
  · simp only [handleCut_of_ge hx, zero_div]
  · rw [handleCut_of_le (by norm_num)]
    norm_num
  · have h1 : 2 * x - 1 = 1 / 2 := Real.smoothTransition_eq_half_iff.1 (by
      simp only [handleCut] at hx
      linarith)
    have h2 : HasDerivAt (fun x : ℝ => 2 * x - 1) (2 * 1) x :=
      ((hasDerivAt_id x).const_mul 2).sub_const 1
    have h3 := (((h1 ▸ Real.smoothTransition_hasDerivAt_half :
      HasDerivAt Real.smoothTransition 2 (2 * x - 1)).comp x h2).const_sub 1).div_const 2
    rw [show deriv (fun x => handleCut x / 2) x = _ from h3.deriv]
    norm_num

/-- **Every neck is a tube at the end of a line.**  Let `U` be two caps in the window `e`, and let
`y` be a point of `U` inside `Ω`.  In a suitable line window the first plane lies on the component
of `y`, the last two planes cross the axis where the caps do, and `U` with the neck is, up to
isotopy, `U` with the tube between these two. -/
theorem exists_lineWindow_neck (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hU : IsClosed U)
    (hs : ∀ p ∈ U ∩ Ω, IsSurfaceAt U p) (he : IsWindow Ω e) (heU : e ⁻¹' U = caps)
    (hy : y ∈ U ∩ Ω) :
    ∃ (m : ℕ) (f : ℂ × ℝ → ℂ × ℝ), IsWindow Ω f ∧ f ⁻¹' U = planes (m + 3) ∧
      f (1, 0) ∈ connectedComponentIn (U ∩ Ω) y ∧
      f (m + 2, 0) = e (0, -1 / 4) ∧ f (m + 3, 0) = e (0, 1 / 4) ∧
      IsotopicIn Ω (implant e U neck) (implant f U (tubedPlanes (m + 3) (m + 1))) := by
  have hg : IsWindow Ω (e ∘ capsWindow) := ComparisonTheorems.WehrliEmbedded.isWindow_comp
    isWindow_capsWindow isOpen_univ he.contDiff.contDiffOn he.injective.injOn
    (fun q _ => he.bijective_fderiv q) fun q _ => he.range_subset (mem_range_self q)
  obtain ⟨m, f, hf, hfU, hf1, hf2, hf3, h⟩ := exists_lineWindow_tube hΩ hc hU hs hg (by
    rw [preimage_comp, heU]
    ext q
    rw [mem_preimage, capsWindow_mem_caps_iff, planes, mem_ofPred_eq, Fin.exists_fin_two]
    norm_num) hy
  have hax : ∀ x : ℝ, (e ∘ capsWindow) (x, 0) = e (0, (2 * x - 3) / 4) := fun x => by
    rw [comp_apply, capsWindow_ofReal]
  refine ⟨m, f, hf, hfU, hf1, ?_, ?_, ?_⟩
  · have h1 := hax 1
    push_cast at h1
    rw [hf2, h1]
    norm_num
  · have h1 := hax 2
    push_cast at h1
    rw [hf3, h1]
    norm_num
  · have h1 := IsotopicIn.implant (U := U) he isotopicIn_neck_tube
    rw [← heU, ← implant_comp he.injective isWindow_capsWindow.injective] at h1
    exact h1.trans h

end RefinedNotions.EmbeddedLocal
