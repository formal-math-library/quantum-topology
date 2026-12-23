/-
The four-tube relation for surfaces with tubes along four segments of a window.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeSurface

/-!
# The relation `4Tu` in the windows of lines

If a surface consists of the four sheets `|x y| = 1` in a window, then two neighbouring sheets are
joined by a segment.  Each of the four segments has a window of its own, in which the surface is two
planes, and the surfaces with a round tube there satisfy the relation `4Tu`.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_fourTubeWindows`: the four windows.
* `RefinedNotions.EmbeddedLocal.TubeTheory.exists_fourTube`: the relation in these windows.
-/

open Set Function Filter Metric Topology FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The line is embedded into an interval, and the points of a smaller interval stay. -/
theorem exists_squeeze_abs {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x, 0 < deriv σ x) ∧ (∀ x, |σ x| < R) ∧
      (∀ x, |x| ≤ r → σ x = x) ∧ ∀ x, r < |x| → r < |σ x| := by
  obtain ⟨σ, hσ, hσd, hσR, hσr⟩ := exists_increasing_embedding 0 hr hrR
  simp only [zero_sub, zero_add] at hσR hσr
  have hr' : ∀ x, |x| ≤ r → σ x = x := fun x hx => hσr x (abs_le.1 hx)
  refine ⟨σ, hσ, hσd, fun x => abs_lt.2 (hσR x), hr', fun x hx => lt_of_not_ge fun h => hx.not_ge ?_⟩
  rwa [← (strictMono_of_deriv_pos hσd).injective (hr' _ h)]

/-- Two of the four sheets and the segment between them: a window in which the sheets are the planes
`re z = 1` and `re z = 2`, and the tube of the relation `4Tu` is the round tube. -/
theorem exists_arm : ∃ A : ℂ × ℝ → ℂ × ℝ, IsWindow (closedBall 0 4) A ∧
    (∀ q, ((A q).1.re * (A q).1.im) ^ 2 = 1 ↔ q.1.re = 1 ∨ q.1.re = 2) ∧
    (∀ q, ((A q).1.re * (A q).1.im) ^ 2 =
      1 - 2 * Real.smoothTransition (2 - ((A q).1.im - 2) ^ 2 - (A q).2 ^ 2) ↔ q ∈ tube) ∧
    (∀ q ∉ range A, (q.1.re * q.1.im) ^ 2 =
      1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2) ↔
        (q.1.re * q.1.im) ^ 2 = 1) ∧
    ∀ x : ℝ, |x - 3 / 2| ≤ 5 / 8 → A (x, 0) = ((x - 3 / 2 : ℝ) + 2 * Complex.I, 0) := by
  obtain ⟨κ, hκ, hκd, hκR, hκr, hκr'⟩ :=
    exists_squeeze_abs (r := 5 / 4) (R := 3 / 2) (by norm_num) (by norm_num)
  obtain ⟨σ, hσ, hσd, hσR, hσr, hσr'⟩ :=
    exists_squeeze_abs (r := 29 / 20) (R := 3 / 2) (by norm_num) (by norm_num)
  have hκi : Injective κ := (strictMono_of_deriv_pos hκd).injective
  have hσi : Injective σ := (strictMono_of_deriv_pos hσd).injective
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have h20 : 0 < √2 := by positivity
  let w : ℂ × ℝ → ℝ := fun q => 2 + σ (√2 * q.1.im)
  have hw0 : ∀ q, 1 / 2 < w q := fun q => by linarith [(abs_lt.1 (hσR (√2 * q.1.im))).1]
  have hw1 : ∀ q, w q < 7 / 2 := fun q => by linarith [(abs_lt.1 (hσR (√2 * q.1.im))).2]
  let A : ℂ × ℝ → ℂ × ℝ := fun q => (⟨κ (2 * q.1.re - 3) / w q, w q⟩, σ (√2 * q.2))
  have hA : ∀ q, (A q).1.re * (A q).1.im = κ (2 * q.1.re - 3) := fun q =>
    div_mul_cancel₀ _ (by linarith [hw0 q])
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hwc : ContDiff ℝ ∞ w := contDiff_const.add (hσ.comp (contDiff_const.mul him))
  have hAc : ContDiff ℝ ∞ A := (Complex.equivRealProdCLM.symm.contDiff.comp
    (((hκ.comp ((contDiff_const.mul hre).sub contDiff_const)).div hwc
      fun q => by linarith [hw0 q]).prodMk hwc)).prodMk (hσ.comp (contDiff_const.mul contDiff_snd))
  have hκc : ∀ {c : ℝ} (u : ℝ), c ≤ 1 → (κ u ^ 2 = c ↔ u ^ 2 = c) := fun {c} u hc => by
    rcases le_or_gt |u| (5 / 4) with h | h
    · rw [hκr u h]
    · have h1 : 1 < u ^ 2 := by rw [← sq_abs]; nlinarith
      have h3 : 1 < κ u ^ 2 := by rw [← sq_abs]; nlinarith [hκr' u h]
      exact iff_of_false (by linarith) (by linarith)
  have hcut : ∀ q, 2 - ((A q).1.im - 2) ^ 2 - (A q).2 ^ 2 =
      2 - σ (√2 * q.1.im) ^ 2 - σ (√2 * q.2) ^ 2 := fun q => by simp [A, w]
  refine ⟨A, ⟨hAc, fun p q h => ?_, fun q => ?_, ?_⟩, fun q => ?_, fun q => ?_, fun q hq => ?_,
    fun x hx => ?_⟩
  · have h3 : w p = w q := congrArg (fun x => x.1.im) h
    have h4 : κ (2 * p.1.re - 3) = κ (2 * q.1.re - 3) := by rw [← hA, ← hA, h]
    have h5 : σ (√2 * p.2) = σ (√2 * q.2) := congrArg Prod.snd h
    refine Prod.ext (Complex.ext ?_ ?_) (mul_left_cancel₀ h20.ne' (hσi h5))
    · linarith [hκi h4]
    · exact mul_left_cancel₀ h20.ne' (hσi (add_left_cancel h3))
  · have hinj : Injective (fderiv ℝ A q : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hl : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
      have hAl : HasDerivAt (fun s : ℝ => A (q + s • v)) 0 0 := by
        have h1 : HasFDerivAt A (fderiv ℝ A q) (q + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]
          exact (hAc.differentiable (by simp) q).hasFDerivAt
        exact (h1.comp_hasDerivAt (0 : ℝ) hl).congr_deriv hv
      have key : ∀ {φ : ℝ → ℝ} {a b : ℝ}, ContDiff ℝ ∞ φ → (∀ x, 0 < deriv φ x) →
          HasDerivAt (fun s => φ (a + s * b)) 0 0 → b = 0 := fun {φ a b} hφ hd h => by
        have h1 : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
        have h2 := h.unique (HasDerivAt.comp (h₂ := φ) (0 : ℝ)
          (hφ.differentiable (by simp) _).hasDerivAt h1)
        exact (mul_eq_zero.1 h2.symm).resolve_left (hd _).ne'
      have hfst : HasDerivAt (fun s : ℝ => (A (q + s • v)).1) 0 0 :=
        hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hAl
      have hr0 : HasDerivAt (fun s : ℝ => (A (q + s • v)).1.re) 0 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfst
      have hi0 : HasDerivAt (fun s : ℝ => (A (q + s • v)).1.im) 0 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hfst
      have hs0 : HasDerivAt (fun s : ℝ => (A (q + s • v)).2) 0 0 :=
        (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hAl
      have h3 := (hr0.mul hi0).congr_deriv (show _ = (0 : ℝ) by simp)
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · have := key (a := 2 * q.1.re - 3) (b := 2 * v.1.re) hκ hκd (h3.congr_of_eventuallyEq
          (.of_forall fun s => by
            rw [Pi.mul_apply, hA]
            simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.real_smul,
              Complex.re_ofReal_mul]
            ring_nf))
        simpa using this
      · have := key (a := √2 * q.1.im) (b := √2 * v.1.im) hσ hσd
          ((hi0.sub_const 2).congr_of_eventuallyEq (.of_forall fun s => by
            simp only [A, w, Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.real_smul,
              Complex.im_ofReal_mul]
            ring_nf))
        simpa [h20.ne'] using this
      · have := key (a := √2 * q.2) (b := √2 * v.2) hσ hσd (hs0.congr_of_eventuallyEq
          (.of_forall fun s => by
            simp only [A, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            ring_nf))
        simpa [h20.ne'] using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  · rintro _ ⟨q, rfl⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs]
    refine ⟨?_, (hσR _).le.trans (by norm_num)⟩
    have h1 : (A q).1.re ^ 2 * (A q).1.im ^ 2 ≤ 9 / 4 := by
      rw [← mul_pow, hA]
      have := hκR (2 * q.1.re - 3)
      nlinarith [abs_nonneg (κ (2 * q.1.re - 3)), sq_abs (κ (2 * q.1.re - 3))]
    have h3 : 1 / 2 < (A q).1.im := hw0 q
    have h4 : (A q).1.im < 7 / 2 := hw1 q
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
    have h5 : 0 < (A q).1.im ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h5
    nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h4)]
  · rw [hA, hκc _ le_rfl]
    constructor
    · intro h
      have : (q.1.re - 1) * (q.1.re - 2) = 0 := by linarith
      simpa [sub_eq_zero] using this
    · rintro (h | h) <;> norm_num [h]
  · have h1 : Real.smoothTransition (2 - ((A q).1.im - 2) ^ 2 - (A q).2 ^ 2) =
        handleCut (q.1.im ^ 2 + q.2 ^ 2) := by
      rw [hcut, handleCut, ← Real.smoothTransition_one_sub]
      by_cases h : |√2 * q.1.im| ≤ 29 / 20 ∧ |√2 * q.2| ≤ 29 / 20
      · rw [hσr _ h.1, hσr _ h.2, mul_pow, mul_pow, h2]
        ring_nf
      · have hσ2 : ∀ {u : ℝ}, 29 / 20 < |u| → 2 < u ^ 2 ∧ 2 < σ u ^ 2 := fun {u} hu => by
          rw [← sq_abs, ← sq_abs (σ u)]
          constructor <;> nlinarith [hσr' u hu]
        have h3 : 2 < (√2 * q.1.im) ^ 2 + (√2 * q.2) ^ 2 ∧
            2 < σ (√2 * q.1.im) ^ 2 + σ (√2 * q.2) ^ 2 := by
          rw [not_and_or, not_le, not_le] at h
          rcases h with h | h
          · exact ⟨by linarith [(hσ2 h).1, sq_nonneg (√2 * q.2)],
              by linarith [(hσ2 h).2, sq_nonneg (σ (√2 * q.2))]⟩
          · exact ⟨by linarith [(hσ2 h).1, sq_nonneg (√2 * q.1.im)],
              by linarith [(hσ2 h).2, sq_nonneg (σ (√2 * q.1.im))]⟩
        rw [mul_pow, mul_pow, h2] at h3
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith)]
    rw [h1, hA, hκc _ (by linarith [handleCut_nonneg (q.1.im ^ 2 + q.2 ^ 2)]), tube, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · rcases le_or_gt (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2) 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h, mul_zero, sub_zero]
    have h3 : 1 < (q.1.re * q.1.im) ^ 2 := by
      by_contra h3
      rw [not_lt, sq_le_one_iff_abs_le_one] at h3
      have hσ2 : ∀ {u : ℝ}, u ^ 2 < 2 → σ u = u := fun {u} hu =>
        hσr u (abs_le_of_sq_le_sq (hu.le.trans (by norm_num)) (by norm_num))
      have h4 : (q.1.im - 2) ^ 2 < 2 := by nlinarith [sq_nonneg q.2]
      have h5 : 0 < q.1.im := by nlinarith
      have h6 : √2 * ((q.1.im - 2) / √2) = q.1.im - 2 := mul_div_cancel₀ _ h20.ne'
      have h7 : √2 * (q.2 / √2) = q.2 := mul_div_cancel₀ _ h20.ne'
      have h8 : 2 * ((q.1.re * q.1.im + 3) / 2) - 3 = q.1.re * q.1.im := by ring
      refine hq ⟨(⟨(q.1.re * q.1.im + 3) / 2, (q.1.im - 2) / √2⟩, q.2 / √2), ?_⟩
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp only [A, w, h6, h8, hσ2 h4, hκr _ (h3.trans (by norm_num : (1 : ℝ) ≤ 5 / 4)),
          add_sub_cancel]
        exact mul_div_cancel_right₀ _ h5.ne'
      · simp only [A, w, h6, hσ2 h4, add_sub_cancel]
      · simp only [A, h7, hσ2 (show q.2 ^ 2 < 2 by nlinarith [sq_nonneg (q.1.im - 2)])]
    have h4 := Real.smoothTransition.nonneg (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2)
    exact iff_of_false (by linarith) (by linarith)
  · have h0 : σ 0 = 0 := hσr 0 (by norm_num)
    have h1 : κ (2 * x - 3) = 2 * x - 3 := hκr _ (by
      rw [abs_le] at hx ⊢
      constructor <;> linarith)
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [A, w, h0, h1]
    ring

theorem tubedPlanes_two_zero : tubedPlanes 2 0 = tube := by
  ext q
  simp [tubedPlanes]

/-- Quarter turns keep the four sheets. -/
theorem sq_re_mul_im_I_pow_mul (k : ℕ) (z : ℂ) :
    ((Complex.I ^ k * z).re * (Complex.I ^ k * z).im) ^ 2 = (z.re * z.im) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, pow_succ' Complex.I, mul_assoc, Complex.I_mul_re, Complex.I_mul_im]
    ring

/-- The windows of the four segments between neighbouring sheets.  In each of them the surface
consists of two planes, and with a round tube between them it is one of the surfaces of the relation
`4Tu`. -/
theorem exists_fourTubeWindows {Ω U : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow Ω e)
    (h : ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, e q ∈ U ↔ (q.1.re * q.1.im) ^ 2 = 1) :
    ∃ g : ℕ → ℂ × ℝ → ℂ × ℝ, ∀ k, IsWindow Ω (g k) ∧ g k ⁻¹' U = planes 2 ∧
      (∀ x : ℝ, |x - 3 / 2| ≤ 5 / 8 →
        g k (x, 0) = e (Complex.I ^ k * ((x - 3 / 2 : ℝ) + 2 * Complex.I), 0)) ∧
      (∀ q ∈ closedBall (0 : ℂ × ℝ) 4,
        e (Complex.I ^ k * q.1, q.2) ∈ implant (g k) U (tubedPlanes 2 0) ↔ (q.1.re * q.1.im) ^ 2 =
          1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2)) ∧
      implant (g k) U (tubedPlanes 2 0) \ e '' closedBall 0 4 = U \ e '' closedBall 0 4 := by
  obtain ⟨A, hA, hA1, hA2, hA3, hA4⟩ := exists_arm
  let ρ : ℕ → ℂ × ℝ → ℂ × ℝ := fun k q => (Complex.I ^ k * q.1, q.2)
  have hρb : ∀ k q, ρ k q ∈ closedBall (0 : ℂ × ℝ) 4 ↔ q ∈ closedBall (0 : ℂ × ℝ) 4 := fun k q => by
    simp [ρ, Prod.norm_def]
  have hρ1 : ∀ k q, ((ρ k q).1.re * (ρ k q).1.im) ^ 2 = (q.1.re * q.1.im) ^ 2 := fun k q =>
    sq_re_mul_im_I_pow_mul k q.1
  have hρi : ∀ k, Injective (ρ k) := fun k p q h =>
    Prod.ext (mul_left_cancel₀ (pow_ne_zero k Complex.I_ne_zero) (congrArg Prod.fst h))
      (congrArg (fun x => x.2) h)
  have hc : ∀ c : ℂ, ContDiff ℝ ∞ fun q : ℂ × ℝ => (c * q.1, q.2) := fun c =>
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hg : ∀ k, IsWindow Ω fun q => e (ρ k (A q)) := fun k => by
    have hI : ∀ z : ℂ, (Complex.I ^ k)⁻¹ * (Complex.I ^ k * z) = z := fun z =>
      inv_mul_cancel_left₀ (pow_ne_zero k Complex.I_ne_zero) z
    have hI' : ∀ z : ℂ, Complex.I ^ k * ((Complex.I ^ k)⁻¹ * z) = z := fun z =>
      mul_inv_cancel_left₀ (pow_ne_zero k Complex.I_ne_zero) z
    have h1 : IsWindow Ω (e ∘ ρ k) := he.comp_of_inverse (hc _) (hc (Complex.I ^ k)⁻¹)
      (fun q => Prod.ext (hI _) rfl) fun q => Prod.ext (hI' _) rfl
    exact ComparisonTheorems.WehrliEmbedded.isWindow_comp (O := univ) (e := A) (ψ := e ∘ ρ k)
      ⟨hA.contDiff, hA.injective, hA.bijective_fderiv, subset_univ _⟩ isOpen_univ
        h1.contDiff.contDiffOn h1.injective.injOn (fun q _ => h1.bijective_fderiv q)
          fun q _ => h1.range_subset (mem_range_self q)
  have hgU : ∀ k, (fun q => e (ρ k (A q))) ⁻¹' U = planes 2 := fun k => by
    ext q
    rw [mem_preimage, h _ ((hρb _ _).2 (hA.range_subset (mem_range_self q))), hρ1, hA1]
    simp [planes, one_add_one_eq_two]
  refine ⟨fun k q => e (ρ k (A q)), fun k => ⟨hg k, hgU k, fun x hx => ?_, fun q hq => ?_, ?_⟩⟩
  · simp only [hA4 x hx, ρ]
  · by_cases hqA : q ∈ range A
    · obtain ⟨x, rfl⟩ := hqA
      rw [hA2, ← tubedPlanes_two_zero]
      exact mem_implant (hg k).injective
    · rw [hA3 q hqA, ← hρ1 k, ← h _ ((hρb _ _).2 hq)]
      refine mem_implant_of_notMem ?_
      rintro ⟨x, hx⟩
      exact hqA ⟨x, hρi k (he.injective hx)⟩
  · ext p
    refine and_congr_left fun hp => mem_implant_of_notMem ?_
    rintro ⟨x, rfl⟩
    exact hp ⟨_, (hρb k _).2 (hA.range_subset (mem_range_self x)), rfl⟩

/-- **The relation `4Tu`.**  Let a surface consist of the four sheets `|x y| = 1` in the ball of
radius `4` of a window.  Then the surfaces with a tube about one of the four segments between two
neighbouring sheets satisfy the relation. -/
theorem TubeTheory.exists_fourTube {Ω U : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V]
    (L : TubeTheory Ω V) {e : ℂ × ℝ → ℂ × ℝ} (hU : L.IsSurface U) (he : IsWindow Ω e)
    (h : ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, e q ∈ U ↔ (q.1.re * q.1.im) ^ 2 = 1) :
    ∃ g : ℕ → ℂ × ℝ → ℂ × ℝ, (∀ k, IsWindow Ω (g k) ∧ g k ⁻¹' U = planes 2 ∧
      ∀ x : ℝ, |x - 3 / 2| ≤ 5 / 8 →
        g k (x, 0) = e (Complex.I ^ k * ((x - 3 / 2 : ℝ) + 2 * Complex.I), 0)) ∧
      L.cls (implant (g 0) U (tubedPlanes 2 0)) + L.cls (implant (g 2) U (tubedPlanes 2 0)) =
        L.cls (implant (g 1) U (tubedPlanes 2 0)) + L.cls (implant (g 3) U (tubedPlanes 2 0)) := by
  obtain ⟨g, hg⟩ := exists_fourTubeWindows he h
  choose hw hgU hx hin hout using hg
  exact ⟨g, fun k => ⟨hw k, hgU k, hx k⟩, L.cls_fourTube
    (C := fun k => implant (g k) U (tubedPlanes 2 0))
    (fun k => L.isSurface_implant_tubedPlanes hU (hw k) (hgU k) (by norm_num)) he
    (fun k => hin k) fun k => (hout k).trans (hout 0).symm⟩

end RefinedNotions.EmbeddedLocal
