/-
Complex functions that cut out a Seifert surface and are the disc coordinate in a given tube.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.CassonGordon.BranchedCover.DefiningFunction
import Canon.Lemmas.Supplements.SeifertMap.CircleMap
import Canon.Lemmas.Supplements.SeifertMap.StraightTube
import Canon.Lemmas.Supplements.SeifertMap.SurfaceFunction
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.TubeScale

/-!
# Normal functions of a Seifert surface in a tube

A Seifert surface that meets the closed solid torus of a tube in its positive radii is, near itself,
the set where a smooth complex function is real and nonnegative, and this function can be taken to
be the disc coordinate on the solid torus.  Off the solid torus the surface need not be radial, so
the imaginary part is corrected there, by Hadamard's lemma.

## Main results

* `ComplementaryLemmas.PreferredClosure.exists_normalFunction_of_tube`: the function.
-/

open Set Function Filter Metric
open Supplements.SeifertMap (fderiv_eq_zero_of_eventually)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

/-- **Hadamard's lemma on the solid torus**: a smooth function is its value at the real part of the
disc coordinate plus a multiple of the imaginary part. -/
theorem exists_eq_add_im_mul {U : ℝ × ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hper : ∀ t w, U (t + 2 * π, w) = U (t, w)) :
    ∃ m : ℝ × ℂ → ℝ, ContDiff ℝ ∞ m ∧ (∀ t w, m (t + 2 * π, w) = m (t, w)) ∧
      (∀ t w, U (t, w) = U (t, w.re) + w.im * m (t, w)) ∧
      ∀ (t x : ℝ), m (t, x) = fderiv ℝ U (t, x) (0, Complex.I) := by
  have hc : ContDiff ℝ ∞ fun q : (ℝ × ℂ) × ℝ =>
      (q.1.1, (q.1.2.re + (q.2 * q.1.2.im : ℝ) * Complex.I : ℂ)) := by
    have hre := Complex.reCLM.contDiff (n := ∞)
    have him := Complex.imCLM.contDiff (n := ∞)
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℂ) × ℝ => q.1.2 := contDiff_snd.comp contDiff_fst
    exact (contDiff_fst.comp contDiff_fst).prodMk ((Complex.ofRealCLM.contDiff.comp
      (hre.comp h1)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul (him.comp h1))).mul
        contDiff_const))
  refine ⟨fun p => ∫ s in (0 : ℝ)..1, fderiv ℝ U (p.1, p.2.re + (s * p.2.im : ℝ) * Complex.I)
    (0, Complex.I), ?_, fun t w => ?_, fun t w => ?_, fun t x => ?_⟩
  · exact contDiff_intervalIntegral_of_contDiff (ψ := fun (p : ℝ × ℂ) s =>
      fderiv ℝ U (p.1, p.2.re + (s * p.2.im : ℝ) * Complex.I) (0, Complex.I))
        (((hU.fderiv_right (m := ∞) (by simp)).comp hc).clm_apply contDiff_const)
  · have h := fun z => ThinTube.fderiv_add_int_mul hper t 1 z
    simp only [Int.cast_one, one_mul] at h
    simp only [h]
  · have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => U (t, w.re + (s * w.im : ℝ) * Complex.I))
        (w.im * fderiv ℝ U (t, w.re + (s * w.im : ℝ) * Complex.I) (0, Complex.I)) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => (t, (w.re + (s * w.im : ℝ) * Complex.I : ℂ)))
          (0, (w.im : ℂ) * Complex.I) s := by
        refine (hasDerivAt_const s t).prodMk ?_
        have h2 := (((hasDerivAt_id s).mul_const w.im).ofReal_comp.mul_const Complex.I).const_add
          (w.re : ℂ)
        simpa using h2
      have h3 := (hU.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1
      have h4 : ((0 : ℝ), (w.im : ℂ) * Complex.I) = w.im • ((0 : ℝ), Complex.I) := by simp
      rwa [h4, map_smul, smul_eq_mul] at h3
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => hd s)
      (Continuous.intervalIntegrable (by
        have h5 := (((hU.fderiv_right (m := ∞) (by simp)).comp hc).clm_apply
          (contDiff_const (c := ((0 : ℝ), Complex.I)))).continuous
        exact continuous_const.mul (h5.comp (Continuous.prodMk_right (t, w)))) _ _)
    rw [intervalIntegral.integral_const_mul] at h
    rw [h]
    simp
  · simp

/-- A function on the solid torus that vanishes on the positive radii, regularly on their ends, has
near these ends the zeros of a function that is the imaginary part of the disc coordinate on the
unit discs. -/
theorem exists_straightening {U : ℝ × ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hper : ∀ t w, U (t + 2 * π, w) = U (t, w)) (h0 : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, U (t, r) = 0)
    (hd : ∀ t, fderiv ℝ U (t, 1) ≠ 0) :
    ∃ (c δ : ℝ) (g κ : ℝ × ℂ → ℝ), c ≠ 0 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ ContDiff ℝ ∞ g ∧
      (∀ t w, g (t + 2 * π, w) = g (t, w)) ∧ (∀ t w, ‖w‖ ≤ 1 → g (t, w) = w.im) ∧
      ∀ t w, ‖w - 1‖ < δ → 0 < κ (t, w) ∧ ContDiffAt ℝ ∞ κ (t, w) ∧
        g (t, w) = κ (t, w) * (c * U (t, w)) := by
  obtain ⟨m, hm, hmp, hUm, hmd⟩ := exists_eq_add_im_mul hU hper
  -- the factor does not vanish on the ends of the radii
  have hm1 : ∀ t, m (t, 1) ≠ 0 := fun t h => hd t <| by
    have hUd : DifferentiableAt ℝ U (t, 1) := hU.differentiable (by simp) _
    have h1 : fderiv ℝ U (t, 1) (1, 0) = 0 :=
      fderiv_eq_zero_of_eventually hUd (.of_forall fun r => by simpa using h0 (t + r) 1 (by simp))
    have h2 : fderiv ℝ U (t, 1) (0, -1) = 0 := by
      refine fderiv_eq_zero_of_eventually hUd ?_
      filter_upwards [Icc_mem_nhdsGE one_pos] with r hr
      have h := h0 t (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have e : ((t, 1) : ℝ × ℂ) + r • (0, -1) = (t, ((1 - r : ℝ) : ℂ)) := by
        ext <;> simp [sub_eq_add_neg]
      rw [e, h]
    have h3 : fderiv ℝ U (t, 1) (0, Complex.I) = 0 := by
      have h4 := hmd t 1
      rw [Complex.ofReal_one] at h4
      rw [← h4, h]
    refine ContinuousLinearMap.ext fun ⟨x, z⟩ => ?_
    rw [show ((x, z) : ℝ × ℂ) = x • (1, 0) + (-z.re) • (0, -1) + z.im • (0, Complex.I) by
      ext <;> simp, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
    simp
  have hmc : Continuous m := hm.continuous
  have hpos : ∀ t, 0 < m (0, 1) * m (t, 1) := fun t => by
    by_contra! h
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge
      (f := fun t => m (0, 1) * m (t, 1)) (by fun_prop) ⟨t, h⟩ ⟨0, mul_self_nonneg _⟩
    exact mul_ne_zero (hm1 0) (hm1 s) hs
  obtain ⟨δ, hδ, hδm⟩ := Supplements.exists_ball_subset_of_closedBall (V := ℂ)
    (isCompact_Icc (a := 0) (b := 2 * π)) le_rfl
    (O := {q | 0 < m (0, 1) * m (q.1, 1 + q.2)})
    (isOpen_lt continuous_const (by fun_prop)) fun ⟨t, w⟩ ⟨_, hw⟩ => by
      obtain rfl : w = 0 := by simpa using hw
      simpa using hpos t
  have hne : ∀ t w, ‖w - 1‖ < δ → 0 < m (0, 1) * m (t, w) := fun t w hw => by
    obtain ⟨t', ht', k, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    rw [ThinTube.apply_add_int_mul hmp]
    simpa using @hδm (t', w - 1) ⟨Ico_subset_Icc_self ht', mem_ball_zero_iff.2 hw⟩
  -- the correction of the imaginary part near the ends of the radii
  set ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  let b : ContDiffBump (1 : ℂ) := ⟨ε / 3, ε / 2, by linarith, by linarith⟩
  have hbs : ContDiff ℝ ∞ fun p : ℝ × ℂ => b p.2 * (m p)⁻¹ := contDiff_iff_contDiffAt.2 fun p => by
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => b p.2 := b.contDiff.comp contDiff_snd
    by_cases hp : ‖p.2 - 1‖ < ε
    · exact hb.contDiffAt.mul (hm.contDiffAt.inv
        (right_ne_zero_of_mul (hne p.1 p.2 (hp.trans_le (min_le_left _ _))).ne'))
    · have h : Tendsto (fun q : ℝ × ℂ => ‖q.2 - 1‖) (𝓝 p) (𝓝 ‖p.2 - 1‖) :=
        Continuous.tendsto (by fun_prop) p
      refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [h.eventually (lt_mem_nhds ((half_lt_self hε).trans_le (not_lt.1 hp)))]
        with q hq
      rw [b.zero_of_le_dist (by rw [dist_eq_norm]; exact hq.le), zero_mul]
  refine ⟨m (0, 1), ε / 3, fun p => p.2.im + b p.2 * (m p)⁻¹ * U (p.1, p.2.re),
    fun p => (m (0, 1) * m p)⁻¹, hm1 0, by linarith, by linarith [min_le_right δ (1 / 2)],
    (Complex.imCLM.contDiff.comp contDiff_snd).add (hbs.mul (hU.comp (contDiff_fst.prodMk
      (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd))))),
    fun t w => by simp only [hmp, hper], fun t w hw => ?_, fun t w hw => ?_⟩
  · rcases le_or_gt 0 w.re with h | h
    · simp [h0 t w.re ⟨h, (Complex.re_le_norm w).trans hw⟩]
    · have h1 : b w = 0 := b.zero_of_le_dist <| by
        have h2 := Complex.abs_re_le_norm (w - 1)
        rw [Complex.sub_re, Complex.one_re, abs_of_neg (by linarith)] at h2
        rw [dist_eq_norm]
        change ε / 2 ≤ _
        linarith [min_le_right δ (1 / 2)]
      simp [h1]
  · have hm0 := hne t w (hw.trans_le ((div_le_self hε.le (by norm_num)).trans (min_le_left _ _)))
    refine ⟨inv_pos.2 hm0, (contDiffAt_const.mul hm.contDiffAt).inv hm0.ne', ?_⟩
    have h1 : b w = 1 := b.one_of_mem_closedBall (mem_closedBall_iff_norm.2 hw.le)
    have h2 := left_ne_zero_of_mul hm0.ne'
    have h3 := right_ne_zero_of_mul hm0.ne'
    simp only [h1, one_mul, mul_inv]
    rw [hUm t w]
    field_simp
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- A function with nonzero differential has nonzero derivative when it is read in a tube. -/
theorem fderiv_comp_tube_ne_zero (T : Knot.Tube K) {u : M → ℝ} {p : ℝ × ℂ}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (T 0 p)) :
    fderiv ℝ (u ∘ T 0) p ≠ 0 ↔ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (T 0 p) ≠ 0 := by
  have hc := mfderiv_comp p hu ((T.contMDiff_self 0).mdifferentiableAt (x := p) (by simp))
  rw [mfderiv_eq_fderiv] at hc
  rw [hc, not_iff_not]
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => ?_⟩
  · obtain ⟨w, rfl⟩ := (T.mfderiv_self_bijective 0 p).2 v
    exact DFunLike.congr_fun h w
  · rw [h]
    exact ContinuousLinearMap.zero_comp _

/-- **Normal functions in a tube**: if a Seifert surface meets a tube in the positive radii, then a
smooth complex function is the disc coordinate in the tube, real and nonnegative on the surface, and
regular there in its imaginary part. -/
theorem exists_normalFunction_of_tube [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (o : Manifold.Orientation (𝓡 3) M) {F : Set M} (hF : Knot.IsSeifertSurface K F)
    (T : Knot.Tube K) (hTF : ∀ t w, ‖w‖ ≤ 1 → (T 0 (t, w) ∈ F ↔ w = ‖w‖)) :
    ∃ A : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ A ∧ (∀ t w, ‖w‖ ≤ 1 → A (T 0 (t, w)) = w) ∧
      ∀ x ∈ F, (A x).im = 0 ∧ 0 ≤ (A x).re ∧ ((A x).re = 0 ↔ x ∈ K.carrier) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (A y).im) x ≠ 0 := by
  obtain ⟨u, hu, huF⟩ := Supplements.SeifertMap.exists_surfaceFunction o hF
  have hrF : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, T 0 (t, r) ∈ F := fun t r hr => by
    have h : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr.1
    exact (hTF t r (h.trans_le hr.2)).2 (by rw [h])
  set U : ℝ × ℂ → ℝ := u ∘ T 0 with hU
  have hUs : ContDiff ℝ ∞ U := (hu.comp (T.contMDiff_self 0)).contDiff
  have hUp : ∀ t w, U (t + 2 * π, w) = U (t, w) := fun t w => congrArg u (T.periodic 0 t w)
  have hUd : ∀ p, T 0 p ∈ F → fderiv ℝ U p ≠ 0 := fun p hp =>
    (fderiv_comp_tube_ne_zero T (hu.mdifferentiableAt (by simp))).2 (huF _ hp).2
  obtain ⟨c, δ, g, κ, hc, hδ, hδ2, hg, hgp, hg1, hgκ⟩ := exists_straightening hUs hUp
    (fun t r hr => (huF _ (hrF t r hr)).1) fun t => hUd _ (by simpa using hrF t 1 (by simp))
  -- near the solid torus the surface stays near the ends of the radii
  obtain ⟨R, hR, hRF⟩ : ∃ R : ℝ, 1 < R ∧ ∀ t w, ‖w‖ < R → T 0 (t, w) ∈ F →
      ‖w‖ < 1 ∨ ‖w - 1‖ < δ := by
    have hT : Continuous (T 0) := (T.contMDiff 0).continuous
    have hO : IsOpen {p : ℝ × ℂ | T 0 p ∈ F → ‖p.2‖ < 1 ∨ ‖p.2 - 1‖ < δ} := by
      have h : {p : ℝ × ℂ | T 0 p ∈ F → ‖p.2‖ < 1 ∨ ‖p.2 - 1‖ < δ} =
          T 0 ⁻¹' Fᶜ ∪ ({p | ‖p.2‖ < 1} ∪ {p | ‖p.2 - 1‖ < δ}) := by
        ext p
        simp [imp_iff_not_or]
      rw [h]
      exact (hF.isCompact.isClosed.isOpen_compl.preimage hT).union
        ((isOpen_lt (by fun_prop) continuous_const).union
          (isOpen_lt (by fun_prop) continuous_const))
    obtain ⟨R, hR, hRO⟩ := Supplements.exists_ball_subset_of_closedBall
      (isCompact_Icc (a := 0) (b := 2 * π)) zero_le_one hO fun ⟨t, w⟩ ⟨_, hw⟩ hx => by
        have hw1 := mem_closedBall_zero_iff.1 hw
        refine hw1.lt_or_eq.imp_right fun h => ?_
        have h' := (hTF t w hw1).1 hx
        rw [h, Complex.ofReal_one] at h'
        rwa [h', sub_self, norm_zero]
    refine ⟨R, hR, fun t w hw hx => ?_⟩
    obtain ⟨t', ht', k, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    rw [ThinTube.apply_add_int_mul (T.periodic 0)] at hx
    exact @hRO (t', w) ⟨Ico_subset_Icc_self ht', mem_ball_zero_iff.2 hw⟩ hx
  let b : ContDiffBump (0 : ℂ) := ⟨1, (1 + R) / 2, one_pos, by linarith⟩
  -- the function in the tube
  set G : ℝ × ℂ → ℂ := fun p => b p.2 * (p.2.re + g p * Complex.I) +
    (1 - b p.2) * (1 + (c * U p : ℝ) * Complex.I) with hG
  have hGs : ContDiff ℝ ∞ G := by
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => (b p.2 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (b.contDiff.comp contDiff_snd)
    exact (hb.mul ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const))).add ((contDiff_const.sub hb).mul
        (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hUs)).mul
          contDiff_const)))
  have hGp : ∀ t w, G (t + 2 * π, w) = G (t, w) := fun t w => by simp only [hG, hgp, hUp]
  have hR0 : 0 < (1 + R) / 2 := by linarith
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => 1 + (c * u x : ℝ) * Complex.I :=
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const)).contMDiff.comp hu
  have hGf : ∀ t w, (1 + R) / 2 ≤ ‖w‖ → G (t, w) = 1 + (c * u (T 0 (t, w)) : ℝ) * Complex.I :=
    fun t w hw => by
      have h : b w = 0 := b.zero_of_le_dist (by rwa [dist_zero_right])
      simp [hG, h, hU]
  obtain ⟨A, hA, hAT, hAo⟩ := (T.scale ((1 + R) / 2) hR0.ne').exists_contMDiff_extend 0
    (G := fun p => G (p.1, ((1 + R) / 2 : ℝ) * p.2))
    (hGs.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    (fun t w => hGp _ _) (fun x _ => hf x) fun t w hw => by
      rw [hGf, T.scale_apply]
      rw [norm_mul, Complex.norm_of_nonneg hR0.le]
      exact le_mul_of_one_le_right hR0.le hw
  have hAG : ∀ p, A (T 0 p) = G p := fun p => by
    have h := hAT p.1 ((((1 + R) / 2 : ℝ) : ℂ)⁻¹ * p.2)
    rwa [T.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hR0.ne')] at h
  have hA1 : ∀ t w, ‖w‖ ≤ 1 → A (T 0 (t, w)) = w := fun t w hw => by
    have h : b w = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)
    rw [hAG]
    simp [hG, h, hg1 t w hw]
  have hAi : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) fun y => (A y).im :=
    (Complex.imCLM.contMDiff.comp hA).mdifferentiable (n := ∞) (by simp)
  have hKT : ∀ t w, T 0 (t, w) ∈ K.carrier ↔ w = 0 := fun t w => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, s, h⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim i 0, ← T.core] at h
      exact (T.disc_eq_of_apply_eq h).symm
    · rw [h, T.core]
      exact mem_iUnion.2 ⟨0, t, rfl⟩
  refine ⟨A, hA, hA1, fun x hx => ?_⟩
  by_cases hxR : ∃ t w, ‖w‖ < R ∧ T 0 (t, w) = x
  · obtain ⟨t, w, hw, rfl⟩ := hxR
    rw [← fderiv_comp_tube_ne_zero T (hAi _), hKT]
    rcases hRF t w hw hx with hw1 | hw1
    · have h := (hTF t w hw1.le).1 hx
      rw [hA1 t w hw1.le]
      refine ⟨by rw [h, Complex.ofReal_im], by rw [h, Complex.ofReal_re]; exact norm_nonneg _,
        ⟨fun h' => by rw [← norm_eq_zero, ← Complex.ofReal_re ‖w‖, ← h, h'],
          fun h' => by rw [h', Complex.zero_re]⟩, fun h0 => ?_⟩
      have h1 : (fun y => (A y).im) ∘ T 0 =ᶠ[𝓝 (t, w)]
          Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℂ := by
        filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
          (show (t, w) ∈ univ ×ˢ ball 0 1 from ⟨mem_univ _, mem_ball_zero_iff.2 hw1⟩)] with p hp
        exact congrArg Complex.im (hA1 p.1 p.2 (mem_ball_zero_iff.1 hp.2).le)
      rw [h1.fderiv_eq, ContinuousLinearMap.fderiv] at h0
      simpa using DFunLike.congr_fun h0 (0, Complex.I)
    · obtain ⟨hκ, hκs, -⟩ := hgκ t w hw1
      have hre : 0 < w.re := by
        have h := (Complex.abs_re_le_norm (w - 1)).trans_lt (hw1.trans_le hδ2)
        rw [Complex.sub_re, Complex.one_re, abs_lt] at h
        linarith
      set k : ℝ × ℂ → ℝ := fun p => (b p.2 * κ p + (1 - b p.2)) * c with hk
      have hbk : 0 < b w * κ (t, w) + (1 - b w) := by
        rcases (b.nonneg (x := w)).eq_or_lt with h | h
        · simp [← h]
        · have := b.le_one (x := w)
          have := mul_pos h hκ
          linarith
      have h1 : (fun y => (A y).im) ∘ T 0 =ᶠ[𝓝 (t, w)] k * U := by
        have h : Tendsto (fun q : ℝ × ℂ => ‖q.2 - 1‖) (𝓝 (t, w)) (𝓝 ‖w - 1‖) :=
          Continuous.tendsto (by fun_prop) (t, w)
        filter_upwards [h.eventually (gt_mem_nhds hw1)] with p hp
        simp only [comp_apply, Pi.mul_apply, hAG, hG, (hgκ p.1 p.2 hp).2.2, hk]
        simp
        ring
      have hU0 : U (t, w) = 0 := (huF _ hx).1
      have hk0 : k (t, w) ≠ 0 := mul_ne_zero hbk.ne' hc
      have hks : DifferentiableAt ℝ k (t, w) := by
        have hb : DifferentiableAt ℝ (fun p : ℝ × ℂ => b p.2) (t, w) :=
          (b.contDiff.comp contDiff_snd).differentiable (n := ∞) (by simp) _
        exact ((hb.mul (hκs.differentiableAt (by simp))).add
          ((differentiableAt_const 1).sub hb)).mul_const c
      have hr : 0 < (A (T 0 (t, w))).re := by
        rw [hAG, show (G (t, w)).re = b w * w.re + (1 - b w) by simp [hG]]
        rcases (b.nonneg (x := w)).eq_or_lt with h | h
        · simp [← h]
        · have := b.le_one (x := w)
          have := mul_pos h hre
          linarith
      refine ⟨h1.self_of_nhds.trans (by rw [Pi.mul_apply, hU0, mul_zero]), hr.le,
        ⟨fun h => absurd h hr.ne', fun h => ?_⟩, fun h0 => hUd _ hx ?_⟩
      · rw [h, Complex.zero_re] at hre
        exact absurd hre (lt_irrefl 0)
      · rw [h1.fderiv_eq, (hks.hasFDerivAt.mul
          (hUs.differentiable (by simp) _).hasFDerivAt).fderiv, hU0, zero_smul, add_zero] at h0
        exact (smul_eq_zero_iff_right hk0).1 h0
  · have hC : IsClosed (T 0 '' (univ ×ˢ closedBall (0 : ℂ) ((1 + R) / 2))) :=
      (Supplements.SeifertMap.isCompact_image_tube T (isCompact_closedBall _ _)).isClosed
    have hxC : x ∉ T 0 '' (univ ×ˢ closedBall (0 : ℂ) ((1 + R) / 2)) := by
      rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact hxR ⟨t, w, (mem_closedBall_zero_iff.1 hw).trans_lt (by linarith), rfl⟩
    have h1 : A =ᶠ[𝓝 x] fun y => 1 + (c * u y : ℝ) * Complex.I := by
      filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
      by_cases hyT : y ∈ range (T 0)
      · obtain ⟨⟨t, w⟩, rfl⟩ := hyT
        rw [hAG, hGf]
        by_contra! h
        exact hy ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 h.le⟩, rfl⟩
      · refine hAo y ?_
        rintro ⟨p, rfl⟩
        exact hyT ⟨_, rfl⟩
    have h2 := h1.self_of_nhds
    have h3 : (fun y => (A y).im) =ᶠ[𝓝 x] fun y => c * u y := by
      filter_upwards [h1] with y hy
      rw [hy]
      simp
    have h4 := ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul c
    refine ⟨by rw [h2]; simp [(huF x hx).1], by rw [h2]; simp, ?_, fun h0 => (huF x hx).2 ?_⟩
    · rw [h2]
      refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
      obtain ⟨i, t, h⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim i 0, ← T.core] at h
      exact absurd ⟨t, 0, by rw [norm_zero]; linarith, h⟩ hxR
    · rw [h3.mfderiv_eq] at h0
      exact (smul_eq_zero_iff_right hc).1 (h4.mfderiv.symm.trans h0)

end ComplementaryLemmas.PreferredClosure
