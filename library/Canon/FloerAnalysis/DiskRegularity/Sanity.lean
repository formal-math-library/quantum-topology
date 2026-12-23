/-
Tests for smoothness up to the boundary and exponential convergence at the ends of the strip.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.HeegaardFloer.Holomorphic.Moduli.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Tests for `FloerAnalysis.IsSmoothUpToBoundary` and `FloerAnalysis.HasExponentialEnds`

* Properties: convergence passes to larger starting lines and to maps that agree near the end; it
  forces the limit, which is unique; it is kept by every map that is smooth near the limit, so it
  does not depend on the chart; a disk with exponential ends has these values at `±i`; smoothness
  up to the boundary gives smoothness on the closed strip.
* Examples: the constant maps; `exp (iπ (s + it))`; the inclusion of the disk, with ends `-i`, `i`;
  the holomorphic bigon between the real axis and the unit circle, two curves that cross
  transversely, is smooth away from `±i` and converges exponentially to its corners `-1`, `1`;
  the square root of the distance to `i` is smooth away from `±i`.
* Non-examples: `1 / (1 + t)` has no positive rate; `e^{-t} sin (e^{3t})` decays without its
  derivatives; the inclusion has not the ends in the other order; `√(1 - |z|²)` is smooth in the
  open disk and not up to the circle.
-/

namespace FloerAnalysis

namespace DiskRegularitySanity

open scoped Manifold ContDiff Topology Real

open Set Filter Metric Complex

/-- The closed half strip has unique derivatives. -/
theorem uniqueDiffOn_halfStrip (R : ℝ) : UniqueDiffOn ℝ (halfStrip R) :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Ici R)

/-- A half strip lies in the half strips that start earlier. -/
theorem halfStrip_subset {R R' : ℝ} (h : R ≤ R') : halfStrip R' ⊆ halfStrip R :=
  prod_mono Subset.rfl (Ici_subset_Ici.2 h)

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a normed space no chart enters: a map converges exponentially to `x` exactly when it is
smooth on a half strip and all derivatives of its difference with `x` decay there. -/
theorem convergesExponentially_model_iff (f : ℝ × ℝ → E) (x : E) :
    ConvergesExponentially 𝓘(ℝ, E) f x ↔ ∃ δ > 0, ∃ R : ℝ, ContDiffOn ℝ ∞ f (halfStrip R) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ p ∈ halfStrip R,
        ‖iteratedFDerivWithin ℝ n (fun q => f q - x) (halfStrip R) p‖ ≤
          C * Real.exp (-δ * p.2) := by
  simp [ConvergesExponentially, chartAt_self_eq]

/-- Exponential decay with all derivatives is kept by a map that is smooth on a compact
neighbourhood of zero and fixes zero. -/
theorem expDecay_comp [FiniteDimensional ℝ E] {h : ℝ × ℝ → E} {G : E → F} {W : Set E} {r δ R : ℝ}
    (hW : IsOpen W) (hB : closedBall (0 : E) r ⊆ W) (hG : ContDiffOn ℝ ∞ G W) (hG0 : G 0 = 0)
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hh : ContDiffOn ℝ ∞ h (halfStrip R))
    (hm : MapsTo h (halfStrip R) (closedBall 0 r))
    (hd : ∀ n : ℕ, ∃ C : ℝ, ∀ p ∈ halfStrip R,
      ‖iteratedFDerivWithin ℝ n h (halfStrip R) p‖ ≤ C * Real.exp (-δ * p.2)) (n : ℕ) :
    ∃ C : ℝ, ∀ p ∈ halfStrip R,
      ‖iteratedFDerivWithin ℝ n (G ∘ h) (halfStrip R) p‖ ≤ C * Real.exp (-δ * p.2) := by
  have hK : IsCompact (closedBall (0 : E) r) := isCompact_closedBall 0 r
  have hb : ∀ i : ℕ, ∃ M, ∀ y ∈ closedBall (0 : E) r, ‖iteratedFDerivWithin ℝ i G W y‖ ≤ M :=
    fun i => hK.exists_bound_of_continuousOn
      ((hG.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hW.uniqueDiffOn).mono hB)
  choose Mg hMg using hb
  choose Ch hCh using hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Mg 1 * Ch 0, fun p hp => ?_⟩
    have hdiff : ∀ y ∈ closedBall (0 : E) r, DifferentiableAt ℝ G y := fun y hy =>
      ((hG.differentiableOn (by simp)).differentiableAt (hW.mem_nhds (hB hy)))
    have hbound : ∀ y ∈ closedBall (0 : E) r, ‖fderiv ℝ G y‖ ≤ Mg 1 := fun y hy => by
      rw [← fderivWithin_of_isOpen hW (hB hy),
        ← norm_iteratedFDerivWithin_one _ (hW.uniqueDiffOn _ (hB hy))]
      exact hMg 1 y hy
    have hz : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr
    have h1 := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hz
      (hm hp)
    have h0 := hCh 0 p hp
    have hM : 0 ≤ Mg 1 := le_trans (norm_nonneg _) (hMg 1 0 hz)
    rw [norm_iteratedFDerivWithin_zero] at h0
    rw [hG0, sub_zero, sub_zero] at h1
    rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h0 hM)
  · set M : ℝ := max 1 (∑ i ∈ Finset.range (n + 1), |Ch i|) with hM
    set K : ℝ := ∑ i ∈ Finset.range (n + 1), |Mg i| with hK'
    refine ⟨n.factorial * K * M ^ n, fun p hp => ?_⟩
    have ht : 0 ≤ p.2 := hR.trans hp.2
    set D : ℝ := M * Real.exp (-δ * p.2 / n) with hD
    have hDi : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDerivWithin ℝ i h (halfStrip R) p‖ ≤ D ^ i := by
      intro i h1 hi
      have hi' : (i : ℝ) / n ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hn)]
        exact_mod_cast hi
      have hexp : Real.exp (-δ * p.2) ≤ Real.exp (-δ * p.2 / n) ^ i := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        rw [show (i : ℝ) * (-δ * p.2 / n) = -(δ * p.2 * (i / n)) by ring]
        nlinarith [mul_le_mul_of_nonneg_left hi' (mul_nonneg hδ ht)]
      have hC : Ch i ≤ M := (le_abs_self _).trans (le_trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (Ch j))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) (le_max_right _ _))
      have hM1 : 1 ≤ M := le_max_left _ _
      calc ‖iteratedFDerivWithin ℝ i h (halfStrip R) p‖ ≤ Ch i * Real.exp (-δ * p.2) := hCh i p hp
        _ ≤ M * Real.exp (-δ * p.2) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        _ ≤ M ^ i * Real.exp (-δ * p.2 / n) ^ i :=
          mul_le_mul (le_self_pow₀ hM1 (by omega)) hexp (Real.exp_pos _).le
            (pow_nonneg (le_trans zero_le_one hM1) _)
        _ = D ^ i := (mul_pow _ _ _).symm
    have hg : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i G W (h p)‖ ≤ K := fun i hi =>
      (hMg i _ (hm hp)).trans ((le_abs_self _).trans (Finset.single_le_sum
        (fun j _ => abs_nonneg (Mg j)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
    refine (norm_iteratedFDerivWithin_comp_le hG hh (by exact_mod_cast le_top) hW.uniqueDiffOn
      (uniqueDiffOn_halfStrip R) (hm.mono_right hB) hp hg hDi).trans_eq ?_
    rw [hD, mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
    ring

end Model

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- Convergence passes to the later half strips. -/
theorem exists_bounds_of_le {f : ℝ × ℝ → X} {x : X} (h : ConvergesExponentially I f x) (R₀ : ℝ) :
    ∃ δ > 0, ∃ R : ℝ, R₀ ≤ R ∧ MapsTo f (halfStrip R) (extChartAt I x).source ∧
      ContDiffOn ℝ ∞ (fun p => extChartAt I x (f p)) (halfStrip R) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ p ∈ halfStrip R,
        ‖iteratedFDerivWithin ℝ n (fun q => extChartAt I x (f q) - extChartAt I x x)
          (halfStrip R) p‖ ≤ C * Real.exp (-δ * p.2) := by
  obtain ⟨δ, hδ, R, hm, hs, hd⟩ := h
  have hss : halfStrip (max R₀ R) ⊆ halfStrip R := halfStrip_subset (le_max_right _ _)
  refine ⟨δ, hδ, max R₀ R, le_max_left _ _, hm.mono_left hss, hs.mono hss, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hd n
  refine ⟨C, fun p hp => ?_⟩
  rw [iteratedFDerivWithin_subset hss (uniqueDiffOn_halfStrip _) (uniqueDiffOn_halfStrip _)
    ((hs.sub contDiffOn_const).of_le (by exact_mod_cast le_top)) hp]
  exact hC p (hss hp)

/-- Maps that agree on a half strip converge alike. -/
theorem convergesExponentially_congr {f f' : ℝ × ℝ → X} {x : X}
    (h : ConvergesExponentially I f x) {R₀ : ℝ} (he : EqOn f' f (halfStrip R₀)) :
    ConvergesExponentially I f' x := by
  obtain ⟨δ, hδ, R, hR, hm, hs, hd⟩ := exists_bounds_of_le h R₀
  have he' : EqOn f' f (halfStrip R) := he.mono (halfStrip_subset hR)
  refine ⟨δ, hδ, R, fun p hp => (he' hp).symm ▸ hm hp,
    hs.congr fun p hp => congrArg _ (he' hp), fun n => ?_⟩
  obtain ⟨C, hC⟩ := hd n
  refine ⟨C, fun p hp => ?_⟩
  rw [iteratedFDerivWithin_congr (f := fun q => extChartAt I x (f q) - extChartAt I x x)
    (fun q hq => by simp only [he' hq]) hp]
  exact hC p hp

/-- A constant map converges exponentially to its value. -/
theorem convergesExponentially_const (x : X) : ConvergesExponentially I (fun _ => x) x := by
  refine ⟨1, one_pos, 0, fun _ _ => mem_extChartAt_source x, contDiffOn_const,
    fun n => ⟨0, fun p _ => ?_⟩⟩
  simp

/-- Only the end of the strip matters: a map that is `x` from some line on converges to `x`,
whatever it does before. -/
theorem convergesExponentially_of_eventually_const (g : ℝ × ℝ → X) (x : X) (R₀ : ℝ) :
    ConvergesExponentially I (fun p => if p.2 < R₀ then g p else x) x :=
  convergesExponentially_congr (convergesExponentially_const x) fun _ hp =>
    if_neg (not_lt.2 hp.2)

/-- A map that converges exponentially tends to its limit along every line of the strip. -/
theorem tendsto_of_convergesExponentially {f : ℝ × ℝ → X} {x : X}
    (h : ConvergesExponentially I f x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => f (s, t)) atTop (𝓝 x) := by
  obtain ⟨δ, hδ, R, hm, -, hd⟩ := h
  obtain ⟨C, hC⟩ := hd 0
  have hev : ∀ᶠ t in atTop, (s, t) ∈ halfStrip R :=
    (eventually_ge_atTop R).mono fun t ht => ⟨hs, ht⟩
  have h0 : Tendsto (fun t => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
  have h1 : Tendsto (fun t => extChartAt I x (f (s, t))) atTop (𝓝 (extChartAt I x x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0)
    filter_upwards [hev] with t ht
    simpa [norm_iteratedFDerivWithin_zero] using hC _ ht
  have h2 := (continuousAt_extChartAt_symm x).tendsto.comp h1
  rw [extChartAt_to_inv x] at h2
  exact h2.congr' (hev.mono fun t ht => (extChartAt I x).left_inv (hm ht))

/-- The limit is unique in a Hausdorff manifold. -/
theorem convergesExponentially_unique [T2Space X] {f : ℝ × ℝ → X} {x y : X}
    (hx : ConvergesExponentially I f x) (hy : ConvergesExponentially I f y) : x = y :=
  tendsto_nhds_unique (tendsto_of_convergesExponentially hx (s := 0) ⟨le_rfl, zero_le_one⟩)
    (tendsto_of_convergesExponentially hy ⟨le_rfl, zero_le_one⟩)

/-- The ends of a disk with exponential ends are its values at `-i` and `i`. -/
theorem eq_of_hasExponentialEnds [T2Space X] {u : C(closedBall (0 : ℂ) 1, X)} {x y : X}
    (h : HasExponentialEnds I u x y) :
    u ⟨-Complex.I, by simp⟩ = x ∧ u ⟨Complex.I, by simp⟩ = y := by
  have key : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (g : ℝ → ℂ),
      Tendsto g atTop (𝓝 z) → (∀ t, g t ∈ closedBall (0 : ℂ) 1) →
      Tendsto (fun t => HeegaardFloer.diskExtension u (g t)) atTop (𝓝 (u ⟨z, hz⟩)) := by
    intro z hz g hg hgm
    rw [← HeegaardFloer.ModuliSanity.diskExtension_of_mem u hz]
    exact ((HeegaardFloer.ModuliSanity.continuousOn_diskExtension u).continuousWithinAt hz
      ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hg, Eventually.of_forall hgm⟩)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem : ∀ t : ℝ, HeegaardFloer.stripMap ((0 : ℂ) + t * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
    fun t => mem_closedBall_zero_iff.2 (HeegaardFloer.norm_stripMap_le (by simp) (by simp))
  constructor
  · refine tendsto_nhds_unique (key _ _ (fun t => HeegaardFloer.stripMap (0 + (-t : ℝ) * Complex.I))
      ((HeegaardFloer.tendsto_stripMap_atBot 0).comp tendsto_neg_atTop_atBot) fun t => hmem _) ?_
    simpa [stripForm] using tendsto_of_convergesExponentially h.1 h0
  · refine tendsto_nhds_unique (key _ _ _ (HeegaardFloer.tendsto_stripMap_atTop 0) hmem) ?_
    simpa [stripForm] using tendsto_of_convergesExponentially h.2 h0

/-- A constant disk has its value as both ends and is smooth up to the boundary. -/
theorem const_disk (x : X) :
    IsSmoothUpToBoundary I (ContinuousMap.const (closedBall (0 : ℂ) 1) x) ∧
      HasExponentialEnds I (ContinuousMap.const (closedBall (0 : ℂ) 1) x) x x := by
  have he : HeegaardFloer.diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) x) =
      fun _ => x := by
    funext z
    simp [HeegaardFloer.diskExtension]
  refine ⟨?_, ?_, ?_⟩
  · rw [IsSmoothUpToBoundary, he]
    exact contMDiffOn_const
  · exact convergesExponentially_congr (convergesExponentially_const x) (R₀ := 0)
      fun p _ => by simp [stripForm, he]
  · exact convergesExponentially_congr (convergesExponentially_const x) (R₀ := 0)
      fun p _ => by simp [stripForm, he]

/-- The source's form: a disk that is smooth up to the boundary is smooth on the closed strip. -/
theorem contMDiffOn_stripForm {u : C(closedBall (0 : ℂ) 1, X)} (h : IsSmoothUpToBoundary I u) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hE : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → cexp (π * Complex.I * w) + Complex.I ≠ 0 :=
    fun w h0 h1 => HeegaardFloer.exp_pi_I_mul_add_I_ne_zero h0 h1
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => HeegaardFloer.stripMap (p.1 + p.2 * Complex.I))
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => cexp (π * Complex.I * (p.1 + p.2 * Complex.I)) :=
      ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))).cexp)
    intro p hp
    unfold HeegaardFloer.stripMap
    have h0 := hE (p.1 + p.2 * Complex.I) (by simpa using hp.1.1) (by simpa using hp.1.2)
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
        cexp (π * Complex.I * (p.1 + p.2 * Complex.I)) + Complex.I) p :=
      hl.contDiffAt.add contDiffAt_const
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
        -Complex.I * (cexp (π * Complex.I * (p.1 + p.2 * Complex.I)) - Complex.I)) p :=
      contDiffAt_const.mul (hl.contDiffAt.sub contDiffAt_const)
    exact (h2.mul (h1.inv h0)).contDiffWithinAt
  refine ContMDiffOn.comp h hs.contMDiffOn fun p hp => ?_
  have h0 : (0 : ℝ) ≤ (p.1 + p.2 * Complex.I : ℂ).re := by simpa using hp.1.1
  have h1 : (p.1 + p.2 * Complex.I : ℂ).re ≤ 1 := by simpa using hp.1.2
  refine ⟨mem_closedBall_zero_iff.2 (HeegaardFloer.norm_stripMap_le h0 h1), ?_⟩
  rintro (hi | hi)
  · have := HeegaardFloer.one_sub_normSq_stripMap (hE _ h0 h1)
    have h2 := HeegaardFloer.halfPlanePoint_stripMap (hE _ h0 h1)
    rw [show HeegaardFloer.stripMap (p.1 + p.2 * Complex.I) = Complex.I from hi] at h2
    exact Complex.exp_ne_zero _ (h2.symm.trans (by simp [HeegaardFloer.halfPlanePoint]))
  · exact HeegaardFloer.stripMap_ne_neg_I (hE _ h0 h1) hi

end Manifold

section Invariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]

/-- The convergence is kept by every map that is smooth near the limit. -/
theorem convergesExponentially_comp {f : ℝ × ℝ → X} {x : X} {g : X → Y} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g U)
    (h : ConvergesExponentially 𝓘(ℝ, E) f x) :
    ConvergesExponentially 𝓘(ℝ, F) (g ∘ f) (g x) := by
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  set ψ := extChartAt 𝓘(ℝ, F) (g x) with hψ
  set U' : Set X := U ∩ g ⁻¹' ψ.source with hU'
  have hU'o : IsOpen U' := hg.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  set W : Set E := φ.target ∩ φ.symm ⁻¹' U' with hW
  have hWo : IsOpen W :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU'o
  have ha : φ x ∈ W := ⟨mem_extChartAt_target x, by
    show φ.symm (φ x) ∈ U'
    rw [φ.left_inv (mem_extChartAt_source x)]
    exact ⟨hx, mem_extChartAt_source (g x)⟩⟩
  have hG : ContDiffOn ℝ ∞ (ψ ∘ g ∘ φ.symm) W :=
    (contMDiffOn_iff.1 hg).2 x (g x)
  set W₀ : Set E := (fun y => φ x + y) ⁻¹' W with hW₀
  have hW₀o : IsOpen W₀ := hWo.preimage (continuous_const.add continuous_id)
  set G : E → F := fun y => ψ (g (φ.symm (φ x + y))) - ψ (g x) with hGdef
  have hG' : ContDiffOn ℝ ∞ G W₀ :=
    (hG.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => hy).sub contDiffOn_const
  have hG0 : G 0 = 0 := by simp [hGdef, hφ]
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hW₀o.mem_nhds (show (0 : E) ∈ W₀ by simpa [hW₀] using ha))
  obtain ⟨δ₀, hδ₀, R₀, -, -, -, hd₀⟩ := exists_bounds_of_le h 0
  obtain ⟨C₀, hC₀⟩ := hd₀ 0
  have h0 : Tendsto (fun t => C₀ * Real.exp (-δ₀ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ₀))).const_mul C₀
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds hr))
  obtain ⟨δ, hδ, R, hR, hm, hs, hd⟩ :=
    exists_bounds_of_le h (max 0 (max T R₀))
  have hh : MapsTo (fun p => φ (f p) - φ x) (halfStrip R) (closedBall (0 : E) r) := by
    intro p hp
    have hT' : T ≤ p.2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hR.trans hp.2)
    have hR₀ : R₀ ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
    rw [mem_closedBall_zero_iff]
    refine le_trans ?_ (hT p.2 hT').le
    have hb := hC₀ p (halfStrip_subset hR₀ hp)
    rw [norm_iteratedFDerivWithin_zero] at hb
    exact hb
  have hback : ∀ p ∈ halfStrip R, φ.symm (φ x + (φ (f p) - φ x)) = f p := fun p hp => by
    rw [add_sub_cancel, φ.left_inv (hm hp)]
  refine ⟨δ, hδ, R, fun p hp => ?_, ?_, fun n => ?_⟩
  · have : φ x + (φ (f p) - φ x) ∈ W := hrW (hh hp)
    have h2 := this.2
    rw [mem_preimage, hback p hp] at h2
    exact h2.2
  · refine ((hG.comp hs fun p hp => ?_).congr fun p hp => ?_)
    · have h3 := hrW (hh hp)
      rwa [hW₀, mem_preimage, add_sub_cancel] at h3
    · simp only [Function.comp_apply, hψ]
      rw [φ.left_inv (hm hp)]
  · obtain ⟨C, hC⟩ := expDecay_comp hW₀o hrW hG' hG0 hr.le hδ.le
      (le_trans (le_max_left _ _) hR) (hs.sub contDiffOn_const) hh hd n
    refine ⟨C, fun p hp => ?_⟩
    rw [iteratedFDerivWithin_congr (f := G ∘ fun q => φ (f q) - φ x) (fun q hq => ?_) hp]
    · exact hC p hp
    · simp only [hGdef, Function.comp_apply, hψ]
      rw [add_sub_cancel, φ.left_inv (hm hq)]

/-- The chart at the limit is no choice: the convergence says the same in every chart of the
maximal atlas there. -/
theorem convergesExponentially_iff_chart {f : ℝ × ℝ → X} {x : X} (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (hx : x ∈ c.source) :
    ConvergesExponentially 𝓘(ℝ, E) f x ↔
      ConvergesExponentially 𝓘(ℝ, E) (c ∘ f) (c x) ∧
        ∃ R, MapsTo f (halfStrip R) c.source := by
  constructor
  · intro h
    refine ⟨convergesExponentially_comp c.open_source hx (contMDiffOn_of_mem_maximalAtlas hc) h, ?_⟩
    set φ := extChartAt 𝓘(ℝ, E) x with hφ
    have hS : IsOpen (φ.target ∩ φ.symm ⁻¹' c.source) :=
      (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
        c.open_source
    have hxS : φ x ∈ φ.target ∩ φ.symm ⁻¹' c.source := ⟨mem_extChartAt_target x, by
      show φ.symm (φ x) ∈ c.source
      rwa [φ.left_inv (mem_extChartAt_source x)]⟩
    obtain ⟨r, hr, hrS⟩ := Metric.nhds_basis_ball.mem_iff.1 (hS.mem_nhds hxS)
    obtain ⟨δ, hδ, R, hm, -, hd⟩ := h
    obtain ⟨C, hC⟩ := hd 0
    have h0 : Tendsto (fun t => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds hr))
    refine ⟨max R T, fun p hp => ?_⟩
    have hp' : p ∈ halfStrip R := halfStrip_subset (le_max_left _ _) hp
    have : φ (f p) ∈ ball (φ x) r := by
      rw [mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ?_ (hT p.2 (le_trans (le_max_right _ _) hp.2))
      have hb := hC p hp'
      rw [norm_iteratedFDerivWithin_zero] at hb
      exact hb
    have h2 := (hrS this).2
    rwa [mem_preimage, φ.left_inv (hm hp')] at h2
  · rintro ⟨h, R, hR⟩
    have h2 := convergesExponentially_comp c.open_target (c.map_source hx)
      (contMDiffOn_symm_of_mem_maximalAtlas hc) h
    rw [c.left_inv hx] at h2
    exact convergesExponentially_congr h2 (R₀ := R) fun p hp => (c.left_inv (hR hp)).symm

end Invariance

/-! ### Examples -/

/-- The exponential `exp (± iπ s - π t)` on the strip. -/
noncomputable def expForm (a : ℂ) (p : ℝ × ℝ) : ℂ :=
  cexp ((p.1 : ℂ) * a - (p.2 : ℂ) * π)

/-- The exponential of a linear map whose real part falls at a positive rate converges exponentially
to zero. -/
theorem convergesExponentially_cexp_comp (L : ℝ × ℝ →L[ℝ] ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ p : ℝ × ℝ, ‖cexp (L p)‖ = Real.exp (-δ * p.2)) :
    ConvergesExponentially 𝓘(ℝ, ℂ) (cexp ∘ L) 0 := by
  rw [convergesExponentially_model_iff]
  refine ⟨δ, hδ, 0, ?_, fun n => ⟨n.factorial * (max ‖L‖ 1) ^ n, fun p hp => ?_⟩⟩
  · exact (Complex.contDiff_exp.comp L.contDiff).contDiffOn
  · simp only [sub_zero]
    have hg : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i cexp univ (L p)‖ ≤ ‖cexp (L p)‖ := by
      intro i _
      rw [iteratedFDerivWithin_univ,
        ← ((Complex.contDiff_exp (𝕜 := ℂ) (n := i)).contDiffAt
          (x := L p)).restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
        ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
    have hf : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDerivWithin ℝ i L (halfStrip 0) p‖ ≤ (max ‖L‖ 1) ^ i := by
      intro i hi _
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_halfStrip 0) L.contDiff.contDiffAt
        hp, ← norm_iteratedFDeriv_fderiv]
      rw [show fderiv ℝ L = fun _ => L from funext fun q => L.fderiv]
      rcases j with - | j
      · simp
      · rw [iteratedFDeriv_succ_const]
        simp
    refine (norm_iteratedFDerivWithin_comp_le (N := ∞) Complex.contDiff_exp.contDiffOn
      L.contDiff.contDiffOn (by exact_mod_cast le_top) uniqueDiffOn_univ (uniqueDiffOn_halfStrip 0)
      (mapsTo_univ _ _) hp hg hf).trans_eq ?_
    rw [hnorm]
    ring

/-- The map `exp (s a - π t)` converges exponentially to zero when `a` is purely imaginary. -/
theorem convergesExponentially_expForm {a : ℂ} (ha : a.re = 0) :
    ConvergesExponentially 𝓘(ℝ, ℂ) (expForm a) 0 := by
  set L : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (π : ℂ) with hL
  have heq : expForm a = cexp ∘ L := by
    funext p
    simp [expForm, hL]
  have hnorm : ∀ p : ℝ × ℝ, ‖cexp (L p)‖ = Real.exp (-π * p.2) := fun p => by
    rw [Complex.norm_exp]
    congr 1
    simp [hL, ha]
    ring
  rw [heq]
  exact convergesExponentially_cexp_comp L Real.pi_pos hnorm

/-- The exponential with half the rate. -/
noncomputable def halfExpForm (a : ℂ) (p : ℝ × ℝ) : ℂ :=
  expForm a ((1 / 2 : ℝ) • p)

/-- The exponential with half the rate converges exponentially to zero as well. -/
theorem convergesExponentially_halfExp {a : ℂ} (ha : a.re = 0) :
    ConvergesExponentially 𝓘(ℝ, ℂ) (halfExpForm a) 0 := by
  set L : ℝ × ℝ →L[ℝ] ℂ := (1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (π : ℂ)) with hL
  have heq : halfExpForm a = cexp ∘ L := by
    funext p
    simp [halfExpForm, expForm, hL]
    ring_nf
  have hnorm : ∀ p : ℝ × ℝ, ‖cexp (L p)‖ = Real.exp (-(π / 2) * p.2) := fun p => by
    rw [Complex.norm_exp]
    congr 1
    simp [hL, ha]
    ring
  rw [heq]
  exact convergesExponentially_cexp_comp L (by positivity) hnorm

/-- The exponential `exp (iπ w / 2)` of a point of the closed strip lies in the closed first
quadrant. -/
theorem quadrant_halfExp {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    0 ≤ (cexp (π * Complex.I * w / 2)).re ∧ 0 ≤ (cexp (π * Complex.I * w / 2)).im := by
  have him : (π * Complex.I * w / 2).im = π * w.re / 2 := by simp
  have hpi := Real.pi_pos
  rw [Complex.exp_re, Complex.exp_im, him]
  exact ⟨mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith, by nlinarith⟩),
    mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
      (by nlinarith))⟩

/-- On the closed strip the bigon is `(1 + i ε) / (1 - i ε)` for `ε = exp (iπ w / 2)`. -/
theorem bigonMap_stripMap {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    HeegaardFloer.bigonMap (HeegaardFloer.stripMap w) =
      (1 + Complex.I * cexp (π * Complex.I * w / 2)) /
        (1 - Complex.I * cexp (π * Complex.I * w / 2)) := by
  obtain ⟨ε, hε⟩ : ∃ ε, cexp (π * Complex.I * w / 2) = ε := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, cexp (π * Complex.I * w) = e := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, HeegaardFloer.stripMap w = z := ⟨_, rfl⟩
  have hεsq : ε ^ 2 = e := by
    rw [← hε, ← he, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hE : e + Complex.I ≠ 0 := he ▸ HeegaardFloer.exp_pi_I_mul_add_I_ne_zero h0 h1
  have hz' : z * (e + Complex.I) = -Complex.I * (e - Complex.I) := by
    rw [← hz, HeegaardFloer.stripMap, he, div_mul_cancel₀ _ hE]
  have hzn : ‖z‖ ≤ 1 := hz ▸ HeegaardFloer.norm_stripMap_le h0 h1
  have hzI : -1 ≤ z.im ∧ z.im ≤ 1 := abs_le.1 ((Complex.abs_im_le_norm z).trans hzn)
  obtain ⟨P, hP⟩ : ∃ P, (z + Complex.I) ^ (2⁻¹ : ℂ) = P := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, (1 + Complex.I * z) ^ (2⁻¹ : ℂ) = R := ⟨_, rfl⟩
  have hP2 : P ^ 2 = z + Complex.I := by rw [← hP]; exact cpow_ofNat_inv_pow _ 2
  have hR2 : R ^ 2 = 1 + Complex.I * z := by rw [← hR]; exact cpow_ofNat_inv_pow _ 2
  have hmid : (P * ε) ^ 2 + R ^ 2 = 0 := by
    rw [mul_pow, hP2, hεsq, hR2]
    linear_combination hz' + Complex.I_mul_I
  have hR0 : 0 < R.re := by
    have hne : (1 + Complex.I * z) ≠ 0 := by
      intro h
      have h2 : z = Complex.I := by linear_combination -Complex.I * h + z * Complex.I_mul_I
      rw [h2] at hz'
      have h3 : e = 0 := by linear_combination (-Complex.I / 2) * hz' + e * Complex.I_mul_I
      exact Complex.exp_ne_zero _ (he.trans h3)
    rw [← hR, Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
    have h2 : (Complex.log (1 + Complex.I * z) * 2⁻¹).im = Complex.arg (1 + Complex.I * z) / 2 := by
      simp [Complex.log_im]
      ring
    rw [h2]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [Complex.neg_pi_lt_arg (1 + Complex.I * z), Real.pi_pos]
    · have := Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (1 + Complex.I * z).re by
        simp; linarith [hzI.2])
      linarith [(abs_le.1 this).2, Real.pi_pos]
  have hPq : 0 ≤ P.re ∧ 0 ≤ P.im := by
    by_cases hne : z + Complex.I = 0
    · rw [← hP, hne]
      simp
    rw [← hP, Complex.cpow_def_of_ne_zero hne, Complex.exp_re, Complex.exp_im]
    have h2 : (Complex.log (z + Complex.I) * 2⁻¹).im = Complex.arg (z + Complex.I) / 2 := by
      simp [Complex.log_im]
      ring
    have ha : 0 ≤ Complex.arg (z + Complex.I) :=
      Complex.arg_nonneg_iff.2 (by simp; linarith [hzI.1])
    have hb := Complex.arg_le_pi (z + Complex.I)
    rw [h2]
    exact ⟨mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos], by linarith⟩),
      mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_pos]))⟩
  have hq := quadrant_halfExp h0 h1
  rw [hε] at hq
  have hfac : (P * ε - Complex.I * R) * (P * ε + Complex.I * R) = 0 := by
    linear_combination hmid - R ^ 2 * Complex.I_mul_I
  have hPε : P * ε = Complex.I * R := by
    rcases mul_eq_zero.1 hfac with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have h2 := congrArg Complex.im h
      simp at h2
      nlinarith [mul_nonneg hPq.1 hq.2, mul_nonneg hPq.2 hq.1]
  have hRP : R = -Complex.I * ε * P := by
    linear_combination Complex.I * hPε + R * Complex.I_mul_I
  have hR0' : R ≠ 0 := fun h => by simp [h] at hR0
  have hP0 : P ≠ 0 := fun h => hR0' (by rw [hRP, h, mul_zero])
  rw [hε, hz, HeegaardFloer.bigonMap, hP, hR, hRP,
    show P - -Complex.I * ε * P = (1 + Complex.I * ε) * P by ring,
    show P + -Complex.I * ε * P = (1 - Complex.I * ε) * P by ring, mul_div_mul_right _ _ hP0]

/-- On the strip the bigon disk is the bigon map. -/
theorem stripForm_bigonDisk {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    stripForm HeegaardFloer.bigonDisk p =
      HeegaardFloer.bigonMap (HeegaardFloer.stripMap (p.1 + p.2 * Complex.I)) := by
  rw [stripForm, HeegaardFloer.ModuliSanity.diskExtension_of_mem]
  · rfl
  · exact mem_closedBall_zero_iff.2
      (HeegaardFloer.norm_stripMap_le (by simpa using hp.1) (by simpa using hp.2))

/-- Example of the source's kind: the holomorphic bigon between the real axis and the unit circle,
from the crossing `-1` to the crossing `1`, is smooth up to the boundary away from its corners and
converges exponentially to them at the ends of the strip. -/
theorem bigonDisk_regular :
    IsSmoothUpToBoundary 𝓘(ℝ, ℂ) HeegaardFloer.bigonDisk ∧
      HasExponentialEnds 𝓘(ℝ, ℂ) HeegaardFloer.bigonDisk (-1) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ContMDiffOn.congr (f := HeegaardFloer.bigonMap) ?_ fun z hz => ?_
    · refine ContDiffOn.contMDiffOn fun z hz => ContDiffAt.contDiffWithinAt ?_
      have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
      have him := abs_le.1 ((Complex.abs_im_le_norm z).trans hn)
      have key : ∀ x : ℂ, ‖x‖ ≤ 1 → x.im = 1 → x = Complex.I := by
        intro x hx hi
        have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        rw [Complex.sq_norm, Complex.normSq_apply, hi] at hsq
        exact Complex.ext (by simp; nlinarith) (by simpa using hi)
      have hs1 : z + Complex.I ∈ slitPlane := by
        refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
        intro h
        refine hz.2 (Or.inr ?_)
        have h2 := key (-z) (by simpa using hn) (by simp at h ⊢; linarith)
        rw [mem_singleton_iff, ← h2, neg_neg]
      have hs2 : 1 + Complex.I * z ∈ slitPlane := by
        refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
        rcases lt_or_eq_of_le him.2 with h | h
        · simp
          linarith
        · exact absurd (Or.inl (key z hn h)) hz.2
      have hc : ∀ {x : ℂ}, x ∈ slitPlane → ContDiffAt ℝ ∞ (fun y : ℂ => y ^ (2⁻¹ : ℂ)) x := by
        intro x hx
        have hd : DifferentiableOn ℂ (fun y : ℂ => y ^ (2⁻¹ : ℂ)) slitPlane := fun y hy =>
          (differentiableAt_id.cpow_const hy).differentiableWithinAt
        exact ((hd.contDiffOn isOpen_slitPlane).contDiffAt
          (isOpen_slitPlane.mem_nhds hx)).restrict_scalars ℝ
      have hP := (hc hs1).comp z (contDiffAt_id.add contDiffAt_const)
      have hR := (hc hs2).comp z (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
      exact (hP.sub hR).mul ((hP.add hR).inv (HeegaardFloer.bigonMap_denom_ne_zero z))
    · rw [HeegaardFloer.ModuliSanity.diskExtension_of_mem _ hz.1]
      rfl
  · set Φ : ℂ → ℂ := fun ζ => (ζ + Complex.I) / (ζ - Complex.I) with hΦ
    have h1 : ContDiff ℝ ∞ fun ζ : ℂ => ζ - Complex.I := contDiff_id.sub contDiff_const
    have h2 : ContDiff ℝ ∞ fun ζ : ℂ => ζ + Complex.I := contDiff_id.add contDiff_const
    have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ {ζ : ℂ | ζ - Complex.I ≠ 0} :=
      ((h2.contDiffOn.mul (h1.contDiffOn.inv fun z hz => hz)).congr
        fun z _ => by simp [hΦ, div_eq_mul_inv]).contMDiffOn
    have h := convergesExponentially_comp (isOpen_ne.preimage (h1.continuous))
      (show (0 : ℂ) ∈ {ζ : ℂ | ζ - Complex.I ≠ 0} by simp) hs
      (convergesExponentially_halfExp (a := -(π * Complex.I)) (by simp))
    rw [show Φ 0 = -1 by simp [hΦ]] at h
    refine convergesExponentially_congr h (R₀ := 0) fun p hp => ?_
    rw [stripForm_bigonDisk (p := (p.1, -p.2)) hp.1,
      bigonMap_stripMap (by simpa using hp.1.1) (by simpa using hp.1.2), Function.comp_apply, hΦ]
    simp only
    have he : halfExpForm (-(π * Complex.I)) p =
        (cexp (π * Complex.I * ((p.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * Complex.I) / 2))⁻¹ := by
      rw [halfExpForm, expForm, ← Complex.exp_neg]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      congr 1
      push_cast
      linear_combination -((π : ℂ) * (p.2 : ℂ) / 2) * Complex.I_mul_I
    rw [he]
    have hne := Complex.exp_ne_zero
      (π * Complex.I * ((p.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * Complex.I) / 2)
    generalize cexp (π * Complex.I * ((p.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * Complex.I) / 2) = ε at hne
    rw [show ε⁻¹ + Complex.I = (1 + Complex.I * ε) / ε by field_simp,
      show ε⁻¹ - Complex.I = (1 - Complex.I * ε) / ε by field_simp,
      div_div_div_cancel_right₀ hne]
  · set Φ : ℂ → ℂ := fun ζ => (1 + Complex.I * ζ) / (1 - Complex.I * ζ) with hΦ
    have h1 : ContDiff ℝ ∞ fun ζ : ℂ => 1 - Complex.I * ζ :=
      contDiff_const.sub (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ ∞ fun ζ : ℂ => 1 + Complex.I * ζ :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ {ζ : ℂ | 1 - Complex.I * ζ ≠ 0} :=
      ((h2.contDiffOn.mul (h1.contDiffOn.inv fun z hz => hz)).congr
        fun z _ => by simp [hΦ, div_eq_mul_inv]).contMDiffOn
    have h := convergesExponentially_comp (isOpen_ne.preimage (h1.continuous))
      (show (0 : ℂ) ∈ {ζ : ℂ | 1 - Complex.I * ζ ≠ 0} by simp) hs
      (convergesExponentially_halfExp (a := π * Complex.I) (by simp))
    rw [show Φ 0 = 1 by simp [hΦ]] at h
    refine convergesExponentially_congr h (R₀ := 0) fun p hp => ?_
    rw [stripForm_bigonDisk hp.1,
      bigonMap_stripMap (by simpa using hp.1.1) (by simpa using hp.1.2), Function.comp_apply, hΦ]
    simp only
    have he : halfExpForm (π * Complex.I) p =
        cexp (π * Complex.I * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / 2) := by
      rw [halfExpForm, expForm]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      congr 1
      push_cast
      linear_combination -((π : ℂ) * (p.2 : ℂ) / 2) * Complex.I_mul_I
    rw [he]

/-- On the strip the inclusion of the disk is the map of the strip onto the disk. -/
theorem stripForm_incl {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    stripForm HeegaardFloer.ModelDisk.incl p = HeegaardFloer.stripMap (p.1 + p.2 * Complex.I) := by
  rw [stripForm, HeegaardFloer.ModuliSanity.diskExtension_of_mem]
  · rfl
  · exact mem_closedBall_zero_iff.2
      (HeegaardFloer.norm_stripMap_le (by simpa using hp.1) (by simpa using hp.2))

/-- The inclusion of the disk has exponential ends `-i` and `i`. -/
theorem hasExponentialEnds_incl :
    HasExponentialEnds 𝓘(ℝ, ℂ) HeegaardFloer.ModelDisk.incl (-Complex.I) Complex.I := by
  constructor
  · set Φ : ℂ → ℂ := fun z => -Complex.I * (1 - Complex.I * z) / (1 + Complex.I * z) with hΦ
    have hU : IsOpen {z : ℂ | 1 + Complex.I * z ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have h1 : ContDiff ℝ ∞ fun z : ℂ => 1 + Complex.I * z :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ ∞ fun z : ℂ => -Complex.I * (1 - Complex.I * z) :=
      contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id))
    have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ {z : ℂ | 1 + Complex.I * z ≠ 0} :=
      ((h2.contDiffOn.mul (h1.contDiffOn.inv fun z hz => hz)).congr
        fun z _ => by simp [hΦ, div_eq_mul_inv]).contMDiffOn
    have h := convergesExponentially_comp hU (show (0 : ℂ) ∈ _ by simp) hs
      (convergesExponentially_expForm (a := -(π * Complex.I)) (by simp))
    rw [show Φ 0 = -Complex.I by simp [hΦ]] at h
    refine convergesExponentially_congr h (R₀ := 0) fun p hp => ?_
    rw [stripForm_incl (p := (p.1, -p.2)) hp.1, HeegaardFloer.stripMap, Function.comp_apply, hΦ]
    have he : cexp (π * Complex.I * ((p.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * Complex.I)) =
        (expForm (-(π * Complex.I)) p)⁻¹ := by
      rw [expForm, ← Complex.exp_neg]
      congr 1
      push_cast
      linear_combination -(π : ℂ) * (p.2 : ℂ) * Complex.I_mul_I
    simp only
    rw [he]
    have hne : expForm (-(π * Complex.I)) p ≠ 0 := Complex.exp_ne_zero _
    generalize expForm (-(π * Complex.I)) p = e at hne
    have e1 : e⁻¹ - Complex.I = (1 - Complex.I * e) / e := by
      field_simp
    have e2 : e⁻¹ + Complex.I = (1 + Complex.I * e) / e := by
      field_simp
    rw [e1, e2, mul_div_assoc', div_div_div_cancel_right₀ hne]
  · set Φ : ℂ → ℂ := fun z => -Complex.I * (z - Complex.I) / (z + Complex.I) with hΦ
    have hU : IsOpen {z : ℂ | z + Complex.I ≠ 0} :=
      isOpen_ne.preimage (continuous_id.add continuous_const)
    have h1 : ContDiff ℝ ∞ fun z : ℂ => z + Complex.I := contDiff_id.add contDiff_const
    have h2 : ContDiff ℝ ∞ fun z : ℂ => -Complex.I * (z - Complex.I) :=
      contDiff_const.mul (contDiff_id.sub contDiff_const)
    have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ {z : ℂ | z + Complex.I ≠ 0} :=
      ((h2.contDiffOn.mul (h1.contDiffOn.inv fun z hz => hz)).congr
        fun z _ => by simp [hΦ, div_eq_mul_inv]).contMDiffOn
    have h := convergesExponentially_comp hU (show (0 : ℂ) ∈ _ by simp) hs
      (convergesExponentially_expForm (a := π * Complex.I) (by simp))
    rw [show Φ 0 = Complex.I by simp [hΦ]] at h
    refine convergesExponentially_congr h (R₀ := 0) fun p hp => ?_
    rw [stripForm_incl hp.1, HeegaardFloer.stripMap, Function.comp_apply, hΦ]
    have he : cexp (π * Complex.I * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =
        expForm (π * Complex.I) p := by
      rw [expForm]
      congr 1
      linear_combination (π : ℂ) * (p.2 : ℂ) * Complex.I_mul_I
    rw [he]

/-- The inclusion of the disk is smooth up to the boundary. -/
theorem isSmoothUpToBoundary_incl : IsSmoothUpToBoundary 𝓘(ℝ, ℂ) HeegaardFloer.ModelDisk.incl := by
  refine contMDiffOn_id.congr fun z hz => ?_
  rw [HeegaardFloer.ModuliSanity.diskExtension_of_mem _ hz.1]
  rfl

/-- The direction matters: the inclusion has not the ends `i` and `-i`. -/
theorem not_hasExponentialEnds_incl :
    ¬ HasExponentialEnds 𝓘(ℝ, ℂ) HeegaardFloer.ModelDisk.incl Complex.I (-Complex.I) := fun h => by
  have h1 : (-Complex.I : ℂ) = Complex.I := (eq_of_hasExponentialEnds h).1
  have h2 := congrArg Complex.im h1
  simp at h2
  linarith

/-- The limit is subtracted: the constant map `1` converges exponentially to `1`. -/
theorem convergesExponentially_one : ConvergesExponentially 𝓘(ℝ, ℝ) (fun _ => (1 : ℝ)) 1 :=
  convergesExponentially_const 1

/-- The limit is forced: the constant map `0` does not converge exponentially to `1`. -/
theorem not_convergesExponentially_zero_one :
    ¬ ConvergesExponentially 𝓘(ℝ, ℝ) (fun _ => (0 : ℝ)) 1 := fun h =>
  zero_ne_one (convergesExponentially_unique (convergesExponentially_const 0) h)

/-- Only a positive rate counts: `1 / (1 + t)` does not converge exponentially to zero. -/
theorem not_convergesExponentially_inv :
    ¬ ConvergesExponentially 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => (1 + p.2)⁻¹) 0 := by
  rw [convergesExponentially_model_iff]
  rintro ⟨δ, hδ, R, -, hd⟩
  obtain ⟨C, hC⟩ := hd 0
  have h1 : Tendsto (fun t : ℝ => C * (t * Real.exp (-δ * t) + Real.exp (-δ * t))) atTop (𝓝 0) := by
    have hA := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ
    have hB := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))
    simpa using (hA.add hB).const_mul C
  obtain ⟨t, ht0, htR, ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_ge_atTop R).and (h1.eventually (gt_mem_nhds one_pos)))).exists
  have hb := hC (0, t) ⟨⟨le_rfl, zero_le_one⟩, htR⟩
  rw [norm_iteratedFDerivWithin_zero, sub_zero, Real.norm_of_nonneg (by positivity)] at hb
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at hb
  nlinarith

/-- All derivatives count: `e^{-t} sin (e^{3t})` does not converge exponentially to zero. -/
theorem not_convergesExponentially_oscillation :
    ¬ ConvergesExponentially 𝓘(ℝ, ℝ)
      (fun p : ℝ × ℝ => Real.exp (-p.2) * Real.sin (Real.exp (3 * p.2))) 0 := by
  rw [convergesExponentially_model_iff]
  rintro ⟨δ, hδ, R, -, hd⟩
  obtain ⟨C, hC⟩ := hd 1
  obtain ⟨m, hm⟩ := exists_nat_gt (max (Real.exp (3 * R)) (max 1 (C ^ 2)))
  set E₀ : ℝ := (m : ℝ) * (2 * π) with hE₀
  have hπ : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hEm : (m : ℝ) ≤ E₀ := le_mul_of_one_le_right hm0 hπ
  have hEpos : 0 < E₀ :=
    lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) ((le_max_left _ _).trans hm.le)) hEm
  set t : ℝ := Real.log E₀ / 3 with ht
  have he : Real.exp (3 * t) = E₀ := by
    rw [ht, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.exp_log hEpos]
  have htR : R ≤ t := by
    have h1 : Real.exp (3 * R) ≤ Real.exp (3 * t) :=
      he ▸ ((le_max_left _ _).trans hm.le).trans hEm
    linarith [Real.exp_le_exp.1 h1]
  have ht0 : 0 ≤ t := by
    have h1 : Real.exp 0 ≤ Real.exp (3 * t) := by
      rw [he, Real.exp_zero]
      exact (((le_max_left _ _).trans (le_max_right _ _)).trans hm.le).trans hEm
    linarith [Real.exp_le_exp.1 h1]
  have hp : ((0 : ℝ), t) ∈ halfStrip R := ⟨⟨le_rfl, zero_le_one⟩, htR⟩
  set f : ℝ × ℝ → ℝ := fun p => Real.exp (-p.2) * Real.sin (Real.exp (3 * p.2)) with hf
  have hfd : DifferentiableAt ℝ f (0, t) := by
    rw [hf]
    fun_prop
  have hline : HasDerivAt (fun r : ℝ => f (0, r)) (fderiv ℝ f (0, t) ((0 : ℝ), (1 : ℝ))) t :=
    hfd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
  have hval : HasDerivAt (fun r : ℝ => f (0, r))
      (-Real.exp (-t) * Real.sin (Real.exp (3 * t)) +
        Real.exp (-t) * (Real.cos (Real.exp (3 * t)) * (Real.exp (3 * t) * 3))) t := by
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (3 * r)) (Real.exp (3 * t) * 3) t := by
      simpa using ((hasDerivAt_id t).const_mul 3).exp
    exact h1.mul h2.sin
  have hv := hline.unique hval
  have hcos : Real.cos E₀ = 1 := Real.cos_nat_mul_two_pi m
  have hsin : Real.sin E₀ = 0 := by
    rw [hE₀, show (m : ℝ) * (2 * π) = ((2 * m : ℕ) : ℝ) * π by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  rw [he, hsin, hcos, mul_zero, zero_add, one_mul] at hv
  have hb := hC _ hp
  simp only [sub_zero] at hb
  rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_halfStrip R _ hp),
    hfd.fderivWithin (uniqueDiffOn_halfStrip R _ hp)] at hb
  have hop := (fderiv ℝ f (0, t)).le_opNorm ((0 : ℝ), (1 : ℝ))
  rw [hv] at hop
  have hn1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [hn1, mul_one] at hop
  have hC' : C * Real.exp (-δ * t) ≤ |C| :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith)))
  have hbig : |C| < Real.exp (-t) * (E₀ * 3) := by
    have hsq : Real.exp (-t) * E₀ = Real.exp t * Real.exp t := by
      rw [← he, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    have h3 : E₀ = Real.exp t * Real.exp t * Real.exp t := by
      rw [← he, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    have hC1 : |C| ^ 2 < E₀ := lt_of_lt_of_le (lt_of_le_of_lt
      ((sq_abs C).le.trans ((le_max_right _ _).trans (le_max_right _ _))) hm) hEm
    have het : 1 ≤ Real.exp t := Real.one_le_exp ht0
    rw [← mul_assoc, hsq]
    by_contra hcon
    have hle : Real.exp t * Real.exp t * 3 ≤ |C| := not_lt.1 hcon
    have h4 := mul_le_mul hle hle (by positivity) (abs_nonneg C)
    nlinarith [mul_le_mul_of_nonneg_left het
      (mul_nonneg (mul_nonneg (Real.exp_pos t).le (Real.exp_pos t).le) (Real.exp_pos t).le)]
  rw [Real.norm_of_nonneg (by positivity)] at hop
  linarith

/-- Only the points `±i` are exempt: the square root of the distance to `i` is smooth up to the
boundary away from them, and is not smooth at `i`. -/
theorem isSmoothUpToBoundary_sqrtDistDisk :
    ∀ u : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z : closedBall (0 : ℂ) 1, u z = √‖(z : ℂ) - Complex.I‖) →
        IsSmoothUpToBoundary 𝓘(ℝ, ℝ) u := by
  intro u hu
  refine ContMDiffOn.congr (f := fun z : ℂ => √‖z - Complex.I‖) ?_ fun z hz => ?_
  · refine ContDiffOn.contMDiffOn fun z hz => ContDiffAt.contDiffWithinAt ?_
    have hne : z - Complex.I ≠ 0 := sub_ne_zero.2 fun h => hz.2 (Or.inl h)
    exact (Real.contDiffAt_sqrt (norm_ne_zero_iff.2 hne)).comp z
      ((contDiffAt_id.sub contDiffAt_const).norm ℝ hne)
  · rw [HeegaardFloer.ModuliSanity.diskExtension_of_mem _ hz.1, hu]

/-- The semicircle `√(1 - (1 - r)²)` has no derivative at `0`. -/
theorem not_differentiableWithinAt_semicircle :
    ¬ DifferentiableWithinAt ℝ (fun r : ℝ => √(1 - (1 - r) ^ 2)) (Icc 0 1) 0 := by
  intro h
  have h1 := h.hasDerivWithinAt
  have hprod := h1.fun_mul h1
  have h0 : √(1 - (1 - (0 : ℝ)) ^ 2) = 0 := by norm_num
  simp only [h0, mul_zero, zero_mul, add_zero] at hprod
  have hsq : HasDerivWithinAt (fun r : ℝ => 1 - (1 - r) ^ 2) 0 (Icc 0 1) 0 := by
    refine hprod.congr (fun r hr => (Real.mul_self_sqrt ?_).symm) (by norm_num)
    nlinarith [hr.1, hr.2]
  have htwo : HasDerivWithinAt (fun r : ℝ => 1 - (1 - r) ^ 2) 2 (Icc 0 1) 0 := by
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_pow 2).const_sub 1
    norm_num at h2
    exact h2.hasDerivWithinAt
  exact two_ne_zero (((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _
    htwo hsq)

/-- The circle counts: `√(1 - |z|²)` is smooth in the open disk and not up to the boundary. -/
theorem not_isSmoothUpToBoundary_semicircleDisk :
    ∀ u : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z : closedBall (0 : ℂ) 1, u z = √(1 - ‖(z : ℂ)‖ ^ 2)) →
        ¬ IsSmoothUpToBoundary 𝓘(ℝ, ℝ) u := by
  intro u hu h
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, ((1 - r : ℝ) : ℂ) ∈
      closedBall (0 : ℂ) 1 \ {Complex.I, -Complex.I} := by
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hr.1, hr.2]
    rintro (h | h) <;>
      · have := congrArg Complex.im h
        simp at this
  have hdiff := (contMDiffOn_iff_contDiffOn.1 h).differentiableOn (by simp) _ (hd 0 ⟨le_rfl,
    zero_le_one⟩)
  have hc : DifferentiableWithinAt ℝ (fun r : ℝ => ((1 - r : ℝ) : ℂ)) (Icc 0 1) 0 := by
    fun_prop
  have hcomp := DifferentiableWithinAt.comp (𝕜 := ℝ) (f := fun r : ℝ => ((1 - r : ℝ) : ℂ)) 0
    hdiff hc hd
  have hval : ∀ r ∈ Icc (0 : ℝ) 1,
      (HeegaardFloer.diskExtension u ∘ fun r : ℝ => ((1 - r : ℝ) : ℂ)) r =
        √(1 - (1 - r) ^ 2) := by
    intro r hr
    rw [Function.comp_apply, HeegaardFloer.ModuliSanity.diskExtension_of_mem _ (hd r hr).1]
    rw [hu]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hroot : DifferentiableWithinAt ℝ (fun r : ℝ => √(1 - (1 - r) ^ 2)) (Icc 0 1) 0 :=
    hcomp.congr (fun r hr => (hval r hr).symm) (hval 0 ⟨le_rfl, zero_le_one⟩).symm
  exact not_differentiableWithinAt_semicircle hroot

end DiskRegularitySanity

end FloerAnalysis
