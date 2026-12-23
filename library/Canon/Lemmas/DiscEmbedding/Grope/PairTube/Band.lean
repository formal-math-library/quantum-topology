import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Canon.Lemmas.Manifold.ImmersionInjOn
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Framed circles in regular periodic maps

A regular map of an open set of `ℂ × ℂ` which repeats after one turn and is injective modulo turns
on a compact band of the first plane is so near the band.  Squeezed, it is a framed circle.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {R : ℂ × ℂ → M} {O : Set (ℂ × ℂ)} {a b : ℝ}

/-- The thin band about `[a, b]` with thin fibres. -/
def band (a b η : ℝ) : Set (ℂ × ℂ) := {p | p.1.im ∈ Ioo (a - η) (b + η) ∧ ‖p.2‖ < η}

/-- One turn of the middle of a band. -/
def bandCore (a b : ℝ) : Set (ℂ × ℂ) :=
  (fun q : ℝ × ℝ => (((q.1 : ℂ) + q.2 * I), (0 : ℂ))) '' (Icc 0 1 ×ˢ Icc a b)

theorem isCompact_bandCore (a b : ℝ) : IsCompact (bandCore a b) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

theorem mem_bandCore {a b : ℝ} {p : ℂ × ℂ} (h : p ∈ bandCore a b) :
    p.2 = 0 ∧ p.1.im ∈ Icc a b := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨rfl, by simpa using hq.2⟩

/-- A point of a band is near one turn of its middle, up to turns. -/
theorem exists_dist_bandCore_lt {a b η : ℝ} (hab : a ≤ b) {p : ℂ × ℂ} (hp : p ∈ band a b η) :
    ∃ n ∈ circlePeriods, ∃ k ∈ bandCore a b, dist (p.1 - n, p.2) k < η := by
  obtain ⟨z, w⟩ := p
  obtain ⟨⟨h1, h2⟩, hw⟩ := hp
  dsimp only at h1 h2 hw
  have hη : 0 < η := (norm_nonneg w).trans_lt hw
  refine ⟨(⌊z.re⌋ : ℂ), mem_circlePeriods.2 ⟨⌊z.re⌋, rfl⟩, _,
    ⟨(Int.fract z.re, max a (min z.im b)), ⟨⟨Int.fract_nonneg z.re, (Int.fract_lt_one z.re).le⟩,
      le_max_left _ _, max_le hab (min_le_right _ _)⟩, rfl⟩, ?_⟩
  rw [show z - (⌊z.re⌋ : ℂ) = ((Int.fract z.re : ℝ) : ℂ) + (z.im : ℂ) * I from
    Complex.ext (by simp [Int.self_sub_floor]) (by simp)]
  rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_add_left, dist_eq_norm, ← sub_mul,
    norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
  refine ⟨⟨?_, ?_⟩, hw⟩ <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- A periodic open set holding the middle of a band holds a thin band. -/
theorem exists_band_subset (hO : IsOpen O)
    (hperO : ∀ p ∈ O, ∀ n ∈ circlePeriods, (p.1 + n, p.2) ∈ O)
    (hline : ∀ z : ℂ, z.im ∈ Icc a b → (z, (0 : ℂ)) ∈ O) (hab : a ≤ b) :
    ∃ η > 0, band a b η ⊆ O := by
  obtain ⟨η, hη, hsub⟩ :=
    (isCompact_bandCore a b).exists_thickening_subset_open hO fun p hp => by
      obtain ⟨z, w⟩ := p
      obtain ⟨rfl, hz⟩ : w = 0 ∧ z.im ∈ Icc a b := mem_bandCore hp
      exact hline z hz
  refine ⟨η, hη, fun p hp => ?_⟩
  obtain ⟨n, hn, k, hk, hkd⟩ := exists_dist_bandCore_lt hab hp
  have := hperO _ (hsub (mem_thickening_iff.2 ⟨k, hk, hkd⟩)) n hn
  rwa [sub_add_cancel] at this

/-- A regular periodic map injective modulo turns on a band is so near it. -/
theorem exists_band_injective [T2Space M] [IsManifold J ∞ M] (hO : IsOpen O)
    (hR : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ R O)
    (hbij : ∀ p ∈ O, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J R p))
    (hperO : ∀ p ∈ O, ∀ n ∈ circlePeriods, (p.1 + n, p.2) ∈ O)
    (hper : ∀ p : ℂ × ℂ, ∀ n ∈ circlePeriods, R (p.1 + n, p.2) = R p)
    (hline : ∀ z : ℂ, z.im ∈ Icc a b → (z, (0 : ℂ)) ∈ O)
    (hinj : ∀ z z' : ℂ, z.im ∈ Icc a b → z'.im ∈ Icc a b → R (z, 0) = R (z', 0) →
      z' - z ∈ circlePeriods) (hab : a ≤ b) :
    ∃ η > 0, band a b η ⊆ O ∧ ∀ p ∈ band a b η, ∀ q ∈ band a b η,
      R p = R q ↔ p.2 = q.2 ∧ q.1 - p.1 ∈ circlePeriods := by
  obtain ⟨η₀, hη₀, hsub⟩ := exists_band_subset hO hperO hline hab
  set K := bandCore a b
  have hK : IsCompact K := isCompact_bandCore a b
  have hKz : ∀ p ∈ K, p.2 = 0 ∧ p.1.im ∈ Icc a b := fun p => mem_bandCore
  set Q : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    {pq | R pq.1 = R pq.2 → pq.1.2 = pq.2.2 ∧ pq.2.1 - pq.1.1 ∈ circlePeriods}
  have hloc : ∀ x ∈ K ×ˢ K, x ∈ interior Q := by
    rintro ⟨⟨z, w⟩, ⟨z', w'⟩⟩ ⟨hp, hq⟩
    obtain ⟨rfl, hz⟩ : w = 0 ∧ z.im ∈ Icc a b := hKz _ hp
    obtain ⟨rfl, hz'⟩ : w' = 0 ∧ z'.im ∈ Icc a b := hKz _ hq
    rw [mem_interior_iff_mem_nhds]
    by_cases he : R (z, 0) = R (z', 0)
    · obtain ⟨N, hN, hNi⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
        ((hR.contMDiffAt (hO.mem_nhds (hline z' hz'))).of_le (by simp)) (hbij _ (hline z' hz')).1
      have hn : z' - z ∈ circlePeriods := hinj z z' hz hz' he
      have hT : Tendsto (fun pq : (ℂ × ℂ) × (ℂ × ℂ) => (pq.1.1 + (z' - z), pq.1.2))
          (𝓝 ((z, 0), (z', 0))) (𝓝 (z', 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [hT hN, continuousAt_snd.preimage_mem_nhds hN] with pq h1 h2 h3
      have h4 := hNi h1 h2 ((hper pq.1 _ hn).trans h3)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h4
      exact ⟨e2, by rw [show pq.2.1 = pq.1.1 + (z' - z) from e1.symm, add_sub_cancel_left]; exact hn⟩
    · have hc : ∀ y : ℂ, y.im ∈ Icc a b → ContinuousAt R (y, 0) := fun y hy =>
        hR.continuousOn.continuousAt (hO.mem_nhds (hline y hy))
      have hcont : ContinuousAt (fun pq : (ℂ × ℂ) × (ℂ × ℂ) => (R pq.1, R pq.2))
          ((z, 0), (z', 0)) :=
        (ContinuousAt.comp (g := R) (f := Prod.fst) (x := ((z, (0 : ℂ)), (z', (0 : ℂ))))
          (hc z hz) continuousAt_fst).prodMk
          (ContinuousAt.comp (g := R) (f := Prod.snd) (x := ((z, (0 : ℂ)), (z', (0 : ℂ))))
            (hc z' hz') continuousAt_snd)
      filter_upwards [hcont.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds he)]
        with pq h1 h2
      exact absurd h2 h1
  obtain ⟨η₁, hη₁, hsub₁⟩ := (hK.prod hK).exists_thickening_subset_open isOpen_interior hloc
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun p hp => hsub ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · linarith [hp.1.1, min_le_left η₀ η₁]
  · linarith [hp.1.2, min_le_left η₀ η₁]
  · exact hp.2.trans_le (min_le_left _ _)
  intro p hp q hq
  refine ⟨fun he => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨n, hn, k, hk, hkd⟩ := exists_dist_bandCore_lt hab hp
    obtain ⟨m, hm, k', hk', hkd'⟩ := exists_dist_bandCore_lt hab hq
    have hin := interior_subset (hsub₁ (mem_thickening_iff.2 ⟨(k, k'), ⟨hk, hk'⟩,
      show dist ((p.1 - n, p.2), (q.1 - m, q.2)) (k, k') < η₁ from max_lt (hkd.trans_le (min_le_right _ _)) (hkd'.trans_le (min_le_right _ _))⟩))
    have hp' := hper (p.1 - n, p.2) n hn
    have hq' := hper (q.1 - m, q.2) m hm
    rw [sub_add_cancel] at hp' hq'
    obtain ⟨h1, h2⟩ := hin (hp'.symm.trans (he.trans hq'))
    refine ⟨h1, ?_⟩
    convert add_mem (sub_mem hm hn) h2 using 1
    ring
  · rw [← hper p _ h2, add_sub_cancel, h1]

/-- A periodic map squeezed into a band of half width `δ` and fibres of radius `η`. -/
def bandCircle (R : ℂ × ℂ → M) (δ η : ℝ) (p : ℂ × ℂ) : M :=
  R ((p.1.re : ℂ) + OpenPartialHomeomorph.univBall (0 : ℝ) δ p.1.im * I,
    OpenPartialHomeomorph.univBall (0 : ℂ) η p.2)

/-- Squeezed into a band on which it is injective modulo turns, a regular periodic map is a framed
circle. -/
theorem isTube_bandCircle {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hO : IsOpen O)
    (hR : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ R O)
    (hbij : ∀ p ∈ O, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J R p))
    (hint : ∀ p ∈ O, R p ∈ J.interior M)
    (hsub : ∀ p : ℂ × ℂ, |p.1.im| < δ → ‖p.2‖ < η → p ∈ O)
    (heq : ∀ p q : ℂ × ℂ, |p.1.im| < δ → ‖p.2‖ < η → |q.1.im| < δ → ‖q.2‖ < η →
      (R p = R q ↔ p.2 = q.2 ∧ q.1 - p.1 ∈ circlePeriods)) :
    IsTube J circlePeriods (bandCircle R δ η) := by
  have hu : ∀ t : ℝ, |OpenPartialHomeomorph.univBall (0 : ℝ) δ t| < δ := fun t => by
    simpa using univBall_mem_ball (0 : ℝ) hδ t
  have hv : ∀ v : ℂ, ‖OpenPartialHomeomorph.univBall (0 : ℂ) η v‖ < η := fun v => by
    simpa using univBall_mem_ball (0 : ℂ) hη v
  set φ : ℂ × ℂ → ℂ × ℂ := fun q =>
    ((q.1.re : ℂ) + OpenPartialHomeomorph.univBall (0 : ℝ) δ q.1.im * I,
      OpenPartialHomeomorph.univBall (0 : ℂ) η q.2)
  refine isTube_comp (φ := φ) hO hR hbij hint ?_ (fun p => ?_)
    (fun p => hsub _ (by simpa [φ] using hu p.1.im) (hv p.2)) fun p q => ?_
  · exact ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_fst)).add
      ((ofRealCLM.contDiff.comp (OpenPartialHomeomorph.contDiff_univBall.comp
        (imCLM.contDiff.comp contDiff_fst))).mul contDiff_const)).prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
  · obtain ⟨L, hL, hinj⟩ := exists_hasFDerivAt_univBall (0 : ℝ) hδ p.1.im
    obtain ⟨L', hL', hinj'⟩ := exists_hasFDerivAt_univBall (0 : ℂ) hη p.2
    have hre : HasFDerivAt (fun q : ℂ × ℂ => ((q.1.re : ℝ) : ℂ))
        (ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p :=
      (ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).hasFDerivAt
    have him := (ofRealCLM.hasFDerivAt.comp p
      (hL.comp p (imCLM.hasFDerivAt.comp p hasFDerivAt_fst))).mul_const I
    refine ⟨_, (hre.add him).prodMk (hL'.comp p hasFDerivAt_snd),
      (injective_iff_map_eq_zero _).2 fun v hv0 => ?_⟩
    rw [Prod.ext_iff] at hv0
    obtain ⟨h1, h2⟩ := hv0
    simp [Complex.ext_iff] at h1
    exact Prod.ext (Complex.ext h1.1 (hinj (by simpa using h1.2))) (hinj' (by simpa using h2))
  · rw [heq _ _ (by simpa [φ] using hu p.1.im) (hv p.2) (by simpa [φ] using hu q.1.im) (hv q.2)]
    simp only [φ, mem_circlePeriods]
    refine and_congr ⟨fun h => univBall_injective _ _ h, fun h => by rw [h]⟩
      (exists_congr fun n => ?_)
    simp only [Complex.ext_iff, intCast_re, intCast_im, sub_re, sub_im, add_re, add_im,
      ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add,
      add_zero]
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · have := univBall_injective (0 : ℝ) δ
        (sub_eq_zero.1 h.symm : OpenPartialHomeomorph.univBall (0 : ℝ) δ q.1.im = _)
      linarith
    · rw [show q.1.im = p.1.im by linarith, sub_self]

end DiscEmbedding.PairTube
