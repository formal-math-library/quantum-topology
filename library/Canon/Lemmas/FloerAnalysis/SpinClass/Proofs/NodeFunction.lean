/-
A function cut by a middle surface which increases along the flow.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.HeightMap
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SelfIndexing
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting

/-!
# The function of a middle surface

A flow with one source and one sink increases a self-indexing function whose level `3 / 2` is the
collar of a middle surface at some smooth time.  Shifting the time in a compact part of the collar
by less than it runs makes this level the middle surface itself.

## Main results

* `FloerAnalysis.SpinClass.exists_function_cut`: the function.
* `FloerAnalysis.SpinClass.exists_function_cut_isMorseChart`: its normal forms at the zeros.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SpinClass

open Canon

/-- A bump on the line, one at zero, whose derivative times `C` is above `-1`. -/
theorem exists_slow_bump (C : ℝ) : ∃ (ρ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ ρ ∧ ρ 0 = 1 ∧
    (∀ t, R ≤ |t| → ρ t = 0) ∧ ∀ t (c : ℝ), |c| ≤ C → 0 < 1 + c * deriv ρ t := by
  set b : ℝ → ℝ := fun t => Real.smoothTransition (2 - t ^ 2) with hb
  have hbs : ContDiff ℝ ∞ b :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_id.pow 2))
  have hb0 : ∀ t, 2 ≤ |t| → b t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])
  have hsupp : HasCompactSupport b := .of_support_subset_isCompact
    (isCompact_Icc (a := -2) (b := 2)) fun t ht => abs_le.1 (not_lt.1 fun h => ht (hb0 t h.le))
  obtain ⟨B, hB⟩ := hsupp.deriv.exists_bound_of_continuous (hbs.continuous_deriv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set K := max C 0 * B + 1
  have hK : 0 < K := by positivity
  refine ⟨fun t => b (t / K), 2 * K, hbs.comp (contDiff_id.div_const _),
    by simp [hb, Real.smoothTransition.one_of_one_le],
    fun t ht => hb0 _ (by rwa [abs_div, abs_of_pos hK, le_div_iff₀ hK]), fun t c hc => ?_⟩
  have hd : HasDerivAt (fun t => b (t / K)) (deriv b (t / K) * (1 / K)) t :=
    ((hbs.differentiable (by simp) _).hasDerivAt).comp t ((hasDerivAt_id t).div_const K)
  rw [hd.deriv]
  have h1 : |c * (deriv b (t / K) * (1 / K))| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / K by positivity),
      ← mul_assoc, ← div_eq_mul_one_div, div_lt_one hK]
    calc |c| * |deriv b (t / K)| ≤ max C 0 * B :=
          mul_le_mul (hc.trans (le_max_left _ _)) (hB _) (abs_nonneg _) (le_max_right _ _)
      _ < K := lt_add_one _
  linarith [(abs_lt.1 h1).1]

variable {M : Canon.ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

include m in
/-- The flow is gradient-like for a self-indexing function, with linear Morse charts at the
zeros. -/
theorem exists_isSelfIndexing_isMorseChart : ∃ f : M.carrier → ℝ, IsSelfIndexing 3 f ∧
    IsGradientLike f H.field ∧
    (∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p ∧ f p = i) ∧
    (∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i) ∧
    ∀ i, ∀ p ∈ H.zeros i, ∃ φ, IsLinearChart H.field p i φ ∧ IsMorseChart f p i φ := by
  obtain ⟨f, hf, hg, hval, hcrit⟩ := m.exists_isSelfIndexing
  refine ⟨f, hf, hg, hval, hcrit, fun i p hp => ?_⟩
  obtain ⟨j, φ, hφ, hl⟩ := hg.2.2 p (hval i p hp).1
  obtain ⟨k, hk, hfk⟩ := hf.2 p (hval i p hp).1
  have hj (l : Fin 3) : morseSign j l = morseSign (min j 3) l := by
    simp [morseSign, l.2]
  simp only [IsMorseChart, hj] at hφ hl
  obtain rfl : min j 3 = k := HasMorseIndex.unique ⟨min_le_right _ _, φ, hφ⟩ hk
  obtain rfl : i = min j 3 := Nat.cast_injective ((hval i p hp).2.symm.trans hfk)
  exact ⟨φ, ⟨hφ.1, hφ.2.1, hφ.2.2.1, hl⟩, hφ⟩

/-- **The function of a middle surface, with linear Morse charts at the zeros.** -/
theorem exists_function_cut_isMorseChart : ∃ f : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ q, H.field q ≠ 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f q (H.field q)) ∧
    (∀ p, f (m.collar (p, 0)) = 3 / 2) ∧
    (∀ x ∈ H.lowGraph ∪ m.collar '' (univ ×ˢ Iio 0), f x < 3 / 2) ∧
    (∀ x ∈ H.highGraph ∪ m.collar '' (univ ×ˢ Ioi 0), 3 / 2 < f x) ∧
    ∀ i, ∀ q ∈ H.zeros i, f q = i ∧ ∃ φ, IsLinearChart H.field q i φ ∧ IsMorseChart f q i φ := by
  obtain ⟨f₀, hf, hg, hval, hcrit, hmorse⟩ := exists_isSelfIndexing_isMorseChart m
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀ := hf.1.1
  obtain ⟨τ, hτ, hlevel⟩ := m.exists_levelTime hf hg hval
  obtain ⟨C, hC⟩ := (isCompact_univ (X := m.surface.carrier)).bddAbove_image
    hτ.continuous.abs.continuousOn
  obtain ⟨ρ, R, hρ, hρ1, hρR, hρd⟩ := exists_slow_bump C
  set σ : m.surface.carrier → ℝ → ℝ := fun p t => t + τ p * ρ t
  set g : m.surface.carrier × ℝ → ℝ := fun z => f₀ (m.collar (z.1, σ z.1 z.2))
  set f : M.carrier → ℝ := extend m.collar g f₀
  have hpos : ∀ q, H.field q ≠ 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ q (H.field q) :=
    fun q hq => hg.2.1 q fun hc => hq (by
      obtain ⟨i, hi⟩ := hcrit q hc
      exact LinearZeroFlow.field_eq_zero hi)
  have hcol : ∀ z, f (m.collar z) = g z := fun z => m.injective.extend_apply g f₀ z
  have hoff : ∀ x ∉ range m.collar, f x = f₀ x := fun x hx => extend_apply' g f₀ x hx
  have hnear : ∀ x ∉ range m.collar, f =ᶠ[𝓝 x] f₀ := by
    intro x hx
    have hev : ∀ᶠ y in 𝓝 x, ∀ p t, m.collar (p, t) = y → R ≤ |t| := by
      rcases m.mem_lowGraph_union_highGraph_iff.2 hx with h | h
      · filter_upwards [m.eventually_lt_of_mem_lowGraph h (-|R|)] with y hy p t ht
        linarith [hy p t ht, neg_le_abs t, le_abs_self R]
      · filter_upwards [m.eventually_lt_of_mem_highGraph h |R|] with y hy p t ht
        linarith [hy p t ht, le_abs_self t, le_abs_self R]
    filter_upwards [hev] with y hy
    by_cases hyr : y ∈ range m.collar
    · obtain ⟨⟨p, t⟩, rfl⟩ := hyr
      rw [hcol]
      simp [g, σ, hρR t (hy p t rfl)]
    · exact hoff y hyr
  have hgs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ g :=
    hfs.comp (m.isLocalDiffeomorph.contMDiff.comp (contMDiff_fst.prodMk
      (contMDiff_snd.add ((hτ.comp contMDiff_fst).mul (hρ.contMDiff.comp contMDiff_snd)))))
  have hfsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := by
    intro x
    by_cases hx : x ∈ range m.collar
    · refine (hgs.contMDiffAt.comp x (m.contMDiffAt_coords hx)).congr_of_eventuallyEq ?_
      filter_upwards [m.isLocalDiffeomorph.isOpen_range.mem_nhds hx] with y hy
      obtain ⟨z, rfl⟩ := hy
      simp [hcol]
    · exact (hfs x).congr_of_eventuallyEq (hnear x hx)
  have hline : ∀ p t, HasDerivAt (fun s => f₀ (m.collar (p, s)))
      (differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ (m.collar (p, t)) (H.field (m.collar (p, t)))) t :=
    fun p t => by
      have h := H.isFlow.hasDerivAt_comp (hfs.mdifferentiable (by simp)) (m.collar (p, 0)) t
      simpa only [m.flow_collar, add_zero] using h
  have hfield : ∀ z, H.field (m.collar z) ≠ 0 := fun z h => by
    obtain ⟨i, hi⟩ := H.exists_mem_zeros _ h
    have := m.flow_collar z.1 z.2 1
    rw [H.flow_zero_eq hi] at this
    exact absurd (congrArg Prod.snd (m.injective this)) (by simp)
  have hσd : ∀ p t, HasDerivAt (σ p) (1 + τ p * deriv ρ t) t := fun p t =>
    (hasDerivAt_id t).add ((hρ.differentiable (by simp) t).hasDerivAt.const_mul _)
  have hder : ∀ p t, HasDerivAt (fun s => g (p, s))
      (differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ (m.collar (p, σ p t)) (H.field (m.collar (p, σ p t))) *
        (1 + τ p * deriv ρ t)) t := fun p t => (hline p (σ p t)).comp t (hσd p t)
  have hdpos : ∀ p t, 0 <
      differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ (m.collar (p, σ p t)) (H.field (m.collar (p, σ p t))) *
        (1 + τ p * deriv ρ t) := fun p t =>
    mul_pos (hpos _ (hfield _)) (hρd t _ (hC ⟨p, trivial, rfl⟩))
  have h0 : ∀ p, g (p, 0) = 3 / 2 := fun p => by
    have : m.collar (p, σ p 0) ∈ f₀ ⁻¹' {3 / 2} := hlevel ▸ ⟨p, by simp [σ, hρ1]⟩
    exact this
  have hmono : ∀ p, StrictMono fun s => g (p, s) := fun p =>
    strictMono_of_hasDerivAt_pos (hder p) (hdpos p)
  have hlim : ∀ {l : Filter ℝ} {x q : M.carrier} {i : ℕ}, q ∈ H.zeros i →
      Tendsto (fun t => H.flow t x) l (𝓝 q) →
        Tendsto (fun t => f₀ (H.flow t x)) l (𝓝 (i : ℝ)) := fun hq h => by
    have := (hfs.continuous.tendsto _).comp h
    rwa [(hval _ _ hq).2] at this
  refine ⟨f, hfsm, fun x hx => ?_, fun p => by rw [hcol, h0], fun x hx => ?_, fun x hx => ?_,
    fun i q hq => ?_⟩
  · by_cases hxr : x ∈ range m.collar
    · obtain ⟨⟨p, t⟩, rfl⟩ := hxr
      have h1 := H.isFlow.hasDerivAt_comp (hfsm.mdifferentiable (by simp)) (m.collar (p, t)) 0
      rw [H.isFlow.map_zero] at h1
      have h2 : HasDerivAt (fun s => f (H.flow s (m.collar (p, t))))
          (differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ (m.collar (p, σ p t)) (H.field (m.collar (p, σ p t))) *
            (1 + τ p * deriv ρ t)) 0 := by
        have h3 := (hder p ((0 : ℝ) + t)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const t)
        rw [zero_add, mul_one] at h3
        refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp [m.flow_collar, hcol]
      exact h1.unique h2 ▸ hdpos p t
    · have := (hnear x hxr).mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))
      show 0 < (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x) (H.field x)
      rw [this]
      exact hpos x hx
  · rcases hx with hx | ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    · rw [hoff x (m.mem_lowGraph_union_highGraph_iff.1 (Or.inl hx))]
      rcases hx with hx | ⟨q, hq, hx⟩
      · rw [(hval 0 x hx).2]; norm_num
      · have := (hg.monotone_height H.isFlow hfs x).ge_of_tendsto (hlim hq hx) 0
        simp only [H.isFlow.map_zero] at this
        norm_num at this
        linarith
    · rw [hcol]
      exact (hmono p ht).trans_eq (h0 p)
  · rcases hx with hx | ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    · rw [hoff x (m.mem_lowGraph_union_highGraph_iff.1 (Or.inr hx))]
      rcases hx with hx | ⟨q, hq, hx⟩
      · rw [(hval 3 x hx).2]; norm_num
      · have := (hg.monotone_height H.isFlow hfs x).le_of_tendsto (hlim hq hx) 0
        simp only [H.isFlow.map_zero] at this
        norm_num at this
        linarith
    · rw [hcol]
      exact (h0 p).symm.trans_lt (hmono p ht)
  · have hqr : q ∉ range m.collar := fun ⟨z, hz⟩ => hfield z (hz ▸ LinearZeroFlow.field_eq_zero hq)
    obtain ⟨φ, hl, hφ⟩ := hmorse i q hq
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (hnear q hqr)
    exact ⟨(hoff q hqr).trans (hval i q hq).2, φ.restr O, hl.congr hOo hqO fun _ _ => rfl,
      hφ.restr hOo hqO hO⟩

/-- **The function of a middle surface.** -/
theorem exists_function_cut : ∃ f : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ q, H.field q ≠ 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f q (H.field q)) ∧
    (∀ p, f (m.collar (p, 0)) = 3 / 2) ∧
    (∀ x ∈ H.lowGraph ∪ m.collar '' (univ ×ˢ Iio 0), f x < 3 / 2) ∧
    ∀ x ∈ H.highGraph ∪ m.collar '' (univ ×ˢ Ioi 0), 3 / 2 < f x := by
  obtain ⟨f, h₁, h₂, h₃, h₄, h₅, -⟩ := exists_function_cut_isMorseChart m
  exact ⟨f, h₁, h₂, h₃, h₄, h₅⟩

end FloerAnalysis.SpinClass
