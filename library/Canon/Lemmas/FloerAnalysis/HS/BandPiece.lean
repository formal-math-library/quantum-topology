/-
Domains in the band round a circle that the slide keeps.
-/
import Canon.Lemmas.FloerAnalysis.HS.IndicatorValues
import Canon.Lemmas.FloerAnalysis.HS.SampledBand
import Canon.Lemmas.FloerAnalysis.ISO.BandJump

/-!
# Domains in one band

Among the cuts of non-zero coefficient only graphs enter a band.  A lifted domain that is zero
near a point below all of them and one above, and non-negative near two fibres on which the
graphs appear in opposite orders, has zero coefficient on every graph.

## Main results

* `FloerAnalysis.HS.isSideIndicator_belowGraph`: the part below a graph is a side of it.
* `FloerAnalysis.HS.coeff_eq_zero_of_band`: the coefficients in one band vanish.
-/

noncomputable section

open Set Filter Topology Function
open FloerAnalysis.Isotopy

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] {ν : Type*} {G : ν → ℝ × ℝ → S}

/-- One on the part of the band `l` below the graph of `f`, zero elsewhere. -/
def belowGraph (G : ν → ℝ × ℝ → S) (l : ν) (f : ℝ → ℝ) : S → ℤ :=
  (G l '' {p ∈ bandStrip | p.2 < f p.1}).indicator 1

variable (hG : IsBandSystem G) {l : ν} {f : ℝ → ℝ} (hper : Periodic f (2 * Real.pi))
include hG hper

/-- The indicator of the part below a graph at a point of the band. -/
theorem belowGraph_apply {p : ℝ × ℝ} (hp : p ∈ bandStrip) :
    belowGraph G l f (G l p) = if p.2 < f p.1 then 1 else 0 := by
  rw [belowGraph]
  split_ifs with h
  · have hmem : p ∈ {p ∈ bandStrip | p.2 < f p.1} := ⟨hp, h⟩
    rw [indicator_of_mem (mem_image_of_mem (G l) hmem), Pi.one_apply]
  · refine indicator_of_notMem ?_ _
    rintro ⟨q, ⟨hq, hq'⟩, he⟩
    obtain ⟨h1, h2⟩ := hG.apply_eq_of_apply_eq hper hq hp he
    rw [h1, h2] at hq'
    exact h hq'

/-- **The part below a graph is a side of it** in the band. -/
theorem isSideIndicator_belowGraph (hf : Continuous f) (hbd : ∀ θ, f θ ∈ Ioo (-1 : ℝ) 1) :
    IsSideIndicator (G l '' bandStrip) (range fun θ => G l (θ, f θ)) (belowGraph G l f) := by
  have hC : ∀ {p}, p ∈ bandStrip → G l p ∉ range (fun θ => G l (θ, f θ)) → p.2 ≠ f p.1 :=
    fun {p} _ h he => h ⟨p.1, congrArg (G l) (Prod.ext rfl he.symm)⟩
  have hoff : ∀ {p}, p ∈ bandStrip → p.2 ≠ f p.1 →
      G l p ∈ G l '' bandStrip \ range fun θ => G l (θ, f θ) := by
    intro p hp hne
    refine ⟨mem_image_of_mem _ hp, ?_⟩
    rintro ⟨θ, hθ⟩
    obtain ⟨h1, h2⟩ :=
      hG.apply_eq_of_apply_eq hper (p := p) (q := (θ, f θ)) hp ⟨mem_univ _, hbd θ⟩ hθ.symm
    exact hne (h2.trans h1.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hpC⟩
    have hev : ∀ᶠ q in 𝓝 p, q ∈ bandStrip ∧ (q.2 < f q.1 ↔ p.2 < f p.1) := by
      refine ((isOpen_univ.prod isOpen_Ioo).eventually_mem hp).and ?_
      rcases (hC hp hpC).lt_or_gt with h | h
      · exact ((isOpen_lt continuous_snd (hf.comp continuous_fst)).eventually_mem h).mono
          fun q hq => iff_of_true hq h
      · exact ((isOpen_lt (hf.comp continuous_fst) continuous_snd).eventually_mem h).mono
          fun q hq => iff_of_false (lt_asymm hq) (lt_asymm h)
    obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 hev
    refine (continuousWithinAt_const (b := belowGraph G l f (G l p))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds
      ((hG.isOpen_image l W hWo fun q hq => (hW q hq).1).mem_nhds (mem_image_of_mem _ hpW))]
    rintro _ ⟨q, hq, rfl⟩
    rw [belowGraph_apply hG hper (hW q hq).1, belowGraph_apply hG hper hp,
      if_congr (hW q hq).2 rfl rfl]
  · rintro _ ⟨⟨p, hp, rfl⟩, -⟩
    rw [belowGraph_apply hG hper hp]
    split_ifs <;> simp
  all_goals
    rintro _ ⟨⟨θ, rfl⟩, -⟩
    have ht : Tendsto (fun t => G l (θ, t)) (𝓝 (f θ)) (𝓝 (G l (θ, f θ))) :=
      ((hG.continuous l).comp (Continuous.prodMk_right θ)).tendsto _
    have hev : ∀ᶠ t in 𝓝 (f θ), (θ, t) ∈ bandStrip :=
      (isOpen_Ioo.eventually_mem (hbd θ)).mono fun t h => ⟨mem_univ _, h⟩
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio (f θ)))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with t h hs
    exact ⟨hoff hs (ne_of_lt h), by rw [belowGraph_apply hG hper hs]; exact if_pos h⟩
  · refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (f θ)))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with t h hs
    exact ⟨hoff hs (ne_of_gt h), by rw [belowGraph_apply hG hper hs]; exact if_neg (lt_asymm h)⟩

omit hper

variable {κ ι σ : Type*} [Fintype κ] [Fintype ι] [Fintype σ] {F : κ → CutFamily S ι}
  {φ : S → ℤ} {N : κ → ι → ℤ} {L : C(S, ℝ)}

/-- **One band.**  Let the listed cuts be graphs in the band and the others of non-zero
coefficient miss it.  If the domain is zero near a point below and a point above all the graphs,
and is non-negative near the fibres at `θ₀` and `θ₁`, where the graphs appear in opposite orders,
the coefficients of the listed cuts are zero. -/
theorem coeff_eq_zero_of_band
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) {s : σ → κ × ι}
    (hs : Injective s) {f : σ → ℝ → ℝ} (hf : ∀ c, Continuous (f c))
    (hper : ∀ c, Periodic (f c) (2 * Real.pi)) (hbd : ∀ c θ, f c θ ∈ Ioo (-1 : ℝ) 1)
    (hcurve : ∀ c, (F (s c).1).curve (s c).2 = range fun θ => G l (θ, f c θ))
    (hrest : ∀ a i, (a, i) ∉ range s →
      N a i = 0 ∨ Disjoint ((F a).curve i) (G l '' bandStrip))
    {lo hi : ℝ × ℝ} (hlo : lo ∈ bandStrip) (hhi : hi ∈ bandStrip)
    (hlo' : ∀ c, lo.2 < f c lo.1) (hhi' : ∀ c, f c hi.1 < hi.2)
    (hzlo : ∀ᶠ x in 𝓝 (G l lo), x ∉ ⋃ a, (F a).union → φ x = 0)
    (hzhi : ∀ᶠ x in 𝓝 (G l hi), x ∉ ⋃ a, (F a).union → φ x = 0) {θ₀ θ₁ : ℝ}
    (hinj : Injective fun c => f c θ₀) (hrev : ∀ c c', f c θ₀ < f c' θ₀ → f c' θ₁ < f c θ₁)
    (hpos : ∀ θ ∈ ({θ₀, θ₁} : Set ℝ), ∀ y ∈ Ioo (-1 : ℝ) 1, (∀ c, y ≠ f c θ) →
      ∀ᶠ x in 𝓝 (G l (θ, y)), x ∉ ⋃ a, (F a).union → 0 ≤ φ x) :
    ∀ c, N (s c).1 (s c).2 = 0 := by
  have hcont : ∀ c, Continuous fun θ => G l (θ, f c θ) := fun c =>
    (hG.continuous l).comp (continuous_id.prodMk (hf c))
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ bandStrip → ∀ c, p.2 ≠ f c p.1 →
      G l p ∉ (F (s c).1).curve (s c).2 := by
    intro p hp c hne h
    rw [hcurve c] at h
    obtain ⟨θ, hθ⟩ := h
    obtain ⟨h1, h2⟩ := hG.apply_eq_of_apply_eq (hper c) (p := p) (q := (θ, f c θ)) hp
      ⟨mem_univ _, hbd c θ⟩ hθ.symm
    exact hne (h2.trans h1.symm)
  obtain ⟨n, e, hn, hval⟩ := exists_sum_indicator_spec hL
    (hG.isOpen_image l bandStrip (isOpen_univ.prod isOpen_Ioo) subset_rfl)
    ((isPreconnected_univ.prod isPreconnected_Ioo).image _ (hG.continuous l).continuousOn) hs
    (g := fun c => belowGraph G l (f c))
    (fun c => (hcurve c).symm ▸ isSideIndicator_belowGraph hG (hper c) (hf c) (hbd c))
    (fun c => by
      rw [hcurve c, inter_eq_left.2 (range_subset_iff.2 fun θ => mem_image_of_mem _
        (show (θ, f c θ) ∈ bandStrip from ⟨mem_univ _, hbd c θ⟩))]
      exact isPreconnected_range (hcont c))
    hrest
  have hat : ∀ p ∈ bandStrip, (∀ c, p.2 ≠ f c p.1) → ∀ P : ℤ → Prop,
      (∀ᶠ x in 𝓝 (G l p), x ∉ ⋃ a, (F a).union → P (φ x)) →
        P (e + ∑ c, n c * if p.2 < f c p.1 then 1 else 0) := by
    intro p hp hne P hP
    have h := hval _ (mem_image_of_mem _ hp) (fun c => hmem hp c (hne c)) P hP
    simpa only [belowGraph_apply hG (hper _) hp] using h
  have he : e = 0 := by
    have h := hat hi hhi (fun c => (hhi' c).ne') (· = 0) hzhi
    simpa [fun c => (hhi' c).not_gt] using h
  have htot : ∑ c, n c = 0 := by
    have h := hat lo hlo (fun c => (hlo' c).ne) (· = 0) hzlo
    simpa [he, hlo'] using h
  -- the sums from below are minus the values
  have hsum : ∀ θ ∈ ({θ₀, θ₁} : Set ℝ), ∀ y, y ∉ range (fun c => f c θ) →
      0 ≤ ∑ c with f c θ < y, -n c := by
    intro θ hθ y hy
    by_cases hy1 : y ≤ -1
    · refine le_of_eq (Finset.sum_eq_zero fun c hc => ?_).symm
      have := (Finset.mem_filter.1 hc).2
      linarith [(hbd c θ).1]
    by_cases hy2 : 1 ≤ y
    · rw [Finset.filter_true_of_mem fun c _ => (hbd c θ).2.trans_le hy2]
      simp [htot]
    have hne : ∀ c, y ≠ f c θ := fun c h => hy ⟨c, h.symm⟩
    have h := hat (θ, y) ⟨mem_univ _, not_le.1 hy1, not_le.1 hy2⟩ hne (0 ≤ ·)
      (hpos θ hθ y ⟨not_le.1 hy1, not_le.1 hy2⟩ hne)
    rw [he, zero_add] at h
    refine h.trans_eq ?_
    rw [Finset.sum_neg_distrib, Finset.sum_filter,
      show -(∑ c, if f c θ < y then n c else 0) =
          ∑ c, (n c - if f c θ < y then n c else 0) by rw [Finset.sum_sub_distrib, htot, zero_sub]]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases (hne c).lt_or_gt with h' | h'
    · simp [h', h'.not_gt]
    · simp [h', h'.not_gt]
  intro c
  refine (hn c).1 (neg_eq_zero.1 ?_)
  exact eq_zero_of_reversed_samples (fun c => -n c) hinj hrev (by simp [htot])
    (hsum θ₀ (Or.inl rfl)) (hsum θ₁ (Or.inr rfl)) c

end FloerAnalysis.HS
