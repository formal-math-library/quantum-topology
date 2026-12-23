/-
Domains over a window of angles in one band.
-/
import Canon.Lemmas.FloerAnalysis.HS.BandPiece

/-!
# Domains over a window of a band

Over a window of angles shorter than a turn let the cuts of non-zero coefficient be graphs in a
band, of functions that need not be periodic.  As in a whole band, a lifted domain that is zero
near a point below and one above all of them and non-negative near two fibres with the graphs in
opposite orders has zero coefficient on each.

## Main results

* `FloerAnalysis.Surgery.exists_isSideIndicator_window`: the part below a graph over a window.
* `FloerAnalysis.Surgery.coeff_eq_zero_of_window`: the coefficients over a window vanish.
-/

noncomputable section

open Set Filter Topology Function
open FloerAnalysis.Isotopy
open scoped Real

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] {ν : Type*} {G : ν → ℝ × ℝ → S} (hG : IsBandSystem G)
  {l : ν} {lo hi : ℝ} (hturn : hi ≤ lo + 2 * π)

include hG hturn

/-- Over the window the band is injective. -/
theorem eq_of_window {p q : ℝ × ℝ} (hp : p ∈ Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1)
    (hq : q ∈ Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1) (he : G l p = G l q) : p = q := by
  obtain ⟨-, h2, k, hk⟩ := hG.eq_of_apply_eq l l p q ⟨mem_univ _, hp.2⟩ ⟨mem_univ _, hq.2⟩ he
  have h1 : |((k : ℝ)) * (2 * π)| < 1 * (2 * π) := by
    rw [← hk, one_mul]
    exact abs_sub_lt_iff.2 ⟨by linarith [hp.1.2, hq.1.1], by linarith [hq.1.2, hp.1.1]⟩
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have h0 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h0)
  exact Prod.ext (by simpa [sub_eq_zero] using hk) h2

/-- **The part below a graph over a window** is a side of it. -/
theorem exists_isSideIndicator_window {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo lo hi))
    (hbd : ∀ t ∈ Ioo lo hi, f t ∈ Ioo (-1 : ℝ) 1) {C : Set S}
    (hC : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1, (G l p ∈ C ↔ p.2 = f p.1)) :
    ∃ g : S → ℤ, IsSideIndicator (G l '' (Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1)) C g ∧
      IsPreconnected (C ∩ G l '' (Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1)) ∧
      ∀ p ∈ Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1, g (G l p) = if p.2 < f p.1 then 1 else 0 := by
  set B := Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hBs : B ⊆ bandStrip := prod_mono_left (subset_univ _)
  set g : S → ℤ := (G l '' {p ∈ B | p.2 < f p.1}).indicator 1 with hg
  have hval : ∀ p ∈ B, g (G l p) = if p.2 < f p.1 then 1 else 0 := by
    intro p hp
    rw [hg]
    split_ifs with h
    · rw [indicator_of_mem (mem_image_of_mem (G l) (show p ∈ {p ∈ B | p.2 < f p.1} from ⟨hp, h⟩)),
        Pi.one_apply]
    · refine indicator_of_notMem ?_ _
      rintro ⟨q, ⟨hq, hq'⟩, he⟩
      exact h (eq_of_window hG hturn hq hp he ▸ hq')
  have hgraph : ∀ t ∈ Ioo lo hi, (t, f t) ∈ B ∧ G l (t, f t) ∈ C := fun t ht =>
    ⟨⟨ht, hbd t ht⟩, (hC _ ⟨ht, hbd t ht⟩).2 rfl⟩
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, ?_, hval⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hpC⟩
    have hne : p.2 ≠ f p.1 := fun e => hpC ((hC p hp).2 e)
    have hfc : ContinuousAt (fun q : ℝ × ℝ => f q.1) p :=
      (hf.continuousAt (isOpen_Ioo.mem_nhds hp.1)).comp continuousAt_fst
    have hev : ∀ᶠ q in 𝓝 p, q ∈ B ∧ (q.2 < f q.1 ↔ p.2 < f p.1) := by
      refine (hBo.eventually_mem hp).and ?_
      rcases hne.lt_or_gt with h | h
      · exact (continuousAt_snd.eventually_lt hfc h).mono fun q hq => iff_of_true hq h
      · exact (hfc.eventually_lt continuousAt_snd h).mono fun q hq =>
          iff_of_false (lt_asymm hq) (lt_asymm h)
    obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 hev
    refine (continuousWithinAt_const (b := g (G l p))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds
      ((hG.isOpen_image l W hWo fun q hq => hBs (hW q hq).1).mem_nhds (mem_image_of_mem _ hpW))]
    rintro _ ⟨q, hq, rfl⟩
    rw [hval q (hW q hq).1, hval p hp, if_congr (hW q hq).2 rfl rfl]
  · rintro _ ⟨⟨p, hp, rfl⟩, -⟩
    rw [hval p hp]
    split_ifs <;> simp
  all_goals first
    | (rintro _ ⟨hpC, p, hp, rfl⟩
       obtain ⟨t, rfl⟩ : ∃ t, p = (t, f t) := ⟨p.1, Prod.ext rfl ((hC p hp).1 hpC)⟩
       have ht : Tendsto (fun r => G l (t, r)) (𝓝 (f t)) (𝓝 (G l (t, f t))) :=
         ((hG.continuous l).comp (Continuous.prodMk_right t)).tendsto _
       have hev : ∀ᶠ r in 𝓝 (f t), (t, r) ∈ B :=
         (isOpen_Ioo.eventually_mem hp.2).mono fun r h => ⟨hp.1, h⟩
       first
       | (refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio (f t)))) ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with r h hr
          exact ⟨⟨mem_image_of_mem _ hr, fun hm => h.ne ((hC _ hr).1 hm)⟩, by
            rw [hval _ hr]; exact if_pos h⟩)
       | (refine mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (f t)))) ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with r h hr
          exact ⟨⟨mem_image_of_mem _ hr, fun hm => h.ne' ((hC _ hr).1 hm)⟩, by
            rw [hval _ hr]; exact if_neg (lt_asymm h)⟩))
    | (have he : C ∩ G l '' B = (fun t => G l (t, f t)) '' Ioo lo hi := by
         refine Subset.antisymm ?_ (image_subset_iff.2 fun t ht =>
           ⟨(hgraph t ht).2, mem_image_of_mem _ (hgraph t ht).1⟩)
         rintro _ ⟨hpC, p, hp, rfl⟩
         exact ⟨p.1, hp.1, congrArg (G l) (Prod.ext rfl ((hC p hp).1 hpC).symm)⟩
       rw [he]
       exact isPreconnected_Ioo.image _
         ((hG.continuous l).comp_continuousOn (continuousOn_id.prodMk hf)))

variable {κ ι σ : Type*} [Fintype κ] [Fintype ι] [Fintype σ] {F : κ → CutFamily S ι}
  {φ : S → ℤ} {N : κ → ι → ℤ} {L : C(S, ℝ)}

/-- **One window.**  If the domain is zero near a point below and one above all the graphs and is
non-negative off the cuts, and two fibres of the window meet the graphs in opposite orders, the
coefficients of the listed cuts are zero. -/
theorem coeff_eq_zero_of_window
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) {s : σ → κ × ι}
    (hs : Injective s) {f : σ → ℝ → ℝ} (hf : ∀ c, ContinuousOn (f c) (Ioo lo hi))
    (hbd : ∀ c, ∀ t ∈ Ioo lo hi, f c t ∈ Ioo (-1 : ℝ) 1)
    (hcurve : ∀ c, ∀ p ∈ Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1,
      (G l p ∈ (F (s c).1).curve (s c).2 ↔ p.2 = f c p.1))
    (hrest : ∀ a i, (a, i) ∉ range s →
      N a i = 0 ∨ Disjoint ((F a).curve i) (G l '' (Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1)))
    {t yl yh : ℝ} (ht : t ∈ Ioo lo hi) (hyl : -1 < yl) (hyh : yh < 1)
    (hlo' : ∀ c, yl < f c t) (hhi' : ∀ c, f c t < yh)
    (hzlo : ∀ᶠ x in 𝓝 (G l (t, yl)), x ∉ ⋃ a, (F a).union → φ x = 0)
    (hzhi : ∀ᶠ x in 𝓝 (G l (t, yh)), x ∉ ⋃ a, (F a).union → φ x = 0)
    (hpos : ∀ x ∉ ⋃ a, (F a).union, 0 ≤ φ x) {θ₀ θ₁ : ℝ} (h₀ : θ₀ ∈ Ioo lo hi)
    (h₁ : θ₁ ∈ Ioo lo hi) (hinj : Injective fun c => f c θ₀)
    (hrev : ∀ c c', f c θ₀ < f c' θ₀ → f c' θ₁ < f c θ₁) :
    ∀ c, N (s c).1 (s c).2 = 0 := by
  choose g hg hgc hgv using fun c => exists_isSideIndicator_window hG hturn (hf c) (hbd c)
    (hcurve c)
  obtain ⟨n, e, hn, hval⟩ := exists_sum_indicator_spec hL
    (hG.isOpen_image l _ (isOpen_Ioo.prod isOpen_Ioo) (prod_mono_left (subset_univ _)))
    ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hG.continuous l).continuousOn) hs hg hgc
    hrest
  have hat : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1, (∀ c, p.2 ≠ f c p.1) → ∀ P : ℤ → Prop,
      (∀ᶠ x in 𝓝 (G l p), x ∉ ⋃ a, (F a).union → P (φ x)) →
        P (e + ∑ c, n c * if p.2 < f c p.1 then 1 else 0) := fun p hp hne P hP => by
    have h := hval _ (mem_image_of_mem _ hp) (fun c hm => hne c ((hcurve c p hp).1 hm)) P hP
    simpa only [fun c => hgv c p hp] using h
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨c₀⟩⟩
  · exact fun c => isEmptyElim c
  have hyy : yl < yh := (hlo' c₀).trans (hhi' c₀)
  have he : e = 0 := by
    have h := hat (t, yh) ⟨ht, ⟨hyl.trans hyy, hyh⟩⟩ (fun c => (hhi' c).ne') (· = 0) hzhi
    simpa [fun c => (hhi' c).not_gt] using h
  have htot : ∑ c, n c = 0 := by
    have h := hat (t, yl) ⟨ht, ⟨hyl, hyy.trans hyh⟩⟩ (fun c => (hlo' c).ne) (· = 0) hzlo
    simpa [he, hlo'] using h
  have hsum : ∀ θ ∈ Ioo lo hi, ∀ y, y ∉ range (fun c => f c θ) →
      0 ≤ ∑ c with f c θ < y, -n c := by
    intro θ hθ y hy
    by_cases hy1 : y ≤ -1
    · refine le_of_eq (Finset.sum_eq_zero fun c hc => ?_).symm
      have := (Finset.mem_filter.1 hc).2
      linarith [(hbd c θ hθ).1]
    by_cases hy2 : 1 ≤ y
    · rw [Finset.filter_true_of_mem fun c _ => (hbd c θ hθ).2.trans_le hy2]
      simp [htot]
    have hne : ∀ c, y ≠ f c θ := fun c h => hy ⟨c, h.symm⟩
    have h := hat (θ, y) ⟨hθ, not_le.1 hy1, not_le.1 hy2⟩ hne (0 ≤ ·)
      (Eventually.of_forall fun x hx => hpos x hx)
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
  exact HS.eq_zero_of_reversed_samples (fun c => -n c) hinj hrev (by simp [htot])
    (hsum θ₀ h₀) (hsum θ₁ h₁) c

end FloerAnalysis.Surgery
