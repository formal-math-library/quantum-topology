/-
Diffeomorphisms of the plane that move one coordinate inside a rectangle.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moving one coordinate inside a rectangle

An increasing smooth map of the line that is the identity outside an interval gives a family of
the plane, supported in a rectangle, which at the last stage moves the first coordinate by this
map on the middle rows and keeps the second coordinate.  An affine map of a subinterval extends
to such an increasing map.

## Main results

* `FloerAnalysis.BP.exists_increasing_fix`: the increasing map.
* `FloerAnalysis.BP.exists_supportedFamily_coordinate`: the family.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- An increasing affine map of `[a, b]` into `(lo, hi)` extends to an increasing smooth map of
the line that fixes all points outside `(lo, hi)`. -/
theorem exists_increasing_fix {lo hi a b m d : ℝ} (hm : 0 < m) (hab : a ≤ b) (ha : lo < a)
    (hb : b < hi) (ha' : lo < m * a + d) (hb' : m * b + d < hi) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t ∈ Icc a b, h t = m * t + d) ∧
      ∀ t ∉ Ioo lo hi, h t = t := by
  have hl : ContDiff ℝ ∞ fun t : ℝ => m * t + d :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hl' : ∀ t, 0 < deriv (fun t : ℝ => m * t + d) t := fun t => by simpa using hm
  have hi' : ∀ t : ℝ, 0 < deriv (fun t : ℝ => t) t := fun t => by simp
  obtain ⟨f, hf, hf', hf0, hf1⟩ :=
    RibbonGraphB.exists_smooth_increasing_glue contDiff_id hl hi' hl' ha ha'
  obtain ⟨h, hh, hh', hh0, hh1⟩ :=
    RibbonGraphB.exists_smooth_increasing_glue hf contDiff_id hf' hi' hb
      (by rw [hf1 b hab]; exact hb')
  refine ⟨h, hh, hh', fun t ht => (hh0 t ht.2).trans (hf1 t ht.1), fun t ht => ?_⟩
  rcases not_and_or.1 ht with ht | ht
  · rw [not_lt] at ht
    exact (hh0 t (ht.trans (ha.le.trans hab))).trans (hf0 t ht)
  · exact hh1 t (not_lt.1 ht)

/-- An increasing map of the line which fixes the points outside `(lo, hi)`, applied to the first
coordinate on the rows with second coordinate in `[a, b]`, is the last stage of a family of the
plane supported in any set that contains the rectangle `[lo, hi] × [lo', hi']`; all stages keep the
second coordinate and fix the points outside the rectangle. -/
theorem exists_supportedFamily_coordinate (e : ℂ ≃L[ℝ] ℝ × ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh' : ∀ t, 0 < deriv h t) {lo hi lo' hi' a b : ℝ} (hlh : lo ≤ hi)
    (hfix : ∀ t ∉ Ioo lo hi, h t = t) (ha : lo' < a) (hb : b < hi') {O : Set ℂ}
    (hO : ∀ z, (e z).1 ∈ Icc lo hi → (e z).2 ∈ Icc lo' hi' → z ∈ O) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily O Θ ∧
      (∀ z, (e z).2 ∈ Icc a b → e (Θ 1 z) = (h (e z).1, (e z).2)) ∧
      (∀ s z, (e (Θ s z)).2 = (e z).2) ∧
      ∀ s z, (e z).1 ∉ Ioo lo hi ∨ (e z).2 ∉ Ioo lo' hi' → Θ s z = z := by
  obtain ⟨c, hc, hc1, hc0⟩ := RibbonGraphB.exists_contDiff_cutoff (E := ℝ)
    (isCompact_Icc (a := a) (b := b)) (Z := (Ioo lo' hi')ᶜ) isOpen_Ioo.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (Icc_subset_Ioo ha hb))
  set μ : ℝ → ℝ := Real.smoothTransition
  set f : ℝ × ℝ → ℝ := fun p => p.2 + μ p.1 * (h p.2 - p.2) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_snd.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hh.comp contDiff_snd).sub contDiff_snd))
  have hfd : ∀ t u, 0 < deriv (fun u => f (t, u)) u := fun t u => by
    have h1 : HasDerivAt (fun u => f (t, u)) (1 + μ t * (deriv h u - 1)) u :=
      (hasDerivAt_id' u).fun_add
        ((((hh.differentiable (by simp)) u).hasDerivAt.fun_sub (hasDerivAt_id' u)).const_mul (μ t))
    rw [h1.deriv]
    have h2 : 0 ≤ μ t ∧ μ t ≤ 1 :=
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    have h3 := hh' u
    rcases h2.2.eq_or_lt with h4 | h4
    · rw [h4]; linarith
    · nlinarith [mul_nonneg h2.1 h3.le]
  have hfid : ∀ t u, u ∉ Ioo lo hi → f (t, u) = u := fun t u hu => by simp [hf, hfix u hu]
  have hsurj : ∀ t, Surjective fun u => f (t, u) := fun t w => by
    rcases em (w ∈ Ioo lo hi) with hw | hw
    · obtain ⟨u, -, hu⟩ := intermediate_value_Icc hlh
        ((hfs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          (s := Icc lo hi))
        (show w ∈ Icc (f (t, lo)) (f (t, hi)) by
          rw [hfid t lo (by simp), hfid t hi (by simp)]; exact Ioo_subset_Icc_self hw)
      exact ⟨u, hu⟩
    · exact ⟨w, hfid t w hw⟩
  obtain ⟨g, hg, hgl, hgr⟩ := Real.exists_contDiff_fibrewise_inverse hfs hfd hsurj
  have hgid : ∀ t u, u ∉ Ioo lo hi → g (t, u) = u := fun t u hu => by
    conv_lhs => rw [← hfid t u hu]
    exact hgl t u
  set T : ℝ → ℂ → ℝ := fun s z => μ s * c (e z).2 with hT
  set Θ : ℝ → ℂ → ℂ := fun s z => e.symm (f (T s z, (e z).1), (e z).2) with hΘ
  set Θ' : ℝ → ℂ → ℂ := fun s z => e.symm (g (T s z, (e z).1), (e z).2) with hΘ'
  have hTs : ContDiff ℝ ∞ fun p : ℝ × ℂ => T p.1 p.2 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hc.comp (contDiff_snd.comp (e.contDiff.comp contDiff_snd)))
  have hsm : ∀ k : ℝ × ℝ → ℝ, ContDiff ℝ ∞ k →
      ContDiff ℝ ∞ fun p : ℝ × ℂ => e.symm (k (T p.1 p.2, (e p.2).1), (e p.2).2) := fun k hk =>
    e.symm.contDiff.comp ((hk.comp (hTs.prodMk (contDiff_fst.comp (e.contDiff.comp contDiff_snd))))
      |>.prodMk (contDiff_snd.comp (e.contDiff.comp contDiff_snd)))
  have hout : ∀ s z, (e z).1 ∉ Ioo lo hi ∨ (e z).2 ∉ Ioo lo' hi' → Θ s z = z := fun s z hz => by
    have h1 : f (T s z, (e z).1) = (e z).1 := by
      rcases hz with hz | hz
      · exact hfid _ _ hz
      · simp [hf, hT, μ, (hc0 (e z).2 hz).self_of_nhds, Real.smoothTransition.zero]
    simp [hΘ, h1]
  have hback : ∀ s z, T s (Θ s z) = T s z ∧ T s (Θ' s z) = T s z := fun s z => by
    simp [hT, hΘ, hΘ']
  refine ⟨Θ, ⟨hsm f hfs, fun z => ?_, ⟨Θ', hsm g hg, fun s z => ⟨?_, ?_⟩⟩,
    (fun p : ℝ × ℝ => e.symm p) '' (Icc lo hi ×ˢ Icc lo' hi'),
    (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous, ?_, fun s z hz => ?_⟩,
    fun z hz => ?_, fun s z => by simp [hΘ], hout⟩
  · simp [hΘ, hT, hf, μ, Real.smoothTransition.zero]
  · show e.symm (g (T s (Θ s z), (e (Θ s z)).1), (e (Θ s z)).2) = z
    rw [(hback s z).1]
    simp [hΘ, hgl]
  · show e.symm (f (T s (Θ' s z), (e (Θ' s z)).1), (e (Θ' s z)).2) = z
    rw [(hback s z).2]
    simp [hΘ', hgr]
  · rintro _ ⟨p, hp, rfl⟩
    exact hO _ (by simpa using hp.1) (by simpa using hp.2)
  · refine hout s z ?_
    by_contra hin
    rw [not_or, not_not, not_not] at hin
    exact hz ⟨e z, ⟨Ioo_subset_Icc_self hin.1, Ioo_subset_Icc_self hin.2⟩, by simp⟩
  · simp [hΘ, hT, hf, μ, (hc1 (e z).2 hz).self_of_nhds, Real.smoothTransition.one]

end FloerAnalysis.BP

end
