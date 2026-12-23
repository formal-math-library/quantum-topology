/-
The table of two upper families of the surgery triangle: their lenses are the regions off the
basepoint.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.ISO.LensFamily
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FloerAnalysis.SURG.TriangleOutside

/-!
# The lenses of two upper families

Two upper families of the surgery triangle are in each tunnel two graphs that cross twice and on
the torus two curves of the inner cross that meet once.  The two graphs bound two lenses in each
tunnel, and every other region holds the basepoint: a point off the lenses is joined to the
outside of the inner bands and the inner cross.  So the lenses are all the regions of the pair
without the basepoint.  The same holds for any marked points that the torus regions reach.

## Main results

* `FloerAnalysis.Isotopy.IsBandFamily.exists_lensBands`: bands in which two twice crossing graphs
  are the cores and the graphs of `sin / 4`, with all the points between the graphs within half
  width.
* `FloerAnalysis.Surgery.TriangleFrame.exists_lensTable_of_marked`: the table with marked points.
* `FloerAnalysis.Surgery.TriangleFrame.exists_lensTable_of_bands`: the table in given bands.
* `FloerAnalysis.Surgery.TriangleFrame.exists_lensTable`: the table.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis

namespace Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : Type*}
  {K : Set S} {G : ι → ℝ × ℝ → S}

/-- **Bands for the lenses of two twice crossing graphs.**  They are positive, the first graph is
their core and the second the graph of `sin / 4`, and what lies between the two graphs lies within
half width. -/
theorem IsBandFamily.exists_lensBands (hG : IsBandFamily K G) {f g : ι → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfp : ∀ i, Periodic (f i) (2 * π)) (hgp : ∀ i, Periodic (g i) (2 * π))
    (hfb : ∀ i s, |f i s| < 1) (hgb : ∀ i s, |g i s| < 1)
    (hcr : ∀ i, ∃ a b, IsTwoCrossing (fun s => g i s - f i s) a b) :
    ∃ H : ι → ℝ × ℝ → S, IsBandFamily K H ∧ (∀ i, IsPositiveAt (H i) 0) ∧
      (∀ i, (range fun u => H i (u, 0)) = range fun s => G i (s, f i s)) ∧
      (∀ i, (range fun u => H i (u, lensHeight u)) = range fun s => G i (s, g i s)) ∧
      ∀ i s, ∀ y ∈ uIcc (f i s) (g i s), ∃ p : ℝ × ℝ, |p.2| < 1 / 2 ∧ H i p = G i (s, y) := by
  classical
  choose a b hab using hcr
  choose Φ A _ _ hsurj _ _ _ _ hA hfst hAb hAp hAi _ hAd hA0 hAr using fun i =>
    exists_sineCoordinates (hf i) (hg i) (hfp i) (hgp i) (hfb i) (hgb i) (hab i)
      (c := 1 / 4) (by norm_num)
  have hband : ∀ i, IsBand (G i ∘ A i) := fun i =>
    (hG.isBand i).comp (hA i) (hAb i) (hAp i) (hAi i) (hAd i)
  set H : ι → ℝ × ℝ → S := fun i =>
    if IsPositiveAt (G i ∘ A i) 0 then G i ∘ A i else flipBand (G i ∘ A i) with hH
  -- a point of the old bands is one of the new ones
  have hto : ∀ i (p : ℝ × ℝ), ∃ p' : ℝ × ℝ, |p'.2| = |p.2| ∧ H i p' = G i (A i p) := by
    intro i p
    simp only [hH]
    split_ifs
    exacts [⟨p, rfl, rfl⟩, ⟨(p.1 - π, -p.2), abs_neg _, by simp [flipBand]⟩]
  have hfrom : ∀ i (p : ℝ × ℝ), ∃ p' : ℝ × ℝ, |p'.2| < 1 ∧ H i p = G i p' := by
    intro i p
    simp only [hH]
    split_ifs
    exacts [⟨A i p, hAb i p, rfl⟩, ⟨A i (p.1 + π, -p.2), hAb i _, rfl⟩]
  refine ⟨H, ⟨fun i => ?_, fun i j p q _ _ he => ?_, fun i p _ => ?_⟩, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i s y hy => ?_⟩
  · simp only [hH]
    split_ifs
    exacts [hband i, (hband i).flipBand]
  · obtain ⟨p', hp', hpe⟩ := hfrom i p
    obtain ⟨q', hq', hqe⟩ := hfrom j q
    exact hG.eq_of_apply_eq i j p' q' hp' hq' (hpe.symm.trans (he.trans hqe))
  · obtain ⟨p', hp', hpe⟩ := hfrom i p
    exact hpe ▸ hG.notMem i p' hp'
  · simp only [hH]
    split_ifs with h
    exacts [h, (hband i).isPositive_flipBand.2 h]
  · have e : (range fun u => (G i ∘ A i) (u, 0)) = range fun s => G i (s, f i s) := by
      simp only [comp_apply, hA0]
      exact (hsurj i).range_comp fun u => G i (u, f i u)
    simp only [hH]
    split_ifs
    exacts [e, (range_flipBand (k := fun _ => 0) fun _ => neg_zero).trans e]
  · have e : (range fun u => (G i ∘ A i) (u, lensHeight u)) = range fun s => G i (s, g i s) := by
      simp only [comp_apply, lensHeight, show ∀ u : ℝ, Real.sin u / 4 = 1 / 4 * Real.sin u from
        fun u => by ring, hAr]
      exact (hsurj i).range_comp fun u => G i (u, g i u)
    simp only [hH]
    split_ifs
    exacts [e, (range_flipBand fun u => (lensHeight_add_pi u).symm).trans e]
  · obtain ⟨u, rfl⟩ := hsurj i s
    have h0 : (A i (u, 0)).2 = f i (Φ i u) := by rw [hA0]
    have h1 : (A i (u, 1 / 4 * Real.sin u)).2 = g i (Φ i u) := by rw [hAr]
    have hc : Continuous fun τ => (A i (u, τ)).2 :=
      continuous_snd.comp ((hA i).continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨τ, hτ, hτy⟩ := intermediate_value_uIcc hc.continuousOn
      (show y ∈ uIcc ((A i (u, 0)).2) ((A i (u, 1 / 4 * Real.sin u)).2) by rwa [h0, h1])
    obtain ⟨p, hp, hpe⟩ := hto i (u, τ)
    refine ⟨p, ?_, hpe.trans (congrArg _ (Prod.ext (hfst i u τ) hτy))⟩
    rw [hp]
    have h4 : |1 / 4 * Real.sin u| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [Real.abs_sin_le_one u]
    have := abs_sub_left_of_mem_uIcc hτ
    simp only [sub_zero] at this
    exact lt_of_le_of_lt (this.trans h4) (by norm_num)

end Isotopy

namespace Surgery.TriangleFrame

open Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {t : ℕ} (F : TriangleFrame S t)

omit [RiemannSurface S] in
/-- The thinner bands of the tunnels avoid the cross and the basepoint. -/
theorem isBandFamily_half :
    IsBandFamily (F.torus '' cross F.radius ∪ {F.base})
      fun i (p : ℝ × ℝ) => F.band i (p.1, 1 / 2 * p.2) := by
  have hb : ∀ p : ℝ × ℝ, |p.2| < 1 → |1 / 2 * p.2| < 1 / 2 := fun p hp => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  refine ⟨fun i => isBand_scale (F.isBand i) (by norm_num) (by norm_num),
    fun i j p q hp hq h => F.band_disjoint i j _ _ ((hb p hp).trans (by norm_num))
      ((hb q hq).trans (by norm_num)) h, fun i p hp => ?_⟩
  rintro (⟨x, hx, he⟩ | he)
  · exact F.band_ne_torus i _ ((hb p hp).trans (by norm_num)) x hx he.symm
  · exact F.base_outside (Or.inl (mem_iUnion.2 ⟨i, (p.1, 1 / 2 * p.2), hb p hp, he⟩))

omit [RiemannSurface S] in
/-- The outside of the inner bands and the inner cross is off two families of graphs with sets
in the inner cross. -/
theorem outside_subset_offCurves {a b : Fin (t + 1) → Circle → S} {f g : ℝ → ℝ}
    (hfb : ∀ s, |f s| < 1 / 2) (hgb : ∀ s, |g s| < 1 / 2) {T₁ T₂ : Set S}
    (hT₁ : T₁ ⊆ F.torus '' cross (F.radius / 2)) (hT₂ : T₂ ⊆ F.torus '' cross (F.radius / 2))
    (hA : circleSet a = (⋃ i, range fun s => F.band i (s, f s)) ∪ T₁)
    (hB : circleSet b = (⋃ i, range fun s => F.band i (s, g s)) ∪ T₂) :
    ((⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2))ᶜ ⊆
      offCurves (range ∘ a) (range ∘ b) := by
  show _ ⊆ (circleSet a ∪ circleSet b)ᶜ
  rw [compl_subset_compl, hA, hB]
  rintro x ((h | h) | h | h)
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact Or.inl (mem_iUnion.2 ⟨i, (s, f s), hfb s, rfl⟩)
  · exact Or.inr (hT₁ h)
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    exact Or.inl (mem_iUnion.2 ⟨i, (s, g s), hgb s, rfl⟩)
  · exact Or.inr (hT₂ h)

/-- **The table of two families of graphs with marked points.**  Let the two families be the
graphs of `f` and `g` with sets `T₁`, `T₂` in the inner cross, and let the marked set `W` hold the
basepoint and lie otherwise on the torus.  If every point of the inner cross off the families is
joined to `W` and the two families have no common points but those of the graphs and the points
`q u`, then in positive bands `H` as above the regions without a marked point are the lenses, and
no `q u` has a quarter in one of them. -/
theorem exists_lensTable_of_marked {a b : Fin (t + 1) → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (hna : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a k (Circle.exp θ))
    (hnb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b k (Circle.exp θ))
    {f g : ℝ → ℝ} (hfp : Periodic f (2 * π))
    (hgp : Periodic g (2 * π)) (hfb : ∀ s, |f s| < 1 / 2) (hgb : ∀ s, |g s| < 1 / 2)
    {T₁ T₂ : Set S}
    (hT₁ : T₁ ⊆ F.torus '' cross (F.radius / 2)) (hT₂ : T₂ ⊆ F.torus '' cross (F.radius / 2))
    (hA : circleSet a = (⋃ i, range fun s => F.band i (s, f s)) ∪ T₁)
    (hB : circleSet b = (⋃ i, range fun s => F.band i (s, g s)) ∪ T₂)
    {W : Set S} (hbase : F.base ∈ W) (hW : W ⊆ F.torus '' cross F.radius ∪ {F.base})
    (hjoin : ∀ z ∈ cross (F.radius / 2), F.torus z ∈ offCurves (range ∘ a) (range ∘ b) →
      ∃ w ∈ W, w ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) (F.torus z))
    {U : Type*} {q : U → S} (hq : Injective q) (hqT : ∀ u, q u ∈ T₁ ∩ T₂)
    (honly : ∀ x ∈ circleSet a ∩ circleSet b,
      (∃ i s, f s = g s ∧ x = F.band i (s, f s)) ∨ ∃ u, q u = x)
    {H : Fin t → ℝ × ℝ → S} (hH : IsBandFamily (F.torus '' cross F.radius ∪ {F.base}) H)
    (hpos : ∀ i, IsPositiveAt (H i) 0)
    (hH0 : ∀ i, (range fun u => H i (u, 0)) = range fun s => F.band i (s, f s))
    (hH1 : ∀ i, (range fun u => H i (u, lensHeight u)) = range fun s => F.band i (s, g s))
    (hbetween : ∀ i s, ∀ y ∈ uIcc (f s) (g s), ∃ p : ℝ × ℝ,
      |p.2| < 1 / 2 ∧ H i p = F.band i (s, y)) :
    ∃ T : RegionTable (range ∘ a) (range ∘ b) W (Fin t × Bool) ((Fin t × Bool) ⊕ U),
      (∀ c : Fin t × Bool, T.region c = bandLenses (H c.1) c.2) ∧
      (∀ c : Fin t × Bool, (T.crossing (.inl c) : S) = H c.1 (Isotopy.cornerAngle c.2, 0)) ∧
      (∀ u, (T.crossing (.inr u) : S) = q u) ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ u j, T.quarter (.inr u) j = none := by
  have hT₁' : T₁ ⊆ F.torus '' cross F.radius := hT₁.trans (image_mono F.cross_half_subset)
  have hT₂' : T₂ ⊆ F.torus '' cross F.radius := hT₂.trans (image_mono F.cross_half_subset)
  have hlens : IsLensFamily (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) H := by
    refine ⟨hH.isBand, hH.eq_of_apply_eq, hpos, fun i p hp => ?_, fun i p hp => ?_⟩
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      show H i p ∈ circleSet a ↔ _
      rw [hA]
      constructor
      · rintro (h | h)
        · obtain ⟨k, hk⟩ := mem_iUnion.1 h
          rw [← hH0 k] at hk
          obtain ⟨v, hv⟩ := hk
          obtain rfl := hH.eq_of_apply_eq k i (v, 0) p (by simp) hp1 hv
          exact ((hH.isBand k).injective (v, 0) p (by simp) hp1 hv).1.symm
        · exact absurd (Or.inl (hT₁' h)) (hH.notMem i p hp1)
      · intro h
        refine Or.inl (mem_iUnion.2 ⟨i, ?_⟩)
        rw [← hH0 i]
        exact ⟨p.1, by rw [← h]⟩
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      show H i p ∈ circleSet b ↔ _
      rw [hB]
      constructor
      · rintro (h | h)
        · obtain ⟨k, hk⟩ := mem_iUnion.1 h
          rw [← hH1 k] at hk
          obtain ⟨v, hv⟩ := hk
          have hl : |lensHeight v| < 1 := (abs_lensHeight_lt v).trans (by norm_num)
          obtain rfl := hH.eq_of_apply_eq k i (v, lensHeight v) p hl hp1 hv
          obtain ⟨h2, m, hm⟩ := (hH.isBand k).injective (v, lensHeight v) p hl hp1 hv
          rw [← h2, show v = p.1 + m * (2 * π) by simp only at hm; linarith, lensHeight, lensHeight,
            Real.sin_add_int_mul_two_pi]
        · exact absurd (Or.inl (hT₂' h)) (hH.notMem i p hp1)
      · intro h
        refine Or.inl (mem_iUnion.2 ⟨i, ?_⟩)
        rw [← hH1 i]
        exact ⟨p.1, congrArg (H i) (Prod.ext rfl h.symm)⟩
  set X : Set S := offCurves (range ∘ a) (range ∘ b)
  have hXeq : X = (circleSet a ∪ circleSet b)ᶜ := rfl
  have houtX := F.outside_subset_offCurves hfb hgb hT₁ hT₂ hA hB
  have hbandX : ∀ i s τ, |τ| < 1 → τ ≠ f s → τ ≠ g s → F.band i (s, τ) ∈ X := by
    intro i s τ hτ h₁ h₂
    rw [hXeq, hA, hB, mem_compl_iff, mem_union,
      F.band_mem_iff i hfp (fun s => (hfb s).trans (by norm_num)) hT₁' hτ,
      F.band_mem_iff i hgp (fun s => (hgb s).trans (by norm_num)) hT₂' hτ]
    exact fun h => h.elim h₁ h₂
  have hout : ∀ x ∈ X, (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → H i p ≠ x) →
      ∃ w ∈ W, w ∈ connectedComponentIn X x := by
    intro x hx hoff
    by_cases h1 : x ∈ ⋃ i, F.band i '' {p | |p.2| < 1 / 2}
    · refine ⟨F.base, hbase, ?_⟩
      obtain ⟨i, ⟨s, y⟩, hy, rfl⟩ := mem_iUnion.1 h1
      have hy' : |y| < 1 / 2 := hy
      have hn : y ∉ uIcc (f s) (g s) := fun hm => by
        obtain ⟨p, hp, he⟩ := hbetween i s y hm
        exact hoff i p hp he
      obtain ⟨hy₁, hy₂⟩ := abs_lt.1 hy'
      rw [mem_uIcc] at hn
      rcases lt_or_ge y (f s) with hl | hl
      · have hl' : y < g s := by
          by_contra hg'
          exact hn (Or.inr ⟨not_lt.1 hg', hl.le⟩)
        refine F.base_mem_component_band houtX i (e := -(1 / 2)) (by norm_num) fun τ hτ => ?_
        rw [uIcc_of_ge hy₁.le] at hτ
        exact hbandX i s τ (abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
          (hτ.2.trans_lt hl).ne (hτ.2.trans_lt hl').ne
      · have hl₁ : f s < y := hl.lt_of_ne fun e => by
          exact hn (by rcases le_total y (g s) with h | h
                       · exact Or.inl ⟨e.le, h⟩
                       · exact Or.inr ⟨h, e.ge⟩)
        have hl₂ : g s < y := by
          by_contra hg'
          exact hn (Or.inl ⟨hl, not_lt.1 hg'⟩)
        refine F.base_mem_component_band houtX i (e := 1 / 2) (by norm_num) fun τ hτ => ?_
        rw [uIcc_of_le hy₂.le] at hτ
        exact hbandX i s τ (abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
          (hl₁.trans_le hτ.1).ne' (hl₂.trans_le hτ.1).ne'
    by_cases h2 : x ∈ F.torus '' cross (F.radius / 2)
    · obtain ⟨z, hz, rfl⟩ := h2
      exact hjoin z hz hx
    · exact ⟨F.base, hbase, F.base_mem_component_outside houtX fun h => h.elim h1 h2⟩
  have hqband : ∀ u i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → H i p ≠ q u := fun u i p hp h =>
    hH.notMem i p (hp.trans_lt (by norm_num)) (h ▸ Or.inl (hT₁' (hqT u).1))
  have hqA : ∀ u, q u ∈ circleSet a := fun u => hA ▸ Or.inr (hqT u).1
  have hqB : ∀ u, q u ∈ circleSet b := fun u => hB ▸ Or.inr (hqT u).2
  have hqmem : ∀ x, (∃ u, q u = x) ↔ x ∈ curveUnion (range ∘ a) ∩ curveUnion (range ∘ b) ∧
      ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → H i p ≠ x := by
    refine fun x => ⟨?_, fun ⟨hx, hoff⟩ => (honly x hx).resolve_left ?_⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨hqA u, hqB u⟩, fun i p hp => hqband u i p hp.le⟩
    · rintro ⟨i, s, hs, rfl⟩
      obtain ⟨p, hp, he⟩ := hbetween i s (f s) left_mem_uIcc
      exact hoff i p hp he
  have hchart : ∀ u, ∃ Φ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (q u) Φ ∧
      (∀ z ∈ Φ.source, (z ∈ curveUnion (range ∘ a) ↔ (Φ z).im = 0) ∧
        (z ∈ curveUnion (range ∘ b) ↔ (Φ z).re = 0)) ∧
      ∀ j, ∃ w ∈ W, w ∈ connectedComponentIn X (quadrantPoint (CornerChart.onUniv Φ) j) := by
    intro u
    have hU : (⋃ i, H i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ ∈ 𝓝 (q u) := by
      refine (isClosed_iUnion_of_finite fun i =>
        (hH.isBand i).isClosed_image_middle).isOpen_compl.mem_nhds ?_
      rintro h
      obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 h
      exact hqband u i p (abs_le.2 hp) he
    obtain ⟨k, v, hk⟩ := mem_iUnion.1 (hqA u)
    obtain ⟨l, v', hl⟩ := mem_iUnion.1 (hqB u)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective v'
    obtain ⟨_, _, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ :=
      exists_straightening_crossing (n := 1) one_ne_zero ha hb hab hna hnb (hk.trans hl.symm)
        (U := (⋃ i, H i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ) (hk.symm ▸ hU)
    rw [hk] at hΨ
    refine ⟨Ψ, hΨ, hax, fun j => hout _ (quadrantPoint_mem_offCurves
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) j)
      fun i p hp he => ?_⟩
    have hsrc : quadrantPoint (CornerChart.onUniv Ψ) j ∈ Ψ.source := Ψ.map_target (by
      rw [hΨ.target_eq, Metric.mem_ball, dist_zero_right]
      exact (CornerChart.middle_mem_sector j).1)
    exact hΨU hsrc (mem_iUnion.2 ⟨i, p, ⟨trivial, abs_le.1 hp.le⟩, he⟩)
  exact hlens.exists_table (fun i p hp h => hH.notMem i p hp (hW h)) hout q hq hqmem hchart

/-- **The table of two upper families in given bands.**  Let the first family be the graphs of `f`
with a set `T₁` and the second the graphs of `g` with a set `T₂`, where `T₁`, `T₂` lie in the inner
cross, lifting there to a closed set `Z` with cells reaching outside, and let positive bands `H`
have the graphs as cores and as graphs of `sin / 4`, with what lies between within half width.  If
the two families have no common points but those of the graphs and `q ∈ T₁ ∩ T₂`, then the regions
without the basepoint are the lenses of `H`, and `q` has no quarter in one of them. -/
theorem exists_lensTable_of_bands {a b : Fin (t + 1) → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (hna : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a k (Circle.exp θ))
    (hnb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b k (Circle.exp θ))
    {f g : ℝ → ℝ} (hfp : Periodic f (2 * π))
    (hgp : Periodic g (2 * π)) (hfb : ∀ s, |f s| < 1 / 2) (hgb : ∀ s, |g s| < 1 / 2)
    {T₁ T₂ : Set S}
    (hT₁ : T₁ ⊆ F.torus '' cross (F.radius / 2)) (hT₂ : T₂ ⊆ F.torus '' cross (F.radius / 2))
    (hA : circleSet a = (⋃ i, range fun s => F.band i (s, f s)) ∪ T₁)
    (hB : circleSet b = (⋃ i, range fun s => F.band i (s, g s)) ∪ T₂)
    {Z : Set (ℝ × ℝ)} (hZ : IsClosed Z)
    (hZT : ∀ z ∈ cross F.radius, (F.torus z ∈ T₁ ∪ T₂ ↔ z ∈ Z))
    (hcell : ∀ z ∉ Z, ∃ C, IsPreconnected C ∧ z ∈ C ∧ C ⊆ Zᶜ ∧ ∃ y ∈ C, y ∉ cross (F.radius / 2))
    {q : S} (hq : q ∈ T₁ ∩ T₂)
    (honly : ∀ x ∈ circleSet a ∩ circleSet b,
      (∃ i s, f s = g s ∧ x = F.band i (s, f s)) ∨ x = q)
    {H : Fin t → ℝ × ℝ → S} (hH : IsBandFamily (F.torus '' cross F.radius ∪ {F.base}) H)
    (hpos : ∀ i, IsPositiveAt (H i) 0)
    (hH0 : ∀ i, (range fun u => H i (u, 0)) = range fun s => F.band i (s, f s))
    (hH1 : ∀ i, (range fun u => H i (u, lensHeight u)) = range fun s => F.band i (s, g s))
    (hbetween : ∀ i s, ∀ y ∈ uIcc (f s) (g s), ∃ p : ℝ × ℝ,
      |p.2| < 1 / 2 ∧ H i p = F.band i (s, y)) :
    ∃ T : RegionTable (range ∘ a) (range ∘ b) (range fun _ : Fin 1 => F.base) (Fin t × Bool)
        ((Fin t × Bool) ⊕ Unit),
      (∀ c : Fin t × Bool, T.region c = bandLenses (H c.1) c.2) ∧
      (∀ c : Fin t × Bool, (T.crossing (.inl c) : S) = H c.1 (Isotopy.cornerAngle c.2, 0)) ∧
      (T.crossing (.inr ()) : S) = q ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  have hXeq : offCurves (range ∘ a) (range ∘ b) = (circleSet a ∪ circleSet b)ᶜ := rfl
  have hZX : ∀ w ∈ cross F.radius, w ∉ Z → F.torus w ∈ offCurves (range ∘ a) (range ∘ b) := by
    intro w hw hwZ
    rw [hXeq, hA, hB]
    rintro ((h | h) | h | h)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact F.band_ne_torus i _ ((hfb s).trans (by norm_num)) w hw hs
    · exact hwZ ((hZT w hw).1 (Or.inl h))
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact F.band_ne_torus i _ ((hgb s).trans (by norm_num)) w hw hs
    · exact hwZ ((hZT w hw).1 (Or.inr h))
  obtain ⟨T, hreg, hcr, hcq, hT, hT'⟩ := F.exists_lensTable_of_marked ha hb hab hna hnb hfp hgp
    hfb hgb hT₁ hT₂ hA hB (W := range fun _ : Fin 1 => F.base) ⟨0, rfl⟩
    (range_subset_iff.2 fun _ => Or.inr rfl) (fun z hz hx => ⟨F.base, ⟨0, rfl⟩,
      F.base_mem_component_torus (F.outside_subset_offCurves hfb hgb hT₁ hT₂ hA hB) hZ hZX hcell
        (F.cross_half_subset hz) fun hzZ => by
          rw [hXeq, hA, hB] at hx
          exact hx (((hZT z (F.cross_half_subset hz)).2 hzZ).imp Or.inr Or.inr)⟩)
    (q := fun _ : Unit => q) (fun _ _ _ => rfl) (fun _ => hq)
    (fun x hx => (honly x hx).imp_right fun h => ⟨(), h.symm⟩) hH hpos hH0 hH1 hbetween
  exact ⟨T, hreg, hcr, hcq (), hT, hT' ()⟩

/-- **The table of two upper families.**  Let the first family be the graphs of `f` with a set
`T₁` and the second the graphs of `g` with a set `T₂`, where the graphs cross twice in each tunnel
and lie in the inner bands, and `T₁`, `T₂` lie in the inner cross, lifting there to a closed set `Z`
with cells reaching outside.  If the two families have no common points but those of the graphs
and `q ∈ T₁ ∩ T₂`, then the regions without the basepoint are the lenses of the graphs, and `q`
has no quarter in one of them. -/
theorem exists_lensTable {a b : Fin (t + 1) → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (hna : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a k (Circle.exp θ))
    (hnb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b k (Circle.exp θ))
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfp : Periodic f (2 * π))
    (hgp : Periodic g (2 * π)) (hfb : ∀ s, |f s| < 1 / 2) (hgb : ∀ s, |g s| < 1 / 2)
    {c c' : ℝ} (hfg : IsTwoCrossing (fun s => 2 * g s - 2 * f s) c c') {T₁ T₂ : Set S}
    (hT₁ : T₁ ⊆ F.torus '' cross (F.radius / 2)) (hT₂ : T₂ ⊆ F.torus '' cross (F.radius / 2))
    (hA : circleSet a = (⋃ i, range fun s => F.band i (s, f s)) ∪ T₁)
    (hB : circleSet b = (⋃ i, range fun s => F.band i (s, g s)) ∪ T₂)
    {Z : Set (ℝ × ℝ)} (hZ : IsClosed Z)
    (hZT : ∀ z ∈ cross F.radius, (F.torus z ∈ T₁ ∪ T₂ ↔ z ∈ Z))
    (hcell : ∀ z ∉ Z, ∃ C, IsPreconnected C ∧ z ∈ C ∧ C ⊆ Zᶜ ∧ ∃ y ∈ C, y ∉ cross (F.radius / 2))
    {q : S} (hq : q ∈ T₁ ∩ T₂)
    (honly : ∀ x ∈ circleSet a ∩ circleSet b,
      (∃ i s, f s = g s ∧ x = F.band i (s, f s)) ∨ x = q) :
    ∃ T : RegionTable (range ∘ a) (range ∘ b) (range fun _ : Fin 1 => F.base) (Fin t × Bool)
        ((Fin t × Bool) ⊕ Unit),
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  have h2 : ∀ {y : ℝ}, |y| < 1 / 2 → |2 * y| < 1 := fun {y} hy => by
    rw [abs_mul, abs_two]
    linarith
  obtain ⟨H, hH, hpos, hH0, hH1, hbetween⟩ := F.isBandFamily_half.exists_lensBands
    (f := fun _ s => 2 * f s) (g := fun _ s => 2 * g s) (fun _ => contDiff_const.mul hf)
    (fun _ => contDiff_const.mul hg) (fun _ s => by simp only [hfp s])
    (fun _ s => by simp only [hgp s]) (fun _ s => h2 (hfb s)) (fun _ s => h2 (hgb s))
    fun _ => ⟨c, c', hfg⟩
  have hhalf : ∀ x : ℝ, 1 / 2 * (2 * x) = x := fun x => by ring
  simp only [hhalf] at hH0 hH1
  obtain ⟨T, -, -, -, hT, hT'⟩ := F.exists_lensTable_of_bands ha hb hab hna hnb hfp hgp hfb hgb
    hT₁ hT₂ hA hB hZ hZT hcell hq honly hH hpos hH0 hH1 fun i s y hy => by
      obtain ⟨p, hp, he⟩ := hbetween i s (2 * y) (by
        rw [mem_uIcc] at hy ⊢
        rcases hy with h | h
        · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
        · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
      exact ⟨p, hp, by simpa only [hhalf] using he⟩
  exact ⟨T, hT, hT'⟩

end Surgery.TriangleFrame

end FloerAnalysis
