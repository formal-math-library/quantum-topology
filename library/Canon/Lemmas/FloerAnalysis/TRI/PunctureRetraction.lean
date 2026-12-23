/-
Retractions of the strip onto compact parts of it that avoid the punctures of a triangle chart.
-/
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Canon.Lemmas.FloerAnalysis.TRI.FamilySpace
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Retractions away from the punctures

In a chart of the triangle a family of structures does not extend to the puncture, and far out
on the strip it depends on `s` only.  So we read it through a smooth map `ρ` of the strip into a
compact part of the strip without the punctures, with bounded derivatives of all orders, which
preserves the points at a given distance from the punctures up to a given time and only moves
later times to later times.

## Main results

* `FloerAnalysis.exists_punctureRetraction`: the map `ρ`.
-/

open Set Metric Filter Complex
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- Bounds on the derivatives pass through a continuous linear map, to any set that it sends
into the domain of the bounds. -/
theorem HasUniformDerivBounds.comp_clm {ι X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ι → X → Y} {s : Set X} (h : HasUniformDerivBounds ⊤ f s) (hs : UniqueDiffOn ℝ s)
    (L : Z →L[ℝ] X) (hLs : UniqueDiffOn ℝ (L ⁻¹' s)) {t : Set Z} (ht : UniqueDiffOn ℝ t)
    (hts : t ⊆ L ⁻¹' s) : HasUniformDerivBounds ⊤ (fun i z => f i (L z)) t := by
  have hpre : ∀ i, ContDiffOn ℝ ∞ (f i ∘ L) (L ⁻¹' s) := fun i =>
    (h.1 i).comp L.contDiff.contDiffOn fun _ hq => hq
  refine ⟨fun i => (hpre i).mono hts, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.2 k hk
  refine ⟨max C 0 * ‖L‖ ^ k, fun i z hz => ?_⟩
  show ‖iteratedFDerivWithin ℝ k (f i ∘ L) t z‖ ≤ _
  rw [iteratedFDerivWithin_subset hts ht hLs ((hpre i).of_le (by exact_mod_cast le_top)) hz,
    L.iteratedFDerivWithin_comp_right (h.1 i) hs hLs (hts hz) (by exact_mod_cast le_top)]
  refine ((iteratedFDerivWithin ℝ k (f i) s (L z)).norm_compContinuousLinearMap_le _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((hC i (L z) (hts hz)).trans (le_max_left _ _)) (by positivity)

/-- A smooth bounded function with bounded derivatives of all orders that is the identity on
`[-a, a]` and keeps the two outer half lines. -/
theorem exists_timeClamp (ι : Type*) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c : ℝ → ℝ, HasUniformDerivBounds ⊤ (fun _ : ι => c) univ ∧
      (∀ t, |c t| ≤ 3 * (a + 1)) ∧
      (∀ t, |t| ≤ a → c t = t) ∧ (∀ t, a ≤ t → a ≤ c t) ∧ ∀ t, t ≤ -a → c t ≤ -a := by
  set σ := Real.smoothTransition
  set c : ℝ → ℝ := fun t => t + σ (t - a) * (a + 1 - t) + σ (-t - a) * (-(a + 1) - t) with hc
  have hcd : ContDiff ℝ ∞ c := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    exact ((contDiff_id.add ((this.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))).add ((this.comp (contDiff_id.neg.sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id)))
  have hmid : ∀ t, |t| ≤ a → c t = t := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [hc, σ, Real.smoothTransition.zero_of_nonpos (show t - a ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t - a ≤ 0 by linarith)]
    ring
  have hhi : ∀ t, a ≤ t → c t = t + σ (t - a) * (a + 1 - t) := fun t ht => by
    simp only [hc, σ, Real.smoothTransition.zero_of_nonpos (show -t - a ≤ 0 by linarith)]
    ring
  have hlo : ∀ t, t ≤ -a → c t = t + σ (-t - a) * (-(a + 1) - t) := fun t ht => by
    simp only [hc, σ, Real.smoothTransition.zero_of_nonpos (show t - a ≤ 0 by linarith)]
    ring
  have htop : ∀ t, a + 1 ≤ t → c t = a + 1 := fun t ht => by
    rw [hhi t (by linarith),
      show σ (t - a) = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have hbot : ∀ t, t ≤ -(a + 1) → c t = -(a + 1) := fun t ht => by
    rw [hlo t (by linarith),
      show σ (-t - a) = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have hpos : ∀ t, a ≤ t → a ≤ c t := fun t ht => by
    rw [hhi t ht]
    nlinarith [Real.smoothTransition.nonneg (t - a), Real.smoothTransition.le_one (t - a)]
  have hneg : ∀ t, t ≤ -a → c t ≤ -a := fun t ht => by
    rw [hlo t ht]
    nlinarith [Real.smoothTransition.nonneg (-t - a), Real.smoothTransition.le_one (-t - a)]
  have hbound : ∀ t, |c t| ≤ 3 * (a + 1) := fun t => by
    rcases le_or_gt (a + 1) t with h | h
    · rw [htop t h, abs_of_nonneg (by linarith)]; linarith
    rcases le_or_gt t (-(a + 1)) with h' | h'
    · rw [hbot t h', abs_neg, abs_of_nonneg (by linarith)]; linarith
    rcases le_total a t with ht | ht
    · rw [hhi t ht, abs_le]
      constructor <;>
        nlinarith [Real.smoothTransition.nonneg (t - a), Real.smoothTransition.le_one (t - a)]
    rcases le_total (-a) t with ht' | ht'
    · rw [hmid t (abs_le.2 ⟨ht', ht⟩), abs_le]
      constructor <;> linarith
    · rw [hlo t ht', abs_le]
      constructor <;>
        nlinarith [Real.smoothTransition.nonneg (-t - a), Real.smoothTransition.le_one (-t - a)]
  refine ⟨c, ⟨fun _ => hcd.contDiffOn, fun k _ => ?_⟩, hbound, hmid, hpos, hneg⟩
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨3 * (a + 1), fun _ t _ => by
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]; exact hbound t⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(a + 1)) (b := a + 1)).exists_bound_of_continuousOn
    (hcd.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max C 0, fun _ t _ => ?_⟩
  rw [iteratedFDerivWithin_univ]
  by_cases ht : t ∈ Icc (-(a + 1)) (a + 1)
  · exact (hC t ht).trans (le_max_left _ _)
  refine le_trans (le_of_eq ?_) (le_max_right C 0)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, c =ᶠ[𝓝 t] fun _ => b := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · exact ⟨_, mem_of_superset (Iio_mem_nhds h) fun u hu => hbot u (le_of_lt hu)⟩
    · exact ⟨_, mem_of_superset (Ioi_mem_nhds h) fun u hu => htop u (le_of_lt hu)⟩
  rw [(hb.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_of_ne hk b]
  simp

/-- The strip is a set of unique differentiability. -/
theorem uniqueDiffOn_closedStrip : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- **The retraction.**  For `ε ≤ 1/4` and `a ≥ 1` a smooth map of the closed strip into a
compact part of it that avoids the origin and, if `η` is true, also the point `(1, 0)`, with
bounded derivatives: at distance more than `ε` from these points it moves no point with
`|t| ≤ a` and keeps `s` and the half lines `t ≥ a` and `t ≤ -a`. -/
theorem exists_punctureRetraction (ι : Type*) (η : Bool) {ε a : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (ha : 1 ≤ a) :
    ∃ (ρ : ℝ × ℝ → ℝ × ℝ) (B : Set (ℝ × ℝ)), IsCompact B ∧
      B ⊆ Icc (0 : ℝ) 1 ×ˢ univ ∧ (0, 0) ∉ B ∧ (η = true → (1, 0) ∉ B) ∧
      MapsTo ρ (Icc (0 : ℝ) 1 ×ˢ univ) B ∧
      HasUniformDerivBounds ⊤ (fun _ : ι => ρ) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ε < dist z (0, 0) →
        (η = true → ε < dist z (1, 0)) → (ρ z).1 = z.1 ∧
          (|z.2| ≤ a → (ρ z).2 = z.2) ∧ (a ≤ z.2 → a ≤ (ρ z).2) ∧ (z.2 ≤ -a → (ρ z).2 ≤ -a) := by
  obtain ⟨c, hc, hcb, hcmid, hchi, hclo⟩ := exists_timeClamp ι (by linarith : 0 ≤ a)
  let f₀ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  let k : ℝ := if η then 1 else 0
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set R : ℝ := 3 * (a + 1) with hR
  set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R with hQ
  set G : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, c z.2) with hG
  set F : ℝ × ℝ → ℝ × ℝ := fun z =>
    (z.1 + (1 / 4) * (f₀ z.2 * (f₀ z.1 - k * f₀ (z.1 - 1))), z.2) with hF
  have hk : k = 0 ∨ k = 1 := by cases η <;> simp [k]
  have hf : ∀ x : ℝ, 0 ≤ f₀ x ∧ f₀ x ≤ 1 := fun x => ⟨f₀.nonneg, f₀.le_one⟩
  have hfz : ∀ x : ℝ, ε ≤ |x| → f₀ x = 0 := fun x hx =>
    f₀.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  have hFd : ContDiff ℝ ∞ F := (contDiff_fst.add (contDiff_const.mul
    ((f₀.contDiff.comp contDiff_snd).mul ((f₀.contDiff.comp contDiff_fst).sub
      (contDiff_const.mul (f₀.contDiff.comp (contDiff_fst.sub contDiff_const))))))).prodMk
    contDiff_snd
  have hFQ : MapsTo F Q Q := fun z hz => by
    refine ⟨?_, hz.2⟩
    obtain ⟨h0, h1⟩ := hz.1
    show z.1 + (1 / 4) * (f₀ z.2 * (f₀ z.1 - k * f₀ (z.1 - 1))) ∈ Icc (0 : ℝ) 1
    by_cases hs : z.1 < ε
    · rw [hfz (z.1 - 1) (by rw [abs_of_nonpos (by linarith)]; linarith)]
      constructor <;> nlinarith [hf z.2, hf z.1, mul_nonneg (hf z.2).1 (hf z.1).1,
        mul_le_one₀ (hf z.2).2 (hf z.1).1 (hf z.1).2]
    rw [hfz z.1 (by rw [abs_of_nonneg h0]; linarith)]
    by_cases hs' : 1 - ε < z.1
    · constructor <;> rcases hk with hk | hk <;> rw [hk] <;>
        nlinarith [hf z.2, hf (z.1 - 1), mul_nonneg (hf z.2).1 (hf (z.1 - 1)).1,
          mul_le_one₀ (hf z.2).2 (hf (z.1 - 1)).1 (hf (z.1 - 1)).2]
    rw [hfz (z.1 - 1) (by rw [abs_of_nonpos (by linarith)]; linarith)]
    constructor <;> nlinarith
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hGQ : MapsTo G S Q := fun z hz => ⟨hz.1, abs_le.1 (hcb z.2)⟩
  refine ⟨F ∘ G, F '' Q, hQc.image hFd.continuous,
    (hFQ.image_subset).trans (prod_mono subset_rfl (subset_univ _)), ?_, ?_,
    fun z hz => ⟨G z, hGQ hz, rfl⟩, ?_, ?_⟩
  · rintro ⟨z, ⟨⟨h0, h1⟩, -⟩, hz⟩
    simp only [hF, Prod.mk.injEq] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have hb : f₀ z.2 = 1 := f₀.one_of_mem_closedBall (by simp [hz2, f₀]; linarith)
    rw [hb, one_mul] at hz1
    by_cases hs : z.1 < ε
    · rw [hfz (z.1 - 1) (by rw [abs_of_nonpos (by linarith)]; linarith)] at hz1
      have hs0 : z.1 = 0 := by nlinarith [hf z.1]
      have : f₀ z.1 = 1 := f₀.one_of_mem_closedBall (by simp [hs0, f₀]; linarith)
      rw [this, hs0] at hz1
      norm_num at hz1
    · rw [hfz z.1 (by rw [abs_of_nonneg h0]; linarith)] at hz1
      by_cases hs' : 1 - ε < z.1
      · rcases hk with hk | hk <;> rw [hk] at hz1 <;> nlinarith [hf (z.1 - 1)]
      · rw [hfz (z.1 - 1) (by rw [abs_of_nonpos (by linarith)]; linarith)] at hz1
        linarith
  · rintro hη ⟨z, ⟨⟨h0, h1⟩, -⟩, hz⟩
    simp only [hF, Prod.mk.injEq, k, if_pos hη] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have hb : f₀ z.2 = 1 := f₀.one_of_mem_closedBall (by simp [hz2, f₀]; linarith)
    rw [hb, one_mul, one_mul] at hz1
    by_cases hs : z.1 < ε
    · rw [hfz (z.1 - 1) (by rw [abs_of_nonpos (by linarith)]; linarith)] at hz1
      nlinarith [hf z.1]
    · rw [hfz z.1 (by rw [abs_of_nonneg h0]; linarith)] at hz1
      have hs1 : z.1 = 1 := by nlinarith [hf (z.1 - 1)]
      have : f₀ (z.1 - 1) = 1 := f₀.one_of_mem_closedBall (by simp [hs1, f₀]; linarith)
      rw [this, hs1] at hz1
      norm_num at hz1
  · have hsu := uniqueDiffOn_closedStrip
    have hQu : UniqueDiffOn ℝ Q :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by rw [hR]; linarith))
    have hsnd : HasUniformDerivBounds ⊤ (fun _ : ι => fun z : ℝ × ℝ => c z.2) S :=
      hc.comp_clm uniqueDiffOn_univ (ContinuousLinearMap.snd ℝ ℝ ℝ)
        uniqueDiffOn_univ hsu (subset_univ _)
    have hfst : HasUniformDerivBounds ⊤ (fun _ : ι => fun z : ℝ × ℝ => z.1) S := by
      obtain ⟨c', hc', -, hc'mid, -⟩ := exists_timeClamp ι (zero_le_one (α := ℝ))
      exact (hc'.comp_clm uniqueDiffOn_univ (ContinuousLinearMap.fst ℝ ℝ ℝ)
        uniqueDiffOn_univ hsu (subset_univ _)).congr fun _ z hz =>
        (hc'mid z.1 (abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩)).symm
    exact (HasUniformDerivBounds.of_contDiffOn_isCompact hFd.contDiffOn uniqueDiffOn_univ hQc
      (subset_univ _) subset_rfl hQu).comp (hfst.prodMk hsnd hsu) hQu hsu fun _ => hGQ
  · intro z hz h0 h1
    have hzero : f₀ (c z.2) * (f₀ z.1 - k * f₀ (z.1 - 1)) = 0 := by
      by_cases hct : f₀ (c z.2) = 0
      · rw [hct, zero_mul]
      have hlt : |c z.2| < ε := not_le.1 fun h => hct (hfz _ h)
      have hta : |z.2| ≤ a := by
        by_contra h
        rcases le_total 0 z.2 with h2 | h2
        · rw [abs_of_nonneg h2, not_le] at h
          linarith [hchi _ h.le, le_abs_self (c z.2)]
        · rw [abs_of_nonpos h2, not_le] at h
          linarith [hclo z.2 (by linarith), neg_abs_le (c z.2)]
      rw [hcmid _ hta] at hlt
      have hz0 : f₀ z.1 = 0 := hfz _ <| by
        by_contra h
        refine absurd h0 (not_lt.2 ?_)
        simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
        exact max_le (not_le.1 h).le hlt.le
      rcases hk with hk | hk
      · rw [hk, hz0]; ring
      · have hη : η = true := by cases η <;> simp_all [k]
        have hz1 : f₀ (z.1 - 1) = 0 := hfz _ <| by
          by_contra h
          refine absurd (h1 hη) (not_lt.2 ?_)
          simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
          exact max_le (not_le.1 h).le hlt.le
        rw [hz0, hz1]; ring
    refine ⟨?_, fun h => hcmid _ h, fun h => hchi _ h, fun h => hclo _ h⟩
    show z.1 + (1 / 4) * (f₀ (c z.2) * (f₀ z.1 - k * f₀ (z.1 - 1))) = z.1
    rw [hzero, mul_zero, add_zero]

end FloerAnalysis
