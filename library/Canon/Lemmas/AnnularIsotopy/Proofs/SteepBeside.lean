/-
Annular tangles whose strings beside the hole are nowhere horizontal.
-/
import Canon.Lemmas.AnnularIsotopy.Proofs.VerticalMotion
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Heights
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Annular tangles with steep strings beside the hole

By the theorem of Sard an annular tangle is nowhere horizontal at almost all heights.  A thin band
about such a height is stretched beside the hole until it is higher than the hole.

## Main results

* `ComparisonTheorems.AnnularIsotopy.eventually_forall_of_isCompact`: what holds locally uniformly on a
  compact set holds uniformly.
* `ComparisonTheorems.AnnularIsotopy.ae_forall_deriv_ne_zero`: Sard's theorem for functions on the line.
* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.exists_isIsotopic_steep_beside`: every tangle is
  isotopic to one that is steep at the heights of the hole.
-/

open Set Filter Topology AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB TangleB MeasureTheory
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-- What holds near every point of a compact set for almost all parameters holds for almost all
parameters on the whole set. -/
theorem eventually_forall_of_isCompact {X Y : Type*} [TopologicalSpace Y] {l : Filter X} {K : Set Y}
    (hK : IsCompact K) {P : X → Y → Prop} (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ y ∈ K, P x y :=
  Eventually.mono (Eventually.curry (hK.mem_prod_nhdsSet_of_forall h)) fun _ hx =>
    hx.self_of_nhdsSet

/-- **Sard's theorem on the line.** Almost no number is the value of a smooth function at a critical
point. -/
theorem ae_forall_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ y, ∀ x, f x = y → deriv f x ≠ 0 := by
  have h1 : volume (f '' {x | deriv f x = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun x hx => ?_) fun x _ => by simp
    have h2 := (hf.differentiable (by simp) x).hasDerivAt
    rw [show deriv f x = 0 from hx] at h2
    simpa using h2.hasFDerivAt.hasFDerivWithinAt (s := {x | deriv f x = 0})
  filter_upwards [compl_mem_ae_iff.2 h1] with y hy x hx h0
  exact hy ⟨x, h0, hx⟩

/-- An increasing diffeomorphism that stretches a band between the heights `0` and `1` so that it
covers these heights. -/
theorem exists_stretch {y ε δ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ s : ℝ → ℝ, IsIncrDiffeo s ∧ (∀ t ∉ Ioo (-δ) (1 + δ), s t = t) ∧
      ∀ t, s t ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 ∧ |t - y| < ε := by
  obtain ⟨η, hη, hηε, hη0, hη1⟩ : ∃ η > 0, η < ε ∧ η < y ∧ η < 1 - y := by
    refine ⟨min ε (min y (1 - y)) / 2, half_pos (lt_min hε (lt_min hy.1 (sub_pos.2 hy.2))), ?_⟩
    have h0 : 0 < min ε (min y (1 - y)) := lt_min hε (lt_min hy.1 (sub_pos.2 hy.2))
    have h1 := min_le_left ε (min y (1 - y))
    have h2 := (min_le_right ε (min y (1 - y))).trans (min_le_left _ _)
    have h3 := (min_le_right ε (min y (1 - y))).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨s, hs, hl, hr, ε', hε', htr⟩ := exists_isIncrDiffeo_translate (m := 2)
    (α := ![y - η, y + η]) (β := ![y - η, y + η])
    (δ := ![-(δ / 2) - (y - η), 1 + δ / 2 - (y + η)]) (c := -δ) (d := 1 + δ) (by linarith)
    (fun i => le_rfl)
    (fun i => by fin_cases i <;> simp <;> constructor <;> linarith)
    (fun i => by fin_cases i <;> simp <;> constructor <;> linarith)
    (fun i i' hi => by
      fin_cases i <;> fin_cases i' <;> simp at hi ⊢
      constructor <;> linarith)
  have h0 : s (y - η) = -(δ / 2) := by
    rw [htr 0 (y - η) ⟨by simp [hε'.le], by simp [hε'.le]⟩]
    simp
  have h1 : s (y + η) = 1 + δ / 2 := by
    rw [htr 1 (y + η) ⟨by simp [hε'.le], by simp [hε'.le]⟩]
    simp
  refine ⟨s, hs, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_or_gt t (-δ) with h | h
    · exact hl t h
    · exact hr t (not_lt.1 fun h' => ht ⟨h, h'⟩)
  · have h2 : y - η < t := hs.strictMono.lt_iff_lt.1 (by rw [h0]; linarith [ht.1])
    have h3 : t < y + η := hs.strictMono.lt_iff_lt.1 (by rw [h1]; linarith [ht.2])
    exact ⟨⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

variable {a b : ShadedObj}

namespace GeometricTangle

/-- At some height between the edges of the hole a tangle is nowhere horizontal. -/
theorem exists_forall_isSteepAt (T : GeometricTangle a b) :
    ∃ y ∈ Ioo (0 : ℝ) 1, ∀ p ∈ T.curve, p.im = y → T.IsSteepAt p := by
  have h1 : ∀ᵐ y : ℝ, ∀ p ∈ T.curve, p.im = y → T.IsSteepAt p := by
    have h2 := eventually_forall_of_isCompact (l := ae (volume : Measure ℝ)) T.isCompact
      (P := fun y p => p ∈ T.curve → p.im = y → T.IsSteepAt p) fun p hp => by
        rcases isSteepAt_or hp with h | ⟨-, f, hf, -, -, h⟩
        · exact (h.eventually.prod_inr _).mono fun z hz hz' _ => hz hz'
        · filter_upwards [(ae_forall_deriv_ne_zero hf).prod_mk h.eventually_nhds] with z hz hzT hzy
          have h3 : f z.2.re = z.2.im := (hz.2.self_of_nhds.1 hzT).symm
          have h4 : ContinuousAt (fun s => (⟨s, f s⟩ : ℂ)) z.2.re :=
            (Complex.equivRealProdCLM.symm.continuous.comp
              (continuous_id.prodMk hf.continuous)).continuousAt
          have h5 : (⟨z.2.re, f z.2.re⟩ : ℂ) = z.2 := by rw [h3]
          rw [ContinuousAt, h5] at h4
          have h6 := isSteepAt_of_curve (T := T) (hasDerivAt_id' z.2.re)
            (hf.differentiable (by simp) z.2.re).hasDerivAt (hz.1 _ (h3.trans hzy))
            ((h4.eventually hz.2).mono fun s hs => hs.2 rfl)
          rwa [h5] at h6
    exact h2.mono fun y hy p hp => hy p hp hp
  exact (Measure.dense_of_ae h1).exists_mem_open isOpen_Ioo ⟨1 / 2, by norm_num⟩ |>.imp
    fun y hy => ⟨hy.2, hy.1⟩

/-- **Steep strings beside the hole.** Every tangle is isotopic to one that is nowhere horizontal at
the heights of the hole. -/
theorem exists_isIsotopic_steep_beside (T : GeometricTangle a b) :
    ∃ T' : GeometricTangle a b, T.IsIsotopic T' ∧
      ∀ p ∈ T'.curve, p.im ∈ Icc (0 : ℝ) 1 → T'.IsSteepAt p := by
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = a.weight := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((a.weight : ℝ) + 2) * ((b.weight : ℝ) + 1) - 1 / 2 := ⟨_, rfl⟩
  have hj0 : 0 ≤ j := hj ▸ Nat.cast_nonneg _
  have hA : ∀ {z : ℂ}, _ := fun {z} => mem_annulus' (z := z) hr (hj ▸ rfl : j + 3 / 2 = _)
    (hj ▸ rfl : j + 1 = _)
  have hfr : ∀ {z : ℂ}, _ := fun {z} => mem_frontier_annulus' (z := z) hr (hj ▸ rfl : j + 3 / 2 = _)
    (hj ▸ rfl : j + 1 = _)
  have hTf : ∀ p ∈ T.curve, p ∈ frontier (annulus a.weight b.weight) →
      p ∈ annulusMarks a.weight b.weight := fun p hp hpf => T.inter_frontier.subset ⟨hp, hpf⟩
  -- the marked points
  have hmark : ∀ p ∈ annulusMarks a.weight b.weight, p.re ∈ Ioo (-(1 / 2) : ℝ) r ∧
      (p.re ∈ Ioo 0 (j + 1) ∧ (p.im = 0 ∨ p.im = 1) ∨ p.im = -(1 / 2) ∨ p.im = j + 3 / 2) := by
    intro p hp
    have hb0 : (0 : ℝ) ≤ b.weight := Nat.cast_nonneg _
    rcases mem_annulusMarks.1 hp with ⟨⟨i, h1, h2, h3⟩, h⟩ | ⟨⟨i, h1, h2, h3⟩, h⟩
    · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have h2' : (i : ℝ) ≤ a.weight := by exact_mod_cast h2
      rw [h3, hr, hj]
      exact ⟨⟨by linarith, by nlinarith⟩, Or.inl ⟨⟨by linarith, by linarith⟩, h⟩⟩
    · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have h2' : (i : ℝ) ≤ b.weight := by exact_mod_cast h2
      rw [h3, hr, hj]
      exact ⟨⟨by nlinarith, by nlinarith⟩, Or.inr h⟩
  -- a height at which the tangle is nowhere horizontal
  obtain ⟨y, hy, hsteep⟩ := T.exists_forall_isSteepAt
  obtain ⟨ε, hε, hband⟩ : ∃ ε > 0, ∀ p ∈ T.curve, |p.im - y| < ε → T.IsSteepAt p := by
    have h1 := (T.isCompact_setOf_not_isSteepAt.image Complex.continuous_im).isClosed
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (h1.isOpen_compl.mem_nhds (x := y) (by
      rintro ⟨p, ⟨hp, hps⟩, hpy⟩
      exact hps (hsteep p hp hpy)))
    exact ⟨ε, hε, fun p hp hpy => by_contra fun hps =>
      h (show p.im ∈ Metric.ball y ε from hpy) ⟨p, ⟨hp, hps⟩, rfl⟩⟩
  -- the tangle keeps a distance from the upright edges of the hole
  obtain ⟨δ, hδ, hδ2, hedge⟩ : ∃ δ > 0, δ < 1 / 2 ∧
      ∀ p ∈ T.curve, p.re = 0 ∨ p.re = j + 1 → p.im ∉ Icc (-δ) (1 + δ) := by
    have h1 : IsCompact (T.curve ∩ {p | p.re = 0 ∨ p.re = j + 1}) :=
      T.isCompact.inter_right ((isClosed_eq Complex.continuous_re continuous_const).union
        (isClosed_eq Complex.continuous_re continuous_const))
    obtain ⟨δ, hδ, h2⟩ := h1.exists_forall_le' (f := fun p => max (-p.im) (p.im - 1)) (a := 0)
      (by fun_prop) fun p hp => by
        by_contra hcon
        obtain ⟨h3, h4⟩ := max_le_iff.1 (not_lt.1 hcon)
        have h5 : p ∈ frontier (annulus a.weight b.weight) := hfr.2 (Or.inr ⟨by
          rcases hp.2 with h | h <;> rw [h] <;> constructor <;> linarith,
          ⟨by linarith, by linarith⟩, hp.2.imp_right Or.inl⟩)
        obtain ⟨-, ⟨h6, -⟩ | h6 | h6⟩ := hmark p (hTf p hp.1 h5)
        · rcases hp.2 with h | h
          · exact h6.1.ne' h
          · exact h6.2.ne h
        · linarith
        · linarith
    refine ⟨min δ (1 / 2) / 2, half_pos (lt_min hδ one_half_pos), ?_, fun p hp hpe hI => ?_⟩
    · linarith [min_le_right δ (1 / 2)]
    · have h3 := min_le_left δ (1 / 2)
      rcases le_max_iff.1 (h2 p ⟨hp, hpe⟩) with h4 | h4
      · linarith [hI.1]
      · linarith [hI.2]
  obtain ⟨s, hs, hfix, hstretch⟩ := exists_stretch hy hε hδ
  -- the regions beside the hole
  let B : Set ℂ := {z | z.re ∈ Ioo (-(1 / 2) : ℝ) 0 ∪ Ioo (j + 1) r}
  have hB : IsOpen B := (isOpen_Ioo.union isOpen_Ioo).preimage Complex.continuous_re
  let k : ℂ → ℝ := B.indicator fun z => s z.im - z.im
  have hkB : ∀ z ∈ B, k z = s z.im - z.im := fun z hz => indicator_of_mem hz _
  have hkB' : ∀ z ∉ B, k z = 0 := fun z hz => indicator_of_notMem hz _
  have hkfix : ∀ z : ℂ, z.im ∉ Ioo (-δ) (1 + δ) → k z = 0 := fun z hz => by
    by_cases hzB : z ∈ B
    · rw [hkB z hzB, hfix _ hz, sub_self]
    · exact hkB' z hzB
  have hnear : ∀ p : ℂ, p.im ∉ Icc (-δ) (1 + δ) → ∀ᶠ z in 𝓝 p, k z = 0 := fun p hp => by
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (isClosed_Icc.isOpen_compl.mem_nhds hp)] with z hz
    exact hkfix z fun h => hz ⟨h.1.le, h.2.le⟩
  have hover : ∀ p : ℂ, p.re ∈ Ioo 0 (j + 1) → ∀ᶠ z in 𝓝 p, k z = 0 := fun p hp => by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)] with
      z hz
    refine hkB' z ?_
    rintro (h | h)
    · exact lt_asymm hz.1 h.2
    · exact lt_asymm hz.2 h.1
  -- a point of the tangle that is not beside the hole
  have hside : ∀ p ∈ T.curve, p ∉ B → p.re ∈ Icc 0 (j + 1) := fun p hp hpB => by
    have h1 := hA.1 (T.subset_annulus hp)
    have h2 : p.re ≠ -(1 / 2) := fun h => (hmark p (hTf p hp (hfr.2
      (Or.inl ⟨h1.1.1, h1.1.2, Or.inl h⟩)))).1.1.ne' h
    have h3 : p.re ≠ r := fun h => (hmark p (hTf p hp (hfr.2
      (Or.inl ⟨h1.1.1, h1.1.2, Or.inr (Or.inl h)⟩)))).1.2.ne h
    constructor
    · by_contra h
      exact hpB (Or.inl ⟨lt_of_le_of_ne h1.1.1.1 (Ne.symm h2), not_le.1 h⟩)
    · by_contra h
      exact hpB (Or.inr ⟨not_le.1 h, lt_of_le_of_ne h1.1.1.2 h3⟩)
  obtain ⟨T', hi, hT'⟩ := T.exists_isIsotopic_vertical (k := k)
    (fun p hp => by
      rcases hfr.1 hp with ⟨h1, -, h3 | h3 | h3⟩ | ⟨h1, -⟩
      · refine hkB' p ?_
        rintro (h | h)
        · exact h.1.ne' h3
        · linarith [h.1]
      · refine hkB' p ?_
        rintro (h | h)
        · have hb0 : (0 : ℝ) ≤ b.weight := Nat.cast_nonneg _
          have h4 := h.2
          rw [h3, hr] at h4
          nlinarith
        · exact h.2.ne h3
      · exact hkfix p fun h => by rcases h3 with h3 | h3 <;> linarith [h.1, h.2]
      · refine hkB' p ?_
        rintro (h | h)
        · exact absurd h1.1 (not_le.2 h.2)
        · exact absurd h1.2 (not_le.2 h.1))
    (fun p hp => by
      obtain ⟨-, ⟨h1, -⟩ | h1⟩ := hmark p hp
      · exact hover p h1
      · exact hnear p fun h => by rcases h1 with h1 | h1 <;> linarith [h.1, h.2])
    (fun x => by
      by_cases hx : x ∈ Ioo (-(1 / 2) : ℝ) 0 ∪ Ioo (j + 1) r
      · have h1 : (fun y => y + k ⟨x, y⟩) = s := funext fun y => by
          rw [hkB ⟨x, y⟩ hx, add_sub_cancel]
        rw [h1]
        exact hs.strictMono
      · have h1 : (fun y => y + k ⟨x, y⟩) = id := funext fun y => by
          rw [hkB' ⟨x, y⟩ hx, add_zero, id]
        rw [h1]
        exact strictMono_id)
    (fun p hp => by
      by_cases hpB : p ∈ B
      · have h1 : HasFDerivAt (fun z : ℂ => s z.im - z.im)
            (deriv s p.im • Complex.imCLM - Complex.imCLM) p :=
          (((hs.contDiff.differentiable (by simp)) p.im).hasDerivAt.comp_hasFDerivAt p
            Complex.imCLM.hasFDerivAt).sub Complex.imCLM.hasFDerivAt
        refine ⟨fun z => s z.im - z.im, (hs.contDiff.comp Complex.imCLM.contDiff).sub
          Complex.imCLM.contDiff, ?_, ?_⟩
        · filter_upwards [hB.mem_nhds hpB] with z hz using hkB z hz
        · rw [h1.fderiv]
          simpa using hs.deriv_pos p.im
      · refine ⟨fun _ => 0, contDiff_const, ?_, by simp⟩
        by_cases hpI : p.im ∈ Icc (-δ) (1 + δ)
        · have h1 := hside p hp hpB
          exact hover p ⟨lt_of_le_of_ne h1.1 fun h => hedge p hp (Or.inl h.symm) hpI,
            lt_of_le_of_ne h1.2 fun h => hedge p hp (Or.inr h) hpI⟩
        · exact hnear p hpI)
  refine ⟨T', hi, fun q hq hqI => ?_⟩
  rw [hT'] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  beta_reduce at hqI ⊢
  by_cases hpB : p ∈ B
  · have h0 : p.im + k p = s p.im := by rw [hkB p hpB, add_sub_cancel]
    obtain ⟨h1, h2⟩ := hstretch p.im (by rwa [← h0])
    obtain ⟨g, hg, hgp, h⟩ := hband p hp h2
    have hpm : p ∉ annulusMarks a.weight b.weight := fun hpm => by
      rcases (hmark p hpm).2 with ⟨-, h3 | h3⟩ | h3 | h3 <;> linarith [h1.1, h1.2]
    have h3 : Tendsto (fun t : ℝ => (⟨g t, t⟩ : ℂ)) (𝓝 p.im) (𝓝 p) := by
      have h4 := (contDiff_mk hg contDiff_id).continuous.tendsto p.im
      simpa [hgp] using h4
    have h4 := isSteepAt_of_curve (T := T') (hg.differentiable (by simp) p.im).hasDerivAt
      (hs.contDiff.differentiable (by simp) p.im).hasDerivAt (hs.deriv_pos _).ne' (by
        filter_upwards [h3.eventually h, h3.eventually (hB.mem_nhds hpB),
          h3.eventually (annulus_mem_nhds hp hpm)] with t h4 h5 h6
        rw [hT']
        refine ⟨⟨g t, t⟩, h4.2 ⟨h6, rfl⟩, ?_⟩
        simp only [hkB (⟨g t, t⟩ : ℂ) h5, add_sub_cancel])
    rwa [hgp, ← h0] at h4
  · have h0 : (⟨p.re, p.im + k p⟩ : ℂ) = p := by rw [hkB' p hpB, add_zero]
    rw [h0] at hqI ⊢
    have h1 := hside p hp hpB
    refine T'.exists_graph (hTf p hp (hfr.2 (Or.inr ⟨h1, hqI, ?_⟩)))
    by_contra hcon
    simp only [not_or] at hcon
    exact (hA.1 (T.subset_annulus hp)).2 ⟨⟨lt_of_le_of_ne h1.1 (Ne.symm hcon.1),
      lt_of_le_of_ne h1.2 hcon.2.1⟩, lt_of_le_of_ne hqI.1 (Ne.symm hcon.2.2.1),
      lt_of_le_of_ne hqI.2 hcon.2.2.2⟩

end GeometricTangle

end ComparisonTheorems.AnnularIsotopy
