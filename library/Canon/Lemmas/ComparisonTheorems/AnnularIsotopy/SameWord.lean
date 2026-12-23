/-
Two curves in an annulus that are read as the same word are isotopic.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Coordinates
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Motion
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.ReadMatching

/-!
# Curves read as the same word

Two curves in the annulus `A_{j,k}` that are read as the same word from top to bottom are isotopic
relative to the annulus: the points of one move on straight segments to their partners on the other.

## Main results

* `ComparisonTheorems.AnnularIsotopy.IsPlotted.exists_isAmbientIsotopyRel`: the isotopy.
-/

open Set Filter Function PlanarAlgebra PlanarAlgebraB TangleB IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

variable {j k : ℕ}

/-- Two points inside the annulus that are both above the hole, both below it, both on its left or
both on its right are joined by a segment inside the annulus. -/
theorem add_smul_sub_notMem_frontier {z z' : ℂ} (hz : z ∈ annulus j k)
    (hzf : z ∉ frontier (annulus j k)) (hz' : z' ∈ annulus j k)
    (hzf' : z' ∉ frontier (annulus j k))
    (h : (1 < z.im ∧ 1 < z'.im) ∨ (z.im < 0 ∧ z'.im < 0) ∨ (z.re < 0 ∧ z'.re < 0) ∨
      ((j : ℝ) + 1 < z.re ∧ (j : ℝ) + 1 < z'.re)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    z + σ • (z' - z) ∉ frontier (annulus j k) := by
  obtain ⟨h1, h2⟩ := mem_Ioo_of_notMem_frontier hz hzf
  obtain ⟨h1', h2'⟩ := mem_Ioo_of_notMem_frontier hz' hzf'
  have hre : ∀ {S : Set ℝ}, Convex ℝ S → z.re ∈ S → z'.re ∈ S → (z + σ • (z' - z)).re ∈ S := by
    intro S hS h3 h4
    have := hS.add_smul_sub_mem h3 h4 hσ
    simpa using this
  have him : ∀ {S : Set ℝ}, Convex ℝ S → z.im ∈ S → z'.im ∈ S → (z + σ • (z' - z)).im ∈ S := by
    intro S hS h3 h4
    have := hS.add_smul_sub_mem h3 h4 hσ
    simpa using this
  have h3 := hre (convex_Ioo _ _) h1 h1'
  have h4 := him (convex_Ioo _ _) h2 h2'
  rw [mem_frontier_annulus' rfl rfl rfl]
  rintro (⟨-, -, h5 | h5 | h5 | h5⟩ | ⟨h5, h6, -⟩)
  · exact h3.1.ne' h5
  · exact h3.2.ne h5
  · exact h4.1.ne' h5
  · exact h4.2.ne h5
  · rcases h with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩
    · exact absurd h6.2 (not_le.2 (him (convex_Ioi 1) h7 h8))
    · exact absurd h6.1 (not_le.2 (him (convex_Iio 0) h7 h8))
    · exact absurd h5.1 (not_le.2 (hre (convex_Iio 0) h7 h8))
    · exact absurd h5.2 (not_le.2 (hre (convex_Ioi _) h7 h8))

/-- Near a marked point the boundary of the annulus is horizontal. -/
theorem eventually_im_eq_of_mem_frontier {p : ℂ} (hp : p ∈ annulusMarks j k) :
    ∀ᶠ z in 𝓝 p, z ∈ frontier (annulus j k) → z.im = p.im := by
  obtain ⟨L, hL, hLA⟩ := eventually_mem_annulus_iff hp
  filter_upwards [hLA.eventually_nhds] with z hz hzf
  have hzA : z ∈ annulus j k := (isClosed_annulus j k).frontier_subset hzf
  have h1 : L p ≤ L z := hz.self_of_nhds.1 hzA
  have h2 : L p = L z := by
    by_contra hne
    refine hzf.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [hz, L.continuous.continuousAt.eventually_const_lt (lt_of_le_of_ne h1 hne)] with
      z' h3 h4
    exact h3.2 h4.le
  rcases hL with rfl | rfl
  · exact h2.symm
  · simpa using h2.symm


/-- Curves that are read as the same word have equally many points on the left of every point of the
vertical continuations. -/
theorem IsPlotted.rank_eq_of_mem_rays {T T' : Set ℂ} {P P' : List ℂ} {w : List Entry}
    (h : IsPlotted j k T P w) (h' : IsPlotted j k T' P' w) (hole : ∃ g ∈ w, g.2.isRight) {z : ℂ}
    (hz : z ∈ rays j k) : rank (T' ∪ rays j k) z = rank (T ∪ rays j k) z := by
  rcases hz with ⟨⟨i, h1, h2, h3⟩, h4⟩ | ⟨-, h4⟩
  · have h5 := h.rank_of_re_eq h4 h1 h2 h3
    have h6 := h'.rank_of_re_eq h4 h1 h2 h3
    have h7 := h.ncard_left_eq h' hole h4
    omega
  · rw [rank, rank, h.row_union_rays_of_outer h4, h'.row_union_rays_of_outer h4]

/-- **Curves that are read as the same word are isotopic.** -/
theorem IsPlotted.exists_isAmbientIsotopyRel {T T' : Set ℂ} {P P' : List ℂ} {w : List Entry}
    (h : IsPlotted j k T P w) (h' : IsPlotted j k T' P' w) (hole : ∃ g ∈ w, g.2.isRight) :
    ∃ H, IsAmbientIsotopyRel (annulus j k) H ∧ H 1 '' T = T' := by
  obtain ⟨φ, a, a', hm, hout, h01⟩ := h.exists_isMatched h' hole
  set X := T ∪ rays j k with hX
  set X' := T' ∪ rays j k with hX'
  have hφ := hm.isIncrDiffeo
  choose! F hF hFim hFrank using fun z (hz : z ∈ X) => hm.exists_partner hz
  -- a point of the second curve is the partner if height and rank agree
  have huniq : ∀ z ∈ X, ∀ v ∈ X', v.im = φ z.im → rank X' v = rank X z → F z = v :=
    fun z hz v hv h1 h2 => hm.snd.eq_of_rank_eq (hF z hz) hv ((hFim z hz).trans h1.symm)
      ((hFrank z hz).trans h2.symm)
  have hinj : ∀ z ∈ X, ∀ z' ∈ X, F z = F z' → z = z' := fun z hz z' hz' he => by
    refine hm.fst.eq_of_rank_eq hz hz' (hφ.strictMono.injective ?_) ?_
    · rw [← hFim z hz, ← hFim z' hz', he]
    · rw [← hFrank z hz, ← hFrank z' hz', he]
  have hray : ∀ z ∈ rays j k, F z = z := fun z hz => by
    refine huniq z (Or.inr hz) z (Or.inr hz) ?_ (h.rank_eq_of_mem_rays h' hole hz)
    rcases hz with ⟨-, h4⟩ | ⟨-, h4⟩
    · exact (h01 _ h4).symm
    · exact (hout _ h4).symm
  have hmark : ∀ z ∈ annulusMarks j k, F z = z := fun z hz =>
    hray z (annulusMarks_subset_rays j k hz)
  have hTX : ∀ z ∈ T, z ∈ X := fun z hz => Or.inl hz
  have hnot : ∀ z ∈ T, z ∉ annulusMarks j k → F z ∉ rays j k := fun z hz hzm hr => by
    have h1 : F (F z) = F z := hray _ hr
    have h2 : F z = z := hinj _ (Or.inr hr) z (hTX z hz) h1
    exact hzm (mem_annulusMarks_of_mem_rays (h2 ▸ hr) (h.subset_annulus hz))
  have hFT : ∀ z ∈ T, F z ∈ T' := fun z hz => by
    by_cases hzm : z ∈ annulusMarks j k
    · rw [hmark z hzm]
      exact h'.annulusMarks_subset hzm
    · exact (hF z (hTX z hz)).resolve_right (hnot z hz hzm)
  -- points that are not marked stay inside the annulus
  have hside : ∀ z ∈ T, z ∉ annulusMarks j k → ∀ σ ∈ Icc (0 : ℝ) 1,
      z + σ • (F z - z) ∉ frontier (annulus j k) := fun z hz hzm σ hσ => by
    have hz' := hFT z hz
    have hzm' : F z ∉ annulusMarks j k := fun hc =>
      hnot z hz hzm (annulusMarks_subset_rays j k hc)
    refine add_smul_sub_notMem_frontier (h.subset_annulus hz) (h.notMem_frontier hz hzm)
      (h'.subset_annulus hz') (h'.notMem_frontier hz' hzm') ?_ hσ
    have him := hFim z (hTX z hz)
    rcases lt_or_ge 1 z.im with h1 | h1
    · refine Or.inl ⟨h1, ?_⟩
      rw [him, ← h01 1 ⟨zero_le_one, le_rfl⟩]
      exact hφ.strictMono h1
    rcases lt_or_ge z.im 0 with h0 | h0
    · refine Or.inr (Or.inl ⟨h0, ?_⟩)
      rw [him, ← h01 0 ⟨le_rfl, zero_le_one⟩]
      exact hφ.strictMono h0
    have hI : z.im ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
    rw [h01 _ hI] at him
    have hmid : ∀ {z : ℂ}, z ∈ annulus j k → z ∉ annulusMarks j k → z.im ∈ Icc (0 : ℝ) 1 →
        ¬∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ z.re = i := fun hzA hzm hI hi =>
      hzm (mem_annulusMarks_of_mem_rays (Or.inl ⟨hi, hI⟩) hzA)
    have h2 : z.re < 0 ↔ (F z).re < 0 := by
      rw [h.re_neg_iff (hTX z hz), h'.re_neg_iff (hF z (hTX z hz)), him, h.ncard_left_eq h' hole hI,
        ← hFrank z (hTX z hz)]
    rcases h.re_cases (hTX z hz) hI with h3 | h3 | h3
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h2.1 h3⟩))
    · exact absurd h3 (hmid (h.subset_annulus hz) hzm hI)
    · rcases h'.re_cases (hF z (hTX z hz)) (him ▸ hI) with h4 | h4 | h4
      · have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith [h2.2 h4]
      · exact absurd h4 (hmid (h'.subset_annulus hz') hzm' (him ▸ hI))
      · exact Or.inr (Or.inr (Or.inr ⟨h3, h4⟩))
  obtain ⟨H, hH, h1⟩ := exists_isAmbientIsotopyRel_of_segments (isClosed_annulus j k) h.isCompact
    (F := F) (fun σ hσ z hz z' hz' he => by
      have hre : z.re + σ * ((F z).re - z.re) = z'.re + σ * ((F z').re - z'.re) := by
        simpa using congrArg Complex.re he
      have him : z.im + σ * ((F z).im - z.im) = z'.im + σ * ((F z').im - z'.im) := by
        simpa using congrArg Complex.im he
      rw [hFim z (hTX z hz), hFim z' (hTX z' hz')] at him
      have h1 : z.im = z'.im := by
        rcases lt_trichotomy z.im z'.im with h1 | h1 | h1
        · exact absurd him (add_mul_sub_lt hσ h1 (hφ.strictMono h1)).ne
        · exact h1
        · exact absurd him (add_mul_sub_lt hσ h1 (hφ.strictMono h1)).ne'
      have h2 : ∀ z ∈ T, ∀ z' ∈ T, z.im = z'.im → z.re < z'.re → (F z).re < (F z').re :=
        fun z hz z' hz' h1 => (hm.re_lt_iff (hTX z hz) (hTX z' hz') (hF z (hTX z hz))
          (hF z' (hTX z' hz')) h1 (hFim z (hTX z hz)) (hFim z' (hTX z' hz'))
          (hFrank z (hTX z hz)) (hFrank z' (hTX z' hz'))).1
      rcases lt_trichotomy z.re z'.re with h3 | h3 | h3
      · exact absurd hre (add_mul_sub_lt hσ h3 (h2 z hz z' hz' h1 h3)).ne
      · exact Complex.ext h3 h1
      · exact absurd hre (add_mul_sub_lt hσ h3 (h2 z' hz' z hz h1.symm h3)).ne')
    (fun p hp => by
      have hturn : ∀ i : Turn w, F (P.getD i.1 0) = P'.getD i.1 0 := fun i =>
        huniq _ (hm.fst.mem i) _ (hm.snd.mem i) (hm.apply_im i).symm (hm.rank_eq i).symm
      have hdist : ∀ ε > 0, ∀ᶠ z in 𝓝 p, |z.re - p.re| < ε ∧ |z.im - p.im| < ε := fun ε hε =>
        (Complex.continuous_re.continuousAt.eventually (Metric.ball_mem_nhds _ hε)).and
          (Complex.continuous_im.continuousAt.eventually (Metric.ball_mem_nhds _ hε))
      have hpos : ∀ {σ d : ℝ}, σ ∈ Icc (0 : ℝ) 1 → 0 < d → 1 + σ * (d - 1) ≠ 0 := fun hσ hd => by
        have := add_mul_sub_lt hσ zero_lt_one hd
        simp only [zero_add, mul_zero, sub_self] at this
        exact this.ne'
      by_cases hpq : ∃ i : Turn w, p = P.getD i.1 0
      · obtain ⟨i, rfl⟩ := hpq
        have ha := (hm.fst.isParabolaAt i).1
        have ha' := (hm.snd.isParabolaAt i).1
        set q := P.getD i.1 0 with hq
        set q' := P'.getD i.1 0 with hq'
        have hx : ContDiff ℝ ∞ fun t => q.re + t := contDiff_const.add contDiff_id
        have hx' : ContDiff ℝ ∞ fun t => invFun (a' i) (a i (q.re + t)) :=
          (ha'.invFun.comp ha).contDiff.comp hx
        have hy : ∀ b, ContDiff ℝ ∞ fun t => b + opening w i * a i (q.re + t) ^ 2 := fun b =>
          contDiff_const.add (contDiff_const.mul ((ha.contDiff.comp hx).pow 2))
        have h0 : a i q.re = 0 := (hm.fst.isParabolaAt i).2.1
        have h0' : invFun (a' i) 0 = q'.re := by
          have h3 := ha'.invFun_apply q'.re
          rwa [(hm.snd.isParabolaAt i).2.1] at h3
        refine ⟨fun t => ⟨q.re + t, q.im + opening w i * a i (q.re + t) ^ 2⟩,
          fun t => ⟨invFun (a' i) (a i (q.re + t)), q'.im + opening w i * a i (q.re + t) ^ 2⟩,
          contDiff_mk hx (hy _), contDiff_mk hx' (hy _), ?_, ?_, fun ε hε => ?_, fun σ hσ => ?_⟩
        · simp [h0]
        · rw [hturn i, ← hq']
          simp [h0, h0']
        · filter_upwards [hdist ε hε, hm.eventually_rank_eq_of_isParabolaAt i,
            (hm.fst.isParabolaAt i).2.2,
            Complex.continuous_im.continuousAt.eventually (hm.eventually_eq i)] with
            z h1 h2 h3 h4 hz
          have h5 : z.im = q.im + opening w i * a i z.re ^ 2 := h3.1 (hTX z hz)
          obtain ⟨h6, h7⟩ := h2 (hTX z hz)
          refine ⟨z.re - q.re, h1.1, ?_, ?_⟩
          · simp only [add_sub_cancel, ← h5]
          · rw [huniq z (hTX z hz) _ h6 rfl h7]
            simp only [add_sub_cancel]
            refine Complex.ext rfl ?_
            simp only
            rw [h4, h5]
            ring
        · refine Or.inl ⟨fun h1 => ?_, hside _ hp (fun hmk =>
            (h.exists_isParabolaAt i).1 (annulusMarks_subset_frontier hmk)) σ hσ⟩
          rw [deriv_mk_add_smul_sub hx (hy _) hx' (hy _)] at h1
          have h2 : deriv (fun t => q.re + t) 0 = 1 := by simp
          have h3 : 0 < deriv (fun t => invFun (a' i) (a i (q.re + t))) 0 := by
            rw [deriv_comp_const_add (f := fun t => invFun (a' i) (a i t))]
            exact (ha'.invFun.comp ha).deriv_pos _
          have h4 := congrArg Complex.re h1
          rw [h2] at h4
          exact hpos hσ h3 h4
      · have hpX := hTX p hp
        obtain ⟨g, hg, hgp, hgT⟩ := h.exists_graph p hp
          (h.notMem_of_forall_ne hp fun i hi => hpq ⟨i, hi⟩)
        obtain ⟨g', hg', hgp', hgT'⟩ := h'.exists_graph (F p) (hFT p hp)
          (h'.notMem_of_forall_ne (hFT p hp) fun i hi => hpq ⟨i, hinj _ hpX _ (hm.fst.mem i) (by
            rw [hi, hturn])⟩)
        have hup := isUprightAt_union_rays h.inter_frontier hp (h.subset_annulus hp)
          hg.continuous.continuousAt hgp hgT
        have hup' := isUprightAt_union_rays h'.inter_frontier (hFT p hp)
          (h'.subset_annulus (hFT p hp)) hg'.continuous.continuousAt hgp' hgT'
        have hpart := hm.eventually_rank_eq_of_isUprightAt hpX (hF p hpX) (hFim p hpX)
          (hFrank p hpX) hup hup'
        -- partners of points near `p` are near the partner of `p`
        have hcont : Tendsto (fun z : ℂ => (⟨continued j k (F p) g' (φ z.im), φ z.im⟩ : ℂ)) (𝓝 p)
            (𝓝 (F p)) := by
          have h1 : ContinuousAt (fun z : ℂ => φ z.im) p :=
            (hφ.contDiff.continuous.comp Complex.continuous_im).continuousAt
          have h2 := hup'.1
          rw [hFim p hpX] at h2
          have h3 : ContinuousAt (fun z : ℂ => continued j k (F p) g' (φ z.im)) p :=
            ContinuousAt.comp (g := continued j k (F p) g') h2 h1
          have h4 : Tendsto (fun z : ℂ => (⟨continued j k (F p) g' (φ z.im), φ z.im⟩ : ℂ)) (𝓝 p)
              (𝓝 ⟨continued j k (F p) g' (φ p.im), φ p.im⟩) :=
            continuous_mk_swap.continuousAt.comp (h1.prodMk h3)
          have h5 : (⟨continued j k (F p) g' (φ p.im), φ p.im⟩ : ℂ) = F p := by
            rw [← hFim p hpX, continued_im hgp']
          rwa [h5] at h4
        have hx : ContDiff ℝ ∞ fun t => p.im + t := contDiff_const.add contDiff_id
        have hφx : ContDiff ℝ ∞ fun t => φ (p.im + t) := hφ.contDiff.comp hx
        refine ⟨fun t => ⟨g (p.im + t), p.im + t⟩, fun t => ⟨g' (φ (p.im + t)), φ (p.im + t)⟩,
          contDiff_mk (hg.comp hx) hx, contDiff_mk (hg'.comp hφx) hφx, ?_, ?_, fun ε hε => ?_,
          fun σ hσ => ?_⟩
        · simp [hgp]
        · simp only [add_zero]
          rw [← hFim p hpX, hgp']
        · filter_upwards [hdist ε hε, hgT, hpart, hcont.eventually hgT'] with z h1 h2 h3 h4 hz
          obtain ⟨h5, h6⟩ := h3 (hTX z hz)
          have h7 := huniq z (hTX z hz) _ h5 rfl h6
          refine ⟨z.im - p.im, h1.2, ?_, ?_⟩
          · simp only [add_sub_cancel]
            rw [← (h2.1 hz).2]
          · rw [← h7] at h4
            have h8 := (h4.1 (hFT z hz)).2
            simp only [add_sub_cancel]
            rw [h7, h8]
        · have h1 := deriv_mk_add_smul_sub (hg.comp hx) hx (hg'.comp hφx) hφx σ 0
          have h2 : deriv (fun t => p.im + t) 0 = 1 := by simp
          have h3 : 0 < deriv (fun t => φ (p.im + t)) 0 := by
            rw [deriv_comp_const_add]
            exact hφ.deriv_pos _
          rw [h2] at h1
          by_cases hpm : p ∈ annulusMarks j k
          · refine Or.inr ⟨hmark p hpm, Complex.imCLM, ?_, eventually_im_eq_of_mem_frontier hpm⟩
            simp only [comp_apply] at h1
            rw [h1]
            exact hpos hσ h3
          · refine Or.inl ⟨fun h0 => ?_, hside p hp hpm σ hσ⟩
            simp only [comp_apply] at h1
            rw [h1] at h0
            exact hpos hσ h3 (congrArg Complex.im h0))
  refine ⟨H, hH, ?_⟩
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [h1 z hz]
    exact hFT z hz
  · intro hv
    obtain ⟨z, hz, h2, h3⟩ := hm.exists_partner' (Or.inl hv)
    have h4 : F z = v := huniq z hz v (Or.inl hv) h2 h3
    have hzT : z ∈ T := by
      refine hz.elim id fun hr => ?_
      rw [hray z hr] at h4
      rw [h4] at hr ⊢
      exact h.annulusMarks_subset (mem_annulusMarks_of_mem_rays hr (h'.subset_annulus hv))
    exact ⟨z, hzT, (h1 z hzT).trans h4⟩

end ComparisonTheorems.AnnularIsotopy
