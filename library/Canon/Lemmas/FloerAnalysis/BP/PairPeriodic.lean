/-
The periodic domains of a diagram with a finger pair of circles added.
-/
import Canon.Lemmas.FloerAnalysis.BP.Erase
import Canon.Lemmas.FloerAnalysis.BP.NoJump
import Canon.Lemmas.FloerAnalysis.BP.PairCharts

/-!
# Periodic domains of a finger model

In a finger model the two new circles bound four kinds of pieces at each of their common points:
the lens with the new basepoint, the outside, in the region of an old basepoint, and opposite each
other the half moon and the finger.  The half moon less the finger is a periodic domain, and every
periodic domain of the larger diagram is a multiple of it plus one of the smaller diagram.

## Main definitions

* `FloerAnalysis.BP.PairData.IsFinger`: the position of an added pair of circles in a finger model.
* `FloerAnalysis.BP.fingerDomain`: the half moon less the finger.

## Main results

* `FloerAnalysis.BP.PairData.IsFinger.isSplit_fingerDomain`: it is a periodic domain.
* `FloerAnalysis.BP.PairData.IsFinger.exists_extend_add_fingerDomain`,
  `FloerAnalysis.BP.PairData.IsFinger.exists_eq_add_fingerDomain`: the decomposition.
-/

open Set Filter Metric Topology Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

/-- The function that is one on the set `H`, minus one on the set `V` and zero elsewhere. -/
def fingerDomain {S : Type*} (H V : Set S) : S → ℤ :=
  H.indicator 1 - V.indicator 1

/-- A function split along two sets is split along larger sets. -/
theorem isSplit_mono {X : Type*} [TopologicalSpace X] {A B A' B' : Set X} {φ : X → ℤ}
    (h : IsSplit A B φ) (hA : A ⊆ A') (hB : B ⊆ B') : IsSplit A' B' φ := fun q => by
  obtain ⟨U, hU, hqU, f, g, hf, hg, hfg⟩ := h q
  exact ⟨U, hU, hqU, f, g, hf.mono (sdiff_subset_sdiff_right hA),
    hg.mono (sdiff_subset_sdiff_right hB),
    fun x hx => hfg x ⟨hx.1, fun hx' => hx.2 (union_subset_union hA hB hx')⟩⟩

namespace PairData

variable {D : PointedDiagram} (P : PairData D)

/-- The position of the added pair in a finger model: `H` is the half moon, in which the new lower
circle bounds the new point `z`, `V` is the finger, and at each common point of the new circles
the lens, with the new basepoint, lies opposite the region of the old basepoint `D.w j`. -/
structure IsFinger (H V : Set D.Surface) (j : Fin D.k) : Prop where
  /-- The half moon is open. -/
  isOpen_half : IsOpen H
  /-- The finger is open. -/
  isOpen_finger : IsOpen V
  /-- The half moon ends at the new circles. -/
  frontier_half : frontier H ⊆ range P.a ∪ range P.b
  /-- The finger ends at the new circles. -/
  frontier_finger : frontier V ⊆ range P.a ∪ range P.b
  /-- The two pieces are disjoint. -/
  disjoint : Disjoint H V
  /-- The new basepoint is in neither. -/
  p_notMem : P.p ∉ H ∪ V
  /-- The old basepoints are in neither. -/
  w_notMem : ∀ m, D.w m ∉ H ∪ V
  /-- The four quarters at a common point of the new circles. -/
  quarters : ∀ e ∈ range P.a ∩ range P.b, ∃ c,
    IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) e c ∧
      cornerSet c 0 ⊆ connectedComponentIn
        (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ P.p ∧
      cornerSet c 1 ⊆ H ∧
      cornerSet c 2 ⊆ connectedComponentIn
        (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ (D.w j) ∧
      cornerSet c 3 ⊆ V

variable {P} {H V : Set D.Surface} {j : Fin D.k}

/-- The finger domain takes one value near every point off the new circles. -/
theorem IsFinger.eventually_fingerDomain (h : P.IsFinger H V j) {x : D.Surface}
    (hx : x ∉ range P.a ∪ range P.b) :
    ∀ᶠ y in 𝓝 x, fingerDomain H V y = fingerDomain H V x := by
  have key : ∀ {G : Set D.Surface}, IsOpen G → frontier G ⊆ range P.a ∪ range P.b →
      ∀ᶠ y in 𝓝 x, y ∈ G ↔ x ∈ G := by
    intro G hG hfr
    by_cases hxG : x ∈ G
    · filter_upwards [hG.mem_nhds hxG] with y hy using iff_of_true hy hxG
    · have : x ∉ closure G := fun hc => hx (hfr ⟨hc, by rwa [hG.interior_eq]⟩)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds this] with y hy
      exact iff_of_false (fun hy' => hy (subset_closure hy')) hxG
  filter_upwards [key h.isOpen_half h.frontier_half, key h.isOpen_finger h.frontier_finger]
    with y hyH hyV
  classical
  simp only [fingerDomain, Pi.sub_apply, indicator_apply, hyH, hyV, Pi.one_apply]

/-- The finger domain is constant on the regions of the larger diagram. -/
theorem IsFinger.fingerDomain_eq (h : P.IsFinger H V j) {x y : D.Surface}
    (hy : y ∈ connectedComponentIn
      (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ x) :
    fingerDomain H V y = fingerDomain H V x := by
  refine eq_of_mem_connectedComponentIn
    (U' := (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ)
    (fun q hq => h.eventually_fingerDomain fun hq' => hq ?_) hy
  rw [P.circleSet_lower, P.circleSet_upper]
  exact hq'.imp Or.inl Or.inl

/-- The values of the finger domain at the four quarters of a common point. -/
theorem IsFinger.fingerDomain_quarters (h : P.IsFinger H V j)
    {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (h0 : cornerSet c 0 ⊆ connectedComponentIn
      (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ P.p)
    (h1 : cornerSet c 1 ⊆ H)
    (h2 : cornerSet c 2 ⊆ connectedComponentIn
      (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ (D.w j))
    (h3 : cornerSet c 3 ⊆ V) :
    (∀ q ∈ cornerSet c 0, fingerDomain H V q = 0) ∧ (∀ q ∈ cornerSet c 1, fingerDomain H V q = 1) ∧
      (∀ q ∈ cornerSet c 2, fingerDomain H V q = 0) ∧
      ∀ q ∈ cornerSet c 3, fingerDomain H V q = -1 := by
  have hp := h.p_notMem
  have hw := h.w_notMem j
  simp only [mem_union, not_or] at hp hw
  refine ⟨fun q hq => (h.fingerDomain_eq (h0 hq)).trans ?_, fun q hq => ?_,
    fun q hq => (h.fingerDomain_eq (h2 hq)).trans ?_, fun q hq => ?_⟩
  · simp [fingerDomain, hp.1, hp.2]
  · simp [fingerDomain, h1 hq, disjoint_left.1 h.disjoint (h1 hq)]
  · simp [fingerDomain, hw.1, hw.2]
  · simp [fingerDomain, h3 hq, disjoint_right.1 h.disjoint (h3 hq)]

/-- The finger domain splits along the two families of the larger diagram. -/
theorem IsFinger.isSplit_fingerDomain (h : P.IsFinger H V j) :
    IsSplit (circleSet P.addPair.lower) (circleSet P.addPair.upper) (fingerDomain H V) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  refine isSplit_mono (A := range P.a) (B := range P.b) ?_
    (P.circleSet_lower ▸ subset_union_left) (P.circleSet_upper ▸ subset_union_left)
  refine isSplit_of_forall_exists P.isClosed_range.1 P.isClosed_range.2 (fun x _ y hy => ?_)
    fun e he => ?_
  · rw [← compl_eq_univ_sdiff] at hy
    exact eq_of_mem_connectedComponentIn (fun q hq => h.eventually_fingerDomain hq) hy
  · obtain ⟨c, hc, h0, h1, h2, h3⟩ := h.quarters e he
    have hconst : ∀ x ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper,
        ∀ y ∈ connectedComponentIn (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ x,
        fingerDomain H V y = fingerDomain H V x := fun x _ y hy => h.fingerDomain_eq hy
    obtain ⟨d, hd, hds, hd0, hdsub, hax⟩ := exists_crossing_chart P.addPair (p := e)
      (by rw [P.circleSet_lower, P.circleSet_upper]; exact ⟨Or.inl he.1, Or.inl he.2⟩)
      (isClosed_old.isOpen_compl.mem_nhds (disjoint_left.1 P.disjoint_new.1 he.1))
    have hc' := CornerChart.isCrossingChart_onUniv hd hds hd0 hax
    have hc'' : IsCrossingChart univ (range P.a) (range P.b) e (CornerChart.onUniv d) := by
      refine CornerChart.isCrossingChart_onUniv hd hds hd0 fun x hx => ?_
      have hx' := hdsub hx
      simp only [mem_compl_iff, mem_union, not_or] at hx'
      have hxax := hax x hx
      rw [P.circleSet_lower, P.circleSet_upper] at hxax
      simpa [hx'.1, hx'.2] using hxax
    refine ⟨_, hc'', fun q hq => ?_⟩
    have hsum : CornerChart.alternatingSum (fingerDomain H V) c = 0 := by
      obtain ⟨v0, v1, v2, v3⟩ := h.fingerDomain_quarters h0 h1 h2 h3
      have hm : ∀ i, quadrantPoint c i ∈ cornerSet c i := fun i =>
        mem_image_of_mem _ (CornerChart.middle_mem_sector i)
      simp [CornerChart.alternatingSum, v0 _ (hm 0), v1 _ (hm 1), v2 _ (hm 2), v3 _ (hm 3)]
    have hsum' : CornerChart.alternatingSum (fingerDomain H V) (CornerChart.onUniv d) = 0 := by
      rcases CornerChart.alternatingSum_eq_or_neg hconst hc' hc with h' | h' <;> simp [h', hsum]
    have hq' : ∀ i, fingerDomain H V (q i) =
        fingerDomain H V (quadrantPoint (CornerChart.onUniv d) i) := fun i => by
      have hsub : cornerSet (CornerChart.onUniv d) i ⊆
          (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ :=
        fun y hy => (hc'.cornerSet_subset i hy).2
      exact h.fingerDomain_eq ((hc'.isPreconnected_cornerSet i).subset_connectedComponentIn
        (mem_image_of_mem _ (CornerChart.middle_mem_sector i)) hsub (hq i))
    rw [sum_neg_one_pow_val_mul (fun i => fingerDomain H V (q i)), hq', hq', hq', hq']
    exact hsum'

/-- **Decomposition away from the old crossings.**  A function on the regions of the finger
model that has alternating sum zero at the crossings on the new circles and vanishes at the new
basepoint and at the old one next to it is a multiple of the finger domain plus a function that
takes one value near every point off the old circles. -/
theorem IsFinger.exists_extend_add_fingerDomain (h : P.IsFinger H V j) {e : D.Surface}
    (he : e ∈ range P.a ∩ range P.b) {φ : D.Surface → ℤ}
    (hφ : ∀ x ∈ univ \ (circleSet P.addPair.lower ∪ circleSet P.addPair.upper),
      ∀ y ∈ connectedComponentIn
          (univ \ (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)) x, φ y = φ x)
    (hsum : ∀ p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper,
      p ∈ range P.a ∪ range P.b →
        ∀ c, IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) p c →
          ∀ q : ZMod 4 → D.Surface, (∀ j, q j ∈ cornerSet c j) →
            ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0)
    (hp : φ P.p = 0) (hj : φ (D.w j) = 0) :
    ∃ (m : ℤ) (g : D.Surface → ℤ), g e = 0 ∧
      (∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧
        ∀ x ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper,
          φ x = g x + m * fingerDomain H V x := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set F : Set D.Surface := circleSet P.addPair.lower ∪ circleSet P.addPair.upper with hF
  obtain ⟨c, hc, h0, h1, h2, h3⟩ := h.quarters e he
  have hcont : ∀ x ∉ F, ∀ y ∈ connectedComponentIn Fᶜ x, φ y = φ x := fun x hx y hy =>
    hφ x ⟨mem_univ x, hx⟩ y (by rwa [← compl_eq_univ_sdiff])
  have hmid : ∀ i, ∀ q ∈ cornerSet c i, q ∈ connectedComponentIn Fᶜ (quadrantPoint c i) :=
    fun i q hq => (hc.isPreconnected_cornerSet i).subset_connectedComponentIn
      (mem_image_of_mem _ (CornerChart.middle_mem_sector i))
      (fun y hy => (hc.cornerSet_subset i hy).2) hq
  have hm : ∀ i, quadrantPoint c i ∈ cornerSet c i := fun i =>
    mem_image_of_mem _ (CornerChart.middle_mem_sector i)
  have hoffm : ∀ i, quadrantPoint c i ∉ F := fun i => (hc.cornerSet_subset i (hm i)).2
  set m := φ (quadrantPoint c 1) with hmdef
  set ψ : D.Surface → ℤ := fun x => φ x - m * fingerDomain H V x with hψ
  have hψc : ∀ x ∈ univ \ F, ∀ y ∈ connectedComponentIn (univ \ F) x, ψ y = ψ x :=
    fun x hx y hy => by
      simp only [hψ]
      rw [hφ x hx y hy, h.fingerDomain_eq (by rwa [← compl_eq_univ_sdiff] at hy)]
  have hψs : ∀ p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper,
      p ∈ range P.a ∪ range P.b → ∀ d,
        IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) p d →
          ∀ q : ZMod 4 → D.Surface, (∀ i, q i ∈ cornerSet d i) →
            ∑ i : ZMod 4, (-1) ^ i.val * ψ (q i) = 0 := fun p hp hp' d hd q hq => by
    have h' := sum_cornerSet_eq_zero_of_isSplit h.isSplit_fingerDomain hd hq
    simp only [hψ, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ m, ← Finset.mul_sum, h',
      hsum p hp hp' d hd q hq, mul_zero, sub_zero]
  -- the function vanishes at all four quarters
  have hzero : ∀ i, ∀ q ∈ cornerSet c i, ψ q = 0 := by
    obtain ⟨v0, v1, v2, v3⟩ := h.fingerDomain_quarters h0 h1 h2 h3
    have e0 : ψ (quadrantPoint c 0) = 0 := by
      have := hcont P.p (connectedComponentIn_nonempty_iff.1 ⟨_, h0 (hm 0)⟩) _ (h0 (hm 0))
      simp [hψ, v0 _ (hm 0), this, hp]
    have e1 : ψ (quadrantPoint c 1) = 0 := by simp [hψ, v1 _ (hm 1), hmdef]
    have e2 : ψ (quadrantPoint c 2) = 0 := by
      have := hcont (D.w j) (connectedComponentIn_nonempty_iff.1 ⟨_, h2 (hm 2)⟩) _ (h2 (hm 2))
      simp [hψ, v2 _ (hm 2), this, hj]
    have e3 : ψ (quadrantPoint c 3) = 0 := by
      have := hψs e (by rw [P.circleSet_lower, P.circleSet_upper]
                        exact ⟨Or.inl he.1, Or.inl he.2⟩) (Or.inl he.1) c hc _ hm
      rw [sum_neg_one_pow_val_mul (fun i => ψ (quadrantPoint c i)), e0, e1, e2] at this
      linarith
    intro i q hq
    rw [hψc _ ⟨mem_univ _, hoffm i⟩ q (by rw [← compl_eq_univ_sdiff]; exact hmid i q hq)]
    rcases quarter_cases i with rfl | rfl | rfl | rfl <;> assumption
  -- so it has one value near every point off the old circles
  have hsub : (F)ᶜ ⊆ (old (D := D))ᶜ := P.compl_subset_compl_old
  have hFeq : range P.a ∪ range P.b ∪ old (D := D) = F := P.union_circleSet.symm
  obtain ⟨hsA, hsB⟩ := P.isSplit_of_sum_eq_zero hψc hψs
  have hnear : ∃ v, ∀ᶠ q in 𝓝 e, q ∈ (range P.a ∪ range P.b ∪ old (D := D))ᶜ → ψ q = v := by
    obtain ⟨d, hdt, hd0, hdax, hds⟩ := exists_chart_of_isCrossingChart_univ hc
    refine ⟨0, ?_⟩
    filter_upwards [d.open_source.mem_nhds (hd0 ▸ d.map_target (by simp [hdt]))] with q hq hqF
    rw [hFeq] at hqF
    have hb : d q ∈ ball (0 : ℂ) 1 := hdt ▸ d.map_source hq
    have hax := hdax (d q) hb
    rw [d.left_inv hq] at hax
    obtain ⟨i, hi⟩ := exists_mem_sector (by simpa using hb) (fun h' => hqF (Or.inr (hax.2.2 h')))
      fun h' => hqF (Or.inl (hax.1.2 h'))
    exact hzero i q (hds i ▸ ⟨d q, hi, d.left_inv hq⟩)
  have hconn : IsPreconnected (range P.a) ∧ IsPreconnected (range P.b) :=
    ⟨isPreconnected_range P.a_isSmoothEmbedding.contMDiff.continuous,
      isPreconnected_range P.b_isSmoothEmbedding.contMDiff.continuous⟩
  have hev := eventually_const_of_split P.isClosed_range.1 P.isClosed_range.2 isClosed_old
    hconn.1 hconn.2 hsA hsB P.hasAxisCharts_a P.hasAxisCharts_b he.1 he.2 hnear
  have hdense : (old (D := D))ᶜ ⊆ closure Fᶜ := P.old_compl_subset_closure
  obtain ⟨g, hgψ, hgc⟩ := exists_extend_of_eventually_const (U := Fᶜ)
    isClosed_old.isOpen_compl hsub hdense ψ (fun x hx => by simpa [hFeq] using hev x hx)
  refine ⟨m, g, ?_, hgc, fun x hx => ?_⟩
  · obtain ⟨v, hv⟩ := hnear
    have heO : e ∈ (old (D := D))ᶜ := disjoint_left.1 P.disjoint_new.1 he.1
    obtain ⟨q, hq, hqF⟩ := mem_closure_iff_nhds.1 (hdense heO) _
      ((hgc e heO).and hv)
    have hz : v = 0 := by
      obtain ⟨d, hdt, hd0, hdax, hds⟩ := exists_chart_of_isCrossingChart_univ hc
      obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.1
        ((d.continuousAt_symm (by simp [hdt] : (0 : ℂ) ∈ d.target)).preimage_mem_nhds (hd0 ▸ hv))
      obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball 0 hr
      have hzc : d.symm z ∈ cornerSet c 0 := hds 0 ▸ mem_image_of_mem _ hz
      rw [← hrv hzr (by rw [hFeq]; exact (hc.cornerSet_subset 0 hzc).2), hzero 0 _ hzc]
    rw [← hq.1, hgψ hqF, hq.2 (by rwa [hFeq]), hz]
  · rw [hgψ hx]
    simp [hψ]

/-- **Decomposition.**  A periodic domain of the finger model that vanishes at the new basepoint
and at the old one next to it is a multiple of the finger domain plus a periodic domain of the
smaller diagram. -/
theorem IsFinger.exists_eq_add_fingerDomain (h : P.IsFinger H V j) {e : D.Surface}
    (he : e ∈ range P.a ∩ range P.b) {φ : D.Surface → ℤ}
    (hφ : IsPeriodicDomain univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) ∅ φ)
    (hp : φ P.p = 0) (hj : φ (D.w j) = 0) :
    ∃ (m : ℤ) (g : D.Surface → ℤ),
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) ∅ g ∧ g e = 0 ∧
        (∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧
        ∀ x ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper,
          φ x = g x + m * fingerDomain H V x := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨m, g, hge, hgc, hgeq⟩ := h.exists_extend_add_fingerDomain he hφ.1
    (fun p hp _ => hφ.2.2 p hp) hp hj
  have hcl := isClosed_circleSet P.addPair
  set ψ : D.Surface → ℤ := fun x => φ x - m * fingerDomain H V x with hψ
  have hψp : IsPeriodicDomain univ (circleSet P.addPair.lower) (circleSet P.addPair.upper)
      ∅ ψ := by
    refine ⟨fun x hx y hy => ?_, fun y hy => hy.elim, fun p hp d hd q hq => ?_⟩
    · simp only [hψ]
      rw [hφ.1 x hx y hy, h.fingerDomain_eq (by rwa [← compl_eq_univ_sdiff] at hy)]
    · have h' := sum_cornerSet_eq_zero_of_isSplit h.isSplit_fingerDomain hd hq
      simp only [hψ, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ m, ← Finset.mul_sum, h',
        hφ.2.2 p hp d hd q hq, mul_zero, sub_zero]
  refine ⟨m, g, isPeriodicDomain_of_isSplit (fun x => ?_) (fun y hy => hy.elim), hge, hgc, hgeq⟩
  -- the smaller diagram
  by_cases hxU : x ∈ circleSet D.upper
  · by_cases hxL : x ∈ circleSet D.lower
    · have hxa : x ∉ range P.a := fun h' => disjoint_left.1 P.disjoint_new.1 h' (Or.inl hxL)
      have hxb : x ∉ range P.b := fun h' => disjoint_left.1 P.disjoint_new.2 h' hxU
      obtain ⟨U, hU, hxU', f₁, g₁, hf₁, hg₁, hfg⟩ :=
        FloerAnalysis.isSplit_of_isPeriodicDomain hcl.1 hcl.2
          (fun p hp => by
            obtain ⟨d, hd, hds, hd0, -, hax⟩ := exists_crossing_chart P.addPair hp univ_mem
            exact ⟨_, CornerChart.isCrossingChart_onUniv hd hds hd0 hax⟩) hψp x
      refine ⟨U ∩ (range P.a ∪ range P.b)ᶜ,
        hU.inter (P.isClosed_range.1.union P.isClosed_range.2).isOpen_compl,
        ⟨hxU', by simp [hxa, hxb]⟩, f₁, g₁, hf₁.mono ?_, hg₁.mono ?_, fun y hy => ?_⟩
      · rintro y ⟨⟨hy, hy'⟩, hyL⟩
        refine ⟨hy, fun h' => ?_⟩
        rw [P.circleSet_lower] at h'
        exact h'.elim (fun h'' => hy' (Or.inl h'')) hyL
      · rintro y ⟨⟨hy, hy'⟩, hyU⟩
        refine ⟨hy, fun h' => ?_⟩
        rw [P.circleSet_upper] at h'
        exact h'.elim (fun h'' => hy' (Or.inr h'')) hyU
      · have hyF : y ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper := by
          rw [P.union_circleSet]
          rintro (h' | h')
          exacts [hy.1.2 h', hy.2 h']
        rw [show g y = ψ y by simp [hψ, hgeq y hyF]]
        exact hfg y ⟨hy.1.1, hyF⟩
    · refine ⟨(circleSet D.lower)ᶜ, (isClosed_circleSet D).1.isOpen_compl, hxL, 0, g,
        continuousOn_const, fun y hy => ?_, fun y _ => by simp⟩
      exact ((continuousAt_const (y := g y)).congr
        ((hgc y fun h' => h'.elim hy.1 hy.2).mono fun z hz => hz.symm)).continuousWithinAt
  · refine ⟨(circleSet D.upper)ᶜ, (isClosed_circleSet D).2.isOpen_compl, hxU, g, 0,
      fun y hy => ?_, continuousOn_const, fun y _ => by simp⟩
    exact ((continuousAt_const (y := g y)).congr
      ((hgc y fun h' => h'.elim hy.2 hy.1).mono fun z hz => hz.symm)).continuousWithinAt

end PairData

end FloerAnalysis.BP
