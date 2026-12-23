/-
Both sides of the two arcs of an upper circle with two fingers.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltFingersPair

/-!
# The two arcs of an upper circle with two fingers

Let the upper circle of a round pair have grown a finger in each of its two places, and let the
fingers end near further points on the two sides of the circle.  The common points with the lower
circle of the pair cut the upper circle into two arcs.  Each of them has one finger, so on one of
its sides the region of a further point; on the other it has the region of one of the two
basepoints of the ring.

## Main results

* `ComparisonTheorems.HatHomology.exists_mem_closure`: a finger comes near to a region.
* `ComparisonTheorems.HatHomology.IsFingered.sides`: both sides of the two arcs.
-/

open Set Metric Topology Filter Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP

/-- An arc of the unit circle between two points with real part `-1 / 2`, in angles. -/
theorem forall_exists_exp_eq {s t : ℝ} (hst : s < t) (hs : Real.cos s = -(1 / 2))
    (ht : Real.cos t = -(1 / 2)) :
    (∀ u : Circle, (u : ℂ).re < -(1 / 2) → ∃ θ ∈ Ioo s t, Circle.exp θ = u) ∨
      ∀ u : Circle, -(1 / 2) < (u : ℂ).re → ∃ θ ∈ Ioo s t, Circle.exp θ = u := by
  have hlift : ∀ (a : ℝ) (u : Circle), ∃ θ ∈ Ico a (a + 2 * π), Circle.exp θ = u ∧
      Real.cos θ = (u : ℂ).re := fun a u => by
    obtain ⟨θ, hθ, he⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos (u : ℂ).arg a
    rw [Circle.exp_arg] at he
    exact ⟨θ, hθ, he.symm, by rw [he, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]⟩
  obtain ⟨k, rfl | rfl⟩ := Real.cos_eq_cos_iff.1 (hs.trans ht.symm)
  · -- the arc is more than the whole circle
    have hk : (1 : ℝ) ≤ k := by
      have : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
      exact_mod_cast Int.cast_pos.1 this
    refine Or.inl fun u hu => ?_
    obtain ⟨θ, hθ, he, hc⟩ := hlift s u
    refine ⟨θ, ⟨hθ.1.lt_of_ne ?_, hθ.2.trans_le (by nlinarith [Real.pi_pos])⟩, he⟩
    rintro rfl
    linarith
  · -- the arc is symmetric about a multiple of `π`
    have key : ∀ u : Circle, Real.cos (s - k * π) < (-1) ^ k * (u : ℂ).re →
        ∃ θ ∈ Ioo s (2 * k * π - s), Circle.exp θ = u := by
      intro u hu
      obtain ⟨θ, hθ, he, hc⟩ := hlift (k * π - π) u
      rw [← hc, ← Real.cos_sub_int_mul_pi] at hu
      have hx : |θ - k * π| ≤ π := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hr : |θ - k * π| < k * π - s := by
        by_contra! hn
        refine hu.not_ge ?_
        rw [← Real.cos_abs (θ - k * π), ← Real.cos_neg (s - k * π), neg_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hx hn
      obtain ⟨h1, h2⟩ := abs_lt.1 hr
      exact ⟨θ, ⟨by linarith, by linarith⟩, he⟩
    rw [Real.cos_sub_int_mul_pi, hs] at key
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_one_zpow] at key
      exact Or.inr fun u hu => key u (by linarith)
    · rw [hk.neg_one_zpow] at key
      exact Or.inl fun u hu => key u (by linarith)

/-- Two points of the right circle, one off the left disc and one in it, lie in the closures of the
tip and of the half moon without the boxes. -/
theorem mem_closure_tipCore :
    (1 / 2 + Complex.I : ℂ) ∈ closure tipCore ∧
      (-(3 / 10) + 3 / 5 * Complex.I : ℂ) ∈ closure (Neg.neg ⁻¹' tipCore) := by
  constructor
  · refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun ε : ℝ => (⟨1 / 2, 1 - ε⟩ : ℂ)) ?_ ?_
    · refine tendsto_nhdsWithin_of_tendsto_nhds ((Complex.equivRealProdCLM.symm.continuous.comp
        (by fun_prop : Continuous fun δ : ℝ => ((1 / 2 : ℝ), 1 - δ))).tendsto' 0 _ ?_)
      exact Complex.ext (by norm_num) (by norm_num)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      rw [mem_tipCore_iff]
      refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
      · simp only; nlinarith [hε.1, hε.2]
      · simp only; nlinarith [hε.1, hε.2]
      · simp only at h
        linarith [(abs_le.1 h).2, hε.2]
  · refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun ε : ℝ => (⟨-(3 / 10) - ε, 3 / 5⟩ : ℂ)) ?_ ?_
    · refine tendsto_nhdsWithin_of_tendsto_nhds ((Complex.equivRealProdCLM.symm.continuous.comp
        (by fun_prop : Continuous fun δ : ℝ => (-(3 / 10) - δ, (3 / 5 : ℝ)))).tendsto' 0 _ ?_)
      exact Complex.ext (by norm_num) (by norm_num)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)] with ε hε
      rw [mem_preimage, mem_tipCore_iff]
      refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
      · simp only [Complex.neg_re, Complex.neg_im]; nlinarith [hε.1, hε.2]
      · simp only [Complex.neg_re, Complex.neg_im]; nlinarith [hε.1, hε.2]
      · simp only [Complex.neg_im] at h
        norm_num [abs_le] at h

variable {D : PointedDiagram} {Z : Set D.Surface} {P P' : PairData D} {φ : ℂ → D.Surface}
  {M : Set D.Surface} {e : D.Surface ≃ₜ D.Surface}

/-- A connected set off the other circles that holds a point of a region and one of the new upper
circle meets this circle near the region. -/
theorem exists_mem_closure (P : PairData D) {T : Set D.Surface} (hT : IsPreconnected T)
    (hl : Disjoint T (circleSet P.addPair.lower)) (hu : Disjoint T (circleSet D.upper))
    {z g : D.Surface} (hz : z ∈ T) (hzb : z ∉ range P.b) (hg : g ∈ T) (hgb : g ∈ range P.b) :
    ∃ u, P.b u ∈ T ∧ P.b u ∈ closure
      (connectedComponentIn (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)ᶜ z) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set F := circleSet P.addPair.lower ∪ circleSet P.addPair.upper with hF
  have hFo : IsOpen Fᶜ :=
    ((isClosed_iUnion_of_finite fun i => (P.addPair.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (P.addPair.isClosed_circles i).2)).isOpen_compl
  have hTF : ∀ x ∈ T, x ∈ F → x ∈ range P.b := fun x hx hxF => by
    rw [hF, P.circleSet_upper] at hxF
    exact (hxF.resolve_left (disjoint_left.1 hl hx)).resolve_right (disjoint_left.1 hu hx)
  set R := connectedComponentIn Fᶜ z
  have hRo : IsOpen R := hFo.connectedComponentIn
  obtain ⟨y, hyT, hyc, hyR⟩ : ∃ y ∈ T, y ∈ closure R ∧ y ∉ R := by
    by_contra! hn
    refine connectedComponentIn_subset Fᶜ z (hT.subset_left_of_subset_union hRo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun x hx => (em (x ∈ closure R)).imp (hn x hx) id)
      ⟨z, hz, mem_connectedComponentIn fun h => hzb (hTF z hz h)⟩ hg) ?_
    rw [hF, P.circleSet_upper]
    exact Or.inr (Or.inl hgb)
  have hyF : y ∈ F := by
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hyc _ hFo.connectedComponentIn
      (mem_connectedComponentIn hn)
    refine hyR ?_
    rw [show R = connectedComponentIn Fᶜ z from rfl, connectedComponentIn_eq hx',
      ← connectedComponentIn_eq hx]
    exact mem_connectedComponentIn hn
  obtain ⟨u, rfl⟩ := hTF y hyT hyF
  exact ⟨u, hyT, hyc⟩

namespace IsFingered

/-- The marked points do not move, and the upper circle misses them. -/
theorem apply_mem (h : IsRoundPair Z P φ) (hf : IsFingered P P' φ M e)
    (hM : ∀ v ∈ ball (0 : ℂ) 2 \ {0}, φ v ∈ M → v = 1 ∨ v = -1) {x : D.Surface} (hx : x ∈ M) :
    e x = x ∧ x ∉ range P'.b := by
  have hx' := h.notMem_places hM (Or.inl hx)
  refine ⟨hf.fix x hx', ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨h1, h2, h3⟩ := h.b_apply u
  rw [(hf.apply_eq_iff hx' u).1 hu] at h1
  rw [mem_sphere_iff_norm] at h2
  rcases hM _ h3 (h1 ▸ hx) with h4 | h4 <;> rw [h4] at h2 <;> norm_num at h2

/-- The components off the new upper circles are carried along. -/
theorem mem_upperSide (h : IsRoundPair Z P φ) (hf : IsFingered P P' φ M e)
    (hM : ∀ v ∈ ball (0 : ℂ) 2 \ {0}, φ v ∈ M → v = 1 ∨ v = -1) {q x : D.Surface} (hq : e q = q)
    (hx : e x = x) : x ∈ upperSide P' q ↔ x ∈ upperSide P q := by
  have hU : ∀ y ∈ circleSet D.upper, e y = y := fun y hy =>
    hf.fix y (h.notMem_places hM (Or.inr (Or.inl hy)))
  have hB : range P'.b ∪ circleSet D.upper = e '' (range P.b ∪ circleSet D.upper) := by
    rw [image_union, hf.b_eq, range_comp, EqOn.image_eq_self hU]
  have hmem : ∀ {y : D.Surface}, e y = y →
      (y ∈ (range P'.b ∪ circleSet D.upper)ᶜ ↔ y ∈ (range P.b ∪ circleSet D.upper)ᶜ) :=
    fun {y} hy => by
      rw [hB, mem_compl_iff, mem_compl_iff]
      nth_rw 1 [← hy]
      rw [e.injective.mem_set_image]
  by_cases hqB : q ∈ (range P.b ∪ circleSet D.upper)ᶜ
  · have he := e.image_connectedComponentIn hqB
    rw [e.image_compl, ← hB, hq] at he
    rw [upperSide, upperSide, show (⋃ i, range (D.upper i)) = circleSet D.upper from rfl, ← he]
    nth_rw 1 [← hx]
    exact e.injective.mem_set_image
  · refine iff_of_false (fun hn => hqB ((hmem hq).1 ?_)) fun hn => hqB ?_ <;>
      exact connectedComponentIn_nonempty_iff.1 ⟨x, hn⟩

/-- **Both sides of the two arcs.** -/
theorem sides (h : IsRoundPair Z P φ) (hf : IsFingered P P' φ M e)
    (hM : ∀ v ∈ ball (0 : ℂ) 2 \ {0}, φ v ∈ M → v = 1 ∨ v = -1) (hZM : Z ⊆ M)
    (h1M : φ 1 ∈ M) (h2M : φ (-1) ∈ M) {z₁ z₂ : D.Surface} (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z)
    (hz₁' : z₁ ∈ upperSide P (φ 1)) (hz₂' : z₂ ∈ upperSide P (φ (-1)))
    (hg₁ : e (P.b (-1)) ∈ connectedComponentIn ((upperSide P (φ 1) \
      φ '' (closedBall (1 / 2) 1 \ ball (-(1 / 2)) 1)) \ circleSet D.lower) z₁)
    (hg₂ : e (P.b 1) ∈ connectedComponentIn ((upperSide P (φ (-1)) \
      φ '' (closedBall (-(1 / 2)) 1 \ ball (1 / 2) 1)) \ circleSet D.lower) z₂)
    {s t : ℝ} (hst : s < t)
    (hs : P'.b (Circle.exp s) ∈ range P'.a) (ht : P'.b (Circle.exp t) ∈ range P'.a) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ θ ∈ Ioo s t,
      (∀ j, P'.b (Circle.exp θ) ∉ range (P'.addPair.lower j)) ∧ ∃ q ∈ range P'.addPair.w ∪ Z,
        ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint P'.b θ (σ * ε) ∈
          connectedComponentIn (circleSet P'.addPair.lower ∪ circleSet P'.addPair.upper)ᶜ q := by
  set F := circleSet P'.addPair.lower ∪ circleSet P'.addPair.upper
  -- the points near two regions
  have hoff : ∀ {x : D.Surface}, x ∉ circleSet P'.addPair.lower →
      ∀ j, x ∉ range (P'.addPair.lower j) := fun hx j hj => hx (mem_iUnion.2 ⟨j, hj⟩)
  have key : ∀ u u' : Circle, P'.b u ∉ circleSet P'.addPair.lower →
      P'.b u' ∉ circleSet P'.addPair.lower → (∃ θ ∈ Ioo s t, Circle.exp θ = u) →
      (∃ θ ∈ Ioo s t, Circle.exp θ = u') → ∀ q ∈ range P'.addPair.w ∪ Z,
      ∀ q' ∈ range P'.addPair.w ∪ Z, P'.b u ∈ closure (connectedComponentIn Fᶜ q) →
      P'.b u' ∈ closure (connectedComponentIn Fᶜ q') → q' ∉ upperSide P' q → ∃ θ ∈ Ioo s t,
        (∀ j, P'.b (Circle.exp θ) ∉ range (P'.addPair.lower j)) ∧ ∃ q ∈ range P'.addPair.w ∪ Z,
          ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint P'.b θ (σ * ε) ∈ connectedComponentIn Fᶜ q := by
    rintro _ _ hu hu' ⟨θ, hθ, rfl⟩ ⟨θ', hθ', rfl⟩ q hq q' hq' hc hc' hne
    rcases exists_side_of_ne P'.addPair (j := 0) (θ := θ) (θ' := θ') (hoff hu) (hoff hu') hc hc'
      (by rw [P'.circleSet_upper]; exact hne) hσ with h1 | h1
    exacts [⟨θ, hθ, hoff hu, q, hq, h1⟩, ⟨θ', hθ', hoff hu', q', hq', h1⟩]
  -- the points of the marked set
  have hMe := fun {x : D.Surface} (hx : x ∈ M) => apply_mem h hf hM hx
  have hdis := h.disjoint_upperSide
  have hne : ∀ {q q' : D.Surface}, q ∈ M → q' ∈ M → (q' ∈ upperSide P q → False) →
      q' ∉ upperSide P' q := fun hq hq' hn hn' =>
    hn ((mem_upperSide h hf hM (hMe hq).1 (hMe hq').1).1 hn')
  -- the points of the upper circle that have not moved
  have hstay : ∀ {w : ℂ} {T : Set ℂ} {q : D.Surface}, w ∈ closure T → w ∈ sphere (1 / 2 : ℂ) 1 →
      |w.re - 1 / 2| < 7 / 8 → w ∉ sphere (-(1 / 2) : ℂ) 1 → φ '' T ⊆ connectedComponentIn Fᶜ q →
      ∃ u : Circle, (u : ℂ).re = w.re - 1 / 2 ∧ P'.b u ∉ circleSet P'.addPair.lower ∧
        P'.b u ∈ closure (connectedComponentIn Fᶜ q) := by
    intro w T q hwT hw hw' hwa hT
    obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = w - 1 / 2 :=
      ⟨⟨w - 1 / 2, mem_sphere_zero_iff_norm.2 (mem_sphere_iff_norm.1 hw)⟩, rfl⟩
    have hre : (u : ℂ).re = w.re - 1 / 2 := by
      rw [hu, Complex.sub_re]
      norm_num
    obtain ⟨h1, -, h2⟩ := h.b_apply u
    rw [hu, add_sub_cancel] at h1 h2
    have h3 : P'.b u = φ w := by
      rw [hf.b_eq, Function.comp_apply, hf.fix _ (h.b_notMem_places (hre ▸ hw')), h1]
    refine ⟨u, hre, ?_, ?_⟩
    · rw [h3, P'.circleSet_lower, hf.a_eq]
      exact fun hn => hn.elim (fun hn => hwa ((h.mem_iff h2).1.1 hn)) (h.mem_iff h2).2.2.1
    · rw [h3]
      exact closure_mono hT (mem_closure_image ((h.isRing.continuousOn.mono
        (sdiff_subset_sdiff_left ball_subset_closedBall)).continuousAt
          ((isOpen_ball.sdiff isClosed_singleton).mem_nhds h2)) hwT)
  obtain ⟨ht1, ht2⟩ := hf.image_tipCore_subset h
  have hcos : ∀ {r}, P'.b (Circle.exp r) ∈ range P'.a → Real.cos r = -(1 / 2) := fun {r} hr => by
    have h1 := (hf.apply_eq_of_mem h hr).2.2.1
    rw [Complex.add_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1
    norm_num at h1
    linarith
  -- the fingers
  have hfinger : ∀ {q z : D.Surface} {Q : Set ℂ} {u₀ : Circle}, z ∈ M → e (P.b u₀) ∈
      connectedComponentIn ((upperSide P q \ φ '' Q) \ circleSet D.lower) z →
      (∀ v ∈ sphere (-(1 / 2) : ℂ) 1, φ v ∈ upperSide P q → v ∈ Q) →
      ∃ u, P'.b u ∈ (upperSide P q \ φ '' Q) \ M ∧ P'.b u ∉ circleSet P'.addPair.lower ∧
        P'.b u ∈ closure (connectedComponentIn Fᶜ z) := by
    intro q z Q u₀ hz hg hQ
    set T := connectedComponentIn ((upperSide P q \ φ '' Q) \ circleSet D.lower) z
    have hT : T ⊆ (upperSide P q \ φ '' Q) \ circleSet D.lower := connectedComponentIn_subset _ _
    have hTl : Disjoint T (circleSet P'.addPair.lower) := by
      rw [P'.circleSet_lower, disjoint_union_right]
      refine ⟨disjoint_left.2 fun x hx hn => ?_, disjoint_left.2 fun x hx => (hT hx).2⟩
      rw [hf.a_eq, h.a_eq, range_discCircle] at hn
      obtain ⟨v, hv, rfl⟩ := hn
      exact (hT hx).1.2 (mem_image_of_mem φ (hQ v hv (hT hx).1.1))
    obtain ⟨u, hu, hu'⟩ := exists_mem_closure P' isPreconnected_connectedComponentIn hTl
      (disjoint_left.2 fun x hx hn => connectedComponentIn_subset _ _ (hT hx).1.1 (Or.inr hn))
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hg⟩)) (hMe hz).2 hg
      ⟨u₀, by rw [hf.b_eq]; rfl⟩
    exact ⟨u, ⟨(hT hu).1, fun hn => (hMe hn).2 ⟨u, rfl⟩⟩, disjoint_left.1 hTl hu, hu'⟩
  rcases forall_exists_exp_eq hst (hcos hs) (hcos ht) with harc | harc
  · obtain ⟨u, hu, hul, huc⟩ := hfinger (hZM hz₁) hg₁ fun v hv hvs =>
      ⟨ball_subset_closedBall ((h.mem_upperSide_iff (sphere_subset_ring (by simp) hv)).1.1 hvs),
        fun hn => (mem_ball.1 hn).ne hv⟩
    obtain ⟨u', hu', hul', huc'⟩ := hstay mem_closure_tipCore.2 (by
      rw [mem_discs_iff.1.2.2]; norm_num) (by norm_num [abs_lt])
      (by rw [mem_discs_iff.2.2.2]; norm_num) ht2
    have hre : (u : ℂ).re < -(7 / 8) := (hf.re_of_b_mem h u).1 (Or.inl hu)
    obtain ⟨j, hj⟩ := h.mem_range_w
    exact key u' u hul' hul (harc _ (by rw [hu']; norm_num)) (harc _ (by linarith)) (φ (-1))
      (Or.inl ⟨j.succ, hj⟩) z₁ (Or.inr hz₁) huc' huc
      (hne h2M (hZM hz₁) fun hn => disjoint_left.1 hdis hz₁' hn)
  · obtain ⟨u, hu, hul, huc⟩ := hfinger (hZM hz₂) hg₂ fun v hv hvs =>
      ⟨sphere_subset_closedBall hv, fun hn =>
        (h.mem_upperSide_iff (sphere_subset_ring (by simp) hv)).2.1 hvs (ball_subset_closedBall hn)⟩
    obtain ⟨u', hu', hul', huc'⟩ := hstay mem_closure_tipCore.1 (by
      rw [mem_discs_iff.1.2.2]; norm_num) (by norm_num [abs_lt])
      (by rw [mem_discs_iff.2.2.2]; norm_num) ht1
    have hre : 7 / 8 < (u : ℂ).re := (hf.re_of_b_mem h u).2 (Or.inl hu)
    exact key u' u hul' hul (harc _ (by rw [hu']; norm_num)) (harc _ (by linarith)) (φ 1)
      (Or.inl ⟨0, hf.p_eq.trans h.p_eq⟩) z₂ (Or.inr hz₂) huc' huc
      (hne h1M (hZM hz₂) fun hn => disjoint_left.1 hdis hn hz₂')

end IsFingered

end ComparisonTheorems.HatHomology
