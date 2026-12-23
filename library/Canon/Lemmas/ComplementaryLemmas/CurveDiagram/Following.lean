/-
A component of a curve diagram whose image lies in another curve diagram follows a component of it.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Tangents

/-!
# The set that a curve diagram covers determines its components

Let a component of a curve diagram `D'` lie in the set covered by a curve diagram `D`, near each of
its points together with the rest of `D'`. Then it lies in one component of `D`. It follows that two
diagrams which cover the same set have the same components.

* `ComplementaryLemmas.CurveBranches.exists_component_of_subset`.
* `ComplementaryLemmas.CurveBranches.exists_component_eq`.
-/

open Set Topology Filter CurveDiagram

namespace ComplementaryLemmas.CurveBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D D' : CurveDiagram I S P)

/-- Near an inner parameter a component does not come back to the same point. -/
theorem eventually_path_ne {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ} (hs : s ∈ innerDom c) :
    ∀ᶠ t in 𝓝[≠] s, D.path c t ≠ D.path c s := by
  have h1 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), D.path c (s + h) ≠ D.path c s := by
    have h3 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < 1 := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh
      rwa [Metric.mem_ball, Real.dist_0_eq_abs] at hh
    have h4 : ∀ᶠ h in 𝓝[≠] (0 : ℝ), s + h ∈ innerDom c := by
      refine nhdsWithin_le_nhds ?_
      have h5 : Continuous fun h : ℝ ↦ s + h := by fun_prop
      exact h5.continuousAt ((isOpen_innerDom c).mem_nhds (by simpa using hs))
    filter_upwards [eventually_notMem_cross D hs, h3, h4, self_mem_nhdsWithin] with h k1 k2 k3 k4 k5
    have k6 := (pos_eq_of_path_eq D k3 hs k5 k1).2
    exact k4 (by simpa using eq_of_pos_eq c k6 (by rwa [add_sub_cancel_left]))
  have h2 : Tendsto (fun t : ℝ ↦ t - s) (𝓝[≠] s) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h5 : Continuous fun t : ℝ ↦ t - s := by fun_prop
      have h6 := h5.tendsto s
      rw [sub_self] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_ne_zero.2 ht
  filter_upwards [h2 h1] with t ht
  simpa using ht

theorem continuousAt_path {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ} (hs : s ∈ innerDom c) :
    ContinuousAt (D.path c) s :=
  (continuousOn_path D c).continuousAt
    (mem_of_superset ((isOpen_innerDom c).mem_nhds hs) (innerDom_subset_dom c))

/-- Near an inner parameter a component meets a finite set at that parameter at most. -/
theorem eventually_notMem_finite [T1Space S] {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ} (hs : s ∈ innerDom c)
    {F : Set S} (hF : F.Finite) : ∀ᶠ t in 𝓝[≠] s, D.path c t ∉ F := by
  have h1 : ∀ x ∈ F, ∀ᶠ t in 𝓝[≠] s, D.path c t ≠ x := by
    intro x _
    by_cases hx : D.path c s = x
    · rw [← hx]
      exact eventually_path_ne D hs
    · exact ((continuousAt_path D hs).eventually_ne hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [(Filter.eventually_all_finite hF).2 h1] with t ht htF
  exact ht _ htF rfl

/-- Two different components meet in crossings only. -/
theorem mem_cross_of_mem_components {c d : Fin D.nA ⊕ Fin D.nL} (hcd : c ≠ d) {x : S}
    (hc : x ∈ D.path c '' innerDom c) (hd : x ∈ D.path d '' innerDom d) : x ∈ D.cross := by
  obtain ⟨s, hs, rfl⟩ := hc
  obtain ⟨t, ht, h⟩ := hd
  by_contra hx
  exact hcd (pos_eq_of_path_eq D hs ht h.symm hx).1

/-- A curve does not come in along one strand of a crossing and go out along the other. -/
theorem not_turn [T2Space S] {x : S} {q r : (Fin D.nA ⊕ Fin D.nL) × ℝ} (hq : q ∈ strands D x)
    (hr : r ∈ strands D x) (hqr : q ≠ r) {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ q ∈ strands D x, Icc (q.2 - δ) (q.2 + δ) ⊆ innerDom q.1)
    (hinj : ∀ q ∈ strands D x, ∀ h ∈ Icc (-δ) δ, D.path q.1 (q.2 + h) = x → h = 0)
    {c : Fin D'.nA ⊕ Fin D'.nL} {s : ℝ} (hs : s ∈ innerDom c) (hx : D'.path c s = x)
    {F G : Filter ℝ} [F.NeBot] [G.NeBot] (hF : F ≤ 𝓝[≠] 0) (hG : G ≤ 𝓝[≠] 0)
    (hFq : ∀ᶠ h in F, D'.path c (s + h) ∈ D.path q.1 '' Icc (q.2 - δ) (q.2 + δ))
    (hGr : ∀ᶠ h in G, D'.path c (s + h) ∈ D.path r.1 '' Icc (r.2 - δ) (r.2 + δ)) : False := by
  have hli : LinearIndependent ℝ ![velocity D q.1 q.2, velocity D r.1 r.2] :=
    D.transverse q r hq.1 hr.1 hqr (hq.2.trans hr.2.symm)
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hfin, Fintype.card_fin])
  have hb0 : b 0 = velocity D q.1 q.2 := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : b 1 = velocity D r.1 r.2 := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have h1 : b.coord 1 (velocity D' c s) = 0 := by
    refine apply_velocity_eq_zero D' hs hx hF hFq (LinearMap.toContinuousLinearMap (b.coord 1))
      fun η hη ↦ ?_
    refine eventually_abs_apply_le D hq.2 hδ (hin q hq) (hinj q hq) _ ?_ hη
    rw [← hb0]
    simp
  have h0 : b.coord 0 (velocity D' c s) = 0 := by
    refine apply_velocity_eq_zero D' hs hx hG hGr (LinearMap.toContinuousLinearMap (b.coord 0))
      fun η hη ↦ ?_
    refine eventually_abs_apply_le D hr.2 hδ (hin r hr) (hinj r hr) _ ?_ hη
    rw [← hb1]
    simp
  refine velocity_ne_zero D' hs (b.ext_elem fun i ↦ ?_)
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- Near each of its inner parameters a component of `D'` whose image lies in `D`, near each point
together with the rest of `D'`, lies in one component of `D`. -/
theorem exists_component_near [T2Space S] {c : Fin D'.nA ⊕ Fin D'.nL} {s : ℝ} (hs : s ∈ innerDom c)
    (hsub : ∀ᶠ y in 𝓝 (D'.path c s), y ∈ D'.support → y ∈ D.support) :
    ∃ d, ∀ᶠ t in 𝓝 s, D'.path c t ∈ D.path d '' innerDom d := by
  set x := D'.path c s with hx
  have hxP : x ∉ (P : Set S) := notMem_marks D' hs
  obtain ⟨δ, hδ, hin, hsimple⟩ := exists_radius D x one_pos
  have hinj : ∀ q ∈ strands D x, ∀ h ∈ Icc (-δ) δ, D.path q.1 (q.2 + h) = x → h = 0 := by
    intro q hq h hh heq
    have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [hδ.1], hδ.1.le⟩
    rcases hsimple q hq q hq h hh 0 h0 (by rw [heq, add_zero, hq.2]) with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact h1
    · exact h1
  have hcont := continuousAt_path D' hs
  -- near `s` the component lies on the strands of `D` through `x`
  have hnear : ∀ᶠ t in 𝓝 s, ∃ q ∈ strands D x,
      D'.path c t ∈ D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) := by
    filter_upwards [hcont.eventually (eventually_mem_strand D hxP hδ.1), hcont.eventually hsub,
      (isOpen_innerDom c).mem_nhds hs] with t h1 h2 h3
    obtain ⟨q, hq, h4⟩ := h1 (h2 (mem_iUnion.2 ⟨c, t, innerDom_subset_dom c h3, rfl⟩))
    exact ⟨q, hq, image_mono Ioo_subset_Icc_self h4⟩
  have hstrand : ∀ q ∈ strands D x, D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) ⊆
      D.path q.1 '' innerDom q.1 := fun q hq ↦ image_mono (hin q hq)
  obtain ⟨q, hq, -⟩ := hnear.self_of_nhds
  by_cases hone : ∀ r ∈ strands D x, r = q
  · refine ⟨q.1, ?_⟩
    filter_upwards [hnear] with t ht
    obtain ⟨r, hr, h1⟩ := ht
    exact hstrand q hq (hone r hr ▸ h1)
  push Not at hone
  obtain ⟨r, hr, hrq⟩ := hone
  -- the two strands are closed and meet in `x` only
  have hcl : ∀ q ∈ strands D x, IsClosed (D.path q.1 '' Icc (q.2 - δ) (q.2 + δ)) := fun q hq ↦
    (isCompact_Icc.image_of_continuousOn ((continuousOn_path D q.1).mono
      ((hin q hq).trans (innerDom_subset_dom _)))).isClosed
  have hmeet : ∀ y, y ∈ D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) →
      y ∈ D.path r.1 '' Icc (r.2 - δ) (r.2 + δ) → y = x := by
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
    rcases hsimple q hq r hr (u - q.2) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (v - r.2)
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by
        rw [add_sub_cancel, add_sub_cancel]; exact h.symm) with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [sub_eq_zero.1 h1, hq.2]
    · exact absurd h1.symm hrq
  have hboth : ∀ᶠ t in 𝓝 s, D'.path c t ∈ D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) ∪
      D.path r.1 '' Icc (r.2 - δ) (r.2 + δ) := by
    filter_upwards [hnear] with t ht
    obtain ⟨u, hu, h1⟩ := ht
    rcases D.simple q r u hq.1 hr.1 hu.1 (hq.2.trans hr.2.symm) (hq.2.trans hu.2.symm) with
      h2 | rfl | rfl
    · exact absurd h2.symm hrq
    · exact Or.inl h1
    · exact Or.inr h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hboth.and
    ((eventually_nhdsWithin_iff.1 (eventually_path_ne D' hs)).and
      ((isOpen_innerDom c).mem_nhds hs)))
  have hball' : ∀ t ∈ Ioo (s - ε) (s + ε), D'.path c t ∈ D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) ∪
      D.path r.1 '' Icc (r.2 - δ) (r.2 + δ) ∧ (t ∈ ({s}ᶜ : Set ℝ) → D'.path c t ≠ x) ∧
      t ∈ innerDom c := by
    intro t ht
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  -- an interval on one side of `s` lies on one strand
  have hside : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioo (s - ε) (s + ε) → s ∉ J →
      D'.path c '' J ⊆ D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) ∨
        D'.path c '' J ⊆ D.path r.1 '' Icc (r.2 - δ) (r.2 + δ) := by
    intro J hJ hJs hsJ
    refine isPreconnected_iff_subset_of_disjoint_closed.1 (hJ.image _ fun t ht ↦
      (continuousAt_path D' (hball' t (hJs ht)).2.2).continuousWithinAt) _ _ (hcl q hq) (hcl r hr)
      ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact (hball' t (hJs ht)).1
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨t, ht, rfl⟩, h1, h2⟩
      exact (hball' t (hJs ht)).2.1 (fun h ↦ hsJ (h ▸ ht)) (hmeet _ h1 h2)
  have hleft := hside (Ioo (s - ε) s) isPreconnected_Ioo (Ioo_subset_Ioo_right (by linarith))
    fun h ↦ lt_irrefl _ h.2
  have hright := hside (Ioo s (s + ε)) isPreconnected_Ioo (Ioo_subset_Ioo_left (by linarith))
    fun h ↦ lt_irrefl _ h.1
  have hF : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun h hh ↦ ne_of_gt hh
  have hG : (𝓝[<] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun h hh ↦ ne_of_lt hh
  have hFside : ∀ B : Set S, D'.path c '' Ioo s (s + ε) ⊆ B →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), D'.path c (s + h) ∈ B := by
    intro B hB
    filter_upwards [Ioo_mem_nhdsGT hε] with h hh
    exact hB ⟨s + h, ⟨by linarith [hh.1], by linarith [hh.2]⟩, rfl⟩
  have hGside : ∀ B : Set S, D'.path c '' Ioo (s - ε) s ⊆ B →
      ∀ᶠ h in 𝓝[<] (0 : ℝ), D'.path c (s + h) ∈ B := by
    intro B hB
    filter_upwards [Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with h hh
    exact hB ⟨s + h, ⟨by linarith [hh.1], by linarith [hh.2]⟩, rfl⟩
  have hsame : ∀ q ∈ strands D x, D'.path c '' Ioo (s - ε) s ⊆
      D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) → D'.path c '' Ioo s (s + ε) ⊆
      D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) →
      ∀ᶠ t in 𝓝 s, D'.path c t ∈ D.path q.1 '' innerDom q.1 := by
    intro q hq h1 h2
    filter_upwards [Ioo_mem_nhds (show s - ε < s by linarith) (show s < s + ε by linarith)]
      with t ht
    refine hstrand q hq ?_
    rcases lt_trichotomy t s with h | rfl | h
    · exact h1 ⟨t, ⟨ht.1, h⟩, rfl⟩
    · exact ⟨q.2, ⟨by linarith [hδ.1], by linarith [hδ.1]⟩, hq.2⟩
    · exact h2 ⟨t, ⟨h, ht.2⟩, rfl⟩
  rcases hleft with h1 | h1 <;> rcases hright with h2 | h2
  · exact ⟨q.1, hsame q hq h1 h2⟩
  · exact (not_turn D D' hq hr (Ne.symm hrq) hδ.1 hin hinj hs hx.symm hG hF (hGside _ h1)
      (hFside _ h2)).elim
  · exact (not_turn D D' hq hr (Ne.symm hrq) hδ.1 hin hinj hs hx.symm hF hG (hFside _ h2)
      (hGside _ h1)).elim
  · exact ⟨r.1, hsame r hr h1 h2⟩

/-- **A component that lies in another diagram lies in one component of it.** Let `c` be a component
of `D'` such that near each of its inner points the diagram `D'` lies in the set covered by `D`.
Then the inner points of `c` lie in one component of `D`. -/
theorem exists_component_of_subset [T2Space S] (c : Fin D'.nA ⊕ Fin D'.nL)
    (hsub : ∀ s ∈ innerDom c, ∀ᶠ y in 𝓝 (D'.path c s), y ∈ D'.support → y ∈ D.support) :
    ∃ d, D'.path c '' innerDom c ⊆ D.path d '' innerDom d := by
  let U : (Fin D.nA ⊕ Fin D.nL) → Set ℝ := fun d ↦
    innerDom c ∩ {s | ∀ᶠ t in 𝓝 s, D'.path c t ∈ D.path d '' innerDom d}
  have hU : ∀ d, IsOpen (U d) := fun d ↦
    (isOpen_innerDom c).inter (isOpen_setOfPred_eventually_nhds)
  have hdisj : ∀ d e, d ≠ e → Disjoint (U d) (U e) := by
    intro d e hde
    refine disjoint_left.2 fun s hsd hse ↦ ?_
    have h1 : ∀ᶠ t in 𝓝[≠] s, D'.path c t ∈ D.cross := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [hsd.2, hse.2] with t ht1 ht2
      exact mem_cross_of_mem_components D hde ht1 ht2
    obtain ⟨t, ht1, ht2⟩ := (h1.and
      (eventually_notMem_finite D' hsd.1 D.doublePoints_finite)).exists
    exact ht2 ht1
  have hcover : ∀ s ∈ innerDom c, ∃ d, s ∈ U d := fun s hs ↦ by
    obtain ⟨d, hd⟩ := exists_component_near D D' hs (hsub s hs)
    exact ⟨d, hs, hd⟩
  have hhalf : (1 / 2 : ℝ) ∈ innerDom c := by
    rcases c with i | j
    · exact ⟨by norm_num, by norm_num⟩
    · exact mem_univ _
  obtain ⟨d, hd⟩ := hcover _ hhalf
  refine ⟨d, ?_⟩
  have hall : innerDom c ⊆ U d := by
    refine (isPreconnected_innerDom c).subset_left_of_subset_union (hU d)
      (isOpen_biUnion (s := {e | e ≠ d}) fun e _ ↦ hU e)
      (disjoint_iUnion₂_right.2 fun e he ↦ hdisj d e (Ne.symm he)) (fun s hs ↦ ?_) ⟨_, hhalf, hd⟩
    obtain ⟨e, he⟩ := hcover s hs
    by_cases hed : e = d
    · exact Or.inl (hed ▸ he)
    · exact Or.inr (mem_biUnion hed he)
  rintro _ ⟨s, hs, rfl⟩
  exact (hall hs).2.self_of_nhds

/-- Two components of one diagram are equal if the first lies in the second. -/
theorem component_eq_of_subset [T1Space S] {c d : Fin D.nA ⊕ Fin D.nL}
    (h : D.path c '' innerDom c ⊆ D.path d '' innerDom d) : c = d := by
  by_contra hcd
  have hhalf : (1 / 2 : ℝ) ∈ innerDom c := by
    rcases c with i | j
    · exact ⟨by norm_num, by norm_num⟩
    · exact mem_univ _
  have h1 : ∀ᶠ t in 𝓝[≠] (1 / 2 : ℝ), D.path c t ∈ D.cross := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [(isOpen_innerDom c).mem_nhds hhalf] with t ht
    exact mem_cross_of_mem_components D hcd ⟨t, ht, rfl⟩ (h ⟨t, ht, rfl⟩)
  obtain ⟨t, ht1, ht2⟩ := (h1.and
    (eventually_notMem_finite D hhalf D.doublePoints_finite)).exists
  exact ht2 ht1

end ComplementaryLemmas.CurveBranches
