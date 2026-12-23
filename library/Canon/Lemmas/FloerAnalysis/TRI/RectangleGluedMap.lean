/-
The rectangle of a section in the chart glued from two triangle charts.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartClose
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGluedZeros
import Canon.Lemmas.FloerAnalysis.TRI.RectangleOfStrip
import Canon.Lemmas.FloerAnalysis.TRI.ZeroTriangle

/-!
# The rectangle of a section of a glued chart

A small section of the strip with the punctures `0` and `(0, 2T)` tends to zero at the four ends,
where the glued chart of two joined triangle charts is that of one of them; so its image is a map
of the strip with the four vertices as limits and edges in the four subsets, and extends to a
rectangle.

## Main results

* `FloerAnalysis.IsTriangleChart.vertices_mem`: the vertices lie in their edges.
* `FloerAnalysis.IsJoinedPair.exists_rectangle_of_section`: the rectangle.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]

namespace IsTriangleChart

variable {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

/-- The vertices of a chart family lie in the subsets of their two edges. -/
theorem vertices_mem (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) :
    x ∈ Tα ∩ Tβ ∧ y ∈ Tβ ∩ Tγ ∧ v ∈ Tα ∩ Tγ := by
  have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_self h.radius_pos
  have hreal : (0 : Fin d → ℂ) ∈ realVectors d := fun k => by simp
  have hmem : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → (s, t) ≠ (0 : ℝ × ℝ) →
      ((s, t) : ℝ × ℝ) ∈ triangleStrip := fun hs hne => ⟨⟨hs, mem_univ _⟩, by simpa using hne⟩
  obtain ⟨δ, hδ, hδ1, hdeep⟩ := exists_cornerCoord_lt R
  set t := R + 1 with ht
  have htp : 0 < t := by linarith [h.time_nonneg]
  have hV : ∀ {s r : ℝ}, s ∈ Icc (0 : ℝ) 1 → (s, r) ≠ (0 : ℝ × ℝ) →
      ((s, r), (0 : Fin d → ℂ)) ∈ V := fun hs hne => h.zero_mem (hmem hs hne)
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have n1 : ∀ r : ℝ, ((1 : ℝ), r) ≠ (0 : ℝ × ℝ) := fun r e => one_ne_zero (congrArg Prod.fst e)
  have n0 : ∀ r : ℝ, r ≠ 0 → ((0 : ℝ), r) ≠ (0 : ℝ × ℝ) := fun r hr e =>
    hr (congrArg Prod.snd e)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← h.zero_neg (1, -t) (hV one (n1 _)) (by simp only [ht]; linarith)]
    exact (h.edge_one _ _ h0).2 hreal
  · rw [← h.zero_neg (0, -t) (hV zero (n0 _ (by linarith))) (by simp only [ht]; linarith)]
    exact (h.edge_lower _ (by linarith) _ h0).2 hreal
  · rw [← h.zero_corner (0, -δ) (hmem zero (n0 _ (by linarith))) (hdeep _
      (hmem zero (n0 _ (by linarith))) (by simp [Prod.norm_def, abs_of_pos hδ, hδ.le]))]
    exact (h.edge_lower _ (by linarith) _ h0).2 hreal
  · rw [← h.zero_corner (0, δ) (hmem zero (n0 _ hδ.ne')) (hdeep _
      (hmem zero (n0 _ hδ.ne')) (by simp [Prod.norm_def, abs_of_pos hδ, hδ.le]))]
    exact (h.edge_upper _ hδ _ h0).2 hreal
  · rw [← h.zero_pos (1, t) (hV one (n1 _)) (by simp only [ht]; linarith)]
    exact (h.edge_one _ _ h0).2 hreal
  · rw [← h.zero_pos (0, t) (hV zero (n0 _ htp.ne')) (by simp only [ht]; linarith)]
    exact (h.edge_upper _ htp _ h0).2 hreal

end IsTriangleChart

namespace IsJoinedPair

open Punctured

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X} {ρ R r T : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}

/-- **The rectangle of a section.**  A small section in the chart glued from two joined triangle
charts is read from a rectangle with the four vertices of the pair. -/
theorem exists_rectangle_of_section
    (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hT : R + 1 ≤ T)
    {hC : IsSpaced (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T)}
    (ξ : PuncturedSections d hC p) (hr : r < ρ) (hξ : ∀ q, ‖rep ξ q‖ ≤ r) :
    ∃ u : C(closedBall (0 : ℂ) 1, X),
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (2 * T))) Tα Tβ Tγ Tδ x₁ y₁ y₂ v) u ∧
        ∀ q ∈ puncturedStrip (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
          stripForm u q = glueTop T Φ₁ Φ₂ (q, rep ξ q) := by
  set C' := gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T
  set S : Set (ℝ × ℝ) := {q | q ∈ strip ∧ q ≠ 0 ∧ q ≠ (0, 2 * T)}
  have hS : puncturedStrip C' = S := Set.ext fun q => mem_puncturedStrip_pair
  have hR0 := h.fst.time_nonneg
  have hball : ∀ q, rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hξ q).trans_lt hr)
  have hleft : ∀ q ∈ S, q.2 < 2 * T - R →
      (q, rep ξ q) ∈ V₁ ∧ glueTop T Φ₁ Φ₂ (q, rep ξ q) = Φ₁ (q, rep ξ q) := fun q hq ht => by
    have hm : (q, rep ξ q) ∈ V₁ :=
      h.fst.subset_source ⟨⟨hq.1, by simpa using hq.2.1⟩, hball q⟩
    exact ⟨hm, glueTop_left h.agree ht hm⟩
  have hright : ∀ q ∈ S, R < q.2 → (q + (0, -(2 * T)), rep ξ q) ∈ V₂ ∧
      glueTop T Φ₁ Φ₂ (q, rep ξ q) = Φ₂ (q + (0, -(2 * T)), rep ξ q) := fun q hq ht => by
    have hm : (q + (0, -(2 * T)), rep ξ q) ∈ V₂ :=
      h.snd.subset_source ⟨move_mem_triangleStrip hq.1 hq.2.2, hball q⟩
    exact ⟨hm, glueTop_right h.agree ht hm⟩
  have hrepc : ContinuousOn (rep ξ) S := hS ▸ continuousOn_rep ξ
  have hc : ContinuousOn (fun q => glueTop T Φ₁ Φ₂ (q, rep ξ q)) S := fun q hq => by
    have hpair : ContinuousWithinAt (fun a : ℝ × ℝ => (a, rep ξ a)) S q :=
      continuousWithinAt_id.prodMk (hrepc q hq)
    rcases le_or_gt q.2 T with ht | ht
    · obtain ⟨hm, -⟩ := hleft q hq (by linarith)
      refine ContinuousAt.comp_continuousWithinAt (g := glueTop T Φ₁ Φ₂)
        ((h.fst.contMDiffOn.continuousOn.continuousAt (h.fst.isOpen_source.mem_nhds hm)).congr
          (glueTop_eventuallyEq_left h.agree h.fst.isOpen_source (by simp only; linarith)
            hm).symm) hpair
    · obtain ⟨hm, -⟩ := hright q hq (by linarith)
      refine ContinuousAt.comp_continuousWithinAt (g := glueTop T Φ₁ Φ₂)
        ((ContinuousAt.comp' (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
            (a.1 + (0, -(2 * T)), a.2)) (x := (q, rep ξ q)) (g := Φ₂)
          (h.snd.contMDiffOn.continuousOn.continuousAt (h.snd.isOpen_source.mem_nhds hm))
          (by fun_prop)).congr
          (glueTop_eventuallyEq_right (q := (q, rep ξ q)) h.agree h.snd.isOpen_source
            (show R < q.2 by linarith) hm).symm) hpair
  -- the section tends to zero at the four ends
  have hsmall : ∀ (l : Filter (ℝ × ℝ)), (∀ᶠ q in l, q ∈ S) →
      (∀ K : ℝ, ∀ᶠ q in l, K ≤ |q.2| ∨ ∃ c ∈ C',
        cornerSize c (Complex.equivRealProdCLM.symm q) ≤ Real.exp (-(2 * π * K))) →
      Tendsto (rep ξ) l (𝓝 0) := fun l hl hend => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_norm_rep_le_of_end hp hp' ξ (half_pos hε)
    filter_upwards [hl, hend K] with q hq hq'
    rw [dist_zero_right]
    linarith [hK q (hS ▸ hq) hq']
  have hpunct : ∀ c : ℝ, c ∈ C' → Tendsto (rep ξ) (𝓝[S] (0, c)) (𝓝 0) := fun c hcC => by
    refine hsmall _ self_mem_nhdsWithin fun K => ?_
    have hcont : Continuous fun q : ℝ × ℝ =>
        cornerSize c (Complex.equivRealProdCLM.symm q) := (contDiff_cornerSize c).continuous
    have h0 : cornerSize c (Complex.equivRealProdCLM.symm ((0 : ℝ), c)) = 0 := by
      rw [cornerSize_eq_zero_iff (by simp [Complex.equivRealProdCLM_symm_apply])]
      simp [Complex.equivRealProdCLM_symm_apply]
    exact eventually_nhdsWithin_of_eventually_nhds
      (((hcont.tendsto _).eventually (eventually_le_nhds (by rw [h0]; exact Real.exp_pos _))).mono
        fun q hq => Or.inr ⟨c, hcC, hq⟩)
  have hmemC : ∀ c : ℝ, c = 0 ∨ c = 2 * T → c ∈ C' := fun c hc => by
    simpa [C', gluePunctures] using hc
  have hends : ∀ (l : Filter (ℝ × ℝ)), l ≤ 𝓟 strip → Tendsto (fun q : ℝ × ℝ => |q.2|) l atTop →
      (∀ᶠ q in l, q ∈ S) ∧ Tendsto (rep ξ) l (𝓝 0) := fun l hl hlarge => by
    have hmem : ∀ᶠ q in l, q ∈ S := by
      filter_upwards [hl (mem_principal_self strip),
        hlarge.eventually (eventually_gt_atTop (2 * |T|))] with q hq hlt
      refine ⟨hq, fun e => ?_, fun e => ?_⟩ <;> rw [e] at hlt
      · simp only [Prod.snd_zero, abs_zero] at hlt
        linarith [abs_nonneg T]
      · simp [abs_mul] at hlt
    exact ⟨hmem, hsmall l hmem fun K =>
      (hlarge.eventually (eventually_ge_atTop K)).mono fun q hq => Or.inl hq⟩
  -- the limits
  set η₂ : ℝ × ℝ → Fin d → ℂ := fun q => rep ξ (q + (0, 2 * T)) with hη₂
  have hshift : (fun q : ℝ × ℝ => η₂ (q + (0, -(2 * T)))) = rep ξ := funext fun q => by
    show rep ξ (q + (0, -(2 * T)) + (0, 2 * T)) = rep ξ q
    congr 1
    rw [add_assoc]
    simp [Prod.mk_add_mk, Prod.mk_zero_zero]
  have hbot : Tendsto (fun q => glueTop T Φ₁ Φ₂ (q, rep ξ q)) GLUB.stripBot (𝓝 x₁) := by
    have ht : Tendsto Prod.snd (GLUB.stripBot) atBot := tendsto_comap.mono_left inf_le_left
    obtain ⟨hmem, h0⟩ := hends GLUB.stripBot inf_le_right (tendsto_abs_atBot_atTop.comp ht)
    refine (h.fst.tendsto_chart_of_small (g := id) (ξ := rep ξ) ?_ ?_ h0).congr' ?_
    · filter_upwards [hmem, ht.eventually (eventually_lt_atBot (-R))] with q hq hlt
      exact ⟨hq.1, by simpa using hq.2.1⟩
    · filter_upwards [hmem, ht.eventually (eventually_lt_atBot (-R))] with q hq hlt
      exact h.fst.zero_neg q (h.fst.zero_mem ⟨hq.1, by simpa using hq.2.1⟩) hlt
    · filter_upwards [hmem, ht.eventually (eventually_lt_atBot (-R))] with q hq hlt
      exact (hleft q hq (by linarith)).2.symm
  have htop : Tendsto (fun q => glueTop T Φ₁ Φ₂ (q, rep ξ q)) GLUB.stripTop (𝓝 v) := by
    have ht : Tendsto Prod.snd (GLUB.stripTop) atTop := tendsto_comap.mono_left inf_le_left
    obtain ⟨hmem, h0⟩ := hends GLUB.stripTop inf_le_right (tendsto_abs_atTop_atTop.comp ht)
    refine (h.snd.tendsto_chart_of_small (g := fun q => q + (0, -(2 * T))) (ξ := η₂) ?_ ?_
      (by rw [hshift]; exact h0)).congr' ?_
    · filter_upwards [hmem, ht.eventually (eventually_gt_atTop (2 * T + R))] with q hq hlt
      exact move_mem_triangleStrip hq.1 hq.2.2
    · filter_upwards [hmem, ht.eventually (eventually_gt_atTop (2 * T + R))] with q hq hlt
      exact h.snd.zero_pos _ (h.snd.zero_mem (move_mem_triangleStrip hq.1 hq.2.2))
        (by simp only [Prod.snd_add]; linarith)
    · filter_upwards [hmem, ht.eventually (eventually_gt_atTop (2 * T + R))] with q hq hlt
      rw [congrFun hshift q]
      exact (hright q hq (by linarith)).2.symm
  obtain ⟨δ, hδ, hδ1, hdeep⟩ := exists_cornerCoord_lt R
  have hy₁ : Tendsto (fun q => glueTop T Φ₁ Φ₂ (q, rep ξ q)) (𝓝[S] 0) (𝓝 y₁) := by
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝[S] 0, q ∈ S ∧ ‖q‖ ≤ δ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ × ℝ) hδ)] with q hq hd
      exact ⟨hq, mem_closedBall_zero_iff.1 hd⟩
    refine (h.fst.tendsto_chart_of_small (g := id) (ξ := rep ξ) ?_ ?_
      (hpunct 0 (hmemC 0 (Or.inl rfl)))).congr' ?_
    · filter_upwards [hnear] with q ⟨hq, hd⟩
      have hm : q ∈ triangleStrip := ⟨hq.1, by simpa using hq.2.1⟩
      exact hm
    · filter_upwards [hnear] with q ⟨hq, hd⟩
      have hm : q ∈ triangleStrip := ⟨hq.1, by simpa using hq.2.1⟩
      exact h.fst.zero_corner q hm (hdeep q hm hd)
    · filter_upwards [hnear] with q ⟨hq, hd⟩
      refine (hleft q hq ?_).2.symm
      have := (norm_snd_le q).trans hd
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self q.2]
  have hy₂ : Tendsto (fun q => glueTop T Φ₁ Φ₂ (q, rep ξ q)) (𝓝[S] (0, 2 * T)) (𝓝 y₂) := by
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝[S] (0, 2 * T), q ∈ S ∧ ‖q + (0, -(2 * T))‖ ≤ δ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds ((0, 2 * T) : ℝ × ℝ) hδ)] with q hq hd
      refine ⟨hq, ?_⟩
      rwa [show q + (0, -(2 * T)) = q - (0, 2 * T) by ext <;> simp [sub_eq_add_neg],
        ← dist_eq_norm]
    refine (h.snd.tendsto_chart_of_small (g := fun q => q + (0, -(2 * T))) (ξ := η₂) ?_ ?_
      (by rw [hshift]; exact hpunct _ (hmemC _ (Or.inr rfl)))).congr' ?_
    · filter_upwards [hnear] with q ⟨hq, hd⟩
      exact move_mem_triangleStrip hq.1 hq.2.2
    · filter_upwards [hnear] with q ⟨hq, hd⟩
      exact h.snd.zero_corner _ (move_mem_triangleStrip hq.1 hq.2.2)
        (hdeep _ (move_mem_triangleStrip hq.1 hq.2.2) hd)
    · filter_upwards [hnear] with q ⟨hq, hd⟩
      rw [congrFun hshift q]
      refine (hright q hq ?_).2.symm
      have := (norm_snd_le _).trans hd
      rw [Real.norm_eq_abs, Prod.snd_add] at this
      linarith [(abs_le.1 this).1]
  -- the edges
  have hreal : ∀ q : ℝ × ℝ, q.1 = 0 ∨ q.1 = 1 → rep ξ q ∈ realVectors d := fun q hq =>
    rep_mem_edge ξ hq
  have hedge : ∀ t : ℝ, t ≠ 0 → t ≠ 2 * T → ((0, t) : ℝ × ℝ) ∈ S := fun t a b =>
    ⟨⟨by simp, mem_univ _⟩, fun e => a (congrArg Prod.snd e), fun e => b (congrArg Prod.snd e)⟩
  have hmove : ∀ s t : ℝ, ((s, t) : ℝ × ℝ) + (0, -(2 * T)) = (s, t - 2 * T) := fun s t => by
    ext <;> simp [sub_eq_add_neg]
  obtain ⟨hvx, hvy₁, -⟩ := h.fst.vertices_mem
  obtain ⟨-, hvy₂, hvv⟩ := h.snd.vertices_mem
  obtain ⟨u, hu, hform⟩ := exists_rectangle_of_strip (h := 2 * T) (by linarith) hc hbot htop hy₁ hy₂
    (Ta := Tα) (Tb := Tβ) (Tc := Tγ) (Td := Tδ)
    (fun t => by
      have hq : ((1, t) : ℝ × ℝ) ∈ S := ⟨⟨by simp, mem_univ _⟩,
        fun e => one_ne_zero (congrArg Prod.fst e), fun e => one_ne_zero (congrArg Prod.fst e)⟩
      rcases lt_or_ge t (2 * T - R) with ht | ht
      · rw [(hleft _ hq ht).2]
        exact (h.fst.edge_one _ _ (hball _)).2 (hreal _ (Or.inr rfl))
      · rw [(hright _ hq (by simp only; linarith)).2, hmove]
        exact (h.snd.edge_one _ _ (hball _)).2 (hreal _ (Or.inr rfl)))
    (fun t ht => by
      rw [(hleft _ (hedge t ht.ne (by linarith)) (by simp only; linarith)).2]
      exact (h.fst.edge_lower _ ht _ (hball _)).2 (hreal _ (Or.inl rfl)))
    (fun t ht ht' => by
      rcases lt_or_ge t (2 * T - R) with hlt | hlt
      · rw [(hleft _ (hedge t ht.ne' ht'.ne) hlt).2]
        exact (h.fst.edge_upper _ ht _ (hball _)).2 (hreal _ (Or.inl rfl))
      · rw [(hright _ (hedge t ht.ne' ht'.ne) (by simp only; linarith)).2, hmove]
        exact (h.snd.edge_lower _ (by linarith) _ (hball _)).2 (hreal _ (Or.inl rfl)))
    (fun t ht => by
      rw [(hright _ (hedge t (by linarith) ht.ne') (by simp only; linarith)).2, hmove]
      exact (h.snd.edge_upper _ (by linarith) _ (hball _)).2 (hreal _ (Or.inl rfl)))
    hvx hvy₁ hvy₂ hvv
  exact ⟨u, hu, fun q hq => hform q (Set.ext_iff.1 hS q |>.1 hq)⟩

end IsJoinedPair

end FloerAnalysis
