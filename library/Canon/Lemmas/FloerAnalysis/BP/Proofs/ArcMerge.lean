/-
A free stabilisation which is arc placed, merged to the diagram without the pair.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.MergedArc
import Canon.Lemmas.FloerAnalysis.Stab.RegionCharts

/-!
# Merging two pairs of basepoints

When a free stabilisation is arc placed and its small lower arc has a finger chart, the diagram
without the pair is arc placed at the pushed side: the lower arcs are the other lower ones, the
upper arcs the other upper ones and the merged one.  The further point which ends the merged arc
is moved within the disc to the point at which the diagram was stabilised.

## Main results

* `FloerAnalysis.BP.IsFingerPair.isArcPlaced_merged`: the diagram at the pushed side.
* `FloerAnalysis.BP.IsFingerPair.exists_isArcPlaced`: with its own further points.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon MOV

variable {M : ClosedOrientedManifold 3} {E : PointedDiagram} {y : Set E.Surface} {q : E.Surface}
  {χ : ℂ → E.Surface} {O : Set ℂ} {hf : IsFreeDisc E y q χ O} {K : Circle → M.carrier}
  {U : Set M.carrier} {e : E.Surface → M.carrier} {hp : IsPlacedPair hf K U e} {θ θ' r : ℝ}
  {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier} {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

namespace IsFingerPair

/-- The angles near one of a knot point go to points near it. -/
theorem tendsto_angle (hm : IsFingerPair hp θ θ' r ψ h) (t : ℝ) (σ : ℝ) :
    Tendsto (fun u : ℝ => K (Circle.exp (t + σ * u))) (𝓝[>] 0) (𝓝 (K (Circle.exp t))) := by
  have hc : Continuous fun u : ℝ => K (Circle.exp (t + σ * u)) :=
    hm.isEmbedding.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A further point other than the two at the pair and a basepoint of the smaller diagram are
far from the centre. -/
theorem far (hm : IsFingerPair hp θ θ' r ψ h) {x : E.Surface}
    (hx : x ∈ range E.w ∪ y \ {q}) : x ∉ χ '' closedBall 0 5 := fun hx' => by
  have := hm.lt
  rcases hx with hw | hy
  · exact disjoint_left.1 hp.clear hx' (Or.inl (Or.inr hw))
  · exact disjoint_left.1 hp.clear hx' (Or.inr hy)

/-- A basepoint of the smaller diagram is not the centre. -/
theorem w_ne (hm : IsFingerPair hp θ θ' r ψ h) (i : Fin E.k) : e (E.w i) ≠ e (χ 0) := fun he =>
  hm.far (Or.inl (mem_range_self i))
    ⟨0, by simp, (hp.placed.isEmbedding.injective he).symm⟩

/-- The upper arc from another basepoint does not end at `χ 1`. -/
theorem upper_end (hm : IsFingerPair hp θ θ' r ψ h) (i : Fin E.k) {φ φ' : ℝ} (hlt : φ < φ')
    (h0 : K (Circle.exp φ) = e (E.w i))
    (hopen : ∀ s ∈ Ioo φ φ', K (Circle.exp s) ∉ closure U) :
    K (Circle.exp φ') ≠ e (χ 1) := fun h1 => by
  obtain ⟨β, β', hβ, hβ0, hβ1, hβopen, -⟩ := hp.exists_upper_arc
  obtain ⟨m, hm', -⟩ := (hp.placed.isArcIn_compl hβ hβ0 hβ1 hβopen).eq_turn_of_right
    hm.isEmbedding.injective (hp.placed.isArcIn_compl hlt h0 h1 hopen) (h1.trans hβ1.symm)
  exact hm.w_ne i (by rw [← h0, hm', IsArcIn.apply_add_turn K, hβ0])

/-- **The merged diagram.**  Without the pair, with `χ 1` among its further points, the diagram
is arc placed at the pushed side. -/
theorem isArcPlaced_merged (hm : IsFingerPair hp θ θ' r ψ h) :
    IsArcPlaced E (insert (χ 1) (y \ {q})) K (h '' U) (h ∘ e) := by
  have hmarkz : ∀ x ∈ newPoints χ y q, x ≠ χ (-1) → x ∈ insert (χ 1) (y \ {q}) := by
    rintro x ((rfl | rfl) | hy) hne
    exacts [mem_insert _ _, absurd rfl hne, mem_insert_of_mem _ hy]
  have hlowsub : (⋃ j, range (E.lower j)) ⊆ ⋃ j, range (hf.stabilised.lower j) :=
    iUnion_subset fun j => fun x hx => mem_iUnion.2 ⟨j.succ, by simpa using hx⟩
  have hcl : h '' closure U = closure (h '' U) := h.toHomeomorph.image_closure U
  refine { hm.isPlaced with
           isSide := hm.isSide
           crossesOut := fun i => ?_
           crossesIn := fun x hx => ?_
           inter_eq := hm.inter_frontier_eq
           lower_arc := fun i => ?_
           upper_arc := fun i => ?_ }
  · obtain ⟨t, ht, hev⟩ := hp.placed.crossesOut i.succ
    simp only [Fin.cons_succ] at ht
    have hmem : E.w i ∈ range E.w ∪ insert (χ 1) (y \ {q}) := Or.inl (mem_range_self i)
    refine ⟨t, by rw [comp_apply, (hm.mark_fixed hmem).1]; exact ht, ?_⟩
    have h1 := (hm.tendsto_angle t 1).eventually (ht ▸ hm.eventually_eq hmem)
    have h2 := (hm.tendsto_angle t (-1)).eventually (ht ▸ hm.eventually_eq hmem)
    filter_upwards [hev, h1, h2] with u hu hu1 hu2
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hu1 hu2
    rw [hu1.2, hu2.1]
    exact hu
  · have hmem : x ∈ range E.w ∪ insert (χ 1) (y \ {q}) := Or.inr hx
    obtain ⟨t, ht, hev⟩ := hp.placed.crossesIn x
      (hx.elim (fun h' => Or.inl (Or.inl h')) fun h' => Or.inr h')
    refine ⟨t, by rw [comp_apply, (hm.mark_fixed hmem).1]; exact ht, ?_⟩
    have h1 := (hm.tendsto_angle t 1).eventually (ht ▸ hm.eventually_eq hmem)
    have h2 := (hm.tendsto_angle t (-1)).eventually (ht ▸ hm.eventually_eq hmem)
    filter_upwards [hev, h1, h2] with u hu hu1 hu2
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hu1 hu2
    rw [hu1.1, hu2.2]
    exact hu
  · obtain ⟨φ, φ', hlt, ⟨x, hx, hxK⟩, h1, hopen, hsh⟩ := hp.placed.lower_arc i.succ
    simp only [Fin.cons_succ] at h1
    have harc := hp.placed.isArcIn hlt hxK.symm h1 hopen
    have hne : K (Circle.exp φ') ≠ e (χ 0) := h1 ▸ hm.w_ne i
    have hxne : x ≠ χ (-1) := fun he => by
      obtain ⟨m, -, hm'⟩ := hm.isArcIn.eq_turn_of_left hm.isEmbedding.injective harc
        (by rw [← hxK, he, hm.left])
      exact hne (by rw [hm', IsArcIn.apply_add_turn K, hm.right])
    have hx' := hmarkz x hx hxne
    have hfix0 := hm.mark_fixed (Or.inr hx' : x ∈ range E.w ∪ insert (χ 1) (y \ {q}))
    have hfix1 := hm.mark_fixed (Or.inl (mem_range_self i) :
      E.w i ∈ range E.w ∪ insert (χ 1) (y \ {q}))
    have hfix : ∀ s ∈ Icc φ φ', h (K (Circle.exp s)) = K (Circle.exp s) := fun s hs => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · rw [← hxK]; exact hfix0.1
      · rw [h1]; exact hfix1.1
      · exact hm.apply_of_notMem (hm.arc_notMem_range harc hne hs')
    refine ⟨φ, φ', hlt, ⟨x, hx', by rw [comp_apply, hfix0.1, hxK]⟩,
      by rw [comp_apply, hfix1.1]; exact h1, fun s hs => ?_, ?_⟩
    · rw [← hfix s (Ioo_subset_Icc_self hs)]
      exact mem_image_of_mem h (hopen s hs)
    · obtain ⟨σ, hσ, hav, -, -, hG⟩ := hsh.exists_avoidingHomotopic
      rw [← hcl]
      refine IsAvoidingHomotopic.hasShadow (σ := σ) ((hG.map (A' := h '' closure U)
        (B' := range K) h.continuous.continuousOn (mapsTo_image h _)
        fun p hpA hpK => hm.thinChart.apply_notMem_range hm.push hpA hpK).congr
          (fun s _ => rfl) fun s hs => ?_) hσ fun s hs hm' => hav s hs (hlowsub hm')
      exact (hfix _ ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩).symm
  · obtain ⟨φ, φ', hlt, ⟨x, hx, hxK⟩, h0, hopen, hsh⟩ := hp.placed.upper_arc i.succ
    simp only [Fin.cons_succ] at h0
    have hfix0 := hm.mark_fixed (Or.inl (mem_range_self i) :
      E.w i ∈ range E.w ∪ insert (χ 1) (y \ {q}))
    have hsmall : ∀ s, K (Circle.exp s) ∉ closure U → K (Circle.exp s) ∉ closure (h '' U) :=
      fun s hs hm' => hs (closure_mono hm.image_subset hm')
    by_cases hxe : x = χ (-1)
    · obtain ⟨β, β', hβ, hβ0, hβ1, hβopen, hseg⟩ := hp.exists_upper_arc
      subst hxe
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
        (hm.isEmbedding.injective (hxK.symm.trans hm.left.symm))
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1
        (hm.isEmbedding.injective (hβ0.trans hm.right.symm))
      have hmem1 : χ 1 ∈ range E.w ∪ insert (χ 1) (y \ {q}) := Or.inr (mem_insert _ _)
      refine ⟨φ, φ' + (θ' - θ) + (β' - β), by linarith [hm.lt], ⟨χ 1, mem_insert _ _, ?_⟩,
        by rw [comp_apply, hfix0.1]; exact h0, fun s hs => ?_,
        hm.hasShadow_merged hlt hsh h0 hxK.symm (hm.far (Or.inl (mem_range_self i))) hβ hβ0 hseg⟩
      · rw [comp_apply, (hm.mark_fixed hmem1).1, ← hβ1,
          show φ' + (θ' - θ) + (β' - β) = β' + ((k - l : ℤ) : ℝ) * (2 * Real.pi) by
            push_cast; linarith,
          IsArcIn.apply_add_turn K]
      · rcases lt_or_ge s φ' with h' | h'
        · exact hsmall s (hopen s ⟨hs.1, h'⟩)
        rcases le_or_gt s (φ' + (θ' - θ)) with h'' | h''
        · -- a point of the small lower arc is outside the pushed side
          intro hm'
          rw [← hcl] at hm'
          obtain ⟨-, hout⟩ := (hm.thinChart.mem_image_closure_iff hm.push (mem_range_self _)).1 hm'
          obtain ⟨p, hp', -⟩ := hm.chart.arc (s - k * (2 * Real.pi))
            ⟨by linarith, by linarith⟩
          refine hout ⟨p, ?_⟩
          rw [hp', ← IsArcIn.apply_add_turn K (s - k * (2 * Real.pi)) k, sub_add_cancel]
        · refine hsmall s ?_
          have := hβopen (s - ((k - l : ℤ) : ℝ) * (2 * Real.pi))
            ⟨by push_cast; linarith, by push_cast; linarith [hs.2]⟩
          rwa [← IsArcIn.apply_add_turn K _ (k - l), sub_add_cancel] at this
    · have hx' : x ∈ y \ {q} := by
        rcases hmarkz x hx hxe with h' | h'
        · exact absurd (h' ▸ hxK.symm) (hm.upper_end i hlt h0 hopen)
        · exact h'
      refine ⟨φ, φ', hlt, ⟨x, mem_insert_of_mem _ hx', ?_⟩,
        by rw [comp_apply, hfix0.1]; exact h0, fun s hs => hsmall s (hopen s hs),
        hm.hasShadow_pushed hsh h0 hxK.symm (hm.far (Or.inl (mem_range_self i)))
          (hm.far (Or.inr hx'))⟩
      rw [comp_apply, (hm.mark_fixed (Or.inr (mem_insert_of_mem _ hx') :
        x ∈ range E.w ∪ insert (χ 1) (y \ {q}))).1, hxK]

/-- **The diagram without the pair is arc placed**, with its own further points. -/
theorem exists_isArcPlaced (hm : IsFingerPair hp θ θ' r ψ h) (hq : q ∈ y) :
    ∃ e', IsArcPlaced E y K (h '' U) e' := by
  have hsub : closedBall (0 : ℂ) 2 ⊆ closedBall 0 5 := closedBall_subset_closedBall (by norm_num)
  obtain ⟨m, hmd, hmq, hmfix⟩ := Stab.exists_diffeomorph_moving
    (W := χ '' ball 0 2) (a := χ 1) (b := q)
    (hf.isDisc.isOpen_image isOpen_ball (ball_subset_closedBall.trans hf.subset))
    ((convex_ball (0 : ℂ) 2).isPreconnected.image χ
      (hp.continuousOn.mono (ball_subset_closedBall.trans hsub)))
    (mem_image_of_mem χ (by simp)) (hf.centre ▸ mem_image_of_mem χ (mem_ball_self two_pos))
  have hfix : ∀ x ∈ obstacles E y q, m x = x := fun x hx => hmfix x fun hx' =>
    disjoint_left.1 hp.clear (image_mono (ball_subset_closedBall.trans hsub) hx') hx
  have hcirc : ∀ {n : ℕ} (c : Fin n → Circle → E.Surface),
      (⋃ i, range (c i)) ⊆ obstacles E y q →
      range (fun i => range (m ∘ c i)) = range (range ∘ c) := fun c hc =>
    congrArg range (funext fun i => congrArg range (funext fun u =>
      hfix _ (hc (mem_iUnion.2 ⟨i, mem_range_self u⟩))))
  refine hm.isArcPlaced_merged.of_areDiffeomorphic ⟨m, ⟨?_, hcirc _ fun x hx =>
    Or.inl (Or.inl (Or.inl hx)), hcirc _ fun x hx => Or.inl (Or.inl (Or.inr hx)), ?_⟩, ?_⟩
  · exact fun x _ => hmd x
  · exact (image_congr fun x hx => hfix x (Or.inl (Or.inr hx))).trans (image_id' _)
  · rw [image_insert_eq, hmq, (image_congr fun x hx => hfix x (Or.inr hx)).trans (image_id' _),
      insert_sdiff_singleton, insert_eq_of_mem hq]

end IsFingerPair

end FloerAnalysis.BP

end
