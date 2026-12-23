/-
One point on each segment inside.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentSet
import Canon.Lemmas.DefectTQFT.FRS.Net.Tail

/-!
# Middles of segments

Let some of the chosen points of a set be the middles of arcs of the set in compact regions
around them, the others outside all regions and outside one further closed set.  Every segment
inside the surface leaves these sets, so one point outside them can be chosen on each, and on one
segment this may be a given point.

## Main results

* `DefectTQFT.Net.exists_middles`: the chosen points.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]

/-- **One point can be chosen on each segment inside**, outside a closed set `B` without ends and
outside given regions around some of the ends with two rays each, where every component has an
end outside them; a point of `E₀` outside these sets can be one of the points. -/
theorem exists_middles {G V : Set X} (hG : IsNet G) (hV : V.Finite) (hVG : V ⊆ G)
    (hline : ∀ x ∈ G \ V, ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
      IsStar G W ![fun _ => t, fun _ => t + π])
    (hmeet : ∀ x ∈ G, (connectedComponentIn G x ∩ V).Nonempty)
    {ι : Type*} [Finite ι] (K : ι → Set X) (z : ι → X) (W : ι → Disc X)
    (θ : ι → Fin 2 → ℝ → ℝ) (hK : ∀ i, IsCompact (K i))
    (hKd : ∀ i i', i ≠ i' → Disjoint (K i) (K i')) (hKV : ∀ i, V ∩ K i ⊆ {z i})
    (hW : ∀ i, (W i).centrePt = z i ∧ IsStar G (W i) (θ i) ∧
      ∀ v ∈ V, v ∈ (W i).carrier → v = z i)
    (hout : ∀ i, ∃ v ∈ V, v ≠ z i ∧ v ∈ connectedComponentIn G (z i))
    {B : Set X} (hB : IsClosed B) (hBV : Disjoint V B) (hBK : ∀ i, Disjoint (K i) B)
    {E₀ : Set X} (hE₀ : E₀.Subsingleton) (hE₀G : E₀ ⊆ (G \ V) ∩ (𝓡∂ 2).interior X)
    (hE₀K : ∀ i, Disjoint E₀ (K i)) (hE₀B : Disjoint E₀ B) :
    ∃ E : Set X, E.Finite ∧ E₀ ⊆ E ∧ E ⊆ G \ V ∧ E ⊆ (𝓡∂ 2).interior X ∧
      (∀ i, Disjoint E (K i)) ∧ Disjoint E B ∧
      ∀ x ∈ G \ V, x ∈ (𝓡∂ 2).interior X → ∃! e, e ∈ E ∧ e ∈ connectedComponentIn (G \ V) x := by
  classical
  set Ks := B ∪ ⋃ i, K i with hKs
  have hKsc : IsClosed Ks :=
    hB.union (isClosed_iUnion_of_finite fun i => (hK i).isClosed)
  have hmid : ∀ x ∈ G \ V, ∃ e ∈ connectedComponentIn (G \ V) x, e ∉ Ks := by
    intro x hx
    by_contra hsub
    push Not at hsub
    set S := connectedComponentIn (G \ V) x with hS
    obtain ⟨γ, hγ, h0, h1, hrange⟩ := hG.exists_segment hV hline hx
      (closure_segment_inter_nonempty hG.isClosed hV hline hmeet hx)
    have hcont := hγ.smooth.continuousOn
    rw [← hS] at hrange
    have hS' : γ '' Icc 0 1 ⊆ Ks := by
      rw [← closure_Ioo zero_ne_one (α := ℝ)]
      refine (ContinuousOn.image_closure (by rwa [closure_Ioo zero_ne_one])).trans
        (hKsc.closure_subset_iff.2 ?_)
      rw [hrange]
      exact hsub
    -- one region holds the whole segment, so it is a loop at its middle
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((hS' (mem_image_of_mem γ (left_mem_Icc.2
      zero_le_one))).resolve_left (disjoint_left.1 hBV h0))
    have hall : γ '' Icc 0 1 ⊆ K i := by
      have hd : Disjoint (K i) (B ∪ ⋃ i' : {i' // i' ≠ i}, K i') :=
        (hBK i).union_right (disjoint_iUnion_right.2 fun i' => hKd i i' i'.2.symm)
      refine ((isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Icc.image _ hcont))
        (K i) (B ∪ ⋃ i' : {i' // i' ≠ i}, K i') (hK i).isClosed
        (hB.union (isClosed_iUnion_of_finite fun i' => (hK i'.1).isClosed)) (fun y hy => ?_)
        (by rw [disjoint_iff_inter_eq_empty.1 hd, inter_empty])).resolve_right fun hv =>
          disjoint_left.1 hd hi (hv (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)))
      rcases hS' hy with hy' | hy'
      · exact Or.inr (Or.inl hy')
      obtain ⟨i', hi'⟩ := mem_iUnion.1 hy'
      by_cases h : i' = i
      · exact Or.inl (h ▸ hi')
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨i', h⟩, hi'⟩))
    have e0 : γ 0 = z i := hKV i ⟨h0, hall (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one))⟩
    have e1 : γ 1 = z i := hKV i ⟨h1, hall (mem_image_of_mem γ (right_mem_Icc.2 zero_le_one))⟩
    obtain ⟨hc, hstar, hsep⟩ := hW i
    have hsep' : ∀ v ∈ V, v ∈ (W i).carrier → v = (W i).centrePt := fun v hv hv' =>
      (hsep v hv hv').trans hc.symm
    obtain ⟨j, T, hT⟩ := hstar.exists_tail hsep' hγ hrange h0 h1 (e0.trans hc.symm)
    have hrange' : (fun s => γ (1 - s)) '' Ioo 0 1 = S := by
      rw [← image_image γ fun t => 1 - t, image_const_sub_Ioo]
      norm_num
      exact hrange
    obtain ⟨j', T', hT'⟩ := hstar.exists_tail hsep' hγ.reverse hrange' (by simpa using h1)
      (by simpa using h0) (by simpa using e1.trans hc.symm)
    have hne := hT.ne_of_reverse hγ hT'
    -- so the component is this loop
    have hrays : ∀ m, ∀ ρ ∈ Ioc 0 (W i).radius, (W i).rayCurve (θ i) m ρ ∈ S := by
      intro m ρ hρ
      rcases (show m = j ∨ m = j' by omega) with rfl | rfl
      · rw [← hT.apply_eq ρ (Ioc_subset_Icc_self hρ)]
        exact hrange ▸ mem_image_of_mem γ (hT.mapsTo hρ)
      · rw [← hT'.apply_eq ρ (Ioc_subset_Icc_self hρ)]
        exact hrange' ▸ mem_image_of_mem _ (hT'.mapsTo hρ)
    set U := insert (z i) S with hU
    have hUcl : IsClosed U := by
      have : U = γ '' Icc 0 1 := by
        rw [hU, ← hrange, ← Ioo_union_both zero_le_one (α := ℝ), image_union, image_pair, e0, e1,
          pair_eq_singleton, union_singleton]
      rw [this]
      exact (isCompact_Icc.image_of_continuousOn hcont).isClosed
    -- the component near its points
    have hopen : ∀ y ∈ U, ∃ O, IsOpen O ∧ y ∈ O ∧ G ∩ O ⊆ U := by
      rintro y (rfl | hy)
      · refine ⟨(W i).openPart, (W i).isOpen_openPart, hc ▸ (W i).centrePt_mem_openPart,
          fun w ⟨hwG, hw⟩ => ?_⟩
        by_cases hwc : w = (W i).centrePt
        · exact Or.inl (hwc.trans hc)
        · obtain ⟨m, ρ, hρ, rfl⟩ :=
            hstar.exists_rayCurve_eq ⟨hwG, (W i).openPart_subset_carrier hw⟩ hwc
          exact Or.inr (hrays m ρ hρ)
      · have hyL := connectedComponentIn_subset _ _ hy
        obtain ⟨W', t, rfl, hW', hd⟩ := exists_line_avoiding hV hline hyL
        refine ⟨W'.openPart, W'.isOpen_openPart, W'.centrePt_mem_openPart, fun w hw => Or.inr ?_⟩
        rw [hS, connectedComponentIn_eq hy]
        exact hW'.isConnected_inter_carrier.isPreconnected.subset_connectedComponentIn
          (F := G \ V) (show W'.centrePt ∈ G ∩ W'.carrier from ⟨hyL.1,
            W'.openPart_subset_carrier W'.centrePt_mem_openPart⟩)
          (fun u hu => ⟨hu.1, disjoint_left.1 hd hu.2⟩)
          ⟨hw.1, W'.openPart_subset_carrier hw.2⟩
    choose! O hO hyO hOU using hopen
    obtain ⟨v, hvV, hvne, hv⟩ := hout i
    have hzG : z i ∈ G := by rw [← hc]; exact hstar.centrePt_mem
    have hvU : v ∉ U := by
      rintro (rfl | hvS)
      exacts [hvne rfl, (connectedComponentIn_subset _ _ hvS).2 hvV]
    obtain ⟨w, hwC, hwO, hwU⟩ := isPreconnected_connectedComponentIn (⋃ y ∈ U, O y) Uᶜ
      (isOpen_biUnion hO) hUcl.isOpen_compl
      (fun w _ => (em (w ∈ U)).imp (fun h => mem_iUnion₂.2 ⟨w, h, hyO w h⟩) id)
      ⟨z i, mem_connectedComponentIn hzG, mem_iUnion₂.2 ⟨z i, Or.inl rfl, hyO _ (Or.inl rfl)⟩⟩
      ⟨v, hv, hvU⟩
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 hwO
    exact hwU (hOU y hy ⟨connectedComponentIn_subset _ _ hwC, hwy⟩)
  -- one point for each segment
  set Segs := connectedComponentIn (G \ V) '' ((G \ V) ∩ (𝓡∂ 2).interior X) with hSegs
  have hfin : Segs.Finite :=
    (finite_segments hG hV hVG hline hmeet).subset (image_mono inter_subset_left)
  have hE₀Ks : ∀ e ∈ E₀, e ∉ Ks := fun e he h => h.elim (disjoint_left.1 hE₀B he) fun h' =>
    let ⟨i, hi⟩ := mem_iUnion.1 h'
    disjoint_left.1 (hE₀K i) he hi
  have hrep : ∀ S ∈ Segs, ∃ p ∈ S, p ∉ Ks ∧ ∀ e ∈ E₀, e ∈ S → p = e := by
    rintro S ⟨x, hx, rfl⟩
    by_cases h : ∃ e ∈ E₀, e ∈ connectedComponentIn (G \ V) x
    · obtain ⟨e, he, heS⟩ := h
      exact ⟨e, heS, hE₀Ks e he, fun e' he' _ => hE₀ he he'⟩
    · obtain ⟨e, heS, heK⟩ := hmid x hx.1
      exact ⟨e, heS, heK, fun e' he' he'S => absurd ⟨e', he', he'S⟩ h⟩
  choose p hp hpK hpE using hrep
  have := hfin.to_subtype
  refine ⟨range fun S : Segs => p S.1 S.2, finite_range _, fun e he => ?_, ?_, ?_, fun i => ?_,
    ?_, fun x hx hxi => ?_⟩
  · exact ⟨⟨_, e, hE₀G he, rfl⟩,
      hpE _ ⟨e, hE₀G he, rfl⟩ e he (mem_connectedComponentIn (hE₀G he).1)⟩
  · rintro _ ⟨⟨_, x, hx, rfl⟩, rfl⟩
    exact connectedComponentIn_subset _ _ (hp _ ⟨x, hx, rfl⟩)
  · rintro _ ⟨⟨_, x, hx, rfl⟩, rfl⟩
    exact segment_subset_interior hline hx.2 (hp _ ⟨x, hx, rfl⟩)
  · rw [disjoint_left]
    rintro _ ⟨⟨S, hS⟩, rfl⟩ hK'
    exact hpK S hS (Or.inr (mem_iUnion.2 ⟨i, hK'⟩))
  · rw [disjoint_left]
    rintro _ ⟨⟨S, hS⟩, rfl⟩ hB'
    exact hpK S hS (Or.inl hB')
  · have hmem : connectedComponentIn (G \ V) x ∈ Segs := ⟨x, ⟨hx, hxi⟩, rfl⟩
    refine ⟨_, ⟨⟨⟨_, hmem⟩, rfl⟩, hp _ hmem⟩, ?_⟩
    rintro _ ⟨⟨⟨S, hS⟩, rfl⟩, hin⟩
    have hSx : S = connectedComponentIn (G \ V) x := by
      obtain ⟨x', hx', rfl⟩ := hS
      exact (connectedComponentIn_eq (hp _ _)).trans (connectedComponentIn_eq hin).symm
    subst hSx
    rfl

end

end DefectTQFT.Net
