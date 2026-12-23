/-
Any two decompositions into discs through the marks are related by disc moves.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Exchange

/-!
# Independence of the decomposition

`DefectTQFT.Net.related_of_discFaces`: in a compact surface two nets with disc faces, which
contain the same net through the marks and are equal to it around the interior ones, are related
by moves away from the interior marks. No isotopy and no general position is needed: each net is
compared with one generic net of small circles outside the common part, which crosses both cleanly.
A net with its circles is the common net with the circles and all the pieces of the net, which may
be removed piece by piece.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

section metric

variable {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]

/-- A net has no small components: all its points lie in connected parts of a fixed diameter. -/
theorem IsNet.exists_isSpread {G : Set X} (hG : IsNet G) : ∃ δ > 0, IsSpread G δ := by
  have hW : ∀ t : G, ∃ W : Disc X, (t : X) ∈ W.openPart ∧
      ∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), IsStar G W θ := by
    rintro ⟨t, ht⟩
    obtain ⟨W, n, θ, rfl, hs⟩ := hG.hasStar t ht
    exact ⟨W, W.centrePt_mem_openPart, n, θ, hs⟩
  choose W hWt hWs using hW
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hG.isClosed.isCompact
    (fun t : G => (W t).isOpen_openPart) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hWt _⟩
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := hleb x hx
  obtain ⟨n, θ, hs⟩ := hWs t
  obtain ⟨p, hp, hpr⟩ := hs.exists_mem_rim
  refine ⟨G ∩ (W t).carrier, hs.isConnected_inter_carrier.isPreconnected, inter_subset_left,
    ⟨hx, (W t).openPart_subset_carrier (ht (mem_ball_self hδ))⟩, p, hp, ?_⟩
  by_contra hlt
  push Not at hlt
  exact (mem_ball.1 (ht (show p ∈ ball x δ by rwa [mem_ball, dist_comm])).2).ne
    (mem_sphere.1 hpr.2)

omit [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] in
/-- A smaller diameter is no harder. -/
theorem IsSpread.mono {G : Set X} {δ δ' : ℝ} (h : IsSpread G δ) (hle : δ' ≤ δ) :
    IsSpread G δ' := fun x hx => by
  obtain ⟨C, hC, hCG, hxC, y, hy, hd⟩ := h x hx
  exact ⟨C, hC, hCG, hxC, y, hy, hle.trans hd⟩

end metric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]
  [CompactSpace X]

omit [T2Space X] in
/-- A set with disc faces meets every component of the surface. -/
theorem exists_mem_connectedComponent {T : Set X}
    (hfaces : ∀ x ∉ T, IsDiscFace (connectedComponentIn Tᶜ x)) (x : X) :
    ∃ t ∈ T, t ∈ connectedComponent x := by
  by_contra hne
  push Not at hne
  have hxT : x ∉ T := fun h => hne x h mem_connectedComponent
  obtain ⟨φ, c, -, -, hsrc, himg⟩ := hfaces x hxT
  have hF : connectedComponentIn Tᶜ x = connectedComponent x :=
    Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn hxT))
      (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent
        fun y hy hyT => hne y hyT hy)
  have hc : IsCompact (φ.extend (𝓡∂ 2) '' φ.source) := by
    rw [hsrc, hF]
    exact isClosed_connectedComponent.isCompact.image_of_continuousOn
      (φ.continuousOn_extend.mono (by rw [φ.extend_source, hsrc, hF]))
  rw [← φ.extend_source (I := 𝓡∂ 2), PartialEquiv.image_source_eq_target, himg] at hc
  have hcl := hc.isClosed.closure_eq
  rw [closure_ball c one_ne_zero] at hcl
  have hm : polar c 1 0 ∈ closedBall c 1 := by rw [mem_closedBall, dist_polar, abs_one]
  rw [hcl, mem_ball, dist_polar, abs_one] at hm
  exact lt_irrefl _ hm

variable [IsManifold (𝓡∂ 2) ∞ X]

/-- **Independence of the decomposition.** Two nets with disc faces that contain a third one
through the marks and are equal to it in an open set `O₀` around the closure of an open set `O`
with the interior marks are related by moves away from these, if the frontiers of both open sets
lie in the common net and, near each point outside `O₀`, what lies outside is connected and leaves
a neighbourhood. -/
theorem related_of_discFaces {M T T' B O O₀ : Set X} (hM : M.Finite) (hT : IsNet T)
    (hT' : IsNet T') (hBn : IsNet B) (hBT : B ⊆ T) (hBT' : B ⊆ T') (hMB : M ⊆ B)
    (hTB : T ∩ O₀ ⊆ B) (hTB' : T' ∩ O₀ ⊆ B) (hO : IsOpen O) (hO₀ : IsOpen O₀)
    (hOO : closure O ⊆ O₀) (hOB : frontier O ⊆ B) (hO₀B : frontier O₀ ⊆ B)
    (hMO : M \ (𝓡∂ 2).boundary X ⊆ O)
    (hloc : ∀ x ∉ O₀, ∃ U C : Set X, IsOpen U ∧ x ∈ U ∧ IsPreconnected C ∧ U \ O₀ ⊆ C ∧
      C ⊆ O₀ᶜ ∧ ¬ C ⊆ U)
    (hfaces : ∀ x ∉ T, IsDiscFace (connectedComponentIn Tᶜ x))
    (hfaces' : ∀ x ∉ T', IsDiscFace (connectedComponentIn T'ᶜ x)) : Related M T T' := by
  classical
  have := Manifold.metrizableSpace (𝓡∂ 2) X
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  set K := O₀ᶜ with hKdef
  have hKc : IsCompact K := hO₀.isClosed_compl.isCompact
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hT.exists_isSpread
  obtain ⟨δ₂, hδ₂, hs₂⟩ := hT'.exists_isSpread
  obtain ⟨δ₃, hδ₃, hs₃⟩ := hBn.exists_isSpread
  -- the covered part is spread and away from `O`
  choose U C hU hxU hC hUC hCK hCU using hloc
  obtain ⟨δ₄, hδ₄, hleb⟩ := lebesgue_number_lemma_of_metric hKc
    (fun t : K => hU t t.2) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxU y hy⟩
  obtain ⟨δ₅, hδ₅, hthick⟩ := hKc.exists_thickening_subset_open isClosed_closure.isOpen_compl
    (compl_subset_compl.2 hOO)
  set μ := min (min (min δ₁ δ₂) δ₃) (min δ₄ δ₅) with hμ
  have hμ0 : 0 < μ := lt_min (lt_min (lt_min hδ₁ hδ₂) hδ₃) (lt_min hδ₄ hδ₅)
  set δ := μ / 2 with hδdef
  have hδ : 0 < δ := half_pos hμ0
  have hle : δ ≤ μ := half_le_self hμ0.le
  have hKs : IsSpread K δ := fun x hx => by
    obtain ⟨t, ht⟩ := hleb x hx
    obtain ⟨p, hp, hpU⟩ := not_subset.1 (hCU t t.2)
    refine ⟨C t t.2, hC t t.2, hCK t t.2, hUC t t.2 ⟨ht (mem_ball_self hδ₄), hx⟩, p, hp, ?_⟩
    by_contra hlt
    refine hpU (ht ?_)
    rw [mem_ball, dist_comm]
    exact (not_le.1 hlt).trans_le (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  set 𝒢 : Set (Set X) := {T, T', B} with h𝒢
  have hspread : ∀ G ∈ 𝒢, IsSpread G δ := by
    rintro G (rfl | rfl | rfl)
    exacts [hs₁.mono (hle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      (min_le_left _ _)))), hs₂.mono (hle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      (min_le_right _ _)))), hs₃.mono (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))]
  have hconn : IsSpread (univ : Set X) δ := fun x _ => by
    obtain ⟨t, htT, htx⟩ := exists_mem_connectedComponent hfaces x
    obtain ⟨C', hC', -, htC, y, hyC, hd⟩ := hs₁ t htT
    have hyx : y ∈ connectedComponent x := by
      rw [connectedComponent_eq htx]
      exact hC'.subset_connectedComponent htC hyC
    refine ⟨connectedComponent x, isPreconnected_connectedComponent, subset_univ _,
      mem_connectedComponent, ?_⟩
    have h1 : μ ≤ δ₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    by_cases h : δ ≤ dist x y
    · exact ⟨y, hyx, h⟩
    · exact ⟨t, htx, by linarith [dist_triangle_left t y x]⟩
  obtain ⟨g⟩ := exists_fineCover (M := M) hM hKc (𝒢 := 𝒢) (toFinite _) (by
    rintro G (rfl | rfl | rfl)
    exacts [hT, hT', hBn]) hδ
  have hB : B ∈ 𝒢 := Or.inr (Or.inr rfl)
  have hMK : M ∩ K ⊆ (𝓡∂ 2).boundary X := fun m hm => by_contra fun hb =>
    hm.2 (hOO (subset_closure (hMO ⟨hm.1, hb⟩)))
  have hcircO : Disjoint g.circlesAll O := disjoint_left.2 fun y hy hyO => by
    obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
    have hd := g.small i y ((g.disc i).rim_subset_carrier hyi) _
      ((g.disc i).openPart_subset_carrier (g.disc i).centrePt_mem_openPart)
    refine hthick (Metric.mem_thickening_iff.2 ⟨_, g.centre_mem i, ?_⟩) (subset_closure hyO)
    linarith [min_le_right δ₄ δ₅, min_le_right (min (min δ₁ δ₂) δ₃) (min δ₄ δ₅)]
  -- from a net to the common part with the circles
  have hdown : ∀ G ∈ 𝒢, IsNet G → B ⊆ G → G ∩ O₀ ⊆ B →
      (∀ x ∉ G, IsDiscFace (connectedComponentIn Gᶜ x)) →
      Related M G (g.pieces B (fun _ => G) ∅) := by
    intro G hG hGn hBG hGO hGf
    have hMG : M ⊆ G := hMB.trans hBG
    have hK : IsNet (G ∪ g.circlesAll) := by
      simpa [FineCover.circlesAll] using g.nets G hG Finset.univ
    have hfull : g.pieces B (fun _ => G) Finset.univ = G ∪ g.circlesAll := by
      refine Subset.antisymm ?_ ?_
      · rintro x ((hx | hx) | hx)
        · exact Or.inl (hBG hx)
        · exact Or.inr hx
        · obtain ⟨i, -, hxG, -⟩ := mem_iUnion₂.1 hx
          exact Or.inl hxG
      · rintro x (hx | hx)
        · by_cases hxB : x ∈ B
          · exact Or.inl (Or.inl hxB)
          obtain ⟨i, hi⟩ := g.cover x fun hxO => hxB (hGO ⟨hx, hxO⟩)
          exact Or.inr (mem_biUnion (Finset.mem_univ i)
            ⟨hx, (g.disc i).openPart_subset_carrier hi⟩)
        · exact g.circlesAll_subset_pieces _ _ _ hx
    have hfin : (closure (g.circlesAll \ G) ∩ G).Finite := by
      refine (finite_iUnion fun i => (g.cuts G hG i).finite).subset fun x hx => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (closure_minimal sdiff_subset
        (isClosed_iUnion_of_finite fun i => (g.disc i).isClosed_rim) hx.1)
      exact mem_iUnion.2 ⟨i, hx.2, hi⟩
    -- from each centre a connected part of `K` reaches the net
    have hreach : ∀ x ∈ K, ∃ t ∈ G, t ∈ K ∧
        ∃ C', IsPreconnected C' ∧ C' ⊆ K ∧ x ∈ C' ∧ t ∈ C' := by
      intro x hx
      by_cases hxG : x ∈ G
      · exact ⟨x, hxG, hx, {x}, isPreconnected_singleton, singleton_subset_iff.2 hx, rfl, rfl⟩
      set F := connectedComponentIn Gᶜ x
      have hFsub : F ⊆ O₀ ∪ (closure O₀)ᶜ := fun z hz => by
        by_cases hzc : z ∈ closure O₀
        · refine Or.inl (by_contra fun hzO => connectedComponentIn_subset _ _ hz (hBG (hO₀B ?_)))
          rw [hO₀.frontier_eq]
          exact ⟨hzc, hzO⟩
        · exact Or.inr hzc
      have hxc : x ∉ closure O₀ := fun h =>
        (hFsub (mem_connectedComponentIn hxG)).elim hx fun h' => h' h
      have hFK : closure F ⊆ K := closure_minimal (fun z hz hzO =>
        isPreconnected_connectedComponentIn.subset_right_of_subset_union hO₀
          isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) hFsub
          ⟨x, mem_connectedComponentIn hxG, hxc⟩ hz (subset_closure hzO)) hO₀.isClosed_compl
      obtain ⟨φ, c, -, -, hsrc, -⟩ := hGf x hxG
      have hFo : IsOpen F := by
        show IsOpen (connectedComponentIn Gᶜ x)
        rw [← hsrc]
        exact φ.open_source
      obtain ⟨t, htF, htG⟩ : ∃ t ∈ closure F, t ∈ G := by
        by_contra hne
        push Not at hne
        have hcl : closure F = F := Subset.antisymm ((isPreconnected_connectedComponentIn.closure
          ).subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hxG))
            fun z hz => hne z hz) subset_closure
        obtain ⟨t, htG, htx⟩ := exists_mem_connectedComponent hGf x
        have hclo : IsClopen F := ⟨hcl ▸ isClosed_closure, hFo⟩
        exact connectedComponentIn_subset _ _
          (hclo.connectedComponent_subset (mem_connectedComponentIn hxG) htx) htG
      exact ⟨t, htG, hFK htF, closure F, isPreconnected_connectedComponentIn.closure, hFK,
        subset_closure (mem_connectedComponentIn hxG), htF⟩
    have hanch : Anchored (G ∪ g.circlesAll) G := by
      rintro x (hx | hx)
      · exact ⟨{x}, isPreconnected_singleton, singleton_subset_iff.2 (Or.inl hx), rfl, x, rfl, hx⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
        obtain ⟨t, htG, -, C₀, hC₀, hC₀K, hiC₀, htC₀⟩ := hreach _ (g.centre_mem i)
        obtain ⟨j, htj, C', hC', hC'K, hiC, hjC⟩ := g.exists_connected_circles hconn i hC₀ hC₀K
          ⟨_, hiC₀, (g.disc i).openPart_subset_carrier (g.disc i).centrePt_mem_openPart⟩ htC₀
        obtain ⟨C, hC, hCsub, htC, p, hpC, hpr⟩ := g.exists_to_rim hδ hG (hspread G hG) j
          ⟨htG, (g.disc j).openPart_subset_carrier htj⟩
        exact ⟨C' ∪ C, hC'.union p (hjC hpr) hpC hC,
          union_subset (hC'K.trans subset_union_right)
            (fun y hy => Or.inl (hCsub hy).1), Or.inl (hiC hxi), t, Or.inr htC, htG⟩
    refine (related_union hM hGn hK hMG hfin hGf hanch hO (hOB.trans hBG) hMO
      (hcircO.mono_left sdiff_subset)).trans _ _ _ ?_
    rw [← hfull]
    refine Relation.EqvGen.symm _ _ ?_
    have key : ∀ Q : Finset (Fin g.n),
        Related M (g.pieces B (fun _ => G) ∅) (g.pieces B (fun _ => G) Q) := by
      intro Q
      induction Q using Finset.induction_on with
      | empty => exact Relation.EqvGen.refl _
      | insert i Q _ ih =>
        exact ih.trans _ _ _ (g.related_pieces_insert hM hMK hδ hconn hKs hB hspread
          (fun _ _ => hG) (fun _ _ _ _ _ => rfl) (fun _ _ => hBG)
          fun m hm => Or.inl (Or.inl (hMB hm)))
    exact key Finset.univ
  have hsame : g.pieces B (fun _ => T) ∅ = g.pieces B (fun _ => T') ∅ := by
    simp [FineCover.pieces]
  exact ((hdown T (Or.inl rfl) hT hBT hTB hfaces).trans _ _ _ (hsame ▸ Relation.EqvGen.refl _)
    ).trans _ _ _ ((hdown T' (Or.inr (Or.inl rfl)) hT' hBT' hTB' hfaces').symm _ _)

end

end DefectTQFT.Net
