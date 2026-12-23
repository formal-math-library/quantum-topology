import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellBoundary
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.DiscFlip
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SplitValues

/-!
# The sides at a saddle which cuts off a ball

When the discs of level at a split saddle are given and the nonnegative side of the second values
is a ball, its union with the wedge is a ball between the old level and the first new one, so the
two sides of the first values are carried onto those of the old ones.

* `Canon.Ends.IsSplitValues.exists_bijOn_sides`: the maps, fixed on a closed set off the ball.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {Q P₁ P₂ : E → ℝ} {u : E}

/-- The sides of the first values are carried onto those of the old ones, levels to levels, a
closed set off the ball being kept. -/
theorem IsSplitValues.exists_bijOn_sides (h : IsSplitValues K Q u P₁ P₂) (hu : Q u < 0)
    (hD : IsPLCell 1 (starLevel K Q u ∪ starLevel K P₁ u) (starRim K P₂ u))
    (hE : IsPLCell 1 (starLevel K Q u ∪ levelSet K Q ∩ nonnegSet K P₂) (starRim K P₁ u))
    (hD₁ : IsPLCell 1 (starLevel K P₁ u) (starRim K P₁ u))
    (hD₂ : IsPLCell 1 (starLevel K P₂ u) (starRim K P₂ u))
    (hΩ : IsPLCell 2 (nonnegSet K P₂) (levelSet K P₂))
    (hp : ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = nonnegSet K Q ∧
      levelSet K Q ⊆ plBoundary 3 K'.space)
    (hm : ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = nonposSet K P₁ ∧
      levelSet K P₁ ⊆ plBoundary 3 K'.space)
    {F : Set E} (hF : IsClosed F) (hFW : Disjoint F (wedge K Q u))
    (hFΩ : Disjoint F (nonnegSet K P₂)) :
    (∃ g, IsPiecewiseAffineBijOn g (nonnegSet K P₁) (nonnegSet K Q) ∧
      g '' levelSet K P₁ = levelSet K Q ∧ ∀ y ∈ F, y ∈ nonnegSet K P₁ → g y = y) ∧
    ∃ g, IsPiecewiseAffineBijOn g (nonposSet K P₁) (nonposSet K Q) ∧
      g '' levelSet K P₁ = levelSet K Q ∧ ∀ y ∈ F, y ∈ nonposSet K P₁ → g y = y := by
  obtain ⟨hs₁, hs', hdis, hΩ', hlev⟩ := h.sides
  set Q' := changedSign Q u
  set D := starLevel K Q u
  set D₁ := starLevel K P₁ u
  set D₂ := starLevel K P₂ u
  set Ω := nonnegSet K P₂
  set W := wedge K Q u
  set E' := D ∪ levelSet K Q ∩ Ω
  -- off the star the changed map is the old one
  have hoff : ∀ y ∈ K.space, y ∉ closedStar K u → vertexMap K Q' y = vertexMap K Q y :=
    fun y hy hys ↦ by
      obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
      have hb : bary K u y = 0 :=
        le_antisymm (not_lt.1 fun hb ↦ hys (mem_closedStar_of_pos hy hb)) ((bary_spec ht hyt).1 u)
      rw [vertexMap_changedSign Q hy, hb, mul_zero, sub_zero]
  have hrim : ∀ y ∈ K.space, vertexMap K Q' y = 0 → vertexMap K Q y = 0 → bary K u y = 0 :=
    fun y hy h' h0 ↦ by
      rw [vertexMap_changedSign Q hy, h0] at h'
      rcases mul_eq_zero.1 (show 2 * Q u * bary K u y = 0 by linarith) with hb | hb
      · linarith
      · exact hb
  -- the wedge is a ball between the capped piece and the second disc
  have hlev' : starLevel K Q' u = D₁ ∪ D₂ := by
    simp only [starLevel, D₁, D₂, hlev, union_inter_distrib_right]
  have hinter : (D ∪ D₁) ∩ D₂ ⊆ starRim K P₂ u := by
    rintro y ⟨hy₁, hy₂⟩
    refine ⟨⟨hy₂.1, hy₂.2⟩, ?_⟩
    rcases hy₁ with hy₁ | hy₁
    · refine hrim y hy₂.1.1 ?_ hy₁.1.2
      rcases h.vertexMap_cases hy₂.1.1 with ⟨he, -⟩ | ⟨-, hlt⟩
      · linarith [hy₂.1.2]
      · linarith [hy₂.1.2]
    · exact absurd ⟨hy₂.1.1, hy₂.1.2.ge⟩ (disjoint_left.1 hdis ⟨hy₁.1.1, hy₁.1.2.le⟩)
  obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere_two hD hD₂ hinter
  have hne : (D ∪ starLevel K Q' u).Nonempty := by
    obtain ⟨j, hj, -⟩ := hD₂
    exact ⟨j 0, .inr (hlev' ▸ .inr (hj.bijOn.mapsTo (zero_mem_plBall_sdiff 1).1))⟩
  have hW : IsPLCell 2 W (D₂ ∪ (D ∪ D₁)) := by
    have heq : D ∪ starLevel K Q' u = D₂ ∪ (D ∪ D₁) := by rw [hlev', ← union_assoc, union_comm]
    rw [union_comm] at hψ
    rw [show W = coneOver u (D ∪ starLevel K Q' u) from (coneOver_rim_union hu hne).symm]
    simp only [heq]
    exact isPLCell_coneOver hψ u (heq ▸ coneOver_rim_unique hu)
  -- with the nonnegative side of the second values a ball
  obtain ⟨Kω, hKω, hKωs⟩ := hΩ.exists_complex
  have hAA : D₂ ∩ (D ∪ D₁) = starRim K P₂ u :=
    subset_antisymm (by rw [inter_comm]; exact hinter) (subset_inter hD₂.subset hD.subset)
  have hΩW : Ω ∩ W = D₂ := by
    refine subset_antisymm (fun y ⟨hy, hst, _, h'⟩ ↦ ⟨?_, hst⟩) fun y hy ↦
      ⟨⟨hy.1.1, hy.1.2.ge⟩, hW.subset (.inl hy)⟩
    exact hΩ'.le ⟨⟨hy.1, h'⟩, hy⟩
  have hB := IsPLCell.union_of_absorb hKω hW hD₂ hD hAA (by rw [hKωs, hΩW]) (hKωs.symm ▸ hΩ)
    (hKωs.symm ▸ hΩ.subset_plBoundary) inter_subset_left
  rw [hKωs] at hB
  have hbd : levelSet K P₂ \ D₂ ∪ (D ∪ D₁) = E' ∪ D₁ := by
    ext y
    constructor
    · rintro (⟨⟨hy, h2⟩, hn⟩ | hy | hy)
      · have hys : y ∉ closedStar K u := fun hys ↦ hn ⟨⟨hy, h2⟩, hys⟩
        refine .inl (.inr ⟨⟨hy, ?_⟩, hy, h2.ge⟩)
        rcases h.vertexMap_cases hy with ⟨he, -⟩ | ⟨-, hlt⟩
        · linarith [hoff y hy hys]
        · linarith
      exacts [.inl (.inl hy), .inr hy]
    · rintro ((hy | ⟨⟨hy, h0⟩, -, h2⟩) | hy)
      · exact .inr (.inl hy)
      · by_cases hys : y ∈ closedStar K u
        · exact .inr (.inl ⟨⟨hy, h0⟩, hys⟩)
        refine .inl ⟨⟨hy, ?_⟩, fun hn ↦ hys hn.2⟩
        rcases h.vertexMap_cases hy with ⟨he, -⟩ | ⟨-, hlt⟩
        · linarith [hoff y hy hys]
        · linarith
      · exact .inr (.inr hy)
  rw [hbd] at hB
  have hFB : Disjoint F (Ω ∪ W) := disjoint_union_right.2 ⟨hFΩ, hFW⟩
  have hED : E' ∩ D₁ = starRim K P₁ u := by
    refine subset_antisymm ?_ (subset_inter hE.subset hD₁.subset)
    rintro y ⟨hy | ⟨-, hy⟩, hy₁⟩
    · refine ⟨⟨hy₁.1, hy₁.2⟩, hrim y hy.1.1 ?_ hy.1.2⟩
      rcases h.vertexMap_cases hy.1.1 with ⟨-, hpos⟩ | ⟨he, -⟩
      · linarith [hy₁.1.2]
      · linarith [hy₁.1.2]
    · exact absurd hy (disjoint_left.1 hdis ⟨hy₁.1.1, hy₁.1.2.le⟩)
  have hdiff : levelSet K Q \ E' = levelSet K P₁ \ D₁ := by
    ext y
    constructor
    · rintro ⟨⟨hy, h0⟩, hn⟩
      have hys : y ∉ closedStar K u := fun hys ↦ hn (.inl ⟨⟨hy, h0⟩, hys⟩)
      refine ⟨⟨hy, ?_⟩, fun hn' ↦ hys hn'.2⟩
      rcases h.vertexMap_cases hy with ⟨he, -⟩ | ⟨he, -⟩
      · exact absurd (.inr ⟨⟨hy, h0⟩, hy, by linarith [hoff y hy hys]⟩) hn
      · linarith [hoff y hy hys]
    · rintro ⟨⟨hy, h1⟩, hn⟩
      have hys : y ∉ closedStar K u := fun hys ↦ hn ⟨⟨hy, h1⟩, hys⟩
      rcases h.vertexMap_cases hy with ⟨-, hpos⟩ | ⟨he, hlt⟩
      · linarith
      refine ⟨⟨hy, by linarith [hoff y hy hys]⟩, ?_⟩
      rintro (hn' | ⟨-, -, hn'⟩)
      · exact hys hn'.2
      · linarith
  constructor
  · obtain ⟨Kp, hKp, hKps, hKpb⟩ := hp
    have hXW : Kp.space ∩ (Ω ∪ W) = E' := by
      rw [hKps, inter_union_distrib_left, nonnegSet_inter_wedge hu, union_comm]
      refine congrArg (D ∪ ·) (subset_antisymm ?_ fun y hy ↦ ⟨⟨hy.1.1, hy.1.2.ge⟩, hy.2⟩)
      rintro y ⟨⟨hy, h0⟩, hyΩ⟩
      refine ⟨⟨hy, ?_⟩, hyΩ⟩
      rcases h.vertexMap_cases hy with ⟨he, -⟩ | ⟨-, hlt⟩
      · linarith [vertexMap_le_changedSign hu hy, hyΩ.2]
      · linarith [hyΩ.2]
    obtain ⟨g, G, hg, -, -, hgD, -, hgfix, hgN⟩ := exists_absorb hKp hB hE hD₁ hED hXW
      ((union_subset inter_subset_left inter_subset_left).trans hKpb) hF.isOpen_compl
      fun y hy hyF ↦ disjoint_left.1 hFB hyF (hB.subset (.inl hy))
    have hsp : Kp.space ∪ (Ω ∪ W) = nonnegSet K P₁ := by
      rw [hKps, hs₁, nonnegSet_eq_union hu, union_right_comm, union_assoc]
    rw [hsp, hKps] at hg
    refine ⟨g, hg, image_sdiff_union inter_subset_left (union_subset inter_subset_left
      inter_subset_left) hdiff hgD fun x hx ↦ hgfix x ⟨hKpb hx.1, hx.2⟩, fun y hyF hy ↦
        hgN y ⟨?_, fun hn ↦ hn hyF⟩⟩
    exact (hsp.ge hy).resolve_right fun hn ↦ disjoint_left.1 hFB hyF hn
  · obtain ⟨Km, hKm, hKms, hKmb⟩ := hm
    have hXW : Km.space ∩ (Ω ∪ W) = D₁ := by
      rw [hKms, inter_union_distrib_left, disjoint_iff_inter_eq_empty.1 hdis, empty_union]
      refine subset_antisymm (fun y ⟨hy, hst, _, h'⟩ ↦ ⟨⟨hy.1, ?_⟩, hst⟩) fun y hy ↦
        ⟨⟨hy.1.1, hy.1.2.le⟩, hW.subset (.inr (.inr hy))⟩
      rcases h.vertexMap_cases hy.1 with ⟨-, hpos⟩ | ⟨he, -⟩
      · linarith [hy.2]
      · linarith [hy.2]
    obtain ⟨g, G, -, hG, hinv, hgE, -, hgfix, hgN⟩ := exists_absorb hKm
      (A := D₁) (A' := E') (union_comm E' D₁ ▸ hB) hD₁ hE (by rw [inter_comm, hED]) hXW
      (inter_subset_left.trans hKmb) hF.isOpen_compl
      fun y hy hyF ↦ disjoint_left.1 hFB hyF (hB.subset (.inr hy))
    have hsp : Km.space ∪ (Ω ∪ W) = nonposSet K Q := by
      rw [hKms, nonposSet_eq_union hu, hs', union_assoc]
    rw [hsp] at hinv hG
    rw [hKms] at hG hgN hinv
    have hglev : g '' levelSet K Q = levelSet K P₁ :=
      image_sdiff_union (union_subset inter_subset_left inter_subset_left) inter_subset_left
        hdiff.symm hgE fun x hx ↦ hgfix x ⟨hKmb hx.1, hx.2⟩
    refine ⟨G, hG, ?_, fun y hyF hy ↦ ?_⟩
    · rw [← hglev, hinv.1.image_image' fun y hy ↦ ⟨hy.1, hy.2.le⟩]
    · have hy' : y ∈ nonposSet K Q := hsp.le (.inl (hKms.ge hy))
      have := hinv.1 hy'
      rwa [hgN y ⟨hy, fun hn ↦ hn hyF⟩] at this

end Canon.Ends
