/-
Trees of blocks from maps of their nodes.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.BlockTree

/-!
# Charts of nodes

The chart of a node may be any other with the same disc.  So blocks whose nodes at the joints are
carried onto each other, ends of bands to ends of bands, form a tree of blocks: the child takes
the chart of its parent carried over.

## Main definitions

* `Canon.ShadowRow.RibbonFigure.withCharts`: a figure with other charts of its nodes.

## Main results

* `Canon.ShadowRow.RibbonFigure.image_ball`: the open disc of a node is inside;
* `Canon.ShadowRow.RibbonFigure.free_withCharts`: the free part does not change;
* `Canon.ShadowRow.exists_blockTree`: the tree.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.ShadowRow

namespace RibbonFigure

variable {N B : Type*} (F : RibbonFigure TwoSphere N B)

/-- The open disc of a node is the inside of the closed one. -/
theorem image_ball (n : N) : F.node n '' ball 0 1 = interior (F.node n '' closedBall 0 1) := by
  have hd : IsDiscMap (F.node n) := ⟨F.continuousOn_node n, F.injOn_node n⟩
  refine (interior_maximal (image_mono ball_subset_closedBall)
    (hd.isOpen_image_ball hasPlaneCharts_sphere)).antisymm fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := interior_subset hy
  refine mem_image_of_mem _ (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne ?_))
  exact fun h => hd.notMem_interior hasPlaneCharts_sphere h hy

variable {c : N → ℂ → TwoSphere} (hc : ∀ n, IsDiscMap (c n))
  (hci : ∀ n, c n '' closedBall 0 1 = F.node n '' closedBall 0 1)

include hc hci in
theorem image_ball_chart (n : N) : c n '' ball 0 1 = F.node n '' ball 0 1 := by
  rw [F.image_ball, ← hci n]
  refine (interior_maximal (image_mono ball_subset_closedBall)
    ((hc n).isOpen_image_ball hasPlaneCharts_sphere)).antisymm fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := interior_subset hy
  refine mem_image_of_mem _ (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne ?_))
  exact fun h => (hc n).notMem_interior hasPlaneCharts_sphere h hy

include hc hci in
theorem image_sphere_chart (n : N) : c n '' sphere 0 1 = F.node n '' sphere 0 1 := by
  have h : ∀ d : ℂ → TwoSphere, InjOn d (closedBall 0 1) →
      d '' sphere 0 1 = d '' closedBall 0 1 \ d '' ball 0 1 := fun d hd => by
    rw [← hd.image_sdiff_subset ball_subset_closedBall]
    congr 1
    ext z
    simp [le_antisymm_iff]
  rw [h _ (hc n).2, h _ (F.injOn_node n), hci, F.image_ball_chart hc hci]

/-- The figure with other charts of its nodes. -/
def withCharts : RibbonFigure TwoSphere N B where
  node := c
  band := F.band
  ends := F.ends
  continuousOn_node n := (hc n).1
  injOn_node n := (hc n).2
  continuousOn_band := F.continuousOn_band
  injOn_band := F.injOn_band
  disjoint_node m n h := by
    show Disjoint (c m '' _) (c n '' _)
    rw [hci, hci]
    exact F.disjoint_node h
  disjoint_band := F.disjoint_band
  band_end e b a ha := by rw [F.image_sphere_chart hc hci]; exact F.band_end e b a ha
  band_node e n x hx h := F.band_node e n x hx (hci n ▸ h)

theorem free_withCharts : (F.withCharts hc hci).free = F.free := by
  rw [free, free]
  congr 2
  exact iUnion_congr fun n => F.image_ball_chart hc hci n

theorem support_withCharts : (F.withCharts hc hci).support = F.support := by
  rw [support, support]
  congr 1
  exact iUnion_congr fun n => hci n

end RibbonFigure

variable {ι : Type} {Node Band : ι → Type}
  (G₀ : ∀ i, RibbonFigure TwoSphere (Node i) (Band i)) (root : ι) (parent : ι → ι) (rank : ι → ℕ)
  (hrank : ∀ i, i ≠ root → rank (parent i) < rank i) (exchanged : ι → Bool)
  (joint : ∀ i, i ≠ root → Joint (G₀ (parent i)).ends (G₀ i).ends)

include hrank in
/-- **The tree of blocks of maps of nodes**: continuous injective maps of the nodes at the joints
onto each other that carry ends of bands to the ends of their partners make the blocks a tree,
the charts of the nodes at the joints changed, the figures alike otherwise. -/
theorem exists_blockTree
    (hup : ∀ i j hi hj, (⟨parent i, (joint i hi).node₁⟩ : Σ k, Node k) =
      ⟨parent j, (joint j hj).node₁⟩ → i = j)
    (hne : ∀ i j hi hj,
      (⟨parent i, (joint i hi).node₁⟩ : Σ k, Node k) ≠ ⟨j, (joint j hj).node₂⟩)
    (hclosed : ∀ i, IsClosed (G₀ i).free)
    (hends : ∀ i e, (G₀ i).ends e false ≠ (G₀ i).ends e true)
    (m : ∀ i, i ≠ root → TwoSphere → TwoSphere)
    (hmc : ∀ i h, ContinuousOn (m i h)
      ((G₀ (parent i)).node (joint i h).node₁ '' closedBall 0 1))
    (hmb : ∀ i h, BijOn (m i h) ((G₀ (parent i)).node (joint i h).node₁ '' closedBall 0 1)
      ((G₀ i).node (joint i h).node₂ '' closedBall 0 1))
    (hme : ∀ i h e, (∃ b, (G₀ (parent i)).ends e b = (joint i h).node₁) → ∀ a ∈ Icc (-1 : ℝ) 1,
      m i h ((G₀ (parent i)).band e (endTime ((joint i h).endAt₁ e), a)) =
        (G₀ i).band ((joint i h).partner e) (bandFlip ((joint i h).turned e)
          (endTime ((joint i h).endAt₂ ((joint i h).partner e)), a))) :
    ∃ (c : ∀ i, Node i → ℂ → TwoSphere) (hc : ∀ i k, IsDiscMap (c i k))
      (hci : ∀ i k, c i k '' closedBall 0 1 = (G₀ i).node k '' closedBall 0 1)
      (T : BlockTree fun i => (G₀ i).withCharts (hc i) (hci i)),
      T.root = root ∧ T.parent = parent ∧ T.exchanged = exchanged ∧
        (∀ i (h : i ≠ root) (h' : i ≠ T.root),
          T.upNode h' = ⟨parent i, (joint i h).node₁⟩ ∧ T.ownNode h' = ⟨i, (joint i h).node₂⟩ ∧
            ∀ z, c i (joint i h).node₂ z = m i h ((G₀ (parent i)).node (joint i h).node₁ z)) ∧
        (∀ i k, (∀ h : i ≠ root, k ≠ (joint i h).node₂) → c i k = (G₀ i).node k) ∧
        ∀ {B : Type} (S : Finset ι) (label : (Σ k, Band k) → B),
          (∀ i h e, (∃ b, (G₀ (parent i)).ends e b = (joint i h).node₁) →
            label ⟨i, (joint i h).partner e⟩ = label ⟨parent i, e⟩) → T.IsPathLabel S label := by
  classical
  let c : ∀ i, Node i → ℂ → TwoSphere := fun i k =>
    if h : ∃ h : i ≠ root, k = (joint i h).node₂
    then m i h.1 ∘ (G₀ (parent i)).node (joint i h.1).node₁ else (G₀ i).node k
  have hcat : ∀ i h, c i (joint i h).node₂ = m i h ∘ (G₀ (parent i)).node (joint i h).node₁ :=
    fun i h => dif_pos ⟨h, rfl⟩
  have hcoff : ∀ i k, (∀ h : i ≠ root, k ≠ (joint i h).node₂) → c i k = (G₀ i).node k :=
    fun i k hk => dif_neg fun ⟨h, e⟩ => hk h e
  have hboth : ∀ i k, IsDiscMap (c i k) ∧
      c i k '' closedBall 0 1 = (G₀ i).node k '' closedBall 0 1 := fun i k => by
    by_cases hk : ∀ h : i ≠ root, k ≠ (joint i h).node₂
    · rw [hcoff i k hk]
      exact ⟨⟨(G₀ i).continuousOn_node k, (G₀ i).injOn_node k⟩, rfl⟩
    · push Not at hk
      obtain ⟨h, rfl⟩ := hk
      rw [hcat i h, image_comp, (hmb i h).image_eq]
      exact ⟨⟨(hmc i h).comp ((G₀ _).continuousOn_node _) (mapsTo_image _ _),
        (hmb i h).injOn.comp ((G₀ _).injOn_node _) (mapsTo_image _ _)⟩, rfl⟩
  have hmatch : ∀ i h, ∀ e, (∃ b, (G₀ (parent i)).ends e b = (joint i h).node₁) →
      ∀ a ∈ Icc (-1 : ℝ) 1, ∃ w ∈ sphere (0 : ℂ) 1,
        (G₀ (parent i)).band e (endTime ((joint i h).endAt₁ e), a) =
            c (parent i) (joint i h).node₁ w ∧
          (G₀ i).band ((joint i h).partner e) (bandFlip ((joint i h).turned e)
            (endTime ((joint i h).endAt₂ ((joint i h).partner e)), a)) =
              c i (joint i h).node₂ w := by
    intro i h e he a ha
    obtain ⟨b, hb⟩ := he
    obtain ⟨w, hw, hw'⟩ := (G₀ (parent i)).band_end e b a ha
    rw [hb] at hw'
    refine ⟨w, hw, ?_, ?_⟩
    · rw [hcoff _ _ (fun h' => fun e' => hne i (parent i) h h' (by rw [e'])), hw',
        (joint i h).endAt₁_eq hb]
    · rw [← hme i h e ⟨b, hb⟩ a ha, hcat, comp_apply, hw', (joint i h).endAt₁_eq hb]
  refine ⟨c, fun i k => (hboth i k).1, fun i k => (hboth i k).2,
    { root := root, parent := parent, rank := rank, rank_parent := hrank, exchanged := exchanged
      joint := fun i h =>
        { node₁ := (joint i h).node₁, node₂ := (joint i h).node₂, partner := (joint i h).partner
          turned := (joint i h).turned, one_end₁ := (joint i h).one_end₁
          one_end₂ := (joint i h).one_end₂, bijOn_partner := (joint i h).bijOn_partner }
      isMatched := fun i h => hmatch i h
      upNode_inj := hup, upNode_ne := hne
      isClosed_free := fun i => by rw [RibbonFigure.free_withCharts]; exact hclosed i
      ends_ne := hends }, rfl, rfl, rfl,
    fun i h h' => ⟨rfl, rfl, fun z => by rw [hcat, comp_apply]⟩, hcoff,
    fun S label hl i _ h e he => hl i h e he⟩

end Canon.ShadowRow

end
