/-
The outward bicollar of a sphere that bounds a ball, in a space without boundary points.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SmoothBalls

/-!
# Outward collars of spheres bounding balls

The theorem of the other part of the library asks that every point of the ambient space have a Euclidean
chart. Here only the absence of boundary points is asked: charts are needed in the range of the
bicollar alone, and they come from the bicollar itself.

## Main results

* `Export.exists_euclidean_chart_range`: every point in the range of an open bicollar of a sphere
  has a Euclidean chart in that range.
* `Export.exists_outer_collar_of_boundary_eq_empty`: an open bicollar of a sphere bounding a ball
  can be chosen with its positive half outside the ball.
-/

noncomputable section

open Set Metric Function Topology

namespace Export

variable {N : Type*} [TopologicalSpace N] {Z : Set N}

/-- The range of an open bicollar of a sphere is locally Euclidean of dimension three. -/
theorem exists_euclidean_chart_range
    (hs : Nonempty (Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {c : Z × Ioo (-1 : ℝ) 1 → N} (hc : IsEmbedding c) (y : range c) :
    ∃ e : OpenPartialHomeomorph (range c) (EuclideanSpace ℝ (Fin 3)), y ∈ e.source := by
  obtain ⟨h⟩ := hs
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Θ, hΘ⟩ := TopManifold.exists_chart_prod (k := 2) (m := 1)
    (y := (hc.toHomeomorph.symm y).1) (x := (hc.toHomeomorph.symm y).2)
    ⟨h.toOpenPartialHomeomorph.trans
      (chartAt (EuclideanSpace ℝ (Fin 2)) (h (hc.toHomeomorph.symm y).1)), by simp⟩
    ⟨((orderIsoIooNegOneOne ℝ).toHomeomorph.symm.trans
      TopManifold.realEuclidean).toOpenPartialHomeomorph, mem_univ _⟩
  exact ⟨hc.toHomeomorph.symm.toOpenPartialHomeomorph.trans Θ,
    by simpa [OpenPartialHomeomorph.trans_source] using hΘ⟩

/-- In a Hausdorff space without boundary points, a bicollared sphere bounding a ball has an open
bicollar whose positive half lies outside the ball. -/
theorem exists_outer_collar_of_boundary_eq_empty [T2Space N]
    (hN : TopManifold.boundary 3 N = ∅)
    (hs : Nonempty (Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (h2 : Canon.IsTwoSided Z)
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} (hf : IsEmbedding f)
    (hfZ : f '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1} = Z) :
    ∃ d : Z × Ioo (-1 : ℝ) 1 → N, IsOpenEmbedding d ∧ (∀ z : Z, d (z, ⟨0, by simp⟩) = z) ∧
      ∀ q, 0 < (q.2 : ℝ) → d q ∉ range f := by
  obtain ⟨c, hc, hc0⟩ := h2
  obtain ⟨-, hZc⟩ := Canon.isCompact_and_isConnected_of_homeomorph hs
  have := isConnected_iff_connectedSpace.1 hZc
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hFc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hc0' : ∀ q, (q.2 : ℝ) = 0 → c q = q.1 := fun q hq => by
    rw [show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext hq), hc0]
  have hcZ : ∀ q, c q ∈ Z → (q.2 : ℝ) = 0 := fun q hq => by
    simpa using (congrArg (fun r => (r.2 : ℝ)) (hc.injective (hc0 ⟨c q, hq⟩))).symm
  -- the open ball meets the range of the bicollar in an open set
  have hFo : IsOpen ((range f \ Z) ∩ range c) := by
    let V : Set (EuclideanSpace ℝ (Fin 3)) :=
      {v | ∃ h : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f ⟨v, ball_subset_closedBall h⟩ ∈ range c}
    have hV : IsOpen V := by
      have h1 : IsOpen ((fun v : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          f ⟨v, ball_subset_closedBall v.2⟩) ⁻¹' range c) :=
        hc.isOpen_range.preimage (hf.continuous.comp
          (continuous_subtype_val.subtype_mk fun v => ball_subset_closedBall v.2))
      have hV' : V = Subtype.val '' ((fun v : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          f ⟨v, ball_subset_closedBall v.2⟩) ⁻¹' range c) :=
        Set.ext fun v => ⟨fun hv => ⟨⟨v, hv.fst⟩, hv.snd, rfl⟩,
          fun ⟨w, hw, hwv⟩ => hwv ▸ ⟨w.2, hw⟩⟩
      exact hV' ▸ isOpen_ball.isOpenMap_subtype_val _ h1
    let g : V → range c := fun v => ⟨f ⟨v, ball_subset_closedBall v.2.fst⟩, v.2.snd⟩
    have hg : IsOpen (range g) := by
      refine (Canon.isOpenMap_of_injective_interior (X := V) (M := range c) (n := 3) (fun v => ?_)
        (exists_euclidean_chart_range hs hc.isEmbedding)
        ((hf.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
        fun a b h => ?_).isOpen_range
      · have : Nonempty V := ⟨v⟩
        exact ⟨hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩
      · exact Subtype.ext (Subtype.mk.inj (hf.injective (Subtype.mk.inj h)))
    convert hc.isOpen_range.isOpenMap_subtype_val _ hg using 1
    ext y
    constructor
    · rintro ⟨⟨⟨p, rfl⟩, hpZ⟩, hy⟩
      have hp : (p : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 1 :=
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h =>
          hpZ (hfZ ▸ mem_image_of_mem f h))
      exact ⟨⟨f p, hy⟩, ⟨⟨p, hp, hy⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨⟨mem_range_self _, fun h => ?_⟩, v.2.snd⟩
      obtain ⟨q, hq, hqx⟩ := hfZ.superset h
      exact (mem_ball_zero_iff.1 v.2.fst).ne
        (congrArg (fun r : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          ‖(r : EuclideanSpace ℝ (Fin 3))‖) (hf.injective hqx) ▸ hq)
  -- each half of the bicollar is inside the ball or outside it
  have hside : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Ioo (-1) 1 → (0 : ℝ) ∉ I →
      c '' {q | (q.2 : ℝ) ∈ I} ⊆ (range f \ Z) ∩ range c ∨
        c '' {q | (q.2 : ℝ) ∈ I} ⊆ (range f)ᶜ := by
    intro I hI hIs hI0
    have hT : IsPreconnected ((Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' I) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rwa [Subtype.image_preimage_coe, inter_eq_right.2 hIs])
    have hP : IsPreconnected {q : Z × Ioo (-1 : ℝ) 1 | (q.2 : ℝ) ∈ I} := by
      have := (isPreconnected_univ (α := Z)).prod hT
      rwa [univ_prod] at this
    refine (hP.image c hc.continuous.continuousOn).subset_or_subset hFo hFc.isOpen_compl
      (disjoint_left.2 fun y hy h => h hy.1.1) ?_
    rintro _ ⟨q, hq, rfl⟩
    by_cases h : c q ∈ range f
    exacts [.inl ⟨⟨h, fun hZ => hI0 (hcZ q hZ ▸ hq)⟩, mem_range_self q⟩, .inr h]
  -- the ball does not contain both halves
  have hnot : ¬ range c ⊆ range f := fun hsub => by
    obtain ⟨z, hz⟩ := hZc.nonempty
    obtain ⟨p, hp1, hpz⟩ := hfZ.superset hz
    have hpc : f p ∈ range c := ⟨_, (hc0 ⟨z, hz⟩).trans hpz.symm⟩
    have hU : IsOpen (f ⁻¹' range c) := hc.isOpen_range.preimage hf.continuous
    have hemb : IsOpenEmbedding fun q : f ⁻¹' range c => f q :=
      ⟨hf.comp IsEmbedding.subtypeVal, by
        rw [show range (fun q : f ⁻¹' range c => f q) = range c from Subset.antisymm
          (range_subset_iff.2 fun q => q.2) fun y hy => by
            obtain ⟨q, rfl⟩ := hsub hy
            exact ⟨⟨q, hy⟩, rfl⟩]
        exact hc.isOpen_range⟩
    have hp : (⟨p, hpc⟩ : f ⁻¹' range c) ∈ TopManifold.boundary 3 (f ⁻¹' range c) := by
      rw [TopManifold.boundary_subtype_of_isOpen hU, mem_preimage, TopManifold.boundary_closedBall]
      exact hp1
    have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding hemb _).2 hp
    rw [hN] at this
    exact this
  rcases hside (Ioo 0 1) isPreconnected_Ioo (Ioo_subset_Ioo_left (by norm_num)) (by simp)
    with hp | hp
  · rcases hside (Ioo (-1) 0) isPreconnected_Ioo (Ioo_subset_Ioo_right zero_le_one) (by simp)
      with hn | hn
    · refine absurd ?_ hnot
      rintro _ ⟨q, rfl⟩
      rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
      · exact (hn ⟨q, ⟨q.2.2.1, h⟩, rfl⟩).1.1
      · exact image_subset_range f _ (hfZ.superset (hc0' q h ▸ q.1.2))
      · exact (hp ⟨q, ⟨h, q.2.2.2⟩, rfl⟩).1.1
    · let r : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.neg ℝ).subtype fun t => by
        simp only [Homeomorph.coe_neg, mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      refine ⟨c ∘ ((Homeomorph.refl Z).prodCongr r), hc.comp (Homeomorph.isOpenEmbedding _),
        fun z => ?_, fun q hq => hn ⟨(q.1, r q.2), ?_, rfl⟩⟩
      · exact hc0' _ (by simp [r])
      · have := q.2.2.2
        simp only [mem_Ioo, r]
        constructor <;> simp <;> linarith
  · exact ⟨c, hc, hc0, fun q hq => hp ⟨q, ⟨hq, q.2.2.2⟩, rfl⟩⟩

end Export
