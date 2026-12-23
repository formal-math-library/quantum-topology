/-
The disc and the pair of pants through their standard planar models.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.SmoothDomain
import Canon.Lemmas.PlanarDomain.Connected

/-!
# Lemmas on the disc and the pair of pants

`BordismB.disc` and `BordismB.pants` are bordisms picked among those with a standard planar model
(`BordismB.IsStandardDisc`, `BordismB.IsStandardPants`).  This file gives the model of each
(`disc_spec`, `pants_spec`), shows that two bordisms with the same model are equivalent, so that
nothing depends on which one was picked, and derives the first topological properties: a planar
embedding is a topological embedding, and the disc and the pair of pants are connected.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

section Planar

variable {M N : ClosedOrientedManifold 1} {W W' : BordismB M N} {ι : W.carrier → ℂ}
  {ι' : W'.carrier → ℂ}

/-- A planar embedding realises the bordism as a smooth domain of the plane. -/
theorem IsPlanarEmbedding.isSmoothDomain (h : W.IsPlanarEmbedding ι) :
    Manifold.IsSmoothDomain (𝓡∂ 2) ι :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- A planar embedding is a smooth domain of the plane whose inclusion preserves orientation. -/
theorem isPlanarEmbedding_iff :
    W.IsPlanarEmbedding ι ↔ Manifold.IsSmoothDomain (𝓡∂ 2) ι ∧
      W.orientation.Preserves PlanarDomain.planeOrientation ι :=
  ⟨fun h => ⟨h.isSmoothDomain, h.2.2.2⟩, fun h => ⟨h.1.injective, h.1.contMDiff, h.1.lift, h.2⟩⟩

/-- A planar embedding preserves orientation. -/
theorem IsPlanarEmbedding.preserves (h : W.IsPlanarEmbedding ι) :
    W.orientation.Preserves PlanarDomain.planeOrientation ι :=
  h.2.2.2

/-- A planar embedding is continuous. -/
theorem IsPlanarEmbedding.continuous (h : W.IsPlanarEmbedding ι) : Continuous ι :=
  h.2.1.continuous

/-- A planar embedding is a topological embedding. -/
theorem IsPlanarEmbedding.isEmbedding (h : W.IsPlanarEmbedding ι) : Topology.IsEmbedding ι :=
  (h.continuous.isClosedEmbedding h.1).isEmbedding

/-- A bordism with a planar embedding is connected as soon as its image in the plane is. -/
theorem IsPlanarEmbedding.connectedSpace (h : W.IsPlanarEmbedding ι)
    (hc : IsConnected (range ι)) : ConnectedSpace W.carrier := by
  have hpre : IsPreconnected (univ : Set W.carrier) := by
    rw [← h.isEmbedding.isInducing.isPreconnected_image, image_univ]
    exact hc.isPreconnected
  have : PreconnectedSpace W.carrier := ⟨hpre⟩
  obtain ⟨_, x, -⟩ := hc.nonempty
  exact ⟨⟨x⟩⟩

/-- Two bordisms with planar embeddings that have the same image and the same collars are
equivalent. -/
theorem IsPlanarEmbedding.equiv (h : W.IsPlanarEmbedding ι) (h' : W'.IsPlanarEmbedding ι')
    (hrange : range ι = range ι') (hin : ∀ p, ι (W.inCollar p) = ι' (W'.inCollar p))
    (hout : ∀ p, ι (W.outCollar p) = ι' (W'.outCollar p)) : W.Equiv W' :=
  Equiv.of_isSmoothDomain PlanarDomain.complexOrientation h.isSmoothDomain h'.isSmoothDomain
    h.preserves h'.preserves (F := Homeomorph.refl ℂ) PlaneDiffeo.IsOrientedDiffeo.refl
    (by simpa using hrange) ⟨1, one_pos, fun p _ => hin p⟩ ⟨1, one_pos, fun p _ => hout p⟩

end Planar

/-- The circle is connected. -/
theorem connectedSpace_circle : ConnectedSpace circle.carrier :=
  inferInstanceAs (ConnectedSpace Circle)

/-! ### The disc -/

section Disc

variable {W W' : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}
  {ι' : W'.carrier → ℂ}

/-- Two bordisms with the standard disc model are equivalent. -/
theorem IsStandardDisc.equiv (h : IsStandardDisc W ι) (h' : IsStandardDisc W' ι') :
    W.Equiv W' :=
  h.1.equiv h'.1 (h.2.1.trans h'.2.1.symm) (fun p => isEmptyElim p.2)
    fun p => (h.2.2 p).trans (h'.2.2 p).symm

/-- A bordism with the standard disc model is connected. -/
theorem IsStandardDisc.connectedSpace (h : IsStandardDisc W ι) : ConnectedSpace W.carrier := by
  refine h.1.connectedSpace ?_
  rw [h.2.1]
  exact (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩

/-- The disc has the standard disc model. -/
theorem disc_spec : ∃ ι : disc.carrier → ℂ, IsStandardDisc disc ι :=
  Classical.choose_spec exists_isStandardDisc

/-- Every bordism with the standard disc model is equivalent to the disc. -/
theorem IsStandardDisc.equiv_disc (h : IsStandardDisc W ι) : W.Equiv disc := by
  obtain ⟨ι₀, h₀⟩ := disc_spec
  exact h.equiv h₀

/-- The disc is connected. -/
theorem connectedSpace_disc : ConnectedSpace disc.carrier := by
  obtain ⟨ι₀, h₀⟩ := disc_spec
  exact h₀.connectedSpace

/-- The disc, as a bordism from the circle to the empty manifold, is connected. -/
theorem connectedSpace_cap : ConnectedSpace cap.carrier :=
  connectedSpace_disc

end Disc

/-! ### The pair of pants -/

section Pants

variable {W W' : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ} {ι' : W'.carrier → ℂ}

/-- Two bordisms with the standard pair of pants model are equivalent. -/
theorem IsStandardPants.equiv (h : IsStandardPants W ι) (h' : IsStandardPants W' ι') :
    W.Equiv W' := by
  refine h.1.equiv h'.1 (h.2.1.trans h'.2.1.symm) ?_
    fun p => (h.2.2.2.2 p).trans (h'.2.2.2.2 p).symm
  rintro ⟨t, w | w⟩
  · exact (h.2.2.1 (t, w)).trans (h'.2.2.1 (t, w)).symm
  · exact (h.2.2.2.1 (t, w)).trans (h'.2.2.2.1 (t, w)).symm

/-- A bordism with the standard pair of pants model is connected. -/
theorem IsStandardPants.connectedSpace (h : IsStandardPants W ι) :
    ConnectedSpace W.carrier := by
  refine h.1.connectedSpace ?_
  have hset : range ι = PlanarDomain.pantsRegion := by
    rw [h.2.1]
    ext z
    exact PlanarDomain.mem_pantsRegion.symm
  rw [hset]
  refine PlanarDomain.isConnected_region (fun i => ?_) fun i => ?_
  · fin_cases i <;> norm_num [PlanarDomain.pantsCentre]
  · fin_cases i <;> norm_num [PlanarDomain.pantsCentre, PlanarDomain.pantsRadius]

/-- The pair of pants has the standard pair of pants model. -/
theorem pants_spec : ∃ ι : pants.carrier → ℂ, IsStandardPants pants ι :=
  Classical.choose_spec exists_isStandardPants

/-- Every bordism with the standard pair of pants model is equivalent to the pair of pants. -/
theorem IsStandardPants.equiv_pants (h : IsStandardPants W ι) : W.Equiv pants := by
  obtain ⟨ι₀, h₀⟩ := pants_spec
  exact h.equiv h₀

/-- The pair of pants is connected. -/
theorem connectedSpace_pants : ConnectedSpace pants.carrier := by
  obtain ⟨ι₀, h₀⟩ := pants_spec
  exact h₀.connectedSpace

/-- The pair of pants, as a bordism from one circle to two circles, is connected. -/
theorem connectedSpace_copants : ConnectedSpace copants.carrier :=
  connectedSpace_pants

end Pants

end BordismB
