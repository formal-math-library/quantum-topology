/-
The nice beta circles of kept squares in every resolution.
-/
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CubeSystem
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# One nice system for all resolutions

The beta circles of the nice system that keeps given squares bound singular discs in all the
upper handlebodies in which those of the given system bound discs.  With one basepoint they
therefore make, with the alpha circles of any resolution, a Heegaard diagram of the same space as
the given beta circles do.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.2.

## Main results

* `FloerAnalysis.BDC.CutSquares.exists_keeps`: the system.
-/

noncomputable section

open Set Function Manifold3
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.BDC

open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A space with the surface in a set in which the beta circles bound singular discs. -/
private structure DiscSpace (H : PointedHeegaardDiagram) : Type 1 where
  /-- The space. -/
  space : Type
  [topologicalSpace : TopologicalSpace space]
  [t2Space : T2Space space]
  /-- The surface in the space. -/
  map : H.surface → space
  /-- The set of the discs. -/
  target : Set space
  isEmbedding : Topology.IsEmbedding map
  mem_target : ∀ x, map x ∈ target
  bounds : ∀ i, Bridge.BoundsSingularDisc target (map '' H.curves.beta i)

attribute [local instance] DiscSpace.topologicalSpace DiscSpace.t2Space

namespace CutSquares

variable {H : PointedHeegaardDiagram} {X : Type}

/-- **One nice system for all resolutions**: a system keeps its cut squares in a nice one whose beta
circles replace the given ones in every Heegaard diagram with changed alpha circles. -/
theorem exists_keeps (K : CutSquares H X) (γ : X → ℝ → H.surface) :
    ∃ c F O, K.IsKept c F O ∧ ∀ (S : Finset X) (s : X → Bool) {Y : Type} [TopologicalSpace Y]
      [T2Space Y] {ι : H.surface → Y} {H₁ H₂ : Set Y},
        K.IsDiagram γ H.curves.beta S s ι H₁ H₂ → K.IsDiagram γ c.beta S s ι H₁ H₂ := by
  obtain ⟨c, F, O, hkept, hdisc⟩ := K.toKeptSquares.exists_keeps
    (fun j : DiscSpace H => j.map) (fun j => j.isEmbedding) (fun j => j.mem_target)
    fun j => j.bounds
  refine ⟨c, F, O, hkept, fun S s Y _ _ ι H₁ H₂ ⟨hι, hr, a, b, hd, hra, hrb⟩ => ?_⟩
  obtain ⟨-, -, hβ, -, hβd, -, hw, -, hwβ, -⟩ := hkept.change
  choose f hf hfr using hβ
  have hmem : ∀ x, ι x ∈ H₁ ∩ H₂ := fun x => hr ▸ mem_range_self x
  have hb : ∀ i, Bridge.BoundsSingularDisc H₂ (ι '' H.curves.beta i) := fun i => by
    obtain ⟨D, hD, hDH, -, hDb⟩ := hd.upper_bounds i
    exact Bridge.BoundsSingularDisc.of_disc (hd.upper_isEmbedding i) (hrb i) hD.continuous
      (fun z => hDH (mem_range_self z)) hDb
  let j : DiscSpace H := { space := Y, map := ι, target := H₂, isEmbedding := hι,
                           mem_target := fun x => (hmem x).2, bounds := hb }
  have he : ∀ i, Topology.IsEmbedding (ι ∘ f i) := fun i => hι.comp (hf i).isEmbedding
  have hfi : ∀ i, range (ι ∘ f i) = ι '' c.beta i := fun i => by rw [range_comp, hfr]
  have hsub : ∀ i, range (ι ∘ f i) ⊆ H₁ ∩ H₂ := fun i => range_subset_iff.2 fun u => hmem _
  -- the complement of the new circles is one component
  have hconn : IsConnected c.betaUnionᶜ := by
    have : Subsingleton (Fin H.numBasepoints) := K.numBasepoints_eq ▸ inferInstance
    let l : Fin H.numBasepoints := ⟨0, H.numBasepoints_pos⟩
    refine (isConnected_connectedComponentIn_iff.2 fun h => hw l (Or.inr h) :
      IsConnected (connectedComponentIn c.betaUnionᶜ (c.base l))).subset_closure
      (connectedComponentIn_subset _ _) fun z hz => subset_closure ?_
    obtain ⟨k, hk', -⟩ := hwβ z hz
    rw [Subsingleton.elim k l] at hk'
    exact connectedComponentIn_eq hk' ▸ mem_connectedComponentIn hz
  have hcompl : (H₁ ∩ H₂) \ ⋃ i, range (ι ∘ f i) = ι '' c.betaUnionᶜ := by
    simp only [hfi]
    rw [← hr, ← image_iUnion, ← image_compl_eq_range_sdiff_image hι.injective]
    rfl
  refine ⟨hι, hr, a, fun i => ι ∘ f i,
    { hd with
      upper_isEmbedding := he
      upper_subset := hsub
      upper_disjoint := fun i i' hne => by
        show Disjoint (range (ι ∘ f i)) (range (ι ∘ f i'))
        rw [hfi, hfi]
        exact (disjoint_image_iff hι.injective).2 (hβd hne)
      upper_bounds := fun i => by
        obtain ⟨D, hD, hDH, hDe⟩ := hdisc j i (ι ∘ f i) (he i) (hfi i)
        exact Bridge.exists_attachingDisc hd.isHeegaardSplitting.symm (he i)
          (inter_comm H₁ H₂ ▸ hsub i) hD (range_subset_iff.2 hDH) hDe
      upper_connected := hcompl ▸ hconn.image _ hι.continuous.continuousOn }, hra, hfi⟩

end CutSquares

end FloerAnalysis.BDC

end
