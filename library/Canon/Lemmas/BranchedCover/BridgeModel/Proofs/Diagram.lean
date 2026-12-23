/-
The Heegaard diagram of a double covering branched along bridge data.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Attaching
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Splitting
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# The Heegaard diagram of bridge data

The preimages of the hemispheres form the splitting.  On each side let some of the arcs other
than a root carry nested or disjoint discs; then the preimages of the other arcs and one lift of
the boundary of each disc are the circles of a Heegaard diagram of the cover.

## Main results

* `BranchedCover.BridgeModel.BridgeData.isHeegaardDiagram`.
-/

open Set Metric Manifold Manifold3 Topology

noncomputable section

namespace BranchedCover.BridgeModel

/-- The discs carried by the arcs in `J` are nested or disjoint, each holds its arc, every arc
lies inside or outside each of them, the root outside all, and the disc of an arc lies inside
every other disc which holds the arc. -/
structure IsLaminar {k : ℕ} (A : Fin k → Set ℂ) (r : Fin k) (J : Set (Fin k))
    (Δ : Fin k → closedBall (0 : ℂ) 1 → ℂ) : Prop where
  root_notMem : r ∉ J
  isEmbedding : ∀ j ∈ J, IsEmbedding (Δ j)
  subset_open : ∀ j ∈ J, A j ⊆ Δ j '' {z | ‖(z : ℂ)‖ < 1}
  side : ∀ j ∈ J, ∀ i, Disjoint (A i) (range (Δ j)) ∨ A i ⊆ Δ j '' {z | ‖(z : ℂ)‖ < 1}
  root_disjoint : ∀ j ∈ J, Disjoint (A r) (range (Δ j))
  nested : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (range (Δ j)) (range (Δ j')) ∨
    range (Δ j) ⊆ Δ j' '' {z | ‖(z : ℂ)‖ < 1} ∨ range (Δ j') ⊆ Δ j '' {z | ‖(z : ℂ)‖ < 1}
  own : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → A j ⊆ Δ j' '' {z | ‖(z : ℂ)‖ < 1} →
    range (Δ j) ⊆ Δ j' '' {z | ‖(z : ℂ)‖ < 1}

/-- The circles `γ` lie over the arcs other than `r` and over the boundaries of their discs. -/
structure AreOverArcs {g : ℕ} {Y : Type*} [TopologicalSpace Y]
    (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (A : Fin (g + 1) → Set ℂ)
    (r : Fin (g + 1)) (J : Set (Fin (g + 1))) (Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ)
    (s : Fin g ≃ {i : Fin (g + 1) // i ≠ r}) (γ : Fin g → Circle → Y) : Prop where
  isEmbedding : ∀ a, IsEmbedding (γ a)
  range_eq : ∀ a, (s a).1 ∉ J → range (γ a) = π ⁻¹' (equatorPoint '' A (s a).1)
  range_subset : ∀ a, (s a).1 ∈ J →
    range (γ a) ⊆ π ⁻¹' (equatorPoint '' (Δ (s a).1 '' {z | ‖(z : ℂ)‖ = 1}))

namespace BridgeData

/-- **The Heegaard diagram.**  The preimages of the hemispheres with circles over the lower and
the upper arcs are a Heegaard diagram of the covering space. -/
theorem isHeegaardDiagram {g : ℕ} (D : BridgeData (g + 1)) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : IsDoubleBranchedCover π D.carrier) {r r' : Fin (g + 1)} {J J' : Set (Fin (g + 1))}
    {Δ Δ' : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ}
    {s : Fin g ≃ {i : Fin (g + 1) // i ≠ r}} {s' : Fin g ≃ {i : Fin (g + 1) // i ≠ r'}}
    {α β : Fin g → Circle → Y}
    (hl : IsLaminar D.lower r J Δ) (hα : AreOverArcs π D.lower r J Δ s α)
    (hu : IsLaminar D.upper r' J' Δ') (hβ : AreOverArcs π D.upper r' J' Δ' s' β) :
    IsHeegaardDiagram g (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)))
      (π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) α β :=
  isHeegaardDiagram_iff.2 ⟨D.isHeegaardSplitting hπ,
    D.isAttachingCircles_of_laminar hπ (by decide) D.isArc_lower D.disjoint_lower
      D.points_eq_lower D.hemisphere_neg_one_mem_carrier_iff hl.root_notMem hl.isEmbedding
      hl.subset_open hl.side hl.root_disjoint hl.nested hl.own s hα.isEmbedding hα.range_eq
      hα.range_subset,
    D.isAttachingCircles_of_laminar hπ (by decide) D.isArc_upper D.disjoint_upper rfl
      D.hemisphere_one_mem_carrier_iff hu.root_notMem hu.isEmbedding hu.subset_open hu.side
      hu.root_disjoint hu.nested hu.own s' hβ.isEmbedding hβ.range_eq hβ.range_subset⟩

end BridgeData

end BranchedCover.BridgeModel
