/-
Pictures of all branches from joins at nodes and pictures of edges.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.BranchRecursion
import Canon.Bridge.Proofs.Clasper.RootedSlab.EdgePicture

/-!
# Pictures of branches exist

With the squeeze of a node, the pictures of edges and the join of two rooted pictures at a node
give pictures of the branches at all free places of trees of places.

## Main results

* `Clasper.TreeSurgery.PlaceSystem.hasBranchPicture_of_join`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Clasper.TreeSurgery.PlaceSystem

open RootedSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
  {ι : Type} {V : Type*} [Finite ι] {S : PlaceSystem o ι V} {L : Set M} {F : ι → Finset ℂ}

/-- **Pictures of branches exist**, given the join of two rooted pictures at a node by a positive
squeeze of its contents into the band. -/
theorem hasBranchPicture_of_join {k : ℕ} (hC : S.IsTreeSet univ k)
    (hF : ∀ x, ∀ ζ ∈ F x, ‖ζ‖ < 1 / 2) (hfree : ∀ x, S.IsFree univ x ∨ F x = ∅)
    (hL : ∀ x, ∀ q ∈ diskLeafDomain, S.chart x q ∈ L ↔ q.2 ∈ F x)
    (hjoin : ∀ {A B : Type} [Finite A] [Finite B] {a b : ℕ} {τA : A → ℝ × ℂ → ℝ × ℂ} {rA : A}
      {ZA : Set ℂ} {fA : ℝ × ℂ → ℝ × ℂ} {τB : B → ℝ × ℂ → ℝ × ℂ} {rB : B} {ZB : Set ℂ}
      {fB : ℝ × ℂ → ℝ × ℂ}, IsRootPicture a τA rA ZA fA → IsRootPicture b τB rB ZB fB →
      1 ≤ a → 1 ≤ b →
      ∀ (tw : Bool) (σ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ), (∀ z, 0 < (fderiv ℝ σ z).det) →
        (∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z) → MapsTo σ nodeContent band →
        ∃ f, IsRootPicture (a + b) (nodeTubes σ tw τA τB) none (nodeLines σ tw ZA ZB) f)
    {p : ι} (hp : S.IsFree univ p) : S.HasBranchPicture L F p k := by
  refine hasBranchPicture_of_isFree hC (fun x hx => hasBranchPicture_edge S hF hL hx)
    (fun x pl a b h h0 ha1 hb1 ha hb => ?_) hp
  obtain ⟨σ, hdet, hid, hband, hiso⟩ := exists_nodeSqueeze
  refine ha.node (hF x) hfree hL h h0 hb hband (fun C hC' hCN => ?_)
    fun τA rA ZA fA τB rB ZB fB hA hB => hjoin hA hB ha1 hb1 _ σ hdet hid hband
  obtain ⟨ψ, hs, hψ, he⟩ := hiso nodePlane isOpen_nodePlane
    (fun z hz a ha0 ha1 => add_smul_mem_nodePlane hz ha0 ha1)
    (fun z h1 h2 h3 =>
      mem_nodePlane_of_mem_diskLeafDomain (flip_mem_diskLeafDomain_of_bounds h1 h2 h3))
    C hC' fun z hz => ⟨hCN hz, nodeContent_subset_nodePlane (hCN hz)⟩
  exact ⟨ψ, hs.trans inter_subset_left, hψ, he⟩

end Clasper.TreeSurgery.PlaceSystem
