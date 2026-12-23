/-
Smooth Heegaard splittings as the sides of middle surfaces.
-/
import Canon.Bridge.Proofs.Heegaard.HandlebodyBicollar
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.LowSide
import Canon.Manifold3.HeegaardSplitting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Node
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar

/-!
# Smooth Heegaard splittings as sides of middle surfaces

A smooth handlebody has a smooth bicollar (`Bridge.exists_isSideBicollar_of_isSmoothHandlebody`).
A smooth Heegaard splitting is a topological one, so a homeomorphism carries the sides of
some node onto it; between sides with bicollars this is changed to a diffeomorphism, and the image
of the node has exactly the two given pieces as sides.

## Main results

* `Bridge.isHeegaardSplitting_of_smooth`: smooth splittings are topological ones.
* `Bridge.exists_node_of_isSmoothHeegaardSplitting`: smooth splittings are the sides of nodes.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Bridge

open Canon Manifold3 Surface.StandardModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ}
  {H H₁ H₂ : Set M}

/-- A smooth handlebody is a handlebody, boundary to boundary. -/
theorem exists_homeomorph_of_isSmoothHandlebody (h : IsSmoothHandlebody g H) :
    ∃ e : H ≃ₜ handlebody g,
      ∀ x : H, (x : M) ∈ frontier H ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  obtain ⟨e, he⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  have : CompactSpace (smoothHandlebody g) :=
    isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  have hc : Continuous fun q : smoothHandlebody g => f q :=
    hf.contMDiffOn.continuousOn.domRestrict
  let r : smoothHandlebody g ≃ₜ f '' smoothHandlebody g :=
    Continuous.homeoOfEquivCompactToT2
      (f := (BijOn.equiv f (hinj.bijOn_image))) (hc.subtype_mk _)
  have hcar : carrier g ⊆ smoothHandlebody g :=
    frontier_smoothHandlebody g ▸ (isClosed_smoothHandlebody g).frontier_subset
  refine ⟨r.symm.trans e, fun x => ?_⟩
  obtain ⟨q, rfl⟩ := r.surjective x
  rw [Homeomorph.trans_apply, r.symm_apply_apply, ← he, frontier_smoothHandlebody,
    IsSmoothHandlebody.frontier_eq hf hinj]
  exact hinj.mem_image_iff hcar q.2

/-- A smooth Heegaard splitting is a topological one. -/
theorem isHeegaardSplitting_of_smooth (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    Manifold3.IsHeegaardSplitting g H₁ H₂ := by
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_of_isSmoothHandlebody h.isSmoothHandlebody_fst
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_of_isSmoothHandlebody h.isSmoothHandlebody_snd
  refine ⟨h.union_eq_univ, ⟨e₁, fun x => ?_⟩, ⟨e₂, fun x => ?_⟩⟩
  · rw [← he₁, ← h.inter_eq_frontier_fst]
    exact (and_iff_right x.2).symm
  · rw [← he₂, ← h.inter_eq_frontier_snd]
    exact (and_iff_left x.2).symm

/-- The second piece of a smooth splitting is the closure of the complement of the first. -/
theorem snd_eq_closure_compl (h : IsSmoothHeegaardSplitting g H₁ H₂) : H₂ = closure H₁ᶜ := by
  have h2 : IsClosed H₂ := h.isSmoothHandlebody_snd.isCompact.isClosed
  have hsub : H₁ᶜ ⊆ H₂ := fun x hx => (h.union_eq_univ.ge (mem_univ x)).resolve_left hx
  refine subset_antisymm (fun x hx => ?_) (closure_minimal hsub h2)
  by_cases hx1 : x ∈ H₁
  · have : x ∈ frontier H₁ := h.inter_eq_frontier_fst ▸ ⟨hx1, hx⟩
    rw [← frontier_compl] at this
    exact frontier_subset_closure this
  · exact subset_closure hx1

/-- A diffeomorphism of connected oriented three-manifolds preserves or reverses orientation. -/
theorem isOrientationPreserving_or_neg {M M' : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] [ConnectedSpace M'.carrier]
    (D : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.carrier) :
    IsOrientationPreserving M.orientation M'.orientation D ∨
      IsOrientationPreserving M.orientation (-M'.orientation) D := by
  have hD : ∀ {o : ManifoldOrientation (𝓡 3) M'.carrier},
      IsTopologicallyOrientationPreserving M.orientation o D →
      IsOrientationPreserving M.orientation o D := fun h x =>
    h.preservesOrientation (D.mdifferentiable (by simp) x)
      (bijective_differential (D.isLocalDiffeomorph x) (by simp))
  exact (isTopologicallyOrientationPreserving_or_neg_of_homeomorph D.toHomeomorph).imp hD hD

/-- A smooth Heegaard splitting of genus `g` is the pair of closed sides of a node of genus
`g`. -/
theorem exists_node_of_isSmoothHeegaardSplitting {M : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {g : ℕ} {H₁ H₂ : Set M.carrier}
    (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ N : SplittingNode M, N.genus = g ∧ closure N.middle.lowSide = H₁ ∧
      N.middle.lowSideᶜ = H₂ := by
  obtain ⟨N, φ, -, hg, hU, -⟩ :=
    (isHeegaardSplitting_iff_other.1 (isHeegaardSplitting_of_smooth h)).exists_node
  obtain ⟨u, hu⟩ := exists_isSideBicollar_of_isSmoothHandlebody h.isSmoothHandlebody_fst
  obtain ⟨D, hD⟩ :=
    exists_diffeomorph_of_sides (isSideBicollar_closure_lowSide N.middle) hu φ hU
  obtain ⟨N', hg', hlow⟩ := N.exists_image D (isOrientationPreserving_or_neg D)
  have h1 : closure N'.middle.lowSide = H₁ := by
    rw [hlow, ← hD]
    exact (D.toHomeomorph.image_closure _).symm
  refine ⟨N', hg'.trans hg, h1, ?_⟩
  rw [snd_eq_closure_compl h, ← h1,
    FurtherProofs.SmallFacts.closure_compl_closure_lowSide N'.middle]

end Bridge

end
