/-
Every spine has a frame.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.CollapseCollar
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineFrame
import Canon.Lemmas.HandleCalculus.Collapse.Calculus

/-!
# The frame of a spine

A spine of a manifold lies in a frame that collapses onto it: the manifold itself, or the manifold
without an open ball.  As the frame collapses onto the spine, the complement is a collar.

## Main results

* `Canon.GluingSpines.isSpineRelBoundary_of_collapses`: the collar.
* `Canon.GluingSpines.exists_spineFrame`: the frame.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {M : SimplicialComplex ℝ E} {Q : Set E}

/-- What a three-manifold collapses onto in its interior has a collar as complement. -/
theorem isSpineRelBoundary_of_collapses {N : SimplicialComplex ℝ E}
    (hN : N.IsCombinatorialManifoldWithBoundary 3) (hQ : Q ⊆ N.space \ (N.boundary 3).space)
    (hcol : PolyhedronCollapses N.space Q) :
    IsSpineRelBoundary N.space (N.boundary 3).space Q :=
  ⟨HandleCalculus.exists_triangulation_of_polyhedronCollapses hcol, hQ,
    nonempty_collar_of_collapses hN hQ hcol⟩

/-- **The frame of a spine** is a manifold that collapses onto it, so that the spine is collared
there; what it collapses onto in its interior is a spine. -/
theorem exists_spineFrame (hQ : IsSpine M Q) :
    ∃ N : SimplicialComplex ℝ E, N.IsCombinatorialManifoldWithBoundary 3 ∧
      IsSpineFrame M N.space (N.boundary 3).space ∧ PolyhedronCollapses N.space Q ∧
      IsSpineRelBoundary N.space (N.boundary 3).space Q ∧
      (∀ R ⊆ N.space \ (N.boundary 3).space, PolyhedronCollapses N.space R → IsSpine M R) ∧
      ((N.space = M.space ∧ (N.boundary 3).space = (M.boundary 3).space) ∨
        ((M.boundary 3).space = ∅ ∧ ∃ B : SimplicialComplex ℝ E, B.IsCombinatorialBall 3 ∧
          B.space ⊆ M.space ∧ N.space = M.space \ (B.space \ (B.boundary 3).space) ∧
            (N.boundary 3).space = (B.boundary 3).space)) := by
  classical
  obtain ⟨hM, hc, h⟩ := hQ
  replace hM : M.IsCombinatorialManifoldWithBoundary 3 := by convert hM
  have hcpt : ∀ K : SimplicialComplex ℝ E, K.faces.Finite → IsCompact K.space := fun K hK =>
    hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hcb : ∀ K : SimplicialComplex ℝ E, K.faces.Finite → IsCompact (K.boundary 3).space :=
    fun K hK => hcpt _ (hK.subset fun _ hs => hs.1)
  have hT := isTopologicalManifoldWithBoundary_of_links hM
  have hS := mem_manifoldBoundary_iff_mem_space_boundary hM.1 hT
  rcases h with ⟨hne, hQM, hcol⟩ | ⟨he, N, B, hB, hBM, hN, hNM, hne, hQN, hcol⟩
  · refine ⟨M, hM, ⟨hcpt M hM.1, subset_rfl, ⟨hcb M hM.1, space_boundary_subset⟩, ?_,
      fun x hx => hx.2, hne, fun x => (hS x).symm, manifoldInterior_space_boundary hM.1 hT⟩, hcol,
      isSpineRelBoundary_of_collapses hM hQM hcol,
      fun R hR hRc => ⟨by convert hM, hc, .inl ⟨hne, hR, hRc⟩⟩, .inl ⟨rfl, rfl⟩⟩
    rw [preimage_sdiff, Subtype.coe_preimage_self, ← compl_eq_univ_sdiff]
    exact ((hcb M hM.1).isClosed.preimage continuous_subtype_val).isOpen_compl
  · replace hN : N.IsCombinatorialManifoldWithBoundary 3 := by convert hN
    have hF := isSpineFrame_ball hM he hB hBM
    rw [← hNM] at hF
    have hD : (N.boundary 3).space = (B.boundary 3).space := by
      have h := mem_manifoldBoundary_iff_mem_space_boundary hN.1
        (isTopologicalManifoldWithBoundary_of_links hN)
      ext x
      exact ⟨fun hx => (hF.mem_boundary_iff ⟨x, space_boundary_subset hx⟩).2 ((h _).2 hx),
        fun hx => (h ⟨x, hF.boundary_subset.2 hx⟩).1 ((hF.mem_boundary_iff _).1 hx)⟩
    exact ⟨N, hN, hD ▸ hF, hcol, isSpineRelBoundary_of_collapses hN hQN hcol,
      fun R hR hRc => ⟨by convert hM, hc,
        .inr ⟨he, N, B, hB, hBM, by convert hN, hNM, hne, hR, hRc⟩⟩, .inr ⟨he, B, hB, hBM, hNM, hD⟩⟩

end Canon.GluingSpines
