/-
The pieces over the body lie in lower polyhedra.
-/
import Canon.Knot.LowerPolyhedra
import Canon.Knot.StateSurfaceGuts.Proofs.Model.CutBalls
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LowerLoops
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.Double

/-!
# Lower pieces

The interior of a piece of the cut-open exterior is connected and dense in it. If the piece lies
over the body under a level of the white discs, its interior is over one region below the plane
off the surface.  If a point of the piece is joined in that region to an undercrossing, the piece
is in the lower polyhedron of the region.

## Main results

* `SkeinStructure.Guts.exists_connected_dense_piece`
* `SkeinStructure.StateSurface.BoxSystem.exists_lowerPolyhedra_piece`
-/

open Set Topology Metric Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.Guts

/-- A piece of a compact manifold cut along slabs has a connected dense part off the boundary. -/
theorem exists_connected_dense_piece {X : Type} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    {s : Fin m → closedBall (0 : ℂ) 1 × ℝ → X} (hX : TopManifold.IsTopologicalManifold 3 X)
    (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j))) {x : X}
    (hx : ∀ j, x ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}) :
    ∃ W ⊆ connectedComponentIn {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x,
      IsConnected W ∧ (∀ w ∈ W, w ∉ TopManifold.boundary 3 X) ∧
      connectedComponentIn {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x ⊆ closure W := by
  have := hX.t2Space
  set Y := {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} with hYdef
  have hY := isTopologicalManifold_compl_slabs hX hs hd
  have := hY.locallyPathConnectedSpace
  have hYc : IsClosed Y := by
    simp only [hYdef, ofPred_forall]
    exact isClosed_iInter fun i =>
      ((hs i).isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
  set C := connectedComponent (⟨x, hx⟩ : Y)
  have hCo : IsOpen C := isOpen_connectedComponent
  have : CompactSpace C := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hC : TopManifold.IsTopologicalManifold 3 C := hY.of_isOpen hCo
  have hdense := TopManifold.dense_compl_boundary_of_forall_exists_chart hC.exists_halfSpace_chart
  let e : C → X := fun c => ((c : Y) : X)
  have himg : connectedComponentIn Y x = range e := by
    rw [connectedComponentIn_eq_image (show x ∈ Y from hx),
      range_comp' Subtype.val Subtype.val, Subtype.range_coe]
  rw [himg]
  refine ⟨e '' (TopManifold.boundary 3 C)ᶜ, image_subset_range _ _,
    ⟨hdense.nonempty.image e, (TopManifold.isPreconnected_compl_boundary hC).image e
      (by fun_prop : Continuous e).continuousOn⟩, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ hb
    refine hc ?_
    rw [TopManifold.boundary_subtype_of_isOpen hCo]
    exact (mem_boundary_compl_slabs_iff hX hs hd _).2 (Or.inl hb)
  · rintro _ ⟨c, rfl⟩
    exact image_closure_subset_closure_image (by fun_prop : Continuous e) ⟨c, hdense c, rfl⟩

end SkeinStructure.Guts

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D) (S : X.StateDiscs)

/-- **A piece over the body lies in a lower polyhedron.** -/
theorem exists_lowerPolyhedra_piece
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    {Y : Type} [TopologicalSpace Y] {π : Y → E}
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    {m : ℕ} {s : Fin m → closedBall (0 : ℂ) 1 × ℝ → Y} (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j))) {x : Y}
    (hx : ∀ j, x ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}) {r R σ : ℝ} (hr : r ∈ Ioo 0 outer)
    (hσ : σ ∈ Icc (-1 : ℝ) 1)
    (hbody : ∀ v ∈ connectedComponentIn {v | ∀ j, v ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x,
      (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
          Knot.stereoInv '' S.canSurface (1 / 4) one_pos →
        (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Knot.stereoInv '' X.underBody r R σ)
    (hsee : ∃ v ∈ connectedComponentIn {v | ∀ j, v ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x, ∃ T,
      IsPreconnected T ∧ T ⊆ Knot.stereoInv '' {P | P 2 < 0} \
        Knot.stereoInv '' S.canSurface (1 / 4) one_pos ∧
      (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T ∧
      ∃ q ∈ L.carrier, q 2 < 0 ∧ Knot.stereoInv q ∈ closure T) :
    ∃ Lp ∈ Knot.lowerPolyhedra hF hE hπ,
      connectedComponentIn {v | ∀ j, v ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x ⊆ Lp := by
  set F := S.canSurface (1 / 4) one_pos
  obtain ⟨hcpt, hY, hc, -, -, hsub, -, -⟩ := id hπ
  obtain ⟨W, hWA, hW, hWb, hWd⟩ := Guts.exists_connected_dense_piece hY hs hd hx
  let f : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => π v
  have hfW : f '' W ⊆ Knot.stereoInv '' {P | P 2 < 0} \ Knot.stereoInv '' F := by
    rintro _ ⟨w, hw, rfl⟩
    have hwF : f w ∉ Knot.stereoInv '' F := fun h => hWb w hw (hsub h)
    obtain ⟨P, hP, hPw⟩ := hbody w (hWA hw) hwF
    have hPF : P ∉ F := fun h => hwF ⟨P, h, hPw⟩
    exact ⟨⟨P, X.underBody_neg S hr hσ hP hPF, hPw⟩, hwF⟩
  obtain ⟨w₀, hw₀⟩ := hW.nonempty
  have hfc : Continuous f := by fun_prop
  set C := connectedComponentIn
    (Knot.stereoInv '' {P | P 2 < 0} \ Knot.stereoInv '' F) (f w₀)
  have hWC : f '' W ⊆ C :=
    (hW.isPreconnected.image f hfc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f hw₀) hfW
  obtain ⟨v, hv, T, hT, hTbelow, hvT, q, hqL, hq, hqT⟩ := hsee
  -- the point seen from the piece is in its region, and with it the path to the undercrossing
  have hvC : f v ∈ C :=
    ((hW.isPreconnected.image f hfc.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset (image_closure_subset_closure_image hfc (mem_image_of_mem f (hWd hv)))
        subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_image_of_mem f hw₀)) (insert_subset (hTbelow hvT) hfW)
      (mem_insert _ _)
  have hTC : T ⊆ C := (hT.subset_connectedComponentIn hvT hTbelow).trans
    (connectedComponentIn_eq hvC).symm.subset
  exact ⟨_, ⟨_, ⟨f w₀, hfW (mem_image_of_mem f hw₀), ⟨q, hqL, hq, closure_mono hTC hqT⟩, rfl⟩,
      rfl⟩,
    hWd.trans (closure_mono fun w hw => hWC (mem_image_of_mem f hw))⟩

end SkeinStructure.StateSurface.BoxSystem

end
