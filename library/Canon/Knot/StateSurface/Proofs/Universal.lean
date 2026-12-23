/-
All-A state surfaces of connected adequate diagrams are essential.
-/
import Canon.Bridge.Proofs.Diagram.ConnectedCode
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Knot.StateSurface.Proofs.CrossinglessDiagram
import Canon.Knot.StateSurface.Proofs.DehnLabels
import Canon.Knot.StateSurface.Proofs.Essential
import Canon.Knot.StateSurface.Proofs.Exterior
import Canon.Knot.StateSurface.Proofs.Injective.MeridianSpace
import Canon.Knot.StateSurface.Proofs.Injective.Pi1
import Canon.Knot.StateSurface.Proofs.SurfaceConnected
import Canon.Lemmas.SkeinStructure.StateSurface.BoundaryDiscs
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorManifold
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorTransfer
import Canon.Lemmas.SkeinStructure.StateSurface.SphereTransfer
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.FaceLabel

/-!
# Every all-`A` state surface of a connected adequate diagram is essential

Without crossings the surface less the link is an open disc. With crossings, Dehn labels of the
faces give values of paths in the link complement, which are faithful on the loops of the surface
and are no words of it on powers of meridians; so the surface in an adapted exterior is injective
on fundamental groups and boundary incompressible for paths, and hence essential by discs.

## Main results

* `SkeinStructure.StateSurface.isEssentialByDiscs_of_isAllAStateSurface`
* `SkeinStructure.StateSurface.isPi1Injective_and_meridian_of_isAllAStateSurface`
-/

noncomputable section

open scoped Manifold
open Set Metric

namespace SkeinStructure.StateSurface

/-- An all-`A` state surface of a connected adequate code is injective on fundamental groups in
an adapted exterior and, if the code has crossings, no loop of it is homotopic to a power of a
meridian of a boundary torus but the trivial one. -/
theorem isPi1Injective_and_meridian_of_isAllAStateSurface {n : ℕ} {P : Diagram.PD}
    {o : P.Orientation} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hc : P.IsConnected) (hA : P.IsAAdequate) (hD : P.Presents o D)
    (hF : D.IsAllAStateSurface L F) (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    {ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {u : Fin n → C(Circle, Circle)} {T : Fin n → C(Circle × Circle, E)}
    (hν : ∀ i, Topology.IsOpenEmbedding (ν i))
    (hcore : ∀ i, ν i '' {p | p.2 = 0} = range (L.toSphere i))
    (hdisj : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hray : ∀ i (z : Circle) (w : ℂ), ‖w‖ ≤ 1 →
      (ν i (z, w) ∈ Knot.stereoInv '' F ↔ w = (‖w‖ : ℂ) * (u i z : ℂ)))
    (hT : ∀ i p, (T i p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν i (p.1, (p.2 : ℂ)))
    (hgraph : ∀ i, T i ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)) = {p | p.2 = u i p.1}) :
    Manifold3.IsPi1Injective (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) ∧
      (P.numCrossings ≠ 0 → ∀ i (j : ℤ) (s : (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E))
        (γ : Path s s) (δ : Path (s : E) s) (p : Circle × Circle),
        (∀ t, δ t = T i (p.1, p.2 * Circle.exp (2 * Real.pi * j * t))) →
        (γ.map continuous_subtype_val).Homotopic δ → j = 0) := by
  by_cases hn : P.numCrossings = 0
  · have := simplyConnectedSpace_diff_of_crossingless hD hc hn hF
    have hsc : SimplyConnectedSpace (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) :=
      simplyConnectedSpace_exterior hE
    exact ⟨fun x a b _ => Subsingleton.elim a b, fun h => absurd hn h⟩
  · have hA' := (Diagram.PD.isAAdequate_toLinkDiagram_iff P o).2 hA
    obtain ⟨V, ⟨d⟩⟩ := nonempty_drawing hD hF
    have hfree : ∀ i, ∃ x, V.comp x = i := exists_comp_eq_of_isConnected hc hn V
    obtain ⟨G, hG, R, κ, ι, hι, hface, hdehn, hκ, hedge, hmer⟩ :=
      exists_dehnLabels (Diagram.PD.toLinkDiagram_isPlanar P o) hA'
    obtain ⟨φ, hφ⟩ := V.exists_isFaceLabel (hc.toLinkDiagram o) R hface
    obtain ⟨Φ, hΦ⟩ := d.exists_pathValue hφ hdehn
    have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_diff_carrier hD hc hF).1
    exact ⟨isPi1Injective_exterior hE
        (injective_map_toSphere L (hΦ.injective_map_compl hφ hdehn hκ hedge hι hA' hfree)),
      fun _ i j s γ δ p hδ h => eq_zero_of_homotopic_meridian hE (hT i) (hgraph i)
        (eq_zero_of_meridian_of_space L hν hcore hdisj i (hray i)
          (hΦ.exists_meridian_chart hφ hdehn hκ hedge hmer hA' hfree i)) j s γ δ p hδ h⟩

/-- **The universal clause of Ozawa's theorem.** For a connected adequate code, every all-`A` state
surface is essential in every exterior adapted to it. -/
theorem isEssentialByDiscs_of_isAllAStateSurface {n : ℕ} {P : Diagram.PD} {o : P.Orientation}
    {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hc : P.IsConnected) (hA : P.IsAAdequate) (hD : P.Presents o D)
    (hF : D.IsAllAStateSurface L F) (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) :
    Manifold3.IsEssentialByDiscs (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) := by
  obtain ⟨ν, u, T, hν, hcore, hdisj, hray, hEeq, hT, hTinj, hgraph⟩ := exists_boundaryTori hE
  set S : Set E := Subtype.val ⁻¹' (Knot.stereoInv '' F)
  have hM := isTopologicalManifold_exterior hE
  have hB : TopManifold.boundary 3 E = ⋃ i, range (T i) :=
    Tubes.boundary_eq_iUnion_range hν hdisj hEeq hT
  have := hM.t2Space
  have := compactSpace_exterior hE
  have key : Manifold3.IsPi1Injective S ∧
      Manifold3.IsBoundaryIncompressibleRel (TopManifold.boundary 3 E) S := by
    obtain ⟨hinj, hmer⟩ :=
      isPi1Injective_and_meridian_of_isAllAStateSurface hc hA hD hF hE hν hcore hdisj hray hT
        hgraph
    refine ⟨hinj, ?_⟩
    rw [hB]
    by_cases hn : P.numCrossings = 0
    · have := simplyConnectedSpace_diff_of_crossingless hD hc hn hF
      obtain ⟨rfl, -⟩ := eq_one_of_isConnected_of_numCrossings_eq_zero hD hc hn
      have hsc : SimplyConnectedSpace S := simplyConnectedSpace_exterior hE
      rw [show (⋃ i, range (T i)) = range (T 0) from
        (iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)]
      exact isBoundaryIncompressibleRel_of_simplyConnected (T 0) (u 0) (hgraph 0)
    · exact isBoundaryIncompressibleRel_of_isPi1Injective hinj T hTinj u hgraph (hmer hn)
  have hflat := exists_sideChart_allAStateSurface hF hE
  have hcl : IsClosed S := isClosed_exterior_allAStateSurface hF
  have hne : Nonempty (Fin n) := nonempty_fin_of_presents hD hc
  have hpc : PathConnectedSpace ↥(Knot.stereoInv '' F \ L.toSphere.carrier) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_diff_carrier hD hc hF).2
  have := pathConnectedSpace_exterior hE
  exact isEssentialByDiscs_of_graphs hM hcl hflat T hTinj hB u hgraph
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) key.1 key.2

end SkeinStructure.StateSurface

end
