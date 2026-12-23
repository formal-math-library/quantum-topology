/-
Pieces pulled from a target bounded by spheres are balls.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Level
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronComponents
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryCriterion
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapChain
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# The bottom of the levels

A manifold in space is orientable, so a compact irreducible one with a sphere among the components
of its frontier is a ball.  Hence a piece pulled from a target whose boundary consists of spheres
consists of balls, each bounded by one sphere.

## Main results

* `LowDimensionalTopology.Tower.isOrientableManifold_of_space`: a manifold in space is orientable.
* `LowDimensionalTopology.Tower.nonempty_frontier_homeomorph_sphere`: one sphere in the frontier is all of
  it.
* `LowDimensionalTopology.Tower.IsPulledPiece.balls_of_spheres`: the bottom.
-/

open Set Function Topology Metric NormalSurfaces Manifold3 Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A three-manifold in space is orientable. -/
theorem isOrientableManifold_of_space {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : TopManifold.IsTopologicalManifold 3 C) (hne : (interior C).Nonempty) :
    Canon.IsOrientableManifold 3 C := by
  let U : Set C := Subtype.val ⁻¹' interior C
  have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  obtain ⟨v, hv⟩ := hne
  have : Nonempty U := ⟨⟨⟨v, interior_subset hv⟩, hv⟩⟩
  have hf : IsOpenEmbedding fun u : U => (u.1.1 : EuclideanSpace ℝ (Fin 3)) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert isOpen_interior (s := C) using 1
    ext y
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hy => ⟨⟨⟨y, interior_subset hy⟩, hy⟩, rfl⟩⟩
  refine Canon.isOrientableManifold_of_partialHomeomorph hC.toOther
    Canon.isOrientableManifold_euclideanSpace
    ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
      hf.toOpenPartialHomeomorph) fun z hz => ?_
  rw [← hC.compl_boundary_eq_other, boundary_eq_preimage_frontier hC] at hz
  have hzint : (z : EuclideanSpace ℝ (Fin 3)) ∈ interior C :=
    self_sdiff_frontier C ▸ ⟨z.2, hz⟩
  exact ⟨⟨⟨z, hzint⟩, mem_univ _, rfl⟩, mem_univ _⟩

/-- **One sphere in the frontier is all of it.**  A compact connected irreducible three-manifold
in space with a sphere as a component of its frontier is a ball, so its frontier is that
sphere. -/
theorem nonempty_frontier_homeomorph_sphere {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : TopManifold.IsTopologicalManifold 3 C) (hcomp : IsCompact C) (hconn : IsConnected C)
    (hirr : Manifold3.IsIrreducible C) (hne : (interior C).Nonempty)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier C)
    (φ : connectedComponentIn (frontier C) x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (frontier C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := isCompact_iff_compactSpace.1 hcomp
  have := isConnected_iff_connectedSpace.1 hconn
  have hb := boundary_eq_preimage_frontier hC
  have hfr : frontier C ⊆ C := hcomp.isClosed.frontier_subset
  let i : Subtype.val ⁻¹' frontier C ≃ₜ frontier C :=
    { toFun := fun u => ⟨u.1.1, u.2⟩
      invFun := fun u => ⟨⟨u.1, hfr u.2⟩, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let j : TopManifold.boundary 3 C ≃ₜ frontier C := (Homeomorph.setCongr hb).trans i
  have hx' : (⟨x, hfr hx⟩ : C) ∈ TopManifold.boundary 3 C := hb ▸ hx
  obtain ⟨ψ⟩ := Canon.Chartwise.nonempty_homeomorph_connectedComponentIn
    (S := TopManifold.boundary 3 C) (T := frontier C) (ρ := Subtype.val)
    (hb ▸ (isClosed_frontier.preimage continuous_subtype_val).isCompact)
    continuous_subtype_val.continuousOn
    ⟨fun u hu => hb.subset hu, Subtype.val_injective.injOn,
      fun v hv => ⟨⟨v, hfr hv⟩, hb.superset hv, rfl⟩⟩ hx'
  let k := ψ.trans φ
  obtain ⟨e⟩ := Haken.nonempty_homeomorph_closedBall_of_boundary_sphere hC
    (isOrientableManifold_of_space hC hne) hirr hx' k
  have hball : TopManifold.boundary 3 C = e ⁻¹' {y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    rw [← TopManifold.boundary_closedBall, TopManifold.preimage_boundary]
  let g : {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1}
      ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun y => ⟨y.1.1, mem_sphere_zero_iff_norm.2 y.2⟩
      invFun := fun y => ⟨⟨y.1, sphere_subset_closedBall y.2⟩, mem_sphere_zero_iff_norm.1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨j.symm.trans (((Homeomorph.setCongr hball).trans (e.subtype fun _ => Iff.rfl)).trans g)⟩

/-- **The bottom.**  If every component of the boundary of the target is a sphere, every component
of a pulled piece has interior and one sphere as frontier. -/
theorem IsPulledPiece.balls_of_spheres {s : ℕ} {dY : ℕ × List (List ℕ)} {X g d P f π}
    (h : IsPulledPiece s dY X g d P f π)
    (hsph : ∀ y ∈ edgeSet (tetrahedraSpace dY),
      Nonempty (connectedComponentIn (edgeSet (tetrahedraSpace dY)) y ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∀ x ∈ X, (interior (connectedComponentIn X x)).Nonempty ∧
      Nonempty (frontier (connectedComponentIn X x) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro x hx
  set C := connectedComponentIn X x with hCdef
  have hX := h.isPolyhedronWith
  have hsub : C ⊆ X := connectedComponentIn_subset _ _
  have hopen : IsOpen (X \ C)ᶜ := (hX.isClosed_diff_connectedComponentIn x).isOpen_compl
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hne : (interior C).Nonempty := by
    obtain ⟨z, hz, hzi⟩ := mem_closure_iff.1 (h.subset_closure_interior hx) _ hopen
      fun hc => hc.2 hxC
    refine ⟨z, mem_interior.2 ⟨(X \ C)ᶜ ∩ interior X, fun w hw => ?_,
      hopen.inter isOpen_interior, hz, hzi⟩⟩
    exact by_contra fun hwC => hw.1 ⟨interior_subset hw.2, hwC⟩
  refine ⟨hne, ?_⟩
  -- a clopen piece of an irreducible manifold
  have hclosed : IsClosed C := (hX.connectedComponentIn hx).isClosed
  have hrange : range (inclusion hsub) = Subtype.val ⁻¹' C := range_inclusion hsub
  have hemb : IsOpenEmbedding (inclusion hsub) := by
    refine ⟨IsEmbedding.inclusion hsub, ?_⟩
    rw [hrange]
    convert hopen.preimage (continuous_subtype_val (p := (· ∈ X))) using 1
    ext z
    exact ⟨fun hz hc => hc.2 hz, fun hz => by_contra fun hc => hz ⟨z.2, hc⟩⟩
  have hC : TopManifold.IsTopologicalManifold 3 C := h.isManifold.of_isOpenEmbedding hemb
  have hirr : Manifold3.IsIrreducible C := h.isIrreducible.of_isOpenEmbedding_of_isClosed_range
    hemb (hrange ▸ hclosed.preimage continuous_subtype_val)
  have hcomp : IsCompact C := (hX.connectedComponentIn hx).isCompact
  -- a sphere in its frontier
  obtain ⟨z, hz⟩ : (frontier C).Nonempty := nonempty_frontier_iff.2
    ⟨⟨x, hxC⟩, fun hu => noncompact_univ (EuclideanSpace ℝ (Fin 3)) (hu ▸ hcomp)⟩
  have hF : IsCompact (frontier X) :=
    hX.isCompact.of_isClosed_subset isClosed_frontier hX.isClosed.frontier_subset
  have hfr : frontier C = frontier X ∩ C := hX.frontier_connectedComponentIn hx
  have hzX : z ∈ frontier X := (hfr ▸ hz).1
  have hDC : connectedComponentIn (frontier C) z = connectedComponentIn (frontier X) z := by
    refine (connectedComponentIn_mono z (hfr ▸ inter_subset_left)).antisymm ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hzX) fun w hw => hfr ▸ ⟨connectedComponentIn_subset _ _ hw, ?_⟩
    have hw' : w ∈ connectedComponentIn X z :=
      connectedComponentIn_mono z hX.isClosed.frontier_subset hw
    rwa [hCdef, connectedComponentIn_eq (hfr ▸ hz).2]
  obtain ⟨ψ⟩ := Canon.Chartwise.nonempty_homeomorph_connectedComponentIn hF h.continuousOn
    h.bijOn hzX
  obtain ⟨φ⟩ := hsph (g z) (h.bijOn.mapsTo hzX)
  have φ' := (Homeomorph.setCongr hDC).trans (ψ.trans φ)
  exact nonempty_frontier_homeomorph_sphere hC hcomp (isConnected_connectedComponentIn_iff.2 hx)
    hirr hne hz φ'

end LowDimensionalTopology.Tower
