/-
Recognising the balls of a cut of an irreducible manifold.
-/
import Canon.Bridge.Proofs.Export.Manifold.SmoothModelThree
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold.OrientationCover.SimplyConnected
import Canon.Manifold3.Fibration.Proofs.SideExclusions
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology

/-!
# Recognition of balls

A compact simply connected irreducible 3-manifold with boundary is a ball: it is orientable, and
since it has no first cohomology half lives, half dies puts a sphere into its boundary.

## Main results

* `SkeinStructure.Guts.nonempty_homeomorph_closedBall_of_simplyConnected`
-/

open Set Topology Metric Manifold3
open scoped Manifold ContDiff

namespace SkeinStructure.Guts

/-- A simply connected space has no first integral cohomology. -/
theorem subsingleton_firstCohomology_of_simplyConnected {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] : Subsingleton (Canon.FirstCohomology X) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have : Subsingleton (FundamentalGroup X x) :=
    ⟨fun a b => (inferInstance : Subsingleton (Path.Homotopic.Quotient x x)).elim a b⟩
  have : Subsingleton (Abelianization (FundamentalGroup X x)) :=
    Quot.mk_surjective.subsingleton
  have : Subsingleton (Canon.singularHomology 1 X) :=
    (Canon.Hurewicz.hurewiczIso x).symm.toLinearEquiv.injective.subsingleton
  exact ⟨fun u v => AddMonoidHom.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]⟩

/-- A compact simply connected irreducible 3-manifold with boundary is a ball. -/
theorem nonempty_homeomorph_closedBall_of_simplyConnected {B : Type} [TopologicalSpace B]
    [CompactSpace B] [SimplyConnectedSpace B] (hB : TopManifold.IsTopologicalManifold 3 B)
    (hirr : IsIrreducible B) (hb : (TopManifold.boundary 3 B).Nonempty) :
    Nonempty (B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := Export.exists_halfSpaceModel_of_isTopologicalManifold hB
  have hX : TopManifold.IsTopologicalManifold 3 X := hB.of_homeomorph e
  have := hX.t2Space
  have := hX.secondCountableTopology
  have := e.compactSpace
  have : SimplyConnectedSpace X := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace X := hX.toOther.locallyPathConnectedSpace
  have : ConnectedSpace X := inferInstance
  have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hor : Canon.IsOrientableManifold 3 X :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace
      Manifold.nonempty_orientation_of_simplyConnectedSpace
  have hirrX : IsIrreducible X := hirr.of_isOpenEmbedding_of_isClosed_range e.symm.isOpenEmbedding
    e.symm.isClosedEmbedding.isClosed_range
  have hbX : (TopManifold.boundary 3 X).Nonempty := by
    obtain ⟨b, hb⟩ := hb
    exact ⟨e b, by rwa [← Set.mem_preimage, TopManifold.preimage_boundary]⟩
  suffices Nonempty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) from
    this.map e.trans
  by_contra hball
  have hb' : (Canon.manifoldBoundary 3 X).Nonempty := by rwa [← hX.boundary_eq_other]
  have := subsingleton_firstCohomology_of_simplyConnected (X := X)
  obtain ⟨φ, ψ, hne⟩ := Canon.nontrivial_firstCohomology_of_boundary hor hb'
    ((hirrX.toOther hX).isEmpty_boundaryComponent_homeomorph_sphere ⟨fun f => hball ⟨f⟩⟩)
  exact hne (Subsingleton.elim φ ψ)

end SkeinStructure.Guts
