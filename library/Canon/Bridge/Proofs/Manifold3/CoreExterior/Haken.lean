/-
The exterior of an essential knot of an irreducible manifold is Haken.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.CoreExterior.SolidTorus
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.NormalSurfaces.TorusFamily.OrientableInterior
import Canon.Manifold3.Haken
import Canon.Manifold3.SufficientlyLarge.Proofs.Witnesses
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Distinct
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# The exterior of an essential core is Haken

In a closed orientable irreducible 3-manifold whose group is not cyclic, the exterior of a tube
with essential core is a compact, connected, orientable, irreducible manifold bounded by one torus
that is injective on fundamental groups.  Smoothed, it is a Haken manifold, to which the
hyperbolisation theorem applies.

## Main results

* `Manifold3.CoreExterior.isToralPiece_knotExterior`
* `Manifold3.CoreExterior.exists_haken_model`
-/

noncomputable section

open Set Function Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Manifold3.CoreExterior

open Canon (SolidTorus IsTube tubeCore knotExterior)

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {τ : SolidTorus → X}

/-- The exterior of a tube in an orientable manifold is orientable. -/
theorem isOrientableManifold_knotExterior (hor : Canon.IsOrientableManifold 3 X)
    (hτ : IsTube τ) : Canon.IsOrientableManifold 3 (knotExterior τ) := by
  have hint : Canon.manifoldInterior 3 X = univ := Canon.manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨φ⟩ := hτ.nonempty_homeomorph_manifoldInterior hint
  have hM := hτ.isTopologicalManifoldWithBoundary_knotExterior hint
  have hop : IsOpen (tubeCore τ)ᶜ :=
    (range_coreLoop hτ ▸ (isCompact_range (coreLoop hτ).continuous).isClosed).isOpen_compl
  rcases isEmpty_or_nonempty (Canon.manifoldInterior 3 (knotExterior τ)) with h | h
  · exact ⟨hM, ∅, fun x hx => (h.false ⟨x, hx⟩).elim, fun _ he => absurd he (notMem_empty _)⟩
  have : Nonempty ↥(tubeCore τ)ᶜ := h.map φ.symm
  exact Canon.isOrientableManifold_of_partialHomeomorph hM
    (hor.of_isOpenEmbedding hop.isOpenEmbedding_subtypeVal)
    (((Canon.isOpen_manifoldInterior).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
      φ.symm.toOpenPartialHomeomorph)
    fun x hx => ⟨⟨⟨x, hx⟩, mem_univ _, rfl⟩, mem_univ _⟩

omit [SecondCountableTopology X] in
/-- The boundary of the exterior of a tube is a torus. -/
theorem nonempty_boundary_homeomorph_torus (hτ : IsTube τ) :
    Nonempty (Canon.manifoldBoundary 3 (knotExterior τ) ≃ₜ Circle × Circle) := by
  have hb : IsEmbedding hτ.exteriorTorusMap :=
    (hτ.exteriorTorusMap.continuous.isClosedEmbedding hτ.injective_exteriorTorusMap).isEmbedding
  exact ⟨(Homeomorph.setCongr (hτ.manifoldBoundary_knotExterior
    Canon.manifoldInterior_eq_univ_of_chartedSpace)).trans hb.toHomeomorph.symm⟩

variable [CompactSpace X] [ConnectedSpace X]

/-- The exterior of an essential core in a closed orientable irreducible manifold whose group is
not cyclic is a toral piece with one boundary torus. -/
theorem isToralPiece_knotExterior (hor : Canon.IsOrientableManifold 3 X) (hirr : IsIrreducible X)
    (hτ : IsTube τ) (hess : ¬ (coreLoop hτ).Nullhomotopic) (x : X)
    (hcyc : ¬ IsCyclic (FundamentalGroup X x)) :
    NormalSurfaces.TorusUniqueness.IsToralPiece (knotExterior τ) := by
  have hint : Canon.manifoldInterior 3 X = univ := Canon.manifoldInterior_eq_univ_of_chartedSpace
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcyc' : ∀ y : X, ¬ IsCyclic (FundamentalGroup X y) := fun y hy =>
    hcyc (isCyclic_of_surjective
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x)).toMonoidHom
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath y x)).surjective)
  have hM := hτ.isTopologicalManifoldWithBoundary_knotExterior hint
  have := hτ.pathConnectedSpace_knotExterior
  obtain ⟨ψ⟩ := nonempty_boundary_homeomorph_torus hτ
  have : PreconnectedSpace ↥(Canon.manifoldBoundary 3 (knotExterior τ)) := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have := ψ.symm.surjective.connectedSpace ψ.symm.continuous
    infer_instance
  refine ⟨hτ.compactSpace_knotExterior, inferInstance, isOrientableManifold_knotExterior hor hτ,
    (isIrreducible_iff_other (TopManifold.IsTopologicalManifold.ofOther hM)).1
      (isIrreducible_knotExterior hirr hτ hess), ⟨_, (ψ.symm (1, 1)).2⟩, fun y hy => ?_,
    isPi1Injective_boundary hirr hτ hess hcyc'⟩
  rw [(isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn hy]
  exact ⟨ψ⟩

/-- **The exterior of an essential core is Haken.** In a closed orientable irreducible manifold
whose group is not cyclic, the exterior of a tube with essential core is homeomorphic to a smooth
Haken manifold bounded by one torus that is injective on fundamental groups. -/
theorem exists_haken_model (hor : Canon.IsOrientableManifold 3 X) (hirr : IsIrreducible X)
    (hτ : IsTube τ) (hess : ¬ (coreLoop hτ).Nullhomotopic) (x : X)
    (hcyc : ¬ IsCyclic (FundamentalGroup X x)) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : IsManifold (𝓡∂ 3) ∞ N),
      Manifold.IsOrientableB (𝓡∂ 3) N ∧ IsHaken N ∧
        Nonempty (↥(TopManifold.boundary 3 N) ≃ₜ Circle × Circle) ∧
        IsPi1Injective (TopManifold.boundary 3 N) ∧ Nonempty (knotExterior τ ≃ₜ N) := by
  have hP := isToralPiece_knotExterior hor hirr hτ hess x hcyc
  have := hP.compactSpace
  have := hP.connectedSpace
  have hMt := TopManifold.IsTopologicalManifold.ofOther hP.isIrreducible.1
  obtain ⟨cs, hsm⟩ := exists_smoothStructure_halfSpace hMt
  let := cs
  have : IsManifold (𝓡∂ 3) 1 (knotExterior τ) := IsManifold.of_le (n := ∞) (by simp)
  have horB := Bridge.isOrientableB_halfSpace_of_isOrientableManifold hP.isOrientableManifold
  obtain ⟨ψ⟩ := nonempty_boundary_homeomorph_torus hτ
  have hsphere : ∀ y ∈ Canon.manifoldBoundary 3 (knotExterior τ),
      IsEmpty (connectedComponentIn (Canon.manifoldBoundary 3 (knotExterior τ)) y ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun y hy => ⟨fun e => by
    obtain ⟨φ⟩ := hP.nonempty_torus y hy
    exact Canon.isEmpty_sphere_homeomorph_torus.false (φ.symm.trans e)⟩
  refine ⟨knotExterior τ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, cs, hsm, horB,
    ⟨inferInstance, horB, hP.isIrreducible.toManifold3,
      exists_isWitness_of_pi1Injective_boundary hP.isOrientableManifold hP.boundary_nonempty
        hsphere hP.isPi1Injective⟩, ?_, ?_, ⟨Homeomorph.refl _⟩⟩
  · exact ⟨(Homeomorph.setCongr hMt.boundary_eq_other).trans ψ⟩
  · rw [hMt.boundary_eq_other]
    exact hP.isPi1Injective

end Manifold3.CoreExterior

end
