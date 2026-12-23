/-
3-manifolds with incompressible boundary are determined by their fundamental group and its
peripheral structure: proof.
-/
import Canon.Bridge.Proofs.Manifold.Peripheral
import Canon.Bridge.Proofs.Manifold3.SufficientlyLarge
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Manifold3.SufficientlyLarge.Proofs.Witnesses
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable
import Canon.Manifold3.Waldhausen.Proofs.Existence
import Canon.FurtherTheorems.Waldhausen.Statements

/-!
# The peripheral structure determines the manifold: proof

## Main results

* `FurtherTheorems.Waldhausen.isHaken_of_isPi1Injective_boundary`: an irreducible manifold with
  incompressible boundary is Haken.
* `FurtherTheorems.nonempty_homeomorph_of_respectsPeripheralStructure_proved`
-/

open Set Metric TopManifold

namespace FurtherTheorems

open Manifold3

namespace Waldhausen

/-- A homeomorphism carries an atlas of the interior whose changes of charts have local degree one
to such an atlas. -/
theorem isOrientableManifold_of_homeomorph {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (h : Canon.IsOrientableManifold 3 X) (e : X ≃ₜ M) (hM : IsTopologicalManifold 3 M) :
    Canon.IsOrientableManifold 3 M := by
  obtain ⟨-, A, hA, hA'⟩ := h
  refine ⟨hM.toOther, (e.symm.toOpenPartialHomeomorph.trans ·) '' A, fun x ⟨f, hf⟩ => ?_, ?_⟩
  · obtain ⟨g, hg, hxg⟩ := hA (e.symm x) ⟨e.toOpenPartialHomeomorph.trans f, by simpa using hf⟩
    exact ⟨_, mem_image_of_mem _ hg, by simpa using hxg⟩
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ x ⟨hx, hx'⟩
    simpa [Function.comp_def] using hA' f hf g hg (e.symm x)
      ⟨by simpa using hx, by simpa using hx'⟩

variable {M : Type*} [TopologicalSpace M]

/-- A compact, connected, orientable, irreducible 3-manifold with non-empty incompressible boundary
is Haken: a parallel copy of a boundary component is an incompressible surface in it. -/
theorem isHaken_of_isPi1Injective_boundary [CompactSpace M] [ConnectedSpace M]
    (hM : IsTopologicalManifold 3 M) (ho : Nonempty (TopManifold.Orientation 3 M))
    (hi : IsIrreducible M) (hb : (boundary 3 M).Nonempty) (hπ : IsPi1Injective (boundary 3 M))
    (hs : ∀ b : boundary 3 M,
      IsEmpty (connectedComponent b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Canon.IsHaken M := by
  obtain ⟨o⟩ := ho
  have := hM.t2Space
  have := hM.secondCountableTopology
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M
  let e : M ≃ₜ range f := hf.toHomeomorph
  have hX : IsTopologicalManifold 3 (range f) := hM.of_homeomorph e
  have := e.compactSpace
  have hint : ∀ x, x ∈ manifoldInterior 3 M ↔ e x ∈ manifoldInterior 3 (range f) := fun x =>
    have h := mem_boundary_iff_of_isOpenEmbedding (n := 3) e.isOpenEmbedding x
    ⟨fun hx {_} hy => hx (h.1 hy), fun hx {_} hy => hx (h.2 hy)⟩
  have μ : ROrientation ℤ 3 (manifoldInterior 3 M) := by
    refine ⟨o.toFun, fun x => ?_⟩
    obtain ⟨V, hV, hxV, z, hz⟩ := KneserMilnor.isLocallyConsistent_orientation o x
    exact ⟨V, hV, hxV, z, fun y hy => by rw [hz y hy]; exact (o.toFun y).span_eq_top, hz⟩
  obtain ⟨ν⟩ := ROrientation.nonempty_of_homeomorph (e.subtype hint) μ
  obtain ⟨o'⟩ := BorderedFloer.SolidTorus.nonempty_orientation_of_rOrientation
    hX.exists_chart_manifoldInterior ν
  have hor := NormalSurfaces.Haken.isOrientableManifold_of_orientation hX o'
  obtain ⟨_, _⟩ := exists_smoothStructure_halfSpace hX
  have hbd : e '' boundary 3 M = Canon.manifoldBoundary 3 (range f) := by
    rw [image_boundary, hX.boundary_eq_other]
  obtain ⟨S, hS⟩ : ∃ S : Set (range f), IsSufficientlyLarge.IsWitness S := by
    refine exists_isWitness_of_pi1Injective_boundary hor (hbd ▸ hb.image e) ?_ (hbd ▸ hπ.image e)
    rw [← hbd, forall_mem_image]
    refine fun x hx => ⟨fun f => (hs ⟨x, hx⟩).false ?_⟩
    exact (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm).trans
        ((e.image _).trans ((Homeomorph.setCongr (e.image_connectedComponentIn hx)).trans f)))
  exact ⟨inferInstance, inferInstance, isOrientableManifold_of_homeomorph hor e.symm hM,
    hi.toOther hM, IsSufficientlyLarge.toOther ⟨_, hS.image_of_isOpenEmbedding
      e.symm.isOpenEmbedding (by simp) hM⟩⟩

end Waldhausen

/-- **The fundamental group with its peripheral structure determines the manifold.**

Route: Waldhausen's Corollary 7.5. Both manifolds are Haken by
`FurtherTheorems.Waldhausen.isHaken_of_isPi1Injective_boundary`, and his theorem that an isomorphism
respecting the peripheral structure is induced by a homeomorphism is
`Canon.exists_homeomorph_inducing_of_isHaken_all`, which covers `I`-bundles. Departure: Moise's
theorem gives smooth models of the topological manifolds. -/
theorem nonempty_homeomorph_of_respectsPeripheralStructure_proved
    {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
    [CompactSpace N] [ConnectedSpace N] [CompactSpace N'] [ConnectedSpace N']
    (hN : TopManifold.IsTopologicalManifold 3 N) (hN' : TopManifold.IsTopologicalManifold 3 N')
    (ho : Nonempty (TopManifold.Orientation 3 N)) (ho' : Nonempty (TopManifold.Orientation 3 N'))
    (hi : IsIrreducible N) (hi' : IsIrreducible N')
    (hb : (TopManifold.boundary 3 N).Nonempty) (hb' : (TopManifold.boundary 3 N').Nonempty)
    (hπ : IsPi1Injective (TopManifold.boundary 3 N))
    (hπ' : IsPi1Injective (TopManifold.boundary 3 N'))
    (hs : ∀ b : TopManifold.boundary 3 N,
      IsEmpty (connectedComponent b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs' : ∀ b : TopManifold.boundary 3 N',
      IsEmpty (connectedComponent b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {x : N} {x' : N'} (φ : FundamentalGroup N x ≃* FundamentalGroup N' x')
    (hφ : φ.RespectsPeripheralStructure) :
    Nonempty (N ≃ₜ N') := by
  obtain ⟨h, -⟩ := Canon.exists_homeomorph_inducing_of_isHaken_all
    (Waldhausen.isHaken_of_isPi1Injective_boundary hN' ho' hi' hb' hπ' hs')
    (Waldhausen.isHaken_of_isPi1Injective_boundary hN ho hi hb hπ hs)
    (hN'.boundary_eq_other ▸ hπ') (hN.boundary_eq_other ▸ hπ) φ
    ((Canon.preservesPeripheralStructure_iff hN' hN φ).2 hφ.image_eq)
  exact ⟨h⟩

end FurtherTheorems
