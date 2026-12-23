import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.EssentialTorus
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus

/-!
# A manifold bounded by one torus, without essential tori, as a toral piece

The input of the torus theorem in the vocabulary of torus decompositions: a compact, connected,
orientable, irreducible 3-manifold bounded by one torus injective on fundamental groups is a toral
piece, and without essential tori it is geometrically atoroidal.

## Main results

* `NormalSurfaces.TorusUniqueness.isToralPiece_of_torus_boundary`
* `NormalSurfaces.TorusUniqueness.isGeomAtoroidal_of_no_essentialTorus`
-/

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

/-- A compact, connected, orientable, irreducible manifold bounded by one torus that is injective
on fundamental groups is a toral piece. -/
theorem isToralPiece_of_torus_boundary {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hbd : Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ Circle × Circle))
    (hinj : Manifold3.IsPi1Injective (TopManifold.boundary 3 M)) : IsToralPiece M := by
  obtain ⟨φ⟩ := hbd
  have ho := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor
  have hM := TopManifold.IsTopologicalManifold.ofOther ho.1
  have hbe := hM.boundary_eq_other
  rw [hbe] at hinj
  let ψ : ↥(Canon.manifoldBoundary 3 M) ≃ₜ Circle × Circle :=
    (Homeomorph.setCongr hbe).symm.trans φ
  have : PreconnectedSpace ↥(Canon.manifoldBoundary 3 M) := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have := ψ.symm.surjective.connectedSpace ψ.symm.continuous
    infer_instance
  refine ⟨inferInstance, inferInstance, ho, (Manifold3.isIrreducible_iff_other hM).1 hirr,
    ⟨_, (ψ.symm (1, 1)).2⟩, fun x hx => ?_, hinj⟩
  rw [(isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn hx]
  exact ⟨ψ⟩

/-- A compact manifold with one boundary torus in which no torus is essential is geometrically
atoroidal: every inner torus is parallel to the boundary torus. -/
theorem isGeomAtoroidal_of_no_essentialTorus {M : Type*} [TopologicalSpace M]
    (hX : IsToralPiece M) (hbd : Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ Circle × Circle))
    (hno : ∀ S : Set M, ¬ Manifold3.IsEssentialTorus S) : IsGeomAtoroidal M := by
  have := hX.compactSpace
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.ofOther hX.isIrreducible.1
  have := hM.2.1
  obtain ⟨φ⟩ := hbd
  let β : ↥(Canon.manifoldBoundary 3 M) ≃ₜ Circle × Circle :=
    (Homeomorph.setCongr hM.boundary_eq_other).symm.trans φ
  rintro F ⟨⟨c, hc, hcint, hcF⟩, hinj⟩
  obtain ⟨⟨ψ⟩, hts⟩ := Manifold3.exists_torusCollar_iff.1
    ⟨c, hc, (Manifold3.TorusSlice.image_level_zero c).trans hcF⟩
  have hint : F ⊆ Canon.manifoldInterior 3 M :=
    hcF ▸ range_subset_iff.2 fun p => hcint (mem_range_self _)
  have hne : ¬ Canon.IsEssentialTorus F := fun h =>
    hno F ((Manifold3.isEssentialTorus_iff_isEssentialTorus hM).2 h)
  obtain ⟨h, hh, h0, h1, -⟩ : Canon.IsBoundaryParallel F := by
    by_contra hp
    exact hne ⟨⟨⟨ψ⟩, hint, hts, hinj⟩, hp,
      Canon.not_isCuspParallel_of_compactSpace ⟨ψ.symm (1, 1), (ψ.symm (1, 1)).2⟩⟩
  have hsurj : Function.Surjective fun p => β ⟨h (ψ.symm p, 1), h1 _⟩ :=
    surjective_of_injective_torus
      (β.continuous.comp ((hh.continuous.comp
        (ψ.symm.continuous.prodMk continuous_const)).subtype_mk _))
      fun p q hpq => ψ.symm.injective (Prod.ext_iff.1
        (hh.injective (congrArg Subtype.val (β.injective hpq)))).1
  let a := β.symm (1, 1)
  have : PreconnectedSpace ↥(Canon.manifoldBoundary 3 M) := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have := β.symm.surjective.connectedSpace β.symm.continuous
    infer_instance
  refine ⟨a, a.2, _, fun z => h (ψ.symm z.1, z.2),
    hh.isEmbedding.comp (ψ.symm.isEmbedding.prodMap IsEmbedding.id), rfl, ?_, ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => by simp [h0]) fun y hy => ?_
    exact ⟨ψ ⟨y, hy⟩, by simp [h0]⟩
  · rw [(isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn a.2]
    refine Subset.antisymm (range_subset_iff.2 fun p => h1 _) fun y hy => ?_
    obtain ⟨p, hp⟩ := hsurj (β ⟨y, hy⟩)
    exact ⟨p, congrArg Subtype.val (β.injective hp)⟩

end NormalSurfaces.TorusUniqueness
