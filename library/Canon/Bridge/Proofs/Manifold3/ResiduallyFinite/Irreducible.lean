/-
Residual finiteness of the groups of irreducible 3-manifolds with toral boundary.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.AtoroidalPiece
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.CutPieces
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts
import Canon.Lemmas.Riemannian.Geometrisation.HyperbolicQuotient
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Family
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.ToralPiece

/-!
# Residual finiteness for irreducible manifolds

An irreducible orientable manifold with toral boundary is cut by finitely many incompressible tori
into geometrically atoroidal pieces.  If there is a torus, its group is residually finite by gluing
the boundary quotients of the pieces.  If there is none, it is a solid torus, a piece itself, or a
closed manifold, where by geometrisation it is hyperbolic, with a linear group, or Seifert fibred.
So only closed Seifert fibred manifolds without incompressible tori are left.

## Main results

* `Manifold3.residuallyFinite_or_seifertFibration_of_isIrreducible`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal cutSet)

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- A closed geometrically atoroidal manifold has a residually finite group or is Seifert fibred
with infinite group, if closed manifolds with infinite group are geometric. -/
theorem residuallyFinite_or_seifertFibration_of_closed
    (hgeo : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N → IsIrreducible N →
      ∀ x : N, Infinite (FundamentalGroup N x) →
        (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun p : N => TangentSpace (𝓡 3) p),
          Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
        Nonempty (SeifertFibration N) ∨
        ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
          IsPi1Injective (range fun p => c (p, 0)))
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hb : (𝓡∂ 3).boundary M = ∅) (hg : IsGeomAtoroidal M) (x : M) :
    Group.ResiduallyFinite (FundamentalGroup M x) ∨
      Nonempty (SeifertFibration M) ∧ Infinite (FundamentalGroup M x) := by
  by_cases hinf : Infinite (FundamentalGroup M x)
  swap
  · have := not_infinite_iff_finite.1 hinf
    exact .inl inferInstance
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : BoundarylessManifold (𝓡∂ 3) M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
  have hb' : Canon.manifoldBoundary 3 M = ∅ := Canon.manifoldBoundary_eq_boundary.trans hb
  let D := Manifold.OverEuclidean.diffeomorph 3 M ∞
  let e : M ≃ₜ Manifold.OverEuclidean 3 M := D.toHomeomorph
  have : CompactSpace (Manifold.OverEuclidean 3 M) := e.compactSpace
  have : T2Space (Manifold.OverEuclidean 3 M) := e.t2Space
  have : SecondCountableTopology (Manifold.OverEuclidean 3 M) := e.symm.secondCountableTopology
  have : ConnectedSpace (Manifold.OverEuclidean 3 M) := e.surjective.connectedSpace e.continuous
  let η := MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)
  have : Infinite (FundamentalGroup (Manifold.OverEuclidean 3 M) (e x)) :=
    Infinite.of_injective η η.injective
  have hor : Manifold.IsOrientableB (𝓡 3) (Manifold.OverEuclidean 3 M) :=
    hM.map fun o => Manifold.OverEuclidean.orientation 3 o
  rcases hgeo hor (hirr.of_isOpenEmbedding_of_isClosed_range e.symm.isOpenEmbedding
      (by simp [e.symm.surjective.range_eq])) (e x) this with ⟨g, hgc, hgk⟩ | ⟨⟨S⟩⟩ | ⟨c, hc, hinj⟩
  · obtain ⟨S, -⟩ := Hyperbolic.CompleteStructure.exists_smooth_of_hasConstantCurvature g hgc hgk
    have := S.residuallyFinite_fundamentalGroup (e x)
    exact .inl (Group.residuallyFinite_of_mulEquiv η.symm)
  · exact .inr ⟨⟨S.map e.symm⟩, hinf⟩
  · obtain ⟨y, hy, -⟩ := hg (e.symm '' range fun p => c (p, 0))
      ⟨⟨e.symm ∘ c, e.symm.isOpenEmbedding.comp hc,
        fun y _ => not_not.1 fun h => (hb'.subset h : y ∈ (∅ : Set M)).elim,
        range_comp e.symm fun p => c (p, 0)⟩, hinj.image e.symm⟩
    exact (hb'.subset hy).elim

/-- **Irreducible manifolds with toral boundary.**  Given hyperbolisation with torus boundary and
geometrisation of closed manifolds, the group is residually finite or
the manifold is closed, geometrically atoroidal and Seifert fibred with infinite group. -/
theorem residuallyFinite_or_seifertFibration_of_isIrreducible
    (hhyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 M) → ∀ y : M,
      (∀ H : Subgroup (FundamentalGroup M y), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M y, ∃ L ∈ C, H ≤ L) →
      Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    (hgeo : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N → IsIrreducible N →
      ∀ x : N, Infinite (FundamentalGroup N x) →
        (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun p : N => TangentSpace (𝓡 3) p),
          Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
        Nonempty (SeifertFibration N) ∨
        ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
          IsPi1Injective (range fun p => c (p, 0)))
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    (x₀ : M) :
    Group.ResiduallyFinite (FundamentalGroup M x₀) ∨
      (𝓡∂ 3).boundary M = ∅ ∧ IsGeomAtoroidal M ∧ Nonempty (SeifertFibration M) ∧
        Infinite (FundamentalGroup M x₀) := by
  have hsplit := NormalSurfaces.TorusUniqueness.seifertFibration_or_isAtoroidal_of_isToralPiece
  obtain ⟨𝒯, c, hfin, hd, hinc, hc, h0, hint, hgeoat⟩ :=
    NormalSurfaces.TorusUniqueness.exists_family_isGeomAtoroidal hM hirr hbd
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  swap
  · have hS : IsCompact (⋃₀ 𝒯) :=
      hfin.isCompact_sUnion fun T hT => NormalSurfaces.TorusFamily.isCompact (hinc T hT)
    have hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :=
      NormalSurfaces.TorusUniqueness.isClosed_band hS hc
    have hdec : IsTorusDecomposition (𝓡∂ 3) 𝒯 :=
      ⟨hfin, hd, hinc, cutSet c, NormalSurfaces.isCutAlong_of_collar hc h0 hcl,
        fun x hx => hsplit _ (NormalSurfaces.TorusUniqueness.isToralPiece_piece hfin hd hinc hc h0
          hint hM hirr hbd hne hx) (hgeoat x hx)⟩
    exact .inl (residuallyFinite_of_isTorusDecomposition hM hirr hbd hdec hne
      (fun X _ _ _ hX hk =>
        exists_hasBoundaryQuotients_of_seifert_or_isAtoroidal hhyp hX hk) x₀)
  -- no torus
  have hu : cutSet c = univ := eq_univ_of_forall fun y => by
    rintro ⟨⟨⟨z, hz⟩, t⟩, -, -⟩
    simp at hz
  have hcomp : connectedComponentIn (cutSet c) x₀ = univ := by
    rw [hu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have hg : IsGeomAtoroidal M := (hgeoat x₀ (hu ▸ mem_univ _)).of_homeomorph
    ((Homeomorph.setCongr hcomp).trans (Homeomorph.Set.univ M))
  rcases ((𝓡∂ 3).boundary M).eq_empty_or_nonempty with hb | hb
  · exact (residuallyFinite_or_seifertFibration_of_closed hgeo hM hirr hb hg x₀).imp id
      fun h => ⟨hb, hg, h⟩
  left
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  have hirr' : Canon.IsIrreducible M := hirr.toOther (.ofOther hor.1)
  rw [← Canon.manifoldBoundary_eq_boundary] at hbd hb
  rcases NormalSurfaces.TorusUniqueness.isPi1Injective_manifoldBoundary_or_solidTorus hirr' hbd
    with hinj | ⟨⟨e⟩⟩
  · have hX : IsToralPiece M := ⟨inferInstance, inferInstance, hor, hirr', hb, hbd, hinj⟩
    obtain ⟨x, hx⟩ := exists_hasBoundaryQuotients_of_seifert_or_isAtoroidal hhyp hX
      (hsplit M hX hg)
    have := hx.residuallyFinite
    have : PathConnectedSpace M :=
      (TopManifold.IsTopologicalManifold.ofOther hor.1).pathConnectedSpace
    exact Group.residuallyFinite_of_mulEquiv
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀))
  · exact residuallyFinite_of_homeomorph_solidTorus e x₀

end Manifold3

end
