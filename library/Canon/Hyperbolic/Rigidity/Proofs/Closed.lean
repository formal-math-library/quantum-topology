/-
Mostow rigidity: the proof for closed manifolds.
-/
import Canon.Hyperbolic.Rigidity.Statements
import Canon.Lemmas.Hyperbolic.Rigidity.CoverIsometry
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Lemmas.Hyperbolic.Rigidity.TopologicalRigidity
import Canon.Lemmas.Riemannian.CompactComplete

/-!
# Proof of Mostow rigidity for closed hyperbolic manifolds
-/

open scoped Manifold ContDiff ContinuousMap
open Bundle Riemannian

universe u v

namespace Hyperbolic

variable {n : ℕ} {M : Type u} {N : Type v}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

/-- Both manifolds are compact quotients of the upper half-space by deck isometries; the
isomorphism is a conjugation by an isometry of the upper half-space, which descends.

Route: the page prints no proof and refers to Mostow's. His steps are the lemma of Švarc and Milnor
(`Hyperbolic.HalfSpaceModel.exists_equivariant_coarseBilipschitz`), the Morse lemma
(`Hyperbolic.HalfSpaceModel.exists_near_line_of_quasiGeodesic`), the boundary map, which is
quasisymmetric (`Hyperbolic.HalfSpaceModel.exists_boundaryData`), and its differentiability
(`Quasisymmetric.exists_hasFDerivAt_injective`, by Stepanov's theorem
`MeasureTheory.ae_differentiableAt_of_ae_pointwise_lipschitz`). Departure: neither an ergodic
theorem nor the volume of simplices is used; zooming in at one point of differentiability, as
Tukia does, shows that the boundary map is that of an isometry
(`Hyperbolic.HalfSpaceModel.BoundaryData.exists_isometry`). The theorem of Killing and Hopf
(`Hyperbolic.exists_isDevelopingCover`) and the theory of coverings
(`Hyperbolic.HalfSpaceModel.exists_homeomorph_isRealizedBy`) carry this to the manifolds. -/
theorem exists_isometry_isRealizedBy_of_compactSpace_proved [CompactSpace M] [CompactSpace N]
    (hn : 3 ≤ n)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x))
    (hg : HasConstantCurvature g (-1)) (hh : HasConstantCurvature h (-1))
    (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y) :
    IsComplete g ∧ IsComplete h ∧ ∃ f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, IsIsometry g h f ∧
      FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩ := by
  refine ⟨IsComplete.of_compactSpace g, IsComplete.of_compactSpace h, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let hm : HyperboloidCoord.IsModel (HalfSpaceModel.coord (n := m)) :=
    ⟨HalfSpaceModel.cosh_dist_coord, HalfSpaceModel.coord_surjective⟩
  obtain ⟨P, hP⟩ := exists_isDevelopingCover hm g (IsComplete.of_compactSpace g) hg
  obtain ⟨Q, hQ⟩ := exists_isDevelopingCover hm h (IsComplete.of_compactSpace h) hh
  obtain ⟨G, f, hf, hr⟩ := HalfSpaceModel.exists_homeomorph_isRealizedBy (by omega)
    (hP.isCoveringMap.comp_homeomorph hm.toHomeomorph)
    (hP.surjective.comp hm.toHomeomorph.surjective) hP.exists_deck
    (hQ.isCoveringMap.comp_homeomorph hm.toHomeomorph)
    (hQ.surjective.comp hm.toHomeomorph.surjective) hQ.exists_deck φ
  obtain ⟨F, hF, hFf⟩ := hP.exists_diffeomorph_isIsometry hQ G f hf
  refine ⟨F, hF, ?_⟩
  rwa [show (⟨F, F.continuous⟩ : C(M, N)) = ⟨f, f.continuous⟩ from ContinuousMap.ext hFf]

end Hyperbolic
