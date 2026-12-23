/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Reduction.Monogon
import Canon.Bridge.Proofs.Surface.IdealTriangulationExceptional
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Boundaryless
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Connected
import Canon.Lemmas.Skein.PuncturedHalfPlane
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph

/-!
# Müller's basis theorem from its two main cases

A surface without boundary is treated by the bridge to the skein algebra of the thickened surface,
and a connected punctured bordered surface with boundary is the monogon, the bigon, or the space
of the triangles of a smooth ideal triangulation.  So Müller's basis theorem holds as soon as it
holds for the glued spaces of ideal triangles and for the bigon.

## Main statements

* `Skein.ReducedStatedSkein.mullerBasis_basis_of_diffeomorph`: transfer along a diffeomorphism.
* `Skein.ReducedStatedSkein.mullerBasis_basis_of_cases`: the theorem from the two cases.
-/

open Set Function Surface
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace Skein.ReducedStatedSkein

variable {R : Type v} [CommRing R] (r : Rˣ)

/-- **Müller's basis theorem passes along an orientation preserving diffeomorphism.** -/
theorem mullerBasis_basis_of_diffeomorph {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
    [IsManifold (𝓡∂ 2) ∞ S'] {o : Manifold.Orientation (𝓡∂ 2) S}
    {o' : Manifold.Orientation (𝓡∂ 2) S'} (Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') (hΦ : o.Preserves o' Φ)
    (hb : LinearIndependent R
        (fun x : mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
      Submodule.span R (mullerBasis o R r) = ⊤) :
    LinearIndependent R
        (fun x : mullerBasis o' R r => (x : ReducedStatedSkein o' R r)) ∧
      Submodule.span R (mullerBasis o' R r) = ⊤ :=
  mullerBasis_basis_of_mapEmbedding
    (IsMarkedEmbedding.of_inverse (j := Φ) (k := Φ.symm) Φ.symm_apply_apply Φ.apply_symm_apply
      Φ.contMDiff Φ.symm.contMDiff hΦ hΦ.diffeomorph_symm)
    (IsMarkedEmbedding.of_inverse (j := Φ.symm) (k := Φ) Φ.apply_symm_apply Φ.symm_apply_apply
      Φ.symm.contMDiff Φ.contMDiff hΦ.diffeomorph_symm hΦ)
    Φ.symm_apply_apply Φ.apply_symm_apply hb

/-- **Müller's basis theorem from its two main cases**: the glued spaces of finitely many ideal
triangles, and the bigon. -/
theorem mullerBasis_basis_of_cases
    (htri : ∀ (F E : Type) [Finite F] (side : F → Fin 3 → E) [Fact (SideLeTwo side)],
      (∀ e, ∃ f k, side f k = e) →
      LinearIndependent R
          (fun x : mullerBasis (IdealRealization.orientation (side := side)) R r =>
            (x : ReducedStatedSkein (IdealRealization.orientation (side := side)) R r)) ∧
        Submodule.span R (mullerBasis (IdealRealization.orientation (side := side)) R r) = ⊤)
    (hbigon : LinearIndependent R
        (fun x : mullerBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r =>
          (x : ReducedStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r)) ∧
      Submodule.span R (mullerBasis (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r) =
        ⊤)
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsPuncturedBordered o ∨ (T2Space S ∧ (𝓡∂ 2).boundary S = ∅)) :
    LinearIndependent R
        (fun x : mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
      Submodule.span R (mullerBasis o R r) = ⊤ := by
  refine mullerBasis_basis_of_connected r
    (fun T _ _ _ _ o hb => mullerBasis_basis_of_boundary_eq_empty o hb R r)
    (fun T _ _ _ _ o hT hbd => ?_) o hS
  rcases hT.exists_idealTriangulation_isSmooth_or_halfPlane hbd
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) with
    ⟨F, E, lam, hlam⟩ | ⟨Φ, hΦ⟩ | ⟨V, Φ, hV, hΦ⟩
  · have : Fact (SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
    have := lam.finite_faces
    obtain ⟨Θ, hΘ, -⟩ := hlam.exists_diffeomorph_idealRealization_faceMap
    exact mullerBasis_basis_of_diffeomorph r Θ hΘ (htri F E lam.side lam.side_surjective)
  · exact mullerBasis_basis_of_diffeomorph r Φ.symm hΦ.diffeomorph_symm
      (mullerBasis_basis_halfPlane r)
  · obtain rfl : V = puncturedHalfPlane := SetLike.coe_injective hV
    exact mullerBasis_basis_of_diffeomorph r Φ.symm hΦ.diffeomorph_symm hbigon

end Skein.ReducedStatedSkein
