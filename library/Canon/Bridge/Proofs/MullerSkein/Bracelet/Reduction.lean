/-
The bracelet theorem for a surface of any universe follows from that for its model.
-/
import Canon.Bridge.Proofs.MullerSkein.Model
import Canon.Cluster.QuantumSeedTorus
import Canon.Cluster.Scattering.BrokenLine
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Skein.MullerTransport.LocalizedBracelet
import Canon.Skein.MarkedSurface
import Canon.Skein.Muller.SkeinAlgebra
import Mathlib.Algebra.Field.ULift

/-!
# Bracelets and theta functions: reduction to the model

The statement that the quantum bracelets are the quantum theta functions, for a triangulated
marked surface in any universe, follows from the same statement for the marked surfaces of the
lowest universe: the model is diffeomorphic to the surface, and skew fields of fractions,
triangulation seeds, localized algebras and localized bracelets correspond along the isomorphism
of the skein algebras.

## Main results

* `Skein.MullerSkein.bracelets_eq_thetaFunctions_of_model`: the reduction.
-/

open Set
open scoped Manifold ContDiff LaurentPolynomial

universe u z

noncomputable section

namespace Skein.MullerSkein

/-- The theorem on bracelets and theta functions for marked surfaces of any universe, given it
for the models. -/
theorem bracelets_eq_thetaFunctions_of_model
    {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (U : TopologicalSpace.Opens S) (MS : Skein.MarkedSurface S ((U : Set S)ᶜ))
    (hb : ((𝓡∂ 2).boundary S).Nonempty)
    (h1 : ∀ s ∈ (𝓡∂ 2).boundary S,
      ((U : Set S)ᶜ ∩ connectedComponentIn ((𝓡∂ 2).boundary S) s).Nonempty)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (Δ : Surface.IdealTriangulation U F E)
    (v : ℤ[T;T⁻¹]ˣ) (hΔ : IsTriangulation MS.orientation Δ)
    (core : ∀ (M : Canon.MarkedSurface), M.BoundaryMarked → M.IsPuncturedBordered →
      ∀ Δ₀ : Surface.IdealTriangulation M.punctured F E,
        IsTriangulation (Manifold.Orientation.ofOther M.orientation) Δ₀ →
        (∃ (K : Type) (_ : DivisionRing K) (_ : Algebra ℤ[T;T⁻¹] K)
          (φ : mullerSkeinAlgebra (Manifold.Orientation.ofOther M.orientation)
            ((M.punctured : Set M.carrier)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
          IsSkewFieldOfFractions φ.toRingHom) ∧
        ∀ {K : Type z} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
          (φ : mullerSkeinAlgebra (Manifold.Orientation.ofOther M.orientation)
            ((M.punctured : Set M.carrier)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
          IsSkewFieldOfFractions φ.toRingHom →
          ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra ℤ[T;T⁻¹] K),
            IsTriangulationSeed (Manifold.Orientation.ofOther M.orientation) v Δ₀ φ Sd ∧
            IsLocalizedAlgebra (Manifold.Orientation.ofOther M.orientation) v Δ₀ φ L ∧
            L ≤ Sd.upperClusterAlgebra ∧ L ≤ Sd.quantumTorus ∧
            (∃ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹],
              𝔇.IsQuantumClusterDiagram (v ^ 4)) ∧
            ∀ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹], 𝔇.IsQuantumClusterDiagram (v ^ 4) →
              ∀ Q : E → ℝ, LinearIndependent ℚ Q →
                Q ∈ interior (Cluster.positiveChamber ex) →
                (∀ m : E → ℤ, (Function.support (𝔇.quantumTheta (v ^ 4) Q m)).Finite) ∧
                {y : Sd.quantumTorus |
                  IsLocalizedBracelet (Manifold.Orientation.ofOther M.orientation) v Δ₀ φ L
                    (y : K)} =
                  {y : Sd.quantumTorus | ∃ m : E → ℤ,
                    (y : K) = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (v ^ 4) Q m a • Sd.M a}) :
    (∃ (K : Type u) (_ : DivisionRing K) (_ : Algebra ℤ[T;T⁻¹] K)
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type z} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra ℤ[T;T⁻¹] K),
          IsTriangulationSeed MS.orientation v Δ φ Sd ∧
          IsLocalizedAlgebra MS.orientation v Δ φ L ∧ L ≤ Sd.upperClusterAlgebra ∧
          L ≤ Sd.quantumTorus ∧
          (∃ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹],
            𝔇.IsQuantumClusterDiagram (v ^ 4)) ∧
          ∀ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹], 𝔇.IsQuantumClusterDiagram (v ^ 4) →
            ∀ Q : E → ℝ, LinearIndependent ℚ Q →
              Q ∈ interior (Cluster.positiveChamber ex) →
              (∀ m : E → ℤ, (Function.support (𝔇.quantumTheta (v ^ 4) Q m)).Finite) ∧
              {y : Sd.quantumTorus | IsLocalizedBracelet MS.orientation v Δ φ L (y : K)} =
                {y : Sd.quantumTorus | ∃ m : E → ℤ,
                  (y : K) = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (v ^ 4) Q m a • Sd.M a} := by
  obtain ⟨M, Φ, Δ₀, ho, himg, hM, hj, hinv, hclock, hside, hface⟩ :=
    Canon.MarkedSurface.exists_model_triangulation MS.orientation MS.finite MS.subset_boundary Δ
  have hΔ₀ := (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside hface).2 hΔ
  have hbd : Φ '' M.boundary = (𝓡∂ 2).boundary S :=
    Φ.isLocalDiffeomorph.image_boundary (by simp) Φ.surjective
  have hmark : Φ '' (M.marked : Set M.carrier) = (U : Set S)ᶜ := by
    rw [← compl_compl (M.marked : Set M.carrier), ← himg]
    exact image_compl_eq Φ.bijective
  have hp : M.IsPuncturedBordered := by
    constructor
    · obtain ⟨s, hs⟩ := hb
      obtain ⟨p, hp, -⟩ := h1 s hs
      obtain ⟨x, hx, -⟩ := hmark.symm.subset hp
      exact ⟨x, hx⟩
    · intro x hx
      obtain ⟨p, hpU, hpc⟩ := h1 (Φ x) (hbd ▸ mem_image_of_mem Φ hx)
      obtain ⟨q, hq, rfl⟩ := hmark.symm.subset hpU
      refine ⟨q, hq, ?_⟩
      have h := Φ.toHomeomorph.image_connectedComponentIn hx
      rw [show Φ.toHomeomorph '' M.boundary = (𝓡∂ 2).boundary S from hbd] at h
      have hqc : Φ.toHomeomorph q ∈ Φ.toHomeomorph '' connectedComponentIn M.boundary x :=
        h.symm ▸ hpc
      exact Φ.toHomeomorph.injective.mem_set_image.1 hqc
  obtain ⟨hex, hall⟩ := core M hM hp Δ₀ hΔ₀
  constructor
  · obtain ⟨K₀, _, _, φ₀, hi, hfrac⟩ := hex
    let e : K₀ →ₐ[ℤ[T;T⁻¹]] ULift.{u} K₀ :=
      (ULift.algEquiv (R := ℤ[T;T⁻¹]) (A := K₀)).symm.toAlgHom
    refine ⟨ULift.{u} K₀, inferInstance, inferInstance,
      e.comp (φ₀.comp (map hinv ℤ[T;T⁻¹] (v ^ 2))), ?_⟩
    have h0 : IsSkewFieldOfFractions (φ₀.comp (map hinv ℤ[T;T⁻¹] (v ^ 2))).toRingHom := by
      refine (isSkewFieldOfFractions_comp_map_iff Φ.symm hinv ?_ φ₀).2 ⟨hi, hfrac⟩
      exact hj
    refine ⟨(ULift.up_injective).comp h0.1, fun x => ?_⟩
    obtain ⟨a, b, hb0, hab⟩ := h0.2 x.down
    exact ⟨a, b, hb0, ULift.ext _ _ hab⟩
  · intro K _ _ φ hφ
    obtain ⟨ex, Sd, L, hSd, hL, hup, htor, hD, hset⟩ :=
      hall (φ.comp (map hj ℤ[T;T⁻¹] (v ^ 2)))
        ((isSkewFieldOfFractions_comp_map_iff Φ hj hinv φ).2 hφ)
    refine ⟨ex, Sd, L, (isTriangulationSeed_comp_map_iff Φ hj hinv φ ho himg hside hface Sd).1 hSd,
      (isLocalizedAlgebra_comp_map_iff Φ hj hinv φ ho himg hside hface L).1 hL, hup, htor, hD,
      fun 𝔇 h𝔇 Q hQ hQc => ?_⟩
    obtain ⟨hfinite, heq⟩ := hset 𝔇 h𝔇 Q hQ hQc
    refine ⟨hfinite, ?_⟩
    rw [← heq]
    ext y
    exact isLocalizedBracelet_image_iff Φ.toHomeomorph hj hinv hclock
      ((compl_subset_boundary_iff Φ hj hinv).2 MS.subset_boundary) MS.subset_boundary v
      (fun e => (isBoundaryEdge_iff_of_side_eq hside e).symm)
      (fun e x => isEdgeClass_map_iff Φ hj hinv ho himg hside hface)
      (isLocalizedAlgebra_comp_map_iff Φ hj hinv φ ho himg hside hface L).symm (y : K)

end Skein.MullerSkein
