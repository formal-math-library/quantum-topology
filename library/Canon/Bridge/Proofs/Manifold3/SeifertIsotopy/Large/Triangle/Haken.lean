/-
Homeomorphisms inducing the identity on closed irreducible manifolds with a map to the integers.
-/
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Closed
import Canon.Manifold.Orientation
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken.Proofs
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral.Proofs
import Canon.Topology.IsotopyClasses

/-!
# Isotopy to the identity from the fundamental group

A closed orientable irreducible 3-manifold whose group maps non-trivially to the integers is
Haken and no interval bundle, so Waldhausen's uniqueness makes a homeomorphism inducing the
identity isotopic to it.

## Main results

* `Manifold3.SeifertIsotopy.isotopicThrough_one_of_induces_id`
-/

open Set Canon
open scoped Manifold unitInterval

namespace Manifold3.SeifertIsotopy

/-- A closed manifold is no interval bundle over a surface: the foot of an interval is a boundary
point. -/
theorem not_isIntervalBundleOverSurface_of_chartedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty M] :
    ¬ IsIntervalBundleOverSurface M := by
  rintro ⟨B, _, hB, p, hp⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨e, he⟩ := hp (p x₀)
  have h : ((p x₀, 0) : B × I) ∈ TopManifold.boundary 3 (B × I) := by
    rw [(TopManifold.IsTopologicalManifold.ofOther hB).boundary_prod_unitInterval]
    exact Or.inr (Or.inl rfl)
  obtain ⟨Φ, hΦ, hΦ0⟩ := h
  have ht : ((p x₀, 0) : B × I) ∈ e.target := e.mem_target.2 he
  have hx : e.toOpenPartialHomeomorph.symm (p x₀, 0) ∈ TopManifold.boundary 3 M := by
    refine ⟨e.toOpenPartialHomeomorph.trans Φ, ⟨e.map_target ht, ?_⟩, ?_⟩
    · show e.toOpenPartialHomeomorph _ ∈ Φ.source
      rwa [e.toOpenPartialHomeomorph.right_inv ht]
    · show (Φ (e.toOpenPartialHomeomorph _)).1 0 = 0
      rwa [e.toOpenPartialHomeomorph.right_inv ht]
  rw [TopManifold.boundary_eq_empty_of_chartedSpace] at hx
  exact hx

/-- **Inducing the identity gives isotopy to the identity.** -/
theorem isotopicThrough_one_of_induces_id {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (hirr : Manifold3.IsIrreducible M)
    {x : M} (ψ : FundamentalGroup M x →* Multiplicative ℤ) (hψ : ψ ≠ 1) {f : M ≃ₜ M}
    (hf : InducesOnFundamentalGroup (f : C(M, M)) (MonoidHom.id (FundamentalGroup M x))) :
    Homeomorph.IsotopicThrough ⊤ f 1 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hor : Canon.IsOrientableManifold 3 M := Bridge.isOrientableManifold_of_isOrientableB ⟨o⟩
  have hbd : manifoldBoundary 3 M = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  have hirrO := hirr.toOther
    (TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace (n := 3) (X := M))
  have : Nontrivial (FirstCohomology M) := by
    let χ : AbelianizedFundamentalGroup M x →+ ℤ :=
      MonoidHom.toAdditiveLeft (Abelianization.lift ψ)
    let e : AbelianizedFundamentalGroup M x ≃ₗ[ℤ] singularHomology 1 M :=
      (Canon.Hurewicz.hurewiczIso x).toLinearEquiv
    refine ⟨⟨χ.comp e.symm.toLinearMap.toAddMonoidHom, 0, fun h0 => hψ (MonoidHom.ext fun c => ?_)⟩⟩
    have h1 := DFunLike.congr_fun h0 (e (Additive.ofMul (Abelianization.of c)))
    simpa [χ] using h1
  have hball : IsEmpty (M ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun h => by
    have := image_manifoldBoundary (n := 3) h
    rw [hbd, image_empty] at this
    have hv : (⟨EuclideanSpace.single 0 1, by simp⟩ :
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ manifoldBoundary 3
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      mem_manifoldBoundary_closedBall_iff.2 (by simp)
    rw [← this] at hv
    exact hv⟩
  have hH : Canon.IsHaken M :=
    ⟨inferInstance, inferInstance, hor, hirrO,
      (sufficientlyLarge_criterion_proved hor hirrO hball).2 (Or.inr inferInstance)⟩
  have hh : InducesOnFundamentalGroup (f : C(M, M))
      (FundamentalGroup.map ((Homeomorph.refl M : M ≃ₜ M) : C(M, M)) x) := by
    obtain ⟨q, hq⟩ := hf
    exact ⟨q, fun γ => (fundamentalGroup_map_id γ).trans (hq γ)⟩
  have hiso := areIsotopic_of_isHaken hH (by rw [hbd]; exact fun z => z.2.elim)
    not_isIntervalBundleOverSurface_of_chartedSpace f (Homeomorph.refl M) hh
  obtain ⟨k, hk, h0, h1⟩ := exists_family_of_isotopicB hiso.isotopicB
  exact Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => k q.1 q.2, hk⟩, h0, h1, fun t => ⟨k t, Subgroup.mem_top _, fun _ => rfl⟩⟩

end Manifold3.SeifertIsotopy
