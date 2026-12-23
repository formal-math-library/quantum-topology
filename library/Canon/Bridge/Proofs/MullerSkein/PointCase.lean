import Canon.Bridge.Proofs.MullerSkein.EdgeClass
import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Bridge.Proofs.MullerSkein.Model
import Canon.Bridge.Proofs.MullerSkein.Transport
import Canon.Skein.MarkedSurface
import Canon.Skein.Muller.SkeinAlgebra

/-!
# Marked points: the seed and the bounds from the comparison for the models

A triangulated surface with marked points in any universe has a model, and there each class of
an edge is the image of a link on the edge. So an isomorphism of the two algebras of each model
gives Muller's theorem for the surface.

## Main results

* `Skein.MullerSkein.clusterAlgebra_eq_of_comparison`: Muller's theorem from the comparison.
-/

noncomputable section

open Set
open scoped Manifold ContDiff LaurentPolynomial

universe u z

namespace Skein.MullerSkein

open Canon.MarkedSurface

/-- Muller's theorem for surfaces with at least two marked points in each component, given the
comparison isomorphism for the models. -/
theorem clusterAlgebra_eq_of_comparison {S : Type u} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (U : TopologicalSpace.Opens S)
    (MS : Skein.MarkedSurface S (U : Set S)ᶜ)
    (h2 : ∀ s : S, ((U : Set S)ᶜ ∩ connectedComponent s).Nontrivial)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (Δ : Surface.IdealTriangulation U F E) (hΔ : IsTriangulation MS.orientation Δ)
    (v : ℤ[T;T⁻¹]ˣ)
    (hcomp : ∀ (M : Canon.MarkedSurface) (hM : M.BoundaryMarked), Canon.IdealTriangulation M →
      ∃ ψ : Canon.MarkedSurface.MullerAlgebra M ℤ[T;T⁻¹] v →ₐ[ℤ[T;T⁻¹]] Skein.MullerSkein
          (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) ℤ[T;T⁻¹] (v ^ 2),
        Function.Bijective ψ ∧ ∀ L, ψ (MullerAlgebra.mk ℤ[T;T⁻¹] v L) =
          liftValue hM (Manifold.Orientation.ofOther M.orientation) v L) :
    (∃ (K : Type u) (_ : DivisionRing K) (_ : Algebra ℤ[T;T⁻¹] K)
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type z} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra ℤ[T;T⁻¹] K),
          IsTriangulationSeed MS.orientation v Δ φ Sd ∧
          IsLocalizedAlgebra MS.orientation v Δ φ L ∧
          Sd.clusterAlgebra = L ∧ L = Sd.upperClusterAlgebra := by
  obtain ⟨M, Φ, Δ₀, ho, himg, hM, hj, hinv, -, hside₀, hface₀⟩ :=
    exists_model_triangulation MS.orientation MS.finite MS.subset_boundary Δ
  have hΔ₀ := (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside₀ hface₀).2 hΔ
  obtain ⟨o', ho', hs⟩ := hΔ₀.2.2.2.1
  obtain ⟨T₂, eE, eF, hside, hface, -⟩ := Δ₀.exists_other ho' hs
  obtain ⟨ψ, hψ, hval⟩ := hcomp M hM T₂
  -- the two descriptions of the marked points
  have hc : (M.punctured : Set M.carrier)ᶜ = M.marked := compl_compl _
  obtain ⟨hid, hid'⟩ : IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id ∧
      IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) id := by
    rw [hc, and_self_iff]
    exact ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
  have hbij : Function.Bijective (map hid ℤ[T;T⁻¹] (v ^ 2)) :=
    ⟨Function.LeftInverse.injective (map_leftInverse hid hid' (fun _ => rfl) _),
      Function.RightInverse.surjective (map_leftInverse hid' hid (fun _ => rfl) _)⟩
  obtain ⟨hK, hall⟩ :=
    T₂.exists_isSkewFieldOfFractions_and_seed_of_diffeomorph Δ₀ eE Δ Φ hM hj hinv ho himg hside₀
      hface₀ hΔ eF hside ((map hid ℤ[T;T⁻¹] (v ^ 2)).comp ψ) (hbij.comp hψ) fun i x hx => by
        obtain ⟨L, hL, hxL⟩ := Δ₀.exists_isEdgeLink_of_isEdgeClass hM ho' hs eE eF hside hface
          (hasLiftExchange hM v) hid (fun _ => rfl) hx
        exact ⟨L, hL, by rw [hxL, AlgHom.comp_apply, hval]⟩
  refine ⟨hK, fun φ hφ => ?_⟩
  obtain ⟨ex, Sd, L, hSd, hL, -, -, heq⟩ := hall φ hφ
  refine ⟨ex, Sd, L, hSd, hL, heq fun x => ?_⟩
  have hmark : Φ '' (M.marked : Set M.carrier) = (U : Set S)ᶜ := by
    rw [← hc]
    exact (image_compl_eq Φ.bijective).trans (congrArg compl himg)
  obtain ⟨a, ⟨haU, hac⟩, b, ⟨hbU, hbc⟩, hab⟩ := h2 (Φ x)
  obtain ⟨p, hp, rfl⟩ := hmark.symm.subset haU
  obtain ⟨p', hp', rfl⟩ := hmark.symm.subset hbU
  have hcc : ∀ q, Φ q ∈ connectedComponent (Φ x) → q ∈ connectedComponent x := fun q hq => by
    have := Φ.toHomeomorph.symm.continuous.mapsTo_connectedComponent (Φ x) hq
    simpa using this
  exact ⟨p, hp, p', hp', fun h => hab (h ▸ rfl), hcc p hac, hcc p' hbc⟩

end Skein.MullerSkein

end
