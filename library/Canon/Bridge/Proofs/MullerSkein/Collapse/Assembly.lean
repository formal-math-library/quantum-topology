/-
Boundary edges: the seed and the bounds from the comparison for the collapsed models.
-/
import Canon.Bridge.Proofs.MullerSkein.Collapse.EdgeClass
import Canon.Bridge.Proofs.MullerSkein.Collapse.Model
import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Bridge.Proofs.MullerSkein.Transport
import Canon.Lemmas.Skein.IntervalCollapse.Algebra
import Canon.Skein.BoundaryEdgeSurface.TwoPMarked
import Canon.Skein.Muller.SkeinAlgebra

/-!
# Boundary edges: the seed and the bounds from the comparison for the models

A triangulated marked surface with boundary edges has a model, in which the edges collapse to
marked points, and there each class of an edge is the image of a link on that edge. So an
isomorphism of the two algebras of each model gives the theorem of Karuo and Korinman.

## Main results

* `Skein.MullerSkein.clusterAlgebra_le_of_comparison`: the theorem from the comparison.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

universe u w z

namespace Skein.MullerSkein

open _root_.Canon.MarkedSurface

/-- The theorem of Karuo and Korinman for triangulated marked surfaces with boundary edges, given
the comparison isomorphism for the models. -/
theorem clusterAlgebra_le_of_comparison {S : Type u} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (A : Set (Set S)) (MS : Skein.BoundaryEdgeSurface S A)
    (U : TopologicalSpace.Opens S) (hU : (U : Set S)ᶜ = ⋃₀ A)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (T : Surface.IdealTriangulation U F E) (hT : IsTriangulation MS.orientation T)
    {R : Type w} [CommRing R] [IsDomain R] (v : Rˣ)
    (hcomp : ∀ (M : Canon.MarkedSurface) (hM : M.BoundaryMarked), Canon.IdealTriangulation M →
      ∀ (V : TopologicalSpace.Opens M.carrier) (A₀ : Set (Set M.carrier))
        (Φc : ℝ → M.carrier → M.carrier),
      Skein.BoundaryEdgeSurface M.carrier A₀ → (V : Set M.carrier)ᶜ = ⋃₀ A₀ →
      IsIntervalCollapse (Manifold.Orientation.ofOther M.orientation) (V : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) Φc →
      ∀ Ψ : MullerSkein (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) R
          (v ^ 2) →ₐ[R]
        MullerSkein (Manifold.Orientation.ofOther M.orientation) (V : Set M.carrier)ᶜ R (v ^ 2),
      Function.Surjective Ψ →
      (∀ (W₀ : MarkedTangle (𝓡∂ 2) (M.marked : Set M.carrier))
        (W : MarkedTangle (𝓡∂ 2) (V : Set M.carrier)ᶜ), W.1.1 = W₀.1.1 →
        Ψ (mk _ _ R (v ^ 2) W₀) = mk _ _ R (v ^ 2) W) →
      ∃ ψ : MullerAlgebra M R v →ₐ[R] MullerSkein
          (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2),
        Function.Bijective (Ψ.comp ψ) ∧ ∀ L, ψ (MullerAlgebra.mk R v L) =
          liftValue hM (Manifold.Orientation.ofOther M.orientation) v L) :
    (∃ (K : Type (max u w)) (_ : DivisionRing K) (_ : Algebra R K)
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type z} [DivisionRing K] [Algebra R K]
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra R K),
          IsTriangulationSeed MS.orientation v T φ Sd ∧
          IsLocalizedAlgebra MS.orientation v T φ L ∧
          Sd.clusterAlgebra ≤ L ∧ L ≤ Sd.upperClusterAlgebra ∧
          (MS.IsTwoPMarked → Sd.clusterAlgebra = L ∧ L = Sd.upperClusterAlgebra) := by
  obtain ⟨M, V, Φ, A₀, MS₀, Φc, T₀, hor, ho, himg, hV, hj, hinv, hside₀, hface₀, hc, hM, -,
    htwo⟩ := exists_collapse_model MS hU T
  rw [hor] at ho hj hinv hc
  have hT₀ := (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside₀ hface₀).2 hT
  obtain ⟨o', ho', hs⟩ := hT₀.2.2.2.1
  obtain ⟨T₁, hside₁, hmap₁, hs₁⟩ :=
    hc.exists_triangulation (U₀ := M.punctured) rfl (compl_compl _) T₀ ho' hs
  obtain ⟨T₂, eE, eF, hside₂, hface₂, -⟩ :=
    T₁.exists_other (Manifold.Orientation.restrictOpens_preserves _ _) hs₁
  obtain ⟨Ψ, hΨs, hΨ⟩ := hc.exists_algHom_surjective R (v ^ 2)
  obtain ⟨ψ, hbij, hψ⟩ := hcomp M hM T₂ V A₀ Φc MS₀ hV hc Ψ hΨs hΨ
  have hcls : ∀ i x, IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v T₀ (eE i) x →
      ∃ L, T₂.IsEdgeLink i L ∧ x = Ψ.comp ψ (MullerAlgebra.mk R v L) := fun i x hx => by
    obtain ⟨L, hL⟩ := T₂.exists_isEdgeLink hM i
    exact ⟨L, hL, (Surface.IdealTriangulation.isEdgeClass_iff_collapse T₀ hM hc hT₀
      T₁ hside₁ hmap₁
      eE eF hside₂ hface₂ (hasLiftExchange hM v) ψ hψ Ψ hΨ hL).1 hx⟩
  obtain ⟨hK, hall⟩ := T₂.exists_isSkewFieldOfFractions_and_seed_of_diffeomorph.{w, u}
    T₀ eE T Φ hM hj hinv ho himg hside₀ hface₀ hT eF
    (fun f k => (hside₂ f k).trans (congrFun (congrFun hside₁ _) _)) (Ψ.comp ψ) hbij hcls
  refine ⟨hK, fun φ hφ => ?_⟩
  obtain ⟨ex, Sd, L, hSd, hL, hlo, hup, heq⟩ := hall φ hφ
  refine ⟨ex, Sd, L, hSd, hL, hlo, hup, fun h2P => heq fun x => ?_⟩
  obtain ⟨p, hp, p', hp', hne⟩ := htwo h2P.2.1
  have : ConnectedSpace M.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  refine ⟨p, hp, p', hp', hne, ?_, ?_⟩ <;> rw [PreconnectedSpace.connectedComponent_eq_univ] <;>
    exact mem_univ _

end Skein.MullerSkein

end
