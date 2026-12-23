/-
The lattice of a surface without banded points as a span in the space of the theory.
-/
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.ConnectedLattice
import Canon.WRT.IntegralLattice

/-!
# The lattice in the space of the theory

The space of the theory is `V_p` of a surface without banded points, filling to filling, so the span
over `O_p` of the vectors of connected fillings is the lattice `S_p`.

## Main results

* `WRT.PointStateSpace.exists_linearEquiv_map_connectedSpan`: the lattice is the span.
* `WRT.PointStateSpace.exists_fillingLinked_empty_isEquivalent`: fillings without links.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace WRT.PointStateSpace

open BordismB

/-- A connected bordism without links from the empty surface is, up to equivalence, a connected
filling without links. -/
theorem exists_fillingLinked_empty_isEquivalent {S : ExtendedSurface}
    (y : Canon.WeightedBordism Canon.ExtendedSurface.empty S.toOther)
    [ConnectedSpace y.bordism.carrier] :
    ∃ (E : ExtendedSurface) (_ : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S),
      ConnectedSpace M.toBordismB.carrier ∧ (fillingLinked M ∅).IsEquivalent
          (y.withLink (Canon.FramedLink.emptyLink _ _) fun i => i.elim0) := by
  obtain ⟨⟨⟨E, hE⟩, M, L⟩, hw, φ, ho, hin, hout, -⟩ := exists_fillingLinked_isEquivalent
    (y.withLink (Canon.FramedLink.emptyLink _ _) fun i => i.elim0)
  refine ⟨E, hE, M, ?_, hw, φ, ho, hin, hout, ?_⟩
  · let ψ : M.toBordismB.carrier ≃ₜ y.bordism.carrier :=
      M.toBordismB.toOtherDiffeomorph.toHomeomorph.trans φ.toHomeomorph
    exact ψ.symm.surjective.connectedSpace ψ.symm.continuous
  · have h0 : (M.toBordismB.toOtherLink ∅).numComponents = 0 := by
      by_contra h
      have h' := (∅ : Skein.FramedLink (𝓡∂ (2 + 1))
        M.toBordismB.carrier).exists_bands.choose_spec.choose_spec.2
      exact h'.symm.subset ⟨⟨0, Nat.pos_of_ne_zero h⟩, 0, 0, by simp, rfl⟩
    have h1 : ∀ L' : Canon.FramedLink (Canon.collarModel 2) y.bordism.carrier,
        L'.numComponents = 0 → L'.IsIsotopic (Canon.FramedLink.emptyLink _ _) := fun L' hL' => by
      rw [Canon.FramedLink.eq_emptyLink hL']
      exact .refl _
    exact h1 _ h0

/-- The space of the theory is that of a surface without banded points, and carries the span over
`O_p` of the vectors of connected fillings onto the lattice. -/
theorem exists_linearEquiv_map_connectedSpan {p : ℕ} {A : ℂˣ} (hp3 : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] :
    ∃ Φ : Canon.bhmvSpace θ S.toOther ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S),
      (∀ (E : ExtendedSurface) (hE : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (hL),
        Φ (Canon.bhmvSpace.vector θ (fillingLinked M L)) =
          mk p A (P := BandedPoints.empty S) ⟨⟨E, hE⟩, M, L, hL⟩) ∧
      (Submodule.span (integralRing p A) {v | ∃ x : Canon.LinkedBordism
          Canon.ExtendedSurface.empty S.toOther,
          ConnectedSpace x.bordism.carrier ∧ v = Canon.bhmvSpace.vector θ x}).map
        (Φ.toLinearMap.restrictScalars (integralRing p A)) =
          lattice p A (BandedPoints.empty S) := by
  obtain ⟨e₀, he₀⟩ := exists_linearEquiv_stateSpace S p A
  set Φ := (stateSpaceEquiv hp3 hA hθ S).symm.trans e₀
  have hmk : ∀ (E : ExtendedSurface) (hE : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (hL),
      Φ (Canon.bhmvSpace.vector θ (fillingLinked M L)) =
        mk p A (P := BandedPoints.empty S) ⟨⟨E, hE⟩, M, L, hL⟩ := by
    intro E hE M L hL
    rw [← stateSpaceEquiv_mk hp3 hA hθ M L, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
    exact he₀ E hE M L
  refine ⟨Φ, hmk, ?_⟩
  rw [Submodule.map_span, lattice_eq_span_connected]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨⟨⟨E, hE⟩, M, L⟩, heq⟩ := exists_fillingLinked_isEquivalent x
    refine ⟨⟨⟨E, hE⟩, M, L, (isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩, ?_, ?_⟩
    · obtain ⟨-, φ, -⟩ := heq
      let ψ : M.toBordismB.carrier ≃ₜ x.bordism.carrier :=
        M.toBordismB.toOtherDiffeomorph.toHomeomorph.trans φ.toHomeomorph
      exact ψ.symm.surjective.connectedSpace ψ.symm.continuous
    · rw [← hmk, vector_congr hp3 hA hθ heq]; rfl
  · rintro ⟨⟨⟨E, hE⟩, M, L, hL⟩, hM, rfl⟩
    obtain ⟨L', rfl⟩ := (isTangle_empty_outCollar_iff M L).1 hL
    exact ⟨_, ⟨fillingLinked M L', M.toBordismB.toOtherDiffeomorph.surjective.connectedSpace
      M.toBordismB.toOtherDiffeomorph.continuous, rfl⟩, hmk E hE M L' hL⟩

end WRT.PointStateSpace

end
