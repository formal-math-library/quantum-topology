/-
The Hennings invariant of closed oriented 3-manifolds: proof.
-/
import Canon.Bridge.Proofs.Hennings.LinkValueExists
import Canon.Bridge.Proofs.Hennings.SurgeryValue
import Canon.Hennings.Statements

/-!
# The Hennings invariant of closed oriented 3-manifolds: proof

A rotational Gauss code of a plane diagram is read off a sweep of the link turned over. So the
bracket of the code is a value of the algorithm of the other part of the library on the same framed link, and
that library's invariance under Kirby's moves applies.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Metric

namespace Hennings

/-- The Hennings invariant of closed oriented 3-manifolds: every surgery link has a value, the
manifold has exactly one, and it depends only on the oriented homeomorphism type.

Route: Kauffman–Radford's reading of a diagram is `Hennings.exists_diagram_eq_bracket`, which
carries the bracket to the evaluation by `λ ∘ S` of a sliced diagram in the reverse ribbon
structure, with framings by `Knot.Link.framingNumber_blackboard_turned`
(`Hennings.exists_isHenningsAlgorithmValue_bracket`). Diagrams, base points and codes exist by
`Hennings.exists_isLinkValue`; a surgery link exists by the theorem of Lickorish and Wallace
(`Manifold.Orientation.exists_isSurgery`). Independence of all choices is Kirby's theorem
(`Canon.ClosedOrientedManifold.IsPresentedBy.isKirbyEquivalent`) with the handle slide
(`Canon.SpatialFramedLink.IsBandSlide.adInvariantEvaluation_eq`) and the blow-up
(`Canon.SpatialFramedLink.IsKirbyEquivalent.henningsEvaluation_eq_of_slide`), together
`Canon.ClosedOrientedManifold.henningsAlgorithm_eq`, applied to bundled copies
(`Hennings.normalised_bracket_eq`). Departure: Habiro argues on bottom tangles, by moves between
them (his Theorem 12.1) and by his Lemma 12.2; here a slide is computed at a crossing of a closed
braid, by an integral invariant under the adjoint action (`Canon.exists_isHenningsLinkValue_slide`).
Unimodularity is not assumed: it follows from `λ(v) λ(v⁻¹) ≠ 0`
(`Canon.IsRibbonElement.isAdInvariant`). -/
theorem existsUnique_isValue_and_eq_of_homeomorphPreserves_proved
    (k : Type*) [Field k] (H : Type*) [Ring H] [HopfAlgebra k H] [Module.Finite k H]
    (R : H ⊗[k] H) (v : H) (hv : Hopf.IsRibbonElement k R v)
    {ι : Type*} [Fintype ι] (s t : ι → H) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : H →ₗ[k] k) (hlam : Hopf.IsRightIntegralOn k lam) (_hlam0 : lam ≠ 0)
    (hne : lam v * lam (Ring.inverse v) ≠ 0)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ G : Hˣ, (G : H) = Hopf.balancingElement k R v ∧
      (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M o → ∃ z, IsLinkValue lam G s t v L z) ∧
      (∃! z, IsValue lam G s t v M o z) ∧
      ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
        [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
        [BoundarylessManifold (𝓡∂ 3) M'] [ConnectedSpace M']
        (o' : Manifold.Orientation (𝓡∂ 3) M') (h : M ≃ₜ M'), o.HomeomorphPreserves o' h →
        ∀ z z', IsValue lam G s t v M o z → IsValue lam G s t v M' o' z' → z = z' := by
  have hg := hv.isPivotalElem_balancingElement.isGroupLikeElem
  let G : Hˣ := ⟨Hopf.balancingElement k R v, _, hg.mul_antipode_cancel, hg.antipode_mul_cancel⟩
  have hG : (G : H) = Hopf.balancingElement k R v := rfl
  have hex : ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ z, IsLinkValue lam G s t v L z :=
    fun n L => exists_isLinkValue (hR ▸ hv) (hR ▸ hG) hlam hne
  refine ⟨G, hG, fun n L _ => hex n L, ?_,
    fun M' _ _ _ _ _ _ _ _ o' h hh z z' hz hz' => ?_⟩
  · obtain ⟨n, L, hL⟩ := o.exists_isSurgery finrank_euclideanSpace_fin
    obtain ⟨z, hz⟩ := hex n L
    refine ⟨z, ⟨n, L, hL, hz⟩, ?_⟩
    rintro z' ⟨n', L', hL', hz'⟩
    obtain ⟨-, -, -, ⟨K, D, b, m, pos, W, code, h1, h2, h3, h4, rfl⟩, -, -⟩ := hz
    obtain ⟨-, -, -, ⟨K', D', b', m', pos', W', code', h1', h2', h3', h4', rfl⟩, -, -⟩ := hz'
    exact normalised_bracket_eq hv hG hR hlam hne hL' hL
      (Canon.AreOrientedHomeomorphic.refl _) h1' h2' h3' h4' h1 h2 h3 h4
  · obtain ⟨n, L, hL, -, -, -, ⟨K, D, b, m, pos, W, code, h1, h2, h3, h4, rfl⟩, -, -⟩ := hz
    obtain ⟨n', L', hL', -, -, -, ⟨K', D', b', m', pos', W', code', h1', h2', h3', h4', rfl⟩,
      -, -⟩ := hz'
    exact normalised_bracket_eq hv hG hR hlam hne hL hL'
      (areOrientedHomeomorphic_of_homeomorphPreserves hh) h1 h2 h3 h4 h1' h2' h3' h4'

end Hennings

end
