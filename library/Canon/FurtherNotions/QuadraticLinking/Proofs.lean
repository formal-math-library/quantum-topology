/-
The quadratic correction function, by bounding 4-manifolds and by surgery presentations: proof.
-/
import Canon.Bridge.Proofs.CGP.Torsion.GluingMap
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Proofs.Comparison
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.FurtherNotions.QuadraticLinking.Statements

/-!
# The quadratic correction function by 4-manifolds and by surgery presentations

All 4-manifolds with the given boundary give one value of the quadratic linking function, and the
handlebody of a surgery presentation is one of them.  So the value of the quadratic correction
function is the one that the surgery presentations give.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Metric CGP.IsQuadraticLinkingValue

namespace ComparisonTheorems.QuadraticLinking

/-- The quadratic linking function does not depend on the bounding 4-manifold, every closed
connected oriented 3-manifold is the result of surgery on a framed link, and the value by surgery
presentations is that of the quadratic correction function.

Route: as Deloup and Massuyeau do for their quadratic function, two 4-manifolds with the given
boundary are compared on the closed 4-manifold made of the first one and the reversed second one
(`ComparisonTheorems.QuadraticLinking.exists_products_sub_eq_two_mul`). There the first Chern class is
characteristic (`ComparisonTheorems.QuadraticLinking.even_self_sub_chernClass`). Poincaré duality with
coefficients `ℂ/ℤ` is `ComparisonTheorems.QuadraticLinking.exists_isPoincareDual_eq` and
`FurtherNotions.QuadraticCorrection.eq_of_isPoincareDual`. The theorem of Lickorish and Wallace is
`Canon.ClosedOrientedManifold.exists_positive_gluing`, and a presentation of every complex spin
structure is `CGP.IsQuadraticLinkingValue.exists_isPresentation_of_manifold`. That the handlebody of
a presentation has the value of the presentation is
`ComparisonTheorems.QuadraticLinking.isLinkingValue_of_isPresentation`. Departure: the first Chern class
is characteristic by the index theorem and not by the formula of Wu. -/
theorem isQuadraticLinkingValue_iff_isCorrectionValue_proved {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    (∀ (τ : SmoothEulerStructure (𝓡 3) M)
      (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))))).obj (TopCat.of M)),
      ∃! q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ), IsLinkingValue o τ x q) ∧
    (∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M o) ∧
    ∀ (σ : SmoothEulerStructure (𝓡 3) M)
      (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      (∃! ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ), CGP.IsSurgeryCorrection o σ w ψ) ∧
        ∀ ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ),
          CGP.IsSurgeryCorrection o σ w ψ ↔ CGP.IsQuadraticLinkingValue o σ w ψ := by
  refine ⟨fun τ x => ?_, ?_, fun σ w => ?_⟩
  · obtain ⟨u, hu⟩ := exists_isPoincareDual_eq o x
    obtain ⟨q, hq⟩ := exists_isLinkingValue (τ := τ) hu
    exact ⟨q, hq, fun q' hq' => eq_of_isLinkingValue hu hu hq' hq⟩
  · let X : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
    have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
    obtain ⟨F, τ, ψ, s, g, hpos⟩ := X.exists_positive_gluing
    obtain ⟨n, L, T, φ, hφ⟩ : ∃ (n : ℕ)
        (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube L)
        (φ : _ → M),
        Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ :=
      ⟨_, _, _, _, Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing g hpos⟩
    obtain ⟨hT, ⟨h, hg⟩, hs, ho⟩ := hφ.isSurgeryExterior fun _ => rfl
    exact ⟨n, ⟨L, _⟩, inferInstance, T, hT, h, φ, hg, hs, ho⟩
  · have := Manifold.metrizableSpace (𝓡 3) M
    have key : ∀ ψ, CGP.IsSurgeryCorrection o σ w ψ ↔ CGP.IsQuadraticLinkingValue o σ w ψ :=
      fun ψ => ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, isLinkingFunctionValue_iff_isLinkingValue.1 h⟩,
        fun ⟨y, hy, h⟩ => ⟨y, hy, isLinkingFunctionValue_iff_isLinkingValue.2 h⟩⟩
    refine ⟨?_, key⟩
    simp only [key]
    obtain ⟨y, hy⟩ := exists_isPoincareDual (I := 𝓡 3) (by simp) o w
    obtain ⟨u, hu, hd⟩ := exists_isPoincareDual_halfHomology hy
    obtain ⟨ψ, hψ⟩ := exists_isLinkingValue (τ := σ.conj) hd
    refine ⟨ψ, ⟨y, hy, hψ⟩, fun ψ' ⟨y', hy', hψ'⟩ => ?_⟩
    obtain ⟨u', hu', hd'⟩ := exists_isPoincareDual_halfHomology hy'
    obtain rfl : u = u' := sub_eq_zero.1
      (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ _ _ fun x γ => by
        rw [map_sub, hu, hu', sub_self])
    exact eq_of_isLinkingValue hd' hd hψ' hψ

end ComparisonTheorems.QuadraticLinking
