import Canon.CGP.SurgeryPresentation
import Canon.CGP.CompatibleTriple
import Canon.Export.CGP.SurgeryData
import Canon.RibbonGraph.EmptyBoundary
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Computable surgery presentations

Statement that a presented compatible triple with a class which is not integral has an empty link
and a projective colour, or has a computable presentation along a non-empty link.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup UnrolledSl2 CategoryTheory

namespace Export

/-- **Existence of computable presentations.** Let `r ≥ 2` and let `(M, T, ω)` be a compatible
triple on a closed oriented 3-manifold, presented by surgery along a framed link `L` of the
3-sphere, with the induced values `g` of `ω`.  Suppose `ω` takes a value outside `ℤ/2ℤ` on a
loop of `M ∖ T`.  Then either

* `L` is empty, so that `M` is the 3-sphere by an orientation-preserving diffeomorphism, and `T`
  has an edge coloured by a projective module, or
* the triple has a surgery presentation along a non-empty framed link on each component of
  which `ω` takes a value outside `ℤ/2ℤ`: a computable presentation
  (`CGP.IsComputablePresentation`) with a non-empty link.

Catalogue: qt-thm-w-export-isreadby-exists-isreadby-computable -/
theorem exists_isComputablePresentation_of_notIntegral (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hc : CGP.IsCompatible r T w) {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (Λ : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
    (κ : Fin n → Fin Λ.graph.ribbons)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hp : CGP.IsPresentationColouring Tb φ Λ κ T w g)
    (hw : IsNotIntegral w) :
    (n = 0 ∧
      (∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
        (Manifold.sphereOrientation 3).Preserves o f) ∧
      ∃ z ∈ T.strands, Projective z.2.2.2) ∨
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (Tb' : Knot.Tube L') (φ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
      (κ' : Fin n' → Fin Λ'.graph.ribbons)
      (g' : Fin Λ'.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      n' ≠ 0 ∧ CGP.IsComputablePresentation T w Tb' φ' Λ' κ' g' := sorry

end Export
