/-
The quadratic correction function, by bounding 4-manifolds and by surgery presentations: statement.
-/
import Canon.Kirby.Surgery
import Canon.FurtherNotions.QuadraticLinking

/-!
# The quadratic correction function by 4-manifolds and by surgery presentations

The quadratic linking function of Deloup and Massuyeau does not depend on the bounding 4-manifold,
and the quadratic correction function of Blanchet, Costantino, Geer and Patureau-Mirand, which is
made from it, has the value that `CGP.IsSurgeryCorrection` reads off the surgery presentations of
the 3-manifold.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Metric

namespace ComparisonTheorems.QuadraticLinking

/-- Let `(M, o)` be a closed connected oriented 3-manifold.

* The quadratic linking function `φ_τ` of every complex spin structure `τ` of `M` is well defined:
  at each class `x` of `H₂(M; ℂ/ℤ)` there is a value `-(1/2) (y · y - y · c(τ̃))`, and it is the
  same modulo the integers for all compact oriented 4-manifolds `W` with boundary `M`, all complex
  spin structures `τ̃` of `W` that restrict to `τ`, and all complex lifts `y` of `δ(D⁻¹ x)`.
* `M` is the result of surgery on a framed link in the 3-sphere.
* For every complex spin structure `σ` of `M` and every class `ω` of `H¹(M; ℂ/2ℤ)` exactly one
  element of `ℂ/ℤ` meets the condition `CGP.IsSurgeryCorrection`, which is read off all surgery
  presentations of `M`, and this element is the value `ψ_σ(ω) = φ_{σ̄}((1/2) D ω)` of the quadratic
  correction function.

Catalogue: qt-thm-w-std-bridge-1-39-is-quadratic-linking-value
Convention: `M` is connected, without which the second and third claims are false, as surgery on a link in the 3-sphere gives a connected manifold; complex spin structures of `M` are smooth Euler structures. -/
theorem isSurgeryCorrection_iff_isQuadraticLinkingValue {M : Type} [TopologicalSpace M]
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
          CGP.IsSurgeryCorrection o σ w ψ ↔ CGP.IsQuadraticLinkingValue o σ w ψ :=
  sorry

end ComparisonTheorems.QuadraticLinking
