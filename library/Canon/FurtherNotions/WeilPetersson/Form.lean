/-
The Weil–Petersson form of Teichmüller space, from quadratic differentials.
-/
import Canon.FurtherNotions.WeilPetersson
import Canon.Teichmuller.TwistCoordinate.Orientation

/-!
# The Weil–Petersson form

The co-metric on quadratic differentials gives a Hermitian metric on the tangent vectors of the
Teichmüller space by duality: the product of two vectors is that of their dual quadratic
differentials.  Its imaginary part is the Weil–Petersson form.

## Main definition

* `FurtherNotions.WeilPetersson.IsForm o X y ω`: `ω` is the pullback of the Weil–Petersson form by `X`
  at `y`.
-/

open UpperHalfPlane

namespace FurtherNotions.WeilPetersson

open Teichmuller

variable {S : Type*} [TopologicalSpace S] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Weil–Petersson form** of the Teichmüller space of a surface oriented by the charts `o`,
pulled back by a map `X` of a normed space, is `ω` at the point `y`.  For a metric at the point
`X y`, with an orientation preserving covering `p`, every tangent vector has a dual quadratic
differential; the Hermitian metric of two vectors `v`, `w` is the co-metric of the duals, and
`ω v w` is its imaginary part.  On a surface with punctures there is exactly one such `ω` for every
map along which the lengths of closed curves are differentiable
(`FurtherNotions.WeilPetersson.existsUnique_isForm`).  In Penner coordinates it is four times the form
on p.12 of the first source (`FurtherNotions.WeilPetersson.isForm_lambdaTwoForm`). On decorated
Teichmüller space it is `-2` times the form that is `∑ dℓᵢ ∧ dτᵢ` for every pants decomposition
(`FurtherTheory.isDecoratedWeilPeterssonForm_iff_isForm`).

See more: gsv-cluster-algebras-weil p.11
See more: goldman-symplectic-nature p.12
See more: goldman-symplectic-nature p.13
Convention: the metric is linear in `v`, whose dual depends on it conjugate linearly; the form itself, not a multiple; the metric and the duals are not arguments, every choice gives the same form. Its factor is that of the duality in `IsDual`, so the form is four times the expression in Penner coordinates on p.12 of the first source, and `-2 ∑ dℓᵢ ∧ dτᵢ` in lengths and twists. -/
def IsForm (o : Set (OpenPartialHomeomorph S ℂ)) (X : V → FiniteAreaSpace S) (y : V)
    (ω : V → V → ℝ) : Prop :=
  FurtherTheory.IsOrientedAtlas o ∧
    ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p) (ψ : V → QuadraticDifferential p),
      FiniteAreaSpace.mk p hp = X y ∧
      (∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∧
      (∀ v, IsDual X y v p (ψ v)) ∧ ∀ v w, ω v w = (coMetric p (ψ w) (ψ v)).im

end FurtherNotions.WeilPetersson
