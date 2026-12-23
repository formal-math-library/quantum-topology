/-
Generic link cobordisms and reparametrizations of their time.
-/
import Canon.Knot.Cobordism
import Canon.Diagram.Projection

/-!
# Generic link cobordisms and changes of time

The last coordinate of `ℝ³ × [0, 1]` is the time of a link cobordism, and `ℝ³` is projected to the
plane along the vertical direction.  A link cobordism is generic when its slices at all but
finitely many times are links drawn by link diagrams, so that the surface is shown by a movie of
link diagrams.  Two link cobordisms differ by a change of time when one is carried to the other,
with its orientation, by a map `(x, t) ↦ (x, θ t)` for an increasing diffeomorphism `θ`.

## Main definitions

* `Knot.LinkCobordism.IsGeneric`: a link cobordism whose slices are link diagrams at all but
  finitely many times.
* `Knot.LinkCobordism.IsTimeChange`: two link cobordisms that differ by a reparametrization of
  the time.
-/

open scoped Manifold ContDiff

namespace Knot

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The link cobordism `S` is generic, with respect to the time and to the vertical projection:
for all but finitely many times `t` of `[0, 1]`, the slice of the surface at the time `t`, the
set of the points `x` of `ℝ³` with `(x, t)` on the surface, is the set of points of a link whose
vertical projection is a link diagram.  So the slices of the surface are the frames of a movie of
link diagrams, but for finitely many times. -/
def IsGeneric (S : LinkCobordism L₀ L₁) : Prop :=
  {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
    ¬ ∃ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n), D.IsProjectionOf L ∧
        L.carrier = {x | (x, t) ∈ S.carrier}}.Finite

/-- The link cobordism `S'` is the link cobordism `S` with its time reparametrized: there is a
smooth function `θ` on the line with positive derivative, the identity outside `[0, 1]`, such that
`(x, t) ↦ (x, θ t)` maps the surface of `S` onto the surface of `S'` and each positive
parametrized piece of the surface of `S` to a positive parametrized piece of the surface of `S'`.
The restriction of `θ` to `[0, 1]` is an increasing diffeomorphism of `[0, 1]`. -/
def IsTimeChange (S S' : LinkCobordism L₀ L₁) : Prop :=
  ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ (∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t) ∧
    (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) '' S.carrier = S'.carrier ∧
      ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (fun q => ((φ q).1, θ (φ q).2))

end LinkCobordism

end Knot
