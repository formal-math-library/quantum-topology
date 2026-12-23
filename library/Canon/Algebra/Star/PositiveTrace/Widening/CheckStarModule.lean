import Canon.Algebra.Star.PositiveTrace.Widening.FurtherChecks

open scoped ComplexOrder ComplexConjugate

namespace LinearMap.IsPositiveTrace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- On a `ℂ`-algebra `A` with a `StarRing` structure, with `StarModule ℂ A` NOT assumed, a
positive trace `l : A →ₗ[ℂ] ℂ` forces `StarModule ℂ A`. The statement itself shows that
`LinearMap.IsPositiveTrace` takes no `StarModule ℂ A`: it is formed here without one. So the
anti-linearity of the source's `*`-algebra follows from the existence of a positive trace.
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Definition 3.7.1 (the anti-linearity
`(λa)* = λ̄a*` of a `*`-algebra, derived here from a positive trace).
Catalogue: qt-def-positive-trace. -/
theorem starModule {l : A →ₗ[ℂ] ℂ} (h : LinearMap.IsPositiveTrace l) : StarModule ℂ A :=
  starModule_of_fields l h.map_mul_comm h.map_star h.pos

end LinearMap.IsPositiveTrace
