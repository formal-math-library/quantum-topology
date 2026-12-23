import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Vacuum sector of fusion rules

The vacuum sector (trivial anyon) of a family of splitting spaces `V_c^{ab}` with associativity
maps `F_u^{abc}`: a label `1` whose splitting spaces `V_a^{a1}` and `V_a^{1a}` are identified with
`ℂ` compatibly with the associativity maps (the triangle equations).
-/

open scoped DirectSum TensorProduct

/-- A vacuum sector for fusion rules on a set `M` of superselection sectors. The fusion rules are
given by the splitting spaces: `V a b c` is the finite-dimensional complex Hilbert space
`V_c^{ab}` of splittings of `c` into `a` and `b`. The associativity relations are given by the
isomorphisms `F a b c u` from `⨁ e, V_e^{ab} ⊗ V_u^{ec}` to `⨁ f, V_u^{af} ⊗ V_f^{bc}`.

A vacuum sector is a label `one` together with, for every label `a`, identifications of
`V_a^{a1}` and of `V_a^{1a}` with `ℂ`. So these spaces are one-dimensional, and each contains a
distinguished unit vector: the vector `α_a` of `V_a^{a1}` and the vector `β_a` of `V_a^{1a}`
that correspond to `1`. They are subject to the three triangle equations, for all labels `x`,
`w`, `u` and every `ψ` in `V_u^{xw}`:

* `F_u^{x1w} (α_x ⊗ ψ) = ψ ⊗ β_w`, where `α_x ⊗ ψ` lies in the summand `e = x` and `ψ ⊗ β_w` in
  the summand `f = w`;
* `F_u^{1xw} (β_x ⊗ ψ) = β_u ⊗ ψ`, from the summand `e = x` to the summand `f = u`;
* `F_u^{xw1} (ψ ⊗ α_u) = ψ ⊗ α_w`, from the summand `e = u` to the summand `f = w`.

Thus lines labelled `one` may be erased: the equations and the invertibility of `F` give also
`V_b^{a1} = 0` and `V_b^{1a} = 0` for `b ≠ a`. In a fusion theory the second and the third equation
follow from the first and the pentagon equation, which is not part of this notion.

See more: kitaev-anyons p.68
See more: kitaev-anyons p.69
Convention: an identification with `ℂ` is a linear isometric isomorphism onto `ℂ`; the associativity relations of the fusion theory are a parameter, linear isomorphisms `F`; the label set need not be finite. -/
structure VacuumSector {M : Type*} [DecidableEq M] (V : M → M → M → Type*)
    [∀ a b c, NormedAddCommGroup (V a b c)] [∀ a b c, InnerProductSpace ℂ (V a b c)]
    [∀ a b c, FiniteDimensional ℂ (V a b c)]
    (F : ∀ a b c u : M, (⨁ e, V a b e ⊗[ℂ] V e c u) ≃ₗ[ℂ] ⨁ f, V a f u ⊗[ℂ] V b c f) where
  /-- The vacuum sector `1`, also called the trivial anyon. -/
  one : M
  /-- The identification of `V_a^{a1}`, the splittings of `a` into `a` and `1`, with `ℂ`. -/
  rightUnit : ∀ a, V a one a ≃ₗᵢ[ℂ] ℂ
  /-- The identification of `V_a^{1a}`, the splittings of `a` into `1` and `a`, with `ℂ`. -/
  leftUnit : ∀ a, V one a a ≃ₗᵢ[ℂ] ℂ
  /-- The fundamental triangle equation: a trivial line between `x` and `w` may be attached to
  either of them. -/
  triangle : ∀ (x w u : M) (ψ : V x w u),
    F x one w u (DirectSum.lof ℂ M (fun e => V x one e ⊗[ℂ] V e w u) x
      ((rightUnit x).symm 1 ⊗ₜ[ℂ] ψ)) =
    DirectSum.lof ℂ M (fun f => V x f u ⊗[ℂ] V one w f) w (ψ ⊗ₜ[ℂ] (leftUnit w).symm 1)
  /-- The triangle equation for a trivial line on the left of `x` and `w`. -/
  triangle_left : ∀ (x w u : M) (ψ : V x w u),
    F one x w u (DirectSum.lof ℂ M (fun e => V one x e ⊗[ℂ] V e w u) x
      ((leftUnit x).symm 1 ⊗ₜ[ℂ] ψ)) =
    DirectSum.lof ℂ M (fun f => V one f u ⊗[ℂ] V x w f) u ((leftUnit u).symm 1 ⊗ₜ[ℂ] ψ)
  /-- The triangle equation for a trivial line on the right of `x` and `w`. -/
  triangle_right : ∀ (x w u : M) (ψ : V x w u),
    F x w one u (DirectSum.lof ℂ M (fun e => V x w e ⊗[ℂ] V e one u) u
      (ψ ⊗ₜ[ℂ] (rightUnit u).symm 1)) =
    DirectSum.lof ℂ M (fun f => V x f u ⊗[ℂ] V w one f) w (ψ ⊗ₜ[ℂ] (rightUnit w).symm 1)
