/-
Elementary cobordisms: cobordisms with a Morse function that has at most one critical point.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Morse

/-!
# Elementary cobordisms

A Morse function on an oriented cobordism `W` from `M₀` to `M₁` is a smooth function
`f : W → [a, b]` whose level set at `a` is `M₀`, whose level set at `b` is `M₁`, and all of whose
critical points are non-degenerate and lie in the interior of `W`.  The cobordism is elementary
when it has such a function with at most one critical point.  Elementary cobordisms are the
pieces into which a Cerf decomposition cuts a cobordism.

## Main definitions

* `BordismB.IsElementaryCobordism W`: the bordism `W` is an elementary cobordism.
-/

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The oriented bordism `W` from `M` to `N` is an **elementary cobordism**: for some real numbers
`a < b` there is a Morse function `f : W → [a, b]` with at most one critical point.  Here a Morse
function is a smooth real function on the points of `W`, with all values in `[a, b]`, whose level
set at `a` is the incoming boundary of `W` (the points `W.inCollar (0, x)`), whose level set at
`b` is the outgoing boundary (the points `W.outCollar (0, y)`), and whose critical points all lie
in the interior of `W` and are non-degenerate.

See more: juhasz-tqft-via-surgery p.11
See more: juhasz-tqft-via-surgery p.4
Convention: the two ends of the cobordism are the images of its collars at parameter zero; a critical point is a point where the differential vanishes, and it is non-degenerate when the Hessian in the preferred chart is a non-degenerate bilinear form, as in `Manifold.IsNondegenerateCriticalPointB`. -/
def IsElementaryCobordism (W : BordismB M N) : Prop :=
  ∃ (a b : ℝ) (f : W.carrier → ℝ), a < b ∧ ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ x, f x ∈ Set.Icc a b) ∧
    f ⁻¹' {a} = W.inCollar '' {p | p.1.1 0 = 0} ∧
    f ⁻¹' {b} = W.outCollar '' {p | p.1.1 0 = 0} ∧
    (∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x → (𝓡∂ (m + 1)).IsInteriorPoint x ∧
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ (m + 1)) f x) ∧
    {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x}.Subsingleton

end BordismB
