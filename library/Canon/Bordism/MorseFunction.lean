/-
Morse functions on a cobordism between closed oriented one-manifolds.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Morse

/-!
# Morse functions on a cobordism

Let `W` be an oriented cobordism from `S₀` to `S₁`, two closed oriented one-manifolds: a compact
oriented surface whose boundary is the union of the incoming end `S₀` and the outgoing end `S₁`.
A Morse function on the cobordism is a smooth function `f : W → [0, 1]` that vanishes exactly on
`S₀`, takes the value `1` exactly on `S₁`, and has only finitely many critical points, all of
them non-degenerate, with pairwise distinct critical values other than `0` and `1`.

## Main definition

* `BordismB.IsMorseFunction W f`: the real function `f` on the points of the cobordism `W` is a
  Morse function on the cobordism.
-/

open scoped Manifold ContDiff

namespace BordismB

/-- A real function `f` on the points of an oriented cobordism `W` from `S₀` to `S₁`, closed
oriented one-manifolds, is a **Morse function on the cobordism** (a Morse function adapted to
the cobordism) when

* `f` is smooth and takes its values in `[0, 1]`;
* the zero set of `f` is the incoming end `S₀` and the level set of `f` at `1` is the outgoing
  end `S₁`;
* `f` has only finitely many critical points, and each of them is non-degenerate;
* the critical values are pairwise distinct, and none of them is `0` or `1`.

See more: moore-segal-dbranes-ktheory-2d-tft p.68
See more: moore-segal-dbranes-ktheory-2d-tft p.69
See more: moore-segal-dbranes-ktheory-2d-tft p.68
Convention: a predicate on real functions on the points of `W`; the two ends of `W` are the images of its collars at parameter zero; the Hessian at a critical point is read in the preferred chart, as in `Manifold.IsNondegenerateCriticalPointB`. -/
def IsMorseFunction {S₀ S₁ : ClosedOrientedManifold 1} (W : BordismB S₀ S₁)
    (f : W.carrier → ℝ) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    f ⁻¹' {0} = W.inCollar '' {p | p.1.1 0 = 0} ∧
    f ⁻¹' {1} = W.outCollar '' {p | p.1.1 0 = 0} ∧
    {x | Manifold.IsCriticalPoint (𝓡∂ 2) f x}.Finite ∧
    (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f x →
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f x) ∧
    Set.InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ 2) f x} ∧
    ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f x → f x ≠ 0 ∧ f x ≠ 1

end BordismB
