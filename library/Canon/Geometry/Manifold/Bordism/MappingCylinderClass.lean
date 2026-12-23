/-
The cobordism of a diffeomorphism between closed manifolds.
-/
import Canon.Geometry.Manifold.Bordism.SmoothCobordism

/-!
# The cobordism of a diffeomorphism

A diffeomorphism `h : M → M'` of closed `n`-manifolds gives a cobordism `c_h` from `M` to `M'`:
the class, under equivalence of cobordisms, of the cylinder `M × [0, 1]` whose end `M × {0}` is
identified with `M` by `(x, 0) ↦ x` and whose end `M × {1}` is identified with `M'` by
`(x, 1) ↦ h x`.  The identity morphisms of the cobordism category are the classes `c_h` of the
identity maps.

## Main definitions

* `Manifold.SmoothCobordism.mappingCylinderClass h`: the class `c_h`, as the set of cobordisms
  from `M` to `M'` that a diffeomorphism from `M × [0, 1]` identifies with the cylinder.
-/

universe u

namespace Manifold

open scoped Manifold ContDiff unitInterval

namespace SmoothCobordism

variable {n : ℕ} {M M' : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M']

/-- The **cobordism `c_h` of a diffeomorphism** `h : M → M'`: the set of the cobordisms
`(W; V₀, V₁; h₀, h₁)` from `M` to `M'` for which a diffeomorphism `g : M × [0, 1] → W` carries
each `(x, 0)` to the point of `V₀` identified with `x` and each `(x, 1)` to the point of `V₁`
identified with `h x`.  Such a `g` is an equivalence of cobordisms from the cylinder
`(M × [0, 1]; M × {0}, M × {1}; p₀, h₁)`, with `p₀ (x, 0) = x` and `h₁ (x, 1) = h x`, so the set
is the equivalence class of that cylinder.

See more: juhasz-tqft-via-surgery p.9
See more: juhasz-tqft-via-surgery p.9
Convention: the class is a set of cobordisms, given by membership: `g` is a diffeomorphism to `W` from the product of `M` with the closed unit interval `0 ≤ t ≤ 1`, with `g (x, 0) = h₀⁻¹ x` and `g (x, 1) = h₁⁻¹ (h x)`; for `M` not compact it is empty. -/
def mappingCylinderClass (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M') : Set (SmoothCobordism n M M') :=
  {c | ∃ g : (M × I) ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), (𝓡 n).prod (𝓡∂ 1)⟯ c.W,
    ∀ x : M, g (x, 0) = c.h₀.symm x ∧ g (x, 1) = c.h₁.symm (h x)}

end SmoothCobordism

end Manifold
