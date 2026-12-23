/-
Preserving orientation, in the sense of a homotopy and in homology.
-/
import Canon.Knot.SolidTorusOrientation
import Canon.Published3.Manifold.LocalDegree
import Canon.Topology.OrientationPreserving.LocalDegree
import Canon.Topology.OrientationPreserving.TranslationOrientation

/-!
# Orientation and the local degree in homology

`IsOrientationPreservingAt g x` compares a map `g` of `ℝⁿ` with a translation by a homotopy on a
punctured ball around `x`.  In homology one gives `ℝⁿ` the orientation `μ` that is invariant under
translations and asks that `g_* μ_x = μ_(g x)`: the local degree of `g` at `x` is one.  The
statement below says that the two notions agree, and what this means for maps of the solid torus
into the `3`-sphere.

## Main statements

* `ComparisonTheorems.LocalDegree.preservesOrientation_iff_hasLocalDegree_one`.
-/

open AlgebraicTopology CategoryTheory Metric Set TopManifold

namespace ComparisonTheorems.LocalDegree

/-- **To preserve orientation is to have the local degree one in homology.**

1. Let `n ≥ 1`.  The group `H_n(ℝⁿ, ℝⁿ ∖ 0; ℤ)` is infinite cyclic, and for every open ball `B`
   about a point `x` the inclusion induces an isomorphism of `H_n(B, B ∖ x; ℤ)` to
   `H_n(ℝⁿ, ℝⁿ ∖ x; ℤ)`.  Fix a generator of the first group and orient `ℝⁿ` by its images `μ_z`
   under the translations by the points `z`.  Let `g` be a map of `ℝⁿ` to itself and `x` a point.
   * If `g` is continuous on an open ball about `x` and takes the value `g x` there only at `x`, it
     has exactly one local degree at `x`: the integer `d` with `g_* μ_x = d μ_(g x)`.
   * The map `g` preserves orientation at `x` (`IsOrientationPreservingAt`) if and only if its
     local degree at `x` is one.
2. Let `ν` be a map of the solid torus `S¹ × D²` into the `3`-sphere and `F` a radial extension of
   it: a map of `ℝ⁴` to itself with `F (r, θ, x, y) = r ν (exp (iθ), x + iy)` for `r > 0` and
   `x + iy` in the disc.  Then `ν` preserves orientation (`Knot.PreservesOrientation`) if and only
   if `F` has the local degree one at every point over the interior of the solid torus, that is,
   at every point `(r, θ, x, y)` with `r > 0` and `x² + y² < 1`.

Catalogue: qt-thm-w-std-bridge-1-8-preserves-orientation
First proved or stated (we believe): This library. -/
theorem preservesOrientation_iff_hasLocalDegree_one :
    (∀ n : ℕ, 1 ≤ n →
      Nonempty (relativeHomology ℤ (univ : Set (EuclideanSpace ℝ (Fin n))) {0}ᶜ (subset_univ _) n
        ≃ₗ[ℤ] ℤ) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r),
        IsIso (localHomologyMap ⟨Subtype.val, continuous_subtype_val⟩
          (⟨x, mem_ball_self hr⟩ : ball x r) x (fun _ h => Subtype.ext h) n)) ∧
      ∀ (μ : LocalOrientation ℤ n (EuclideanSpace ℝ (Fin n)) 0)
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
        (∀ r > 0, ContinuousOn g (ball x r) → (∀ y ∈ ball x r, y ≠ x → g y ≠ g x) →
          ∃! d : ℤ, Published3.HasLocalDegree (translationOrientation μ) (translationOrientation μ)
            g x d) ∧
        (IsOrientationPreservingAt g x ↔
          Published3.HasLocalDegree (translationOrientation μ) (translationOrientation μ) g x 1)) ∧
    ∀ (μ : LocalOrientation ℤ 4 (EuclideanSpace ℝ (Fin 4)) 0)
      (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      (∀ (r θ : ℝ) (w : closedBall (0 : ℂ) 1), 0 < r →
        F !₂[r, θ, (w : ℂ).re, (w : ℂ).im] =
          r • (ν (Circle.exp θ, w) : EuclideanSpace ℝ (Fin 4))) →
      (Knot.PreservesOrientation ν ↔ ∀ r θ x y : ℝ, 0 < r → x ^ 2 + y ^ 2 < 1 →
        Published3.HasLocalDegree (translationOrientation μ) (translationOrientation μ) F
          !₂[r, θ, x, y] 1) :=
  sorry

end ComparisonTheorems.LocalDegree
