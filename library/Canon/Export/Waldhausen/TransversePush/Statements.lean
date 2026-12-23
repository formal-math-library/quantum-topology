/-
A small isotopy making two zero sets transverse: statement.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Making two zero sets transverse by a small isotopy
-/

open Function
open scoped Manifold ContDiff

namespace Export

/-- Let `N` be a smooth 3-manifold without boundary, `f, g : N → ℝ` smooth, `K` compact and `W`
open. Suppose that every `x ∈ K` with `f x = g x = 0` at which the differential of `(f, g)` is
not surjective lies in `W` and has `df_x ≠ 0` and `dg_x ≠ 0`. Then there are a compact `L ⊆ W`
and diffeomorphisms `e t` of `N`, jointly continuous in `(t, x)`, with `e 0 = id` and each fixing
all points outside `L`, such that arbitrarily small `t` make `y ↦ (f y, g (e t y))` submersive at
every point `x ∈ K` with `f x = 0 = g (e t x)`: on `K` the zero set of `f` is transverse to the
zero set of `g` moved by `(e t)⁻¹`.

Catalogue: qt-thm-w-export-exists-transverse-push -/
theorem exists_transverse_push {N : Type} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {f g : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {K W : Set N} (hK : IsCompact K) (hW : IsOpen W)
    (hbad : ∀ x ∈ K, f x = 0 → g x = 0 →
      ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) →
        x ∈ W ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) :
    ∃ (L : Set N) (e : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), IsCompact L ∧ L ⊆ W ∧
      (∀ t, ∀ x ∉ L, e t x = x) ∧ (Continuous fun p : ℝ × N => e p.1 p.2) ∧
      (∀ x, e 0 x = x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, |t| < ε ∧ ∀ x ∈ K, f x = 0 → g (e t x) = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g (e t y))) x) :=
  sorry

end Export
