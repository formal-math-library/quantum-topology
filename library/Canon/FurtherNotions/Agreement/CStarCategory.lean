import Canon.TensorCat.CStarPositive
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# C*-categories by the formula for the norm

In a C*-category the norm of a morphism `f` can be read off from the composition and the dagger:
its square is the largest absolute value of a number `z` for which `f† ∘ f - z` is not invertible.
Some authors define C*-categories by this formula, others, as `TensorCat.IsCStarCategory` does,
by the laws of the norm.

## Main definitions

* `FurtherNotions.cstarENorm f`: the value of the formula at the morphism `f`, in `[0, ∞]`.
* `FurtherNotions.IsSpectralCStarCategory C`: every `f† ∘ f` is positive and the formula defines
  complete norms with the laws of a C*-category.
-/

universe v u

open CategoryTheory TensorCat TensorCat.DaggerCategory Filter Topology
open scoped ENNReal

namespace FurtherNotions

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The norm of a morphism `f` by the formula for C*-categories, with values in `[0, ∞]`: the square
root of the spectral radius of `f† ∘ f`, which is the supremum of `|z|` over the complex numbers `z`
for which `f† ∘ f - z` is not invertible. -/
noncomputable def cstarENorm {X Y : C} (f : X ⟶ Y) : ℝ≥0∞ :=
  spectralRadius ℂ (End.of (f ≫ dagger f)) ^ (1 / 2 : ℝ)

variable (C) in
/-- A dagger category over `ℂ` is a **C*-category** in terms of the formula for the norm when
every `f† ∘ f` is of the form `g† ∘ g` for an endomorphism `g` of the source of `f`, and
`cstarENorm` is a complete norm on the spaces of morphisms, with `‖g ∘ f‖ ≤ ‖g‖ ‖f‖` and
`‖f† ∘ f‖ = ‖f‖²`.

See more: reutter-uniqueness-unitary-structure p.6
Convention: the printed formula, as we read it, is without the square root that our formal statement uses; without it no non-zero object has a homogeneous norm on its endomorphisms. -/
structure IsSpectralCStarCategory : Prop where
  cstarPositive : IsCStarPositive C
  ne_top {X Y : C} (f : X ⟶ Y) : cstarENorm f ≠ ∞
  eq_zero {X Y : C} (f : X ⟶ Y) (hf : cstarENorm f = 0) : f = 0
  add_le {X Y : C} (f g : X ⟶ Y) : cstarENorm (f + g) ≤ cstarENorm f + cstarENorm g
  smul {X Y : C} (z : ℂ) (f : X ⟶ Y) : cstarENorm (z • f) = ‖z‖ₑ * cstarENorm f
  complete {X Y : C} (u : ℕ → (X ⟶ Y))
    (hu : ∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, cstarENorm (u p - u q) < ε) :
    ∃ f, Tendsto (fun n => cstarENorm (u n - f)) atTop (𝓝 0)
  comp_le {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cstarENorm (f ≫ g) ≤ cstarENorm f * cstarENorm g
  comp_dagger_self {X Y : C} (f : X ⟶ Y) : cstarENorm (f ≫ dagger f) = cstarENorm f ^ 2

end FurtherNotions
