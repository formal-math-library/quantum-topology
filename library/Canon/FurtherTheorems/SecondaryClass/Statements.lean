/-
The values of the secondary class at the separating twists: statement.
-/
import Canon.GroupTheory.ConjInvariantHom
import Canon.FurtherTheorems.SecondaryClass

/-!
# The values of the secondary class: statement

* `FurtherTheorems.SecondaryClass.separatingTwist_values`: Morita's theorem that the secondary class
  `d₁` is `h(g - h)` at the twist about a separating curve of type `(h, g - h)`, up to a constant,
  and that these values characterise it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SecondaryClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) {g : ℕ}

/-- **The secondary class has the value `h(g - h)` at the separating twists.**  Let `S` be a closed
oriented surface of genus `g ≥ 2`, `ℳ_g` its mapping class group and `𝒦_g` its Johnson kernel.  The
secondary class `d₁ : 𝒦_g → ℤ` of the first Mumford–Morita–Miller class exists and is invariant
under `ℳ_g`.  There is a constant `C ≠ 0` such that `d₁` takes the value `C h(g - h)` at the Dehn
twist about every separating curve of type `(h, g - h)`.  Among the `ℳ_g`-invariant homomorphisms
from `𝒦_g` to `ℤ` these values characterise `d₁` up to a non-zero constant: one that has them, for a
non-zero constant of its own, has a non-zero multiple in common with `d₁`.

Catalogue: qt-thm-w-part-morita-casson-johnson-3
See more: mss-torelli-group-johnson p.2
Convention: `g ≥ 2`, the range that p.2 gives for `d₁`; in genus 0 and 1 the Johnson kernel is trivial. -/
theorem separatingTwist_values (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) :
    (∃ d₁, IsSecondaryClass o d₁) ∧
    ∀ d₁, IsSecondaryClass o d₁ →
      d₁ ∈ (Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ) ∧
      (∃ C : ℚ, C ≠ 0 ∧ ∀ h ≤ g, ∀ (c : Set S) (a : Surface.separatingTwistSubgroup o),
        Surface.IsSeparatingCurveOfType c h (g - h) → Surface.IsPositiveDehnTwist o ∅ c a →
          ((Multiplicative.toAdd (d₁ a) : ℤ) : ℚ) = C * (h * (g - h))) ∧
      ∀ f ∈ (Surface.separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ),
        (∃ C : ℚ, C ≠ 0 ∧ ∀ h ≤ g, ∀ (c : Set S) (a : Surface.separatingTwistSubgroup o),
          Surface.IsSeparatingCurveOfType c h (g - h) → Surface.IsPositiveDehnTwist o ∅ c a →
            ((Multiplicative.toAdd (f a) : ℤ) : ℚ) = C * (h * (g - h))) →
        ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ f ^ m = d₁ ^ n :=
  sorry

end FurtherTheorems.SecondaryClass

end
