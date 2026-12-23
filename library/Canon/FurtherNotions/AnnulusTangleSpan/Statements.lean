/-
The closures of oriented tangles and the closures of braids span the same submodule of the skein of
the annulus.
-/
import Canon.Homfly.AnnulusClosure
import Canon.Homfly.AnnulusClosure.PermutationBraid
import Canon.Homfly.AnnulusClosure.Tangle

/-!
# Closures of tangles are combinations of closures of braids

* `ComparisonTheorems.AnnulusClosure.map_tangleClosureSpan`: the two descriptions of `C^(n)` agree.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Homfly.Annulus

/-- The submodule `C^(n)` of the skein `C` of the annulus, over any commutative ring `R` with units
`x`, `v` and an element `z`, is spanned by the closures of braids on `n` strands. Here `C` has the
relation `x⁻¹ D₊ - x D₋ = z D₀`, the value `x v⁻¹` of a positive curl and the value `δ` of a
null-homotopic circle, with `z δ = v⁻¹ - v`, and `C^(n)` is the span of the closures of all
oriented `n`-tangles, with or without closed components. The closures of the `n!` positive
permutation braids span it already.

Catalogue: qt-thm-w-std-bridge-2-11-closure-span
First proved or stated (we believe): Morton and Traczyk (1990), Knots and algebras. -/
theorem map_tangleClosureSpan (R : Type*) [CommRing R] (x v : Rˣ) (z : R) (n : ℕ) :
    (∀ δ : R, z * δ = ↑v⁻¹ - v →
      (tangleClosureSpan x v z n).map (circleRelations x v z δ).mkQ =
        (closureSpan x v z n).map (circleRelations x v z δ).mkQ) ∧
      closureSpan x v z n = Submodule.span R (Set.range fun π : Equiv.Perm (Fin n) =>
        braidClosure x v z (positivePermutationBraid π)) := sorry

end ComparisonTheorems.AnnulusClosure
