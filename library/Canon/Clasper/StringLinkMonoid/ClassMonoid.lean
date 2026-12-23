/-
The monoid of the classes of vertical string links.
-/
import Canon.Clasper.StringLinkMonoid.Classes

/-!
# The monoid of the classes of vertical string links

The set of the classes of vertical string links carries the structure
`Clasper.StringLinkClass.monoid`: the product of two classes is the class of a stack, and the unit
is the class of the trivial string link.
-/

open Clasper

noncomputable section

namespace ComparisonTheorems.StringLinkMonoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

/-- The classes of vertical string links form a monoid under stacking. -/
instance : Monoid (VerticalClass I x) := StringLinkClass.monoid

end ComparisonTheorems.StringLinkMonoid
