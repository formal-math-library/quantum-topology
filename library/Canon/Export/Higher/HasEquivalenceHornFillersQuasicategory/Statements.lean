import Canon.Export.Higher.EquivalenceHornFillers
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Special outer horns in quasicategories
-/

universe u

namespace Export

/-- In a quasicategory every horn `Λ[n, 0]`, `n ≥ 2`, whose edge `0 → 1` is an equivalence
has a filler.

Catalogue: qt-thm-w-export-hasequivalencehornfillers -/
theorem hasEquivalenceHornFillers (S : SSet.{u}) [SSet.Quasicategory S] :
    HasLeftEquivalenceHornFillers S :=
  sorry

end Export
