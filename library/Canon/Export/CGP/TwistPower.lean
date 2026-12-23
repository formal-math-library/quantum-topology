import Canon.RibbonDiagram.Basic

/-!
# Powers of the full twist of a row of strands

## Main definitions

* `Export.twistPower`: the `n`-fold full twist of a row of ends as a ribbon diagram.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The `n`-fold full twist of the row `A` of coloured ends, as an expression in elementary
graphs: `n` copies of the full twist of the whole row, one above another, for `n ≥ 0`, and `-n`
copies of the inverse full twist for `n < 0`; the straight strands for `n = 0`.

See more: standard textbooks
Convention: positive means the full twist `RibbonDiagramB.twist` of the row as one band, the right-handed one. -/
def twistPower (A : FreeMonoidalCategory (C × Bool)) (n : ℤ) : RibbonDiagramB C A A :=
  if 0 ≤ n then (fun D => D.comp (RibbonDiagramB.twist A))^[n.natAbs] (RibbonDiagramB.id A)
  else (fun D => D.comp (RibbonDiagramB.twistInv A))^[n.natAbs] (RibbonDiagramB.id A)

end Export
