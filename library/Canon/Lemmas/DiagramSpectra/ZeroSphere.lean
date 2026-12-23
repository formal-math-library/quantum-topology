import Canon.Lemmas.DiagramSpectra.FinitePointed
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents

/-!
# The product of the zero sphere

`S⁰ ∧ S⁰ → S⁰` sends the pair of non-base points to the non-base point.
-/

open CategoryTheory KTop KTopStar Topology OnePoint

noncomputable section

namespace DiagramSpectraModels

/-- The product `S⁰ ∧ S⁰ → S⁰`. -/
def zeroSphereMul : smash S0.{0} S0.{0} ⟶ S0.{0} :=
  pointedMul (fun x y => y.elim ∞ fun _ => x) (fun y => elim_same _ y) fun _ => rfl

end DiagramSpectraModels

end
