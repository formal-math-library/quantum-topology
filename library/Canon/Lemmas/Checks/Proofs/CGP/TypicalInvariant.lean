/-
The renormalised invariant of closed ribbon graphs with an edge of typical colour.
-/
import Canon.CGP.RenormalizedInvariant.Proofs
import Canon.CGP.TypicalInvariant
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.FurtherTheory.SphereLinkCut

/-!
# The domain and the values of `F'` at a typical colour

In the source `F'` is a function on the coloured ribbon graphs `L` with at least one edge coloured
by a simple module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`: any such edge can be cut, and every cut gives the same
number `d(α) ⟨T⟩`.  `CGP.IsRenormalizedInvariant` is a relation between a closed diagram and a
number, and it asks for one cut.  It is shown here that it is the graph of the function of the
source, defined on these ribbon graphs and on no others, and that the number can be read off
every cut.

## Main results

* `Checks.TypicalInvariant.existsUnique_isRenormalizedInvariant_iff`: the domain of `F'`.
* `Checks.TypicalInvariant.isRenormalizedInvariant_iff_of_isotopic_closure`: the value of every cut.
-/

open CategoryTheory CGP FurtherTheory QuantumGroup QuantumGroup.UnrolledSl2 RibbonDiagramB
open WeightModuleB

namespace Checks.TypicalInvariant

variable {r : ℕ} [NeZero r]

/-- A closed diagram has at most one value of `F'`. -/
theorem eq_of_isRenormalizedInvariant
    {L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x y : ℂ} (hx : IsRenormalizedInvariant r L x) (hy : IsRenormalizedInvariant r L y) :
    x = y := by
  obtain ⟨hr, α, hα, hx⟩ := hx
  obtain ⟨-, β, hβ, hy⟩ := hy
  have hθ : TensorCat.IsRibbon (WeightModuleB.twist r) := isRibbon_of_ribbonSum _ ribbonSum_twist
  exact (renormalized_wellDefined_proved r hr).2 L L (IsotopicB.refl L) α β hα hβ x y
    ⟨hθ, typicalModule_smul_id_bijective (NeZero.pos r) α, hx⟩
    ⟨hθ, typicalModule_smul_id_bijective (NeZero.pos r) β, hy⟩

/-- **The value of every cut.**  Let the closed diagram `L` be isotopic to the closure of a graph
`T` with one incoming and one outgoing end, both coloured `V_α` with `α` in `(ℂ ∖ ℤ) ∪ rℤ`, and let
`F(T) = c Id`.  Then `F'(L) = d(α) c`, and no other number. -/
theorem isRenormalizedInvariant_iff_of_isotopic_closure (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    {L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))} (hT : IsotopicB (closure T) L) {c : ℂ}
    (hc : eval (WeightModuleB.twist r) T = c • 𝟙 (typicalModule r α)) (x : ℂ) :
    IsRenormalizedInvariant r L x ↔ x = modifiedDim r α * c := by
  have h : IsRenormalizedInvariant r L (modifiedDim r α * c) := ⟨hr, α, hα, T, c, hT, hc, rfl⟩
  exact ⟨fun hx => eq_of_isRenormalizedInvariant hx h, fun hx => hx ▸ h⟩

/-- **The domain of `F'`.**  For `r ≥ 2` a closed diagram has one and only one value of `F'` exactly
when one of its edges is coloured by a module `V_α` with `α` in `(ℂ ∖ ℤ) ∪ rℤ`. -/
theorem existsUnique_isRenormalizedInvariant_iff (hr : 2 ≤ r)
    (L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (∃! x : ℂ, IsRenormalizedInvariant r L x) ↔
      ∃ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) ∧ typicalModule r α ∈ strandColours L := by
  constructor
  · rintro ⟨x, ⟨-, α, hα, T, c, hT, -, -⟩, -⟩
    exact ⟨α, hα, hT.strandColours_eq ▸ mem_strandColours_closure T⟩
  · rintro ⟨α, hα, hL⟩
    obtain ⟨V, ⟨β, hβ, rfl⟩, T, hT⟩ := exists_closure_isotopic_of_mem_strandColours
      (I := fun V => ∃ β : ℂ, ((∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r) ∧ typicalModule r β = V)
      L hL ⟨α, hα, rfl⟩
    obtain ⟨c, hc⟩ := (typicalModule_smul_id_bijective (NeZero.pos r) β).2
      (eval (WeightModuleB.twist r) T)
    have h := isRenormalizedInvariant_iff_of_isotopic_closure hr hβ hT hc.symm
    exact ⟨modifiedDim r β * c, (h _).2 rfl, fun y hy => (h y).1 hy⟩

end Checks.TypicalInvariant
