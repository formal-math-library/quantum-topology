/-
The standard closed sentences of the generators of the ribbon presentation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation

/-!
# Standard closed sentences

For a list of numbers `hs` the standard closed sentence composes, over the entries `h` of the
list, the sentences `e ∘ T^h ∘ u` from the empty word to itself, where `T = m ∘ Δ`; its values
are the closed surfaces with one component of genus `h` for each entry.

## Main definitions

* `BordismPresentation.Generation.handles h`: the composite of `h` copies of `T = m ∘ Δ`.
* `BordismPresentation.Generation.closedComponentSentence h`: the sentence `e ∘ T^h ∘ u`.
* `BordismPresentation.Generation.closedStandard hs`: the composite over the list.
-/

universe u

open CategoryTheory Bicategory RibbonGen₁

namespace BordismPresentation.Generation

/-- The composite of `h` handles `T = m ∘ Δ` on the circle. -/
def handles : ℕ → BinarySentence RibbonGen₁.{u} A A
  | 0 => .id A
  | h + 1 => (handles h).comp (m.comp Δ)

/-- The closed component with `h` handles, `e ∘ T^h ∘ u`. -/
def closedComponentSentence (h : ℕ) : BinarySentence RibbonGen₁.{u} .unit .unit :=
  (e.comp (handles h)).comp RibbonGen₁.u

/-- The standard closed sentence of a list of numbers of handles: the composite of its closed
components, the first entry being applied first. -/
def closedStandard : List ℕ → BinarySentence RibbonGen₁.{u} .unit .unit
  | [] => .id .unit
  | h :: hs => (closedStandard hs).comp (closedComponentSentence h)

end BordismPresentation.Generation
