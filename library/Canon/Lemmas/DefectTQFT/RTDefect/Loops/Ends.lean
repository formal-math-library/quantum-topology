/-
Strands that start or end at an object of a row.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Visits

/-!
# Strands that start or end in a row

A strand from the left that is joined to an object of a row does not return.  A strand can also
start at an object: it is one end of a short strand, whose other end is joined to the object.

## Main definitions

* `DefectTQFT.RTDefect.absorb γ`: a strand is joined to an object by `γ`.
* `DefectTQFT.RTDefect.emit t γ`: a strand starts at an object.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

/-- A strand is joined to an object by the family `γ` of actions. -/
def absorb (γ : ∀ X : C, A ⊗ X ⟶ X) (X : C) : A ⊗ X ⟶ 𝟙_ C ⊗ X :=
  γ X ≫ (λ_ X).inv

/-- A strand starts at an object: the other end of `t` is joined to it. -/
def emit (t : 𝟙_ C ⟶ A ⊗ A) (γ : ∀ X : C, A ⊗ X ⟶ X) (X : C) : 𝟙_ C ⊗ X ⟶ A ⊗ X :=
  t ▷ X ≫ (α_ A A X).hom ≫ A ◁ γ X

end DefectTQFT.RTDefect
