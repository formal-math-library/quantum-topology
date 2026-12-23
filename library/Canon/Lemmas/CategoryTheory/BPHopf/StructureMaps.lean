/-
A BP Hopf algebra is determined by its eight structure morphisms.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.StructureMaps

/-!
# The structure morphisms of a BP Hopf algebra

## Main results

* `CategoryTheory.BPHopfObj.HasStructureMaps.unique`: two BP Hopf algebras on one object with the
  same product, unit, coproduct, counit, antipode, ribbon morphism, integral form and integral
  element are equal.
-/

universe v u

namespace CategoryTheory.BPHopfObj

open MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- **The eight structure morphisms determine a BP Hopf algebra**: the axioms give the inverse
antipode, the inverse ribbon morphism and the copairing. -/
theorem HasStructureMaps.unique {H H' : BPHopfObj X} {mul : X ⊗ X ⟶ X} {unit : 𝟙_ C ⟶ X}
    {comul : X ⟶ X ⊗ X} {counit : X ⟶ 𝟙_ C} {antipode ribbon : X ⟶ X} {integral : X ⟶ 𝟙_ C}
    {cointegral : 𝟙_ C ⟶ X}
    (h : H.HasStructureMaps mul unit comul counit antipode ribbon integral cointegral)
    (h' : H'.HasStructureMaps mul unit comul counit antipode ribbon integral cointegral) :
    H = H' := by
  rcases H with @⟨@⟨@⟨@⟨e, m, _, _, _⟩, @⟨c, d, _, _, _⟩, _, _, _, _⟩, s, _, _⟩, s', hs, _, i, l, r,
    p, _, _, _, _, _, _, _, _, hp, _, _, _⟩
  rcases H' with @⟨@⟨@⟨@⟨e', m', _, _, _⟩, @⟨c', d', _, _, _⟩, _, _, _, _⟩, t, _, _⟩, t', _, ht, i',
    l', r', p', _, _, _, _, _, _, _, _, hp', _, _, _⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆', h₇', h₈'⟩ := h'
  obtain rfl : m = m' := h₁.trans h₁'.symm
  obtain rfl : e = e' := h₂.trans h₂'.symm
  obtain rfl : d = d' := h₃.trans h₃'.symm
  obtain rfl : c = c' := h₄.trans h₄'.symm
  obtain rfl : s = t := h₅.trans h₅'.symm
  obtain rfl : r = r' := Iso.ext (h₆.trans h₆'.symm)
  obtain rfl : i = i' := h₇.trans h₇'.symm
  obtain rfl : l = l' := h₈.trans h₈'.symm
  obtain rfl : s' = t' := by
    rw [← Category.id_comp s', ← ht, Category.assoc, hs, Category.comp_id]
  obtain rfl : p = p' := hp.trans hp'.symm
  rfl

end CategoryTheory.BPHopfObj
