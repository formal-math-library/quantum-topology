/-
Adjoint isomorphism classes of 1-morphisms of a bicategory.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.AdjointsUpToEquivalence
import Canon.StatementNotions.HomotopyOneCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjointness in the homotopy category of a bicategory

* `StatementNotions.HomotopyOneCategory.IsLeftAdjointTo φ ψ`: two isomorphism classes of 1-morphisms
  are adjoint.
* `StatementNotions.HomotopyOneCategory.isLeftAdjointTo_homMk_iff`: this does not depend on the
  representatives.
* `StatementNotions.HomotopyOneCategory.exists_equivalence`: isomorphisms are classes of equivalences.
-/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions.HomotopyOneCategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The isomorphism class `φ` consists of left adjoints of the members of the class `ψ`. -/
def IsLeftAdjointTo {a b : HomotopyOneCategory B} (φ : a ⟶ b) (ψ : b ⟶ a) : Prop :=
  ∃ (f : a.as ⟶ b.as) (g : b.as ⟶ a.as), homMk f = φ ∧ homMk g = ψ ∧ Nonempty (f ⊣ g)

/-- Adjointness does not depend on the representatives. -/
theorem isLeftAdjointTo_homMk_iff {a b : B} {f : a ⟶ b} {g : b ⟶ a} :
    IsLeftAdjointTo (homMk f) (homMk g) ↔ Nonempty (f ⊣ g) := by
  refine ⟨?_, fun h => ⟨f, g, rfl, rfl, h⟩⟩
  rintro ⟨f', g', hf, hg, ⟨adj⟩⟩
  obtain ⟨i⟩ := homMk_eq_iff.1 hf
  obtain ⟨j⟩ := homMk_eq_iff.1 hg
  exact adj.nonempty_congr i j

variable {a b c : HomotopyOneCategory B}

/-- An isomorphism of the homotopy category is the class of an equivalence. -/
theorem exists_equivalence (i : a ≅ b) :
    ∃ e : a.as ≌ b.as, homMk e.hom = i.hom ∧ homMk e.inv = i.inv := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep i.hom
  obtain ⟨g, hg⟩ := Quotient.exists_rep i.inv
  obtain ⟨η⟩ := homMk_eq_iff.1 ((congrArg₂ (· ≫ ·) hf hg).trans i.hom_inv_id)
  obtain ⟨ε⟩ := homMk_eq_iff.1 ((congrArg₂ (· ≫ ·) hg hf).trans i.inv_hom_id)
  exact ⟨Equivalence.mkOfAdjointifyCounit η.symm ε, hf, hg⟩

/-- Inverse classes are adjoint. -/
theorem isLeftAdjointTo_inv (i : a ≅ b) : IsLeftAdjointTo i.hom i.inv := by
  obtain ⟨e, hf, hg⟩ := exists_equivalence i
  exact ⟨e.hom, e.inv, hf, hg,
    ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩

/-- Composites of adjoint classes are adjoint. -/
theorem IsLeftAdjointTo.comp {φ : a ⟶ b} {φ' : b ⟶ a} {ψ : b ⟶ c} {ψ' : c ⟶ b}
    (h : IsLeftAdjointTo φ φ') (h' : IsLeftAdjointTo ψ ψ') :
    IsLeftAdjointTo (φ ≫ ψ) (ψ' ≫ φ') := by
  obtain ⟨f, f', rfl, rfl, ⟨adj⟩⟩ := h
  obtain ⟨g, g', rfl, rfl, ⟨adj'⟩⟩ := h'
  exact ⟨f ≫ g, g' ≫ f', rfl, rfl, ⟨adj.comp adj'⟩⟩

/-- A class has at most one right adjoint class. -/
theorem IsLeftAdjointTo.right_unique {φ : a ⟶ b} {ψ ψ' : b ⟶ a} (h : IsLeftAdjointTo φ ψ)
    (h' : IsLeftAdjointTo φ ψ') : ψ = ψ' := by
  obtain ⟨f, g, rfl, rfl, ⟨adj⟩⟩ := h
  obtain ⟨f', g', hf, rfl, ⟨adj'⟩⟩ := h'
  obtain ⟨i⟩ := homMk_eq_iff.1 hf
  exact homMk_eq_iff.2 ⟨conjugateIsoEquiv adj adj' i⟩

/-- A class has at most one left adjoint class. -/
theorem IsLeftAdjointTo.left_unique {φ φ' : a ⟶ b} {ψ : b ⟶ a} (h : IsLeftAdjointTo φ ψ)
    (h' : IsLeftAdjointTo φ' ψ) : φ = φ' := by
  obtain ⟨f, g, rfl, rfl, ⟨adj⟩⟩ := h
  obtain ⟨f', g', rfl, hg, ⟨adj'⟩⟩ := h'
  obtain ⟨i⟩ := homMk_eq_iff.1 hg
  exact homMk_eq_iff.2 ⟨(conjugateIsoEquiv adj' adj).symm i⟩

end StatementNotions.HomotopyOneCategory
