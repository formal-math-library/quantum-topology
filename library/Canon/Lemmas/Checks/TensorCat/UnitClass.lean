/-
The class of the unit object among the simple objects of a fusion category.
-/
import Canon.Lemmas.TensorCat.FusionRules

/-!
# The class of the unit object

The simple objects of a fusion category model the anyons of a physical system, and the unit object
is the one that can be attached to any anyon without changing it (Rowell and Wang, *Mathematics of
topological quantum computing*, Section 2.4.1). This property determines the class of the unit
object in `O(C)`.

* `Checks.UnitClass.eq_unit_iff`: the class of the unit object is the only class `a` with
  `a ⊗ b ≅ b` for all classes `b`.
-/

universe w v u

namespace Checks.UnitClass

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The class of the unit object is the only class of simple objects that can be attached to every
simple object without changing it. -/
theorem eq_unit_iff (a : SimpleClass C) :
    a = SimpleClass.unit k C ↔ ∀ b : SimpleClass C, Nonempty (a.out ⊗ b.out ≅ b.out) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  constructor
  · rintro rfl b
    exact ⟨whiskerRightIso e b.out ≪≫ λ_ b.out⟩
  · intro h
    obtain ⟨f⟩ := h (SimpleClass.unit k C)
    exact SimpleClass.eq_of_nonempty_out_iso
      ⟨(ρ_ a.out).symm ≪≫ whiskerLeftIso a.out e.symm ≪≫ f⟩

end Checks.UnitClass
