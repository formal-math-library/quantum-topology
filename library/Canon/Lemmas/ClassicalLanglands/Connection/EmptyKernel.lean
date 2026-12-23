import Canon.ClassicalLanglands.ConnectionAlong
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Connections on an empty product

If `X × S` is empty, then the zero module on it is a line bundle, and it has a connection.

## Main results

* `ClassicalLanglands.emptyKernel`: the connection.
* `ClassicalLanglands.isZero_of_isEmpty`: modules on an empty scheme are zero.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory DerivedGeometry Limits
  MonoidalCategory

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

/-- There are no functions on an empty scheme but zero. -/
theorem subsingleton_sections_of_isEmpty {Z : Scheme.{u}} [IsEmpty Z] (V : Z.Opens) :
    Subsingleton Γ(Z, V) := by
  obtain rfl : V = ⊥ := Subsingleton.elim _ _
  infer_instance

/-- Modules on an empty scheme are zero. -/
theorem isZero_of_isEmpty {Z : Scheme.{u}} [IsEmpty Z] (P : Z.Modules) : IsZero P :=
  (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun _ =>
      have := subsingleton_sections_of_isEmpty V.unop
      have := Module.subsingleton Γ(Z, V.unop) Γ(P, V.unop)
      Subsingleton.elim (α := Γ(P, V.unop)) _ _)))

variable {k : Type u} [CommRing k] {X S : Over (Spec (CommRingCat.of k))}

/-- Every module on an empty product has the zero connection. -/
def emptyKernel [IsEmpty (X ⊗ S).left] (P : (X ⊗ S).left.Modules) :
    ConnectionAlong (fst X S) (snd X S) P where
  isPullback := IsPullback.of_hasPullback _ _
  act _ := 0
  act_map _ _ _ _ := map_zero _
  act_restrict _ _ _ _ := rfl
  act_smul _ _ _ _ := (smul_zero _).symm
  act_leibniz {_ V} _ _ _ s := by
    have := subsingleton_sections_of_isEmpty V
    exact (Module.subsingleton Γ((X ⊗ S).left, V) Γ(P, V)).elim _ _
  act_const _ _ _ _ _ := (smul_zero _).symm
  act_lie _ _ _ _ := (sub_zero 0).symm

end ClassicalLanglands

end
