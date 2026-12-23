/-
The double delooping of `ℤ/4` with an associator whose unit and counit are not zero.
-/
import Canon.Lemmas.Bicategory.DeloopFourBase

/-!
# Associators with non-zero units

`DeloopFour.shiftedAssociator t` has the tensor product and the associator of
`DeloopFour.tensorAssociator`, but the chosen adjunction data of the associator are shifted: the
components of the unit `1 ≅ a ≫ a•` have the value `t` and those of the counit `a• ≫ a ≅ 1` the
value `-t`. Constructions that use the inverse of the associator see `t`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- The tensor product of `Deloop` and its associator, with unit `t` and counit `-t`. -/
def shiftedAssociator (t : ZMod 4) : TensorAssociator Deloop :=
  ⟨tensor, Equivalence.mkOfAdjointifyCounit (f := tensorAssociator.associator.hom)
    (g := tensorAssociator.associator.inv)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf t) fun {a b} f => by
      obtain ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ := a
      obtain ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ := b
      obtain ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ := f
      revert t
      decide +kernel)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)⟩

/-- The unit of `Deloop` over `shiftedAssociator t`, with zero unitors. -/
def shiftedUnit (t : ZMod 4) : TensorUnit (shiftedAssociator t) :=
  ⟨pt, trivEquiv _ _ (fun η => zero_add (val η)) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun η => add_zero (val η)) (fun _ => rfl) fun _ _ => rfl⟩

/-- The unit of the associator of `shiftedAssociator t` has the value `t`, its counit `-t`. -/
theorem shiftedAssociator_unit_counit (t : ZMod 4) :
    val ((shiftedAssociator t).assocUnitIso pt pt pt).hom = t ∧
      val ((shiftedAssociator t).assocCounitIso pt pt pt).hom = -t := by
  revert t
  decide +kernel

end CategoryTheory.Bicategory.DeloopFour
