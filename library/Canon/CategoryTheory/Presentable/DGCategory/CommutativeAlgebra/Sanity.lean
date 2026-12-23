import Canon.CategoryTheory.Presentable.DGCategory.CommutativeAlgebra
import Mathlib.Algebra.Homology.Single

/-!
# Checks of deformation retracts of complexes

A complex is homotopy equivalent to its deformation retracts.  So a complex retracts to zero by
deformation only if it is contractible, and an object that is not zero, in one degree, does not.
-/

namespace CochainComplex.DeformationRetractDataSanity

open CategoryTheory Limits

variable {V : Type*} [Category V] [Preadditive V] {K L : CochainComplex V ℤ}

/-- A complex is homotopy equivalent to its deformation retracts. -/
def homotopyEquiv (d : DeformationRetractData K L) : HomotopyEquiv K L where
  hom := d.proj
  inv := d.incl
  homotopyHomInvId := d.homotopy
  homotopyInvHomId := .ofEq d.incl_proj

/-- A complex retracts to zero by deformation if and only if it is contractible. -/
theorem nonempty_iff_of_isZero (hL : IsZero L) :
    Nonempty (DeformationRetractData K L) ↔ Nonempty (Homotopy (𝟙 K) 0) := by
  refine ⟨fun ⟨d⟩ => ⟨d.homotopy.symm.trans (.ofEq ?_)⟩, fun ⟨h⟩ => ⟨⟨0, 0, ?_, ?_⟩⟩⟩
  · rw [hL.eq_zero_of_tgt d.proj, zero_comp]
  · exact hL.eq_of_src _ _
  · exact (Homotopy.ofEq zero_comp).trans h.symm

/-- An object that is not zero, as a complex in one degree, does not retract to zero by deformation,
although zero is a retract of it. -/
theorem isEmpty_single [HasZeroObject V] {X : V} (hX : ¬ IsZero X) (n : ℤ) (hL : IsZero L) :
    IsEmpty (DeformationRetractData ((HomologicalComplex.single V (.up ℤ) n).obj X) L) := by
  rw [← not_nonempty_iff, nonempty_iff_of_isZero hL]
  rintro ⟨h⟩
  have e := h.comm n
  rw [dNext_eq h.hom (i' := n + 1) rfl, prevD_eq h.hom (j' := n - 1) (by simp),
    HomologicalComplex.single_obj_d, HomologicalComplex.single_obj_d, zero_comp, comp_zero,
    add_zero, HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero] at e
  exact hX (((IsZero.iff_id_eq_zero _).2 e).of_iso
    (HomologicalComplex.singleObjXSelf (.up ℤ) n X).symm)

end CochainComplex.DeformationRetractDataSanity
