/-
A Deligne category over a field gives one over every isomorphic field.
-/
import Canon.CategoryTheory.Monoidal.Semisimplification.Deligne

/-!
# Change of the field of a Deligne category

A Deligne category over `k` with parameter `e t'`, for an isomorphism of fields `e : k' ≃+* k`,
is one over `k'` with parameter `t'`: the category, its tensor structure and the object `V` are
unchanged, the scalars of `k'` act on morphisms through `e`, and the basis of partition diagrams
is the same family of morphisms (`Module.Basis.mapCoeffs`).

The model of the Deligne category is built for fields in `Type (max 1 w)`; it is moved to
`ℚ : Type` along `ULift.ringEquiv`.
-/

open CategoryTheory MonoidalCategory

universe w w' u

namespace CategoryTheory.DeligneCategory

/-- A Deligne category with parameter `e t'` over `k` gives one with parameter `t'` over the
isomorphic field `k'`. -/
theorem nonempty_of_ringEquiv {k : Type w} {k' : Type w'} [Field k] [Field k'] (e : k' ≃+* k)
    (t' : k') (h : Nonempty (DeligneCategory.{w, u} k (e t'))) :
    Nonempty (DeligneCategory.{w', u} k' t') := by
  obtain ⟨R⟩ := h
  let lin : Linear k' R.D :=
    { homModule := fun X Y => Module.compHom (X ⟶ Y) (e : k' →+* k)
      smul_comp := fun X Y Z r f g => Linear.smul_comp X Y Z (e r) f g
      comp_smul := fun X Y Z f r g => Linear.comp_smul X Y Z f (e r) g }
  have ml : MonoidalLinear k' R.D :=
    { whiskerLeft_smul := fun X Y Z r f => MonoidalLinear.whiskerLeft_smul X (e r) f
      smul_whiskerRight := fun r Y Z f X => MonoidalLinear.smul_whiskerRight (e r) f X }
  have hsmul : ∀ {X Y : R.D} (c : k') (x : X ⟶ Y), c • x = e c • x := fun _ _ => rfl
  exact ⟨{ D := R.D
           isIdempotentComplete := R.isIdempotentComplete
           V := R.V
           basis := fun n m => (R.basis n m).mapCoeffs e.symm fun c x => by
             rw [hsmul, e.apply_symm_apply]
           basis_comp := fun p q => by
             rw [Module.Basis.mapCoeffs_apply, Module.Basis.mapCoeffs_apply,
               Module.Basis.mapCoeffs_apply, R.basis_comp, hsmul, map_pow]
           whiskerLeft_basis := fun p => by
             rw [Module.Basis.mapCoeffs_apply, Module.Basis.mapCoeffs_apply, R.whiskerLeft_basis]
           whiskerRight_basis := fun p => by
             rw [Module.Basis.mapCoeffs_apply, Module.Basis.mapCoeffs_apply,
               R.whiskerRight_basis]
           braiding_basis := by rw [Module.Basis.mapCoeffs_apply, R.braiding_basis]
           coevaluation_basis := by rw [Module.Basis.mapCoeffs_apply, R.coevaluation_basis]
           evaluation_basis := by rw [Module.Basis.mapCoeffs_apply, R.evaluation_basis]
           retract := R.retract }⟩

end CategoryTheory.DeligneCategory
