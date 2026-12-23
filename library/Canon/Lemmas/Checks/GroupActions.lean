/-
Group actions on a monoidal category as monoidal functors.
-/
import Canon.Lemmas.TensorCat.GroupAction

/-!
# Group actions on a monoidal category as monoidal functors

Etingof, Gelaki, Nikshych and Ostrik define an action of a group `G` on a monoidal category `C` as a
monoidal functor from the elements of `G` to the monoidal autoequivalences of `C` (Definition
2.7.1).  Mathlib's monoidal functors from the elements of a monoid to the endofunctors of `C` are
its shifts, `CategoryTheory.HasShift`.  The structure `TensorCat.GroupAction` is a shift of `C` by
the opposite group, because the tensor product of endofunctors in Mathlib applies the left one
first, whose functors and comparisons are monoidal.  That the functors are equivalences follows.

* `Checks.GroupActions.ofShift`: the action of a shift.
* `Checks.GroupActions.exists_ofShift_eq`: every action is of this form.
-/

universe w v u

namespace Checks.GroupActions

open CategoryTheory MonoidalCategory TensorCat MulOpposite

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A shift of a monoidal category by the opposite of a group is an action of the group when its
functors and comparisons are monoidal. -/
noncomputable def ofShift [HasShift C (Additive Gᵐᵒᵖ)]
    (m : ∀ a : Additive Gᵐᵒᵖ, (shiftFunctor C a).Monoidal)
    (hm : ∀ a b : Additive Gᵐᵒᵖ, NatTrans.IsMonoidal (shiftFunctorAdd C a b).inv) :
    GroupAction G C where
  F g := shiftFunctor C (Additive.ofMul (op g))
  monoidal g := m _
  isEquivalence g := inferInstance
  γ g h := (shiftFunctorAdd C (Additive.ofMul (op h)) (Additive.ofMul (op g))).symm
  γ_monoidal g h := hm _ _
  assoc g h k X := by
    have h' := shiftFunctorAdd_assoc_inv_app (C := C) (Additive.ofMul (op k))
      (Additive.ofMul (op h)) (Additive.ofMul (op g)) X
    rw [shiftFunctorAdd'] at h'
    simp only [Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app] at h'
    rw [← Category.assoc] at h'
    refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom _) h')).trans ?_).symm
    simp

/-- Every action of a group on a monoidal category is given by such a shift. -/
theorem exists_ofShift_eq (T : GroupAction G C) :
    ∃ (_ : HasShift C (Additive Gᵐᵒᵖ)) (m : ∀ a : Additive Gᵐᵒᵖ, (shiftFunctor C a).Monoidal)
      (hm : ∀ a b : Additive Gᵐᵒᵖ, NatTrans.IsMonoidal (shiftFunctorAdd C a b).inv),
      ofShift m hm = T :=
  ⟨hasShiftMk C _ T.shiftMkCore, fun a ↦ T.monoidal a.toMul.unop,
    fun _ _ ↦ T.γ_monoidal _ _, rfl⟩

end Checks.GroupActions
