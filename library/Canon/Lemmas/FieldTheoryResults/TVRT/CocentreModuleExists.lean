/-
The objects with a twisted half-braiding as a module category over the centre.
-/
import Canon.Lemmas.TensorCat.Shimizu.CentreExact
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreAction

/-!
# The cocentre is a module category over the centre

* `FieldTheoryResults.TVRT.isModuleCategory_cocentre_of_isLocallyFinite`: with the action by tensoring, the
  objects with a twisted half-braiding form a module category over the centre.
-/

noncomputable section

namespace FieldTheoryResults.TVRT

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open TensorCat.DrinfeldCocenter (ofRigid forget)

attribute [local instance] cocentrePreadditive cocentreLinear centreAction

section Module

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

omit [RigidCategory C] in
/-- The action of the centre on twisted half-braidings is bilinear. -/
theorem actionLinear_cocentre [RightRigidCategory C] :
    ActionLinear k (DrinfeldCenter C) (ofRigid C) where
  add_actionHomLeft _ _ _ := cocentre_hom_ext (MonoidalPreadditive.add_whiskerRight ..)
  actionHomRight_add _ _ _ _ _ := cocentre_hom_ext (MonoidalPreadditive.whiskerLeft_add ..)
  smul_actionHomLeft _ _ _ _ _ := cocentre_hom_ext (MonoidalLinear.smul_whiskerRight ..)
  actionHomRight_smul _ _ _ _ _ := cocentre_hom_ext (MonoidalLinear.whiskerLeft_smul ..)

/-- Over a locally finite rigid category the twisted half-braidings form a module category over
the centre. -/
theorem isModuleCategory_cocentre (hfin : ∀ A B : C, Module.Finite k (A ⟶ B))
    (hlen : ∀ A : C, HasFiniteLength A) : IsModuleCategory k (DrinfeldCenter C) (ofRigid C) :=
  have h (a : ofRigid C) : PreservesFiniteLimits (actionRight (DrinfeldCenter C) a) ∧
      PreservesFiniteColimits (actionRight (DrinfeldCenter C) a) :=
    have := (DrinfeldCenter.exists_abelian_and_exact_forget C).2.1
    have := (DrinfeldCenter.exists_abelian_and_exact_forget C).2.2
    have := MonoidalCategory.preservesFiniteLimits_tensorRight_of_rigid ((forget C).obj a)
    have := MonoidalCategory.preservesFiniteColimits_tensorRight_of_rigid ((forget C).obj a)
    have : PreservesFiniteLimits (actionRight (DrinfeldCenter C) a ⋙ forget C) :=
      inferInstanceAs (PreservesFiniteLimits
        (DrinfeldCenter.forget C ⋙ tensorRight ((forget C).obj a)))
    have : PreservesFiniteColimits (actionRight (DrinfeldCenter C) a ⋙ forget C) :=
      inferInstanceAs (PreservesFiniteColimits
        (DrinfeldCenter.forget C ⋙ tensorRight ((forget C).obj a)))
    exact_of_comp_forget _
  { toIsLocallyFinite := isLocallyFinite_cocentre k hfin hlen
    toActionLinear := actionLinear_cocentre k
    preservesFiniteLimits_actionRight := fun a => (h a).1
    preservesFiniteColimits_actionRight := fun a => (h a).2 }

end Module

universe w v u

/-- A locally finite rigid category's twisted half-braidings form a module category over its
centre, whatever additive structure presents it as abelian. -/
theorem isModuleCategory_cocentre_of_isLocallyFinite (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [IsLocallyFinite k C] :
    IsModuleCategory k (DrinfeldCenter C) (ofRigid C) := by
  have hfin := fun A B : C => IsLocallyFinite.finite_hom (k := k) A B
  have hlen := fun A : C => IsLocallyFinite.hasFiniteLength (k := k) A
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  exact isModuleCategory_cocentre k hfin hlen

end FieldTheoryResults.TVRT
