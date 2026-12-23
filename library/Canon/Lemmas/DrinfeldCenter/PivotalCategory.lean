import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.TwistPivotal
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# Traces and dimensions of the Drinfeld centre of a pivotal category

Let `C` be a rigid monoidal category with a pivotal structure.  The Drinfeld centre is a pivotal
category (`TensorCat.DrinfeldCenter.inducedPivotal`) whose pivotal isomorphisms
`X ≅ Xᘁᘁ` lie over those of `C`.  So the forgetful functor sends the traces and dimensions of
the centre to those of `C`.  In particular the centre is spherical when `C` is, and when `C` is
linear over a field the scalar dimension of an object of the centre is that of its underlying
object.
-/

noncomputable section

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- The forgetful functor sends the pivotal isomorphism of an object of the centre to the
pivotal isomorphism of its underlying object. -/
theorem forget_map_pivotalIso_hom (X : DrinfeldCenter C) :
    (forget C).map (PivotalCategoryB.pivotalIso X).hom =
      (PivotalCategoryB.pivotalIso ((forget C).obj X)).hom :=
  rfl

/-- The forgetful functor sends the inverse pivotal isomorphism of an object of the centre to
the inverse pivotal isomorphism of its underlying object. -/
theorem forget_map_pivotalIso_inv (X : DrinfeldCenter C) :
    (forget C).map (PivotalCategoryB.pivotalIso X).inv =
      (PivotalCategoryB.pivotalIso ((forget C).obj X)).inv :=
  rfl

/-- The forgetful functor sends the left trace of an endomorphism of the centre to the left
trace of the underlying endomorphism. -/
theorem forget_map_leftTrace {X : DrinfeldCenter C} (f : X ⟶ X) :
    (forget C).map (PivotalCategoryB.leftTrace f) = PivotalCategoryB.leftTrace ((forget C).map f) := by
  simp only [PivotalCategoryB.leftTrace, Functor.map_comp, forget_map_whiskerLeft]
  rfl

/-- The forgetful functor sends the right trace of an endomorphism of the centre to the right
trace of the underlying endomorphism. -/
theorem forget_map_rightTrace {X : DrinfeldCenter C} (f : X ⟶ X) :
    (forget C).map (PivotalCategoryB.rightTrace f) =
      PivotalCategoryB.rightTrace ((forget C).map f) := by
  simp only [PivotalCategoryB.rightTrace, Functor.map_comp, forget_map_whiskerRight]
  rfl

/-- The forgetful functor sends the dimension of an object of the centre to the dimension of
its underlying object. -/
theorem forget_map_dim (X : DrinfeldCenter C) :
    (forget C).map (PivotalCategoryB.dim X) = PivotalCategoryB.dim ((forget C).obj X) := by
  rw [PivotalCategoryB.dim, forget_map_leftTrace, CategoryTheory.Functor.map_id]
  rfl

/-- The Drinfeld centre of a spherical category is spherical. -/
instance instIsSpherical [IsSpherical C] : IsSpherical (DrinfeldCenter C) where
  leftTrace_eq_rightTrace f :=
    hom_ext (by
      rw [forget_map_leftTrace, forget_map_rightTrace]
      exact IsSpherical.leftTrace_eq_rightTrace ((forget C).map f))

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [RigidCategory C] [PivotalCategoryB C] in
/-- The scalar of an endomorphism of an object of the centre is the scalar of the underlying
endomorphism. -/
theorem endScalar_forget_map {X : DrinfeldCenter C} (f : X ⟶ X) :
    endScalar k ((forget C).map f) = endScalar k f := by
  have key : ∀ a : k, a • 𝟙 ((forget C).obj X) = (forget C).map f ↔ a • 𝟙 X = f := fun a => by
    rw [← CategoryTheory.Functor.map_id, ← forget_map_smul]
    exact ⟨fun h => (forget C).map_injective h, fun h => congrArg _ h⟩
  have hiff : (∃! a : k, a • 𝟙 ((forget C).obj X) = (forget C).map f) ↔ ∃! a : k, a • 𝟙 X = f :=
    existsUnique_congr key
  unfold endScalar
  by_cases h : ∃! a : k, a • 𝟙 X = f
  · rw [dif_pos h, dif_pos (hiff.2 h)]
    exact h.unique ((key _).1 (hiff.2 h).choose_spec.1) h.choose_spec.1
  · rw [dif_neg h, dif_neg fun h' => h (hiff.1 h')]

/-- The scalar trace of an endomorphism of the centre is the scalar trace of the underlying
endomorphism. -/
theorem scalarTrace_eq_forget {X : DrinfeldCenter C} (f : X ⟶ X) :
    PivotalCategoryB.scalarTrace k f = PivotalCategoryB.scalarTrace k ((forget C).map f) := by
  rw [PivotalCategoryB.scalarTrace, ← endScalar_forget_map, forget_map_leftTrace]
  rfl

/-- The scalar dimension of an object of the centre is the scalar dimension of its underlying
object. -/
theorem scalarDim_eq_forget (X : DrinfeldCenter C) :
    PivotalCategoryB.scalarDim k X = PivotalCategoryB.scalarDim k ((forget C).obj X) := by
  rw [PivotalCategoryB.scalarDim, ← endScalar_forget_map, forget_map_dim]
  rfl

end Linear

end DrinfeldCenter

end TensorCat
