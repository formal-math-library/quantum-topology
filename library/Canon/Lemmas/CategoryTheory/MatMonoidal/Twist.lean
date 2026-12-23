/-
The ribbon structure on the additive envelope of a ribbon category.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Braided
import Canon.Lemmas.CategoryTheory.MatMonoidal.Rigid
import Canon.TensorCat.Ribbon

/-!
# The ribbon structure on the additive envelope

Let `C` be a braided monoidal preadditive category with duals and `θ` an automorphism of its
identity functor. The additive envelope `Mat_ C` has the automorphism `Mat_.twist θ` of its
identity functor whose component at the family `(X i)` is the monomial morphism of the
components `θ_{X i}`. It is a twist when `θ` is (`Mat_.isTwist_twist`), and a ribbon structure
when `θ` is (`Mat_.isRibbon_twist`): the additive envelope of a ribbon category is a ribbon
category.
-/

open CategoryTheory MonoidalCategory
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

universe v u

namespace CategoryTheory

/-- A morphism `g` between right duals is the dual of `f` as soon as pairing `g` with the source
of `f` gives the same as pairing `f` with the dual of its target. -/
theorem eq_rightAdjointMate_of_whiskerRight_comp_evaluation {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) (g : Yᘁ ⟶ Xᘁ)
    (h : g ▷ X ≫ ε_ X (Xᘁ) = (Yᘁ : C) ◁ f ≫ ε_ Y (Yᘁ)) : g = fᘁ := by
  have h' := congrArg (tensorRightHomEquiv _ X (Xᘁ) _) h
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerLeft_comp_evaluation] at h'
  exact (cancel_mono (λ_ _).inv).1 h'

namespace Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The automorphism of a family given by a natural automorphism of the identity functor on each
member. -/
noncomputable def twistIso (θ : 𝟭 C ≅ 𝟭 C) (M : Mat_ C) : M ≅ M :=
  monoIso (M := M) (N := M) id id (fun i => θ.hom.app (M.X i)) (fun i => θ.inv.app (M.X i))
    (fun i => ⟨rfl, by simp⟩) (fun i => ⟨rfl, by simp⟩)

/-- The automorphism of the identity functor of the additive envelope induced by an automorphism
`θ` of the identity functor: its component at a family is the monomial morphism of the components
of `θ` at the members. -/
noncomputable def twist (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 (Mat_ C) ≅ 𝟭 (Mat_ C) :=
  NatIso.ofComponents (twistIso θ) (by
    intro M N f
    ext i j
    refine (comp_mono_apply (M := N) (N := N) f id Function.injective_id _ i j).trans ?_
    refine Eq.trans ?_ (mono_comp_apply (M := M) (N := M) id _ f i j).symm
    exact θ.hom.naturality (f i j))

theorem twist_hom_app (θ : 𝟭 C ≅ 𝟭 C) (M : Mat_ C) :
    (twist θ).hom.app M = mono (M := M) (N := M) id fun i => θ.hom.app (M.X i) := rfl

theorem twist_inv_app (θ : 𝟭 C ≅ 𝟭 C) (M : Mat_ C) :
    (twist θ).inv.app M = mono (M := M) (N := M) id fun i => θ.inv.app (M.X i) := rfl

variable [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]

/-- The induced automorphism of the identity functor of the additive envelope is a twist when
the given one is. -/
theorem isTwist_twist {θ : 𝟭 C ≅ 𝟭 C} (h : TensorCat.IsTwist θ) :
    TensorCat.IsTwist (twist θ) := by
  intro M N
  rw [twist_hom_app, twist_hom_app, twist_hom_app]
  change _ = (braiding M N).hom ≫ (braiding N M).hom ≫ tensorHom _ _
  simp only [braiding_hom_def, tensorHom_mono, mono_comp_mono]
  refine mono_congr fun p => ⟨rfl, ?_⟩
  simp only [eqToHom_refl, Category.comp_id]
  exact h (M.X p.1) (N.X p.2)

variable [RightRigidCategory C]

/-- The additive envelope of a ribbon category is a ribbon category: the induced automorphism of
the identity functor of the additive envelope is a ribbon structure when the given one is. -/
theorem isRibbon_twist {θ : 𝟭 C ≅ 𝟭 C} (h : TensorCat.IsRibbon θ) :
    TensorCat.IsRibbon (twist θ) := by
  refine ⟨isTwist_twist h.1, fun M => ?_⟩
  refine (eq_rightAdjointMate_of_whiskerRight_comp_evaluation _ _ ?_).symm
  rw [evaluation_eq_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twist_hom_app, twist_hom_app]
  change tensorHom (mono (M := dual M) (N := dual M) id fun i => θ.hom.app (M.X i)ᘁ) (𝟙 M) ≫ _ =
    tensorHom (𝟙 (dual M)) (mono (M := M) (N := M) id fun i => θ.hom.app (M.X i)) ≫ _
  rw [mono_id_eq_comono_id, mono_id_eq_comono_id, id_eq_comono, id_eq_comono, tensorHom_comono,
    tensorHom_comono, comono_comp_comono, comono_comp_comono]
  refine comono_congr fun p => ⟨rfl, ?_⟩
  have h₁ := rightAdjointMate_comp_evaluation (θ.hom.app (M.X i))
  have h₂ := h.2 (M.X i)
  simp only at h₂
  rw [h₂] at h₁
  simp only [eqToHom_refl, Category.id_comp]
  refine Eq.trans ?_ (h₁.trans ?_)
  · exact congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ _)
  · exact congrArg (· ≫ _) (MonoidalCategory.id_tensorHom _ _).symm

end Mat_

end CategoryTheory
