import Canon.CategoryTheory.Monoidal.Fusion.Examples.GradedVecComparison

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

namespace GrFGModuleCat

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G] [DecidableEq G]

omit [Group G] [DecidableEq G] in
/-- The comparison keeps the space in every degree.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem toMonoidGradedVect_obj_apply (V : GrFGModuleCat k G) (g : Additive G) :
    ((toMonoidGradedVect k G).obj V).obj g = (V g).obj :=
  rfl

omit [Group G] [DecidableEq G] in
/-- The comparison keeps the linear map in every degree.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem toMonoidGradedVect_map_apply {V W : GrFGModuleCat k G} (f : V ⟶ W) (g : Additive G) :
    ((toMonoidGradedVect k G).map f).hom g = (f g).hom :=
  rfl

/-- Agreement of the two definitions: for a finite group `G`, forgetting finite-dimensionality
degreewise is a monoidal equivalence from `GrFGModuleCat k G` onto the finite-dimensional objects
of `MonoidGradedVect k G`.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem monoidal_equivalence_monoidGradedVect :
    (toMonoidGradedVect k G).IsEquivalence ∧ Nonempty (toMonoidGradedVect k G).Monoidal :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

omit [Group G] in
/-- The image of the simple object `V_g` is not zero in degree `g` (it is the line `k` there): the
comparison is not the zero functor.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem not_isZero_toMonoidGradedVect_simple_apply (g : G) :
    ¬ IsZero (((toMonoidGradedVect k G).obj (simple k g)).obj (Additive.ofMul g)) := fun h => by
  have h₁ : IsZero (simple k g (Additive.ofMul g)).obj := h
  have e : simple k g (Additive.ofMul g) ≅ 𝟙_ (FGModuleCat k) :=
    GradedObject.singleObjApplyIso _ _
  have h₂ : IsZero ((ModuleCat.isFG k).ι.obj (𝟙_ (FGModuleCat k))) :=
    h₁.of_iso ((ModuleCat.isFG k).ι.mapIso e.symm)
  rw [ModuleCat.isZero_iff_subsingleton] at h₂
  exact not_subsingleton k h₂

omit [Group G] in
/-- The image of the simple object `V_g` is zero in every degree other than `g`: the comparison
does not forget the grading.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem isZero_toMonoidGradedVect_simple_apply (g : G) (x : Additive G)
    (hx : x ≠ Additive.ofMul g) :
    IsZero (((toMonoidGradedVect k G).obj (simple k g)).obj x) :=
  (ModuleCat.isFG k).ι.map_isZero (GradedObject.isInitialSingleObjApply _ _ _ hx).isZero

/-- The two statements above at `ℤ/2` over `ℚ`: the image of the odd line is not zero in odd degree and
zero in even degree.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem toMonoidGradedVect_simple_zmod_two :
    (¬ IsZero (((toMonoidGradedVect ℚ (Multiplicative (ZMod 2))).obj
        (simple ℚ (Multiplicative.ofAdd (1 : ZMod 2)))).obj
          (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))))) ∧
      IsZero (((toMonoidGradedVect ℚ (Multiplicative (ZMod 2))).obj
        (simple ℚ (Multiplicative.ofAdd (1 : ZMod 2)))).obj
          (Additive.ofMul (Multiplicative.ofAdd (0 : ZMod 2)))) :=
  ⟨not_isZero_toMonoidGradedVect_simple_apply _,
    isZero_toMonoidGradedVect_simple_apply _ _ fun h =>
      (by decide : (0 : ZMod 2) ≠ 1)
        (Multiplicative.ofAdd.injective (Additive.ofMul.injective h))⟩

end GrFGModuleCat

end CategoryTheory
