import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The module functor `N ↦ Hom(m, N)`

When every object of `C` has a right dual, the canonical maps `c ⊗ Hom(m, n) ⟶ Hom(m, c ⊙ₗ n)` are
invertible, so `N ↦ Hom(m, N)` is a module functor, to `C` and to right `Hom(m, m)`-modules.
-/

universe v₁ u₁ v₂ u₂

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Functor.LaxLeftLinear

open scoped RightMod

namespace MonoidalCategory.MonoidalLeftAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

noncomputable def internalHomLineatorInv (m : M) (c : C) [HasRightDual c] (n : M) :
    (internalHomFunctor C m).obj (c ⊙ₗ n) ⟶ c ⊗ (internalHomFunctor C m).obj n :=
  (λ_ _).inv ≫ η_ c cᘁ ▷ _ ≫ (α_ _ _ _).hom ≫
    c ◁ (μₗ (internalHomFunctor C m) cᘁ (c ⊙ₗ n) ≫
      (internalHomFunctor C m).map ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom))

theorem internalHomLineatorInv_eq_tensorLeftHomEquiv (m : M) (c : C) [HasRightDual c] (n : M) :
    internalHomLineatorInv C m c n =
      tensorLeftHomEquiv ((internalHomFunctor C m).obj (c ⊙ₗ n)) c cᘁ
        ((internalHomFunctor C m).obj n)
        (μₗ (internalHomFunctor C m) cᘁ (c ⊙ₗ n) ≫
          (internalHomFunctor C m).map ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom)) := by
  simp only [internalHomLineatorInv, tensorLeftHomEquiv, Equiv.coe_fn_mk]

theorem μₗ_comp_internalHomLineatorInv (m : M) (c : C) [HasRightDual c] (n : M) :
    μₗ (internalHomFunctor C m) c n ≫ internalHomLineatorInv C m c n = 𝟙 _ := by
  apply (tensorLeftHomEquiv _ c cᘁ _).symm.injective
  rw [internalHomLineatorInv_eq_tensorLeftHomEquiv, tensorLeftHomEquiv_symm_naturality,
    Equiv.symm_apply_apply]
  simp only [Functor.map_comp]
  have h1 := μₗ_associativity_inv_assoc (internalHomFunctor C m) cᘁ c n
    ((internalHomFunctor C m).map (ε_ c cᘁ ⊵ₗ n) ≫ (internalHomFunctor C m).map (λₗ n).hom)
  have h2 := μₗ_naturality_left_assoc (internalHomFunctor C m) (ε_ c cᘁ) n
    ((internalHomFunctor C m).map (λₗ n).hom)
  have h3 := μₗ_unitality (internalHomFunctor C m) (C := C) n
  erw [h1, ← h2, ← h3]
  simp [tensorLeftHomEquiv]

omit [HasInternalHom C M] in
theorem actionZigzag (c : C) [HasRightDual c] (n : M) :
    (λₗ (c ⊙ₗ n)).inv ≫ η_ c cᘁ ⊵ₗ (c ⊙ₗ n) ≫ (αₗ c cᘁ (c ⊙ₗ n)).hom ≫
      c ⊴ₗ ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom) = 𝟙 _ := by
  have h1 : η_ c cᘁ ⊵ₗ (c ⊙ₗ n) =
      (αₗ (𝟙_ C) c n).inv ≫ (η_ c cᘁ ▷ c) ⊵ₗ n ≫ (αₗ (c ⊗ cᘁ) c n).hom := by
    rw [whiskerRight_actionHomLeft]
    simp
  have h2 : (αₗ (c ⊗ cᘁ) c n).hom ≫ (αₗ c cᘁ (c ⊙ₗ n)).hom =
      (α_ c cᘁ c).hom ⊵ₗ n ≫ (αₗ c (cᘁ ⊗ c) n).hom ≫ c ⊴ₗ (αₗ cᘁ c n).hom :=
    (associator_actionHom c cᘁ c n).symm
  have h3 : (αₗ c (cᘁ ⊗ c) n).hom ≫ c ⊴ₗ ε_ c cᘁ ⊵ₗ n =
      (c ◁ ε_ c cᘁ) ⊵ₗ n ≫ (αₗ c (𝟙_ C) n).hom := by
    rw [whiskerLeft_actionHomLeft]
    simp
  have h4 : (αₗ c (𝟙_ C) n).hom ≫ c ⊴ₗ (λₗ n).hom = (ρ_ c).hom ⊵ₗ n :=
    (rightUnitor_actionHom c n).symm
  have h5 : (λₗ (c ⊙ₗ n)).inv ≫ (αₗ (𝟙_ C) c n).inv = (λ_ c).inv ⊵ₗ n := by
    rw [← cancel_mono ((λ_ c).hom ⊵ₗ n), inv_hom_actionHomLeft, leftUnitor_actionHom]
    simp
  have hz := ExactPairing.evaluation_coevaluation c cᘁ
  calc _ = (λₗ (c ⊙ₗ n)).inv ≫ (αₗ (𝟙_ C) c n).inv ≫ (η_ c cᘁ ▷ c) ⊵ₗ n ≫
        ((αₗ (c ⊗ cᘁ) c n).hom ≫ (αₗ c cᘁ (c ⊙ₗ n)).hom) ≫
          c ⊴ₗ ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom) := by
        rw [h1]; simp only [Category.assoc]
    _ = ((λ_ c).inv ≫ η_ c cᘁ ▷ c ≫ (α_ c cᘁ c).hom ≫ c ◁ ε_ c cᘁ ≫ (ρ_ c).hom) ⊵ₗ n := by
        rw [h2]
        simp only [Category.assoc, actionHomRight_comp, actionHomRight_hom_inv_assoc]
        rw [reassoc_of% h3, h4, reassoc_of% h5]
        simp only [comp_actionHomLeft]
    _ = 𝟙 _ := by
        rw [reassoc_of% hz]
        simp

theorem internalHomLineatorInv_comp_μₗ (m : M) (c : C) [HasRightDual c] (n : M) :
    internalHomLineatorInv C m c n ≫ μₗ (internalHomFunctor C m) c n = 𝟙 _ := by
  simp only [internalHomLineatorInv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  erw [μₗ_naturality_right (internalHomFunctor C m) c
    ((αₗ cᘁ c n).inv ≫ ε_ c cᘁ ⊵ₗ n ≫ (λₗ n).hom)]
  erw [← μₗ_associativity_assoc (internalHomFunctor C m) c cᘁ (c ⊙ₗ n)]
  erw [μₗ_naturality_left_assoc (internalHomFunctor C m) (η_ c cᘁ) (c ⊙ₗ n)]
  erw [μₗ_unitality_inv_assoc (internalHomFunctor C m) (C := C) (c ⊙ₗ n)]
  simp only [← Functor.map_comp]
  rw [actionZigzag, Functor.map_id]

theorem comp_eq_of_inverse {D : Type*} [Category D] {X Y X' Y' : D} {μ : X ⟶ Y} {δ : Y ⟶ X}
    {μ' : X' ⟶ Y'} {δ' : Y' ⟶ X'} (h₁ : δ ≫ μ = 𝟙 Y) (h₂ : μ' ≫ δ' = 𝟙 X')
    {a : Y ⟶ Y'} {b : X ⟶ X'} (h : b ≫ μ' = μ ≫ a) : a ≫ δ' = δ ≫ b := by
  rw [← Category.id_comp (a ≫ δ'), ← h₁, Category.assoc, ← Category.assoc μ, ← h,
    Category.assoc, h₂, Category.comp_id]

theorem internalHomLineatorInv_act (m : M) (c : C) [HasRightDual c] (n : M) :
    ((internalHomModFunctor C m).obj (c ⊙ₗ n)).act ≫ internalHomLineatorInv C m c n =
      internalHomLineatorInv C m c n ▷ _ ≫ (c ⊙ₗ (internalHomModFunctor C m).obj n).act := by
  have h1 : internalHomLineatorInv C m c n ▷ (internalHomFunctor C m).obj m ≫
      μₗ (internalHomFunctor C m) c n ▷ (internalHomFunctor C m).obj m = 𝟙 _ := by
    rw [← comp_whiskerRight, internalHomLineatorInv_comp_μₗ, id_whiskerRight]
  have h : (c ⊙ₗ (internalHomModFunctor C m).obj n).act ≫ μₗ (internalHomFunctor C m) c n =
      μₗ (internalHomFunctor C m) c n ▷ _ ≫ ((internalHomModFunctor C m).obj (c ⊙ₗ n)).act :=
    RightMod.act_hom (μₗ (internalHomModFunctor C m) c n)
  exact comp_eq_of_inverse h1 (μₗ_comp_internalHomLineatorInv C m c n) h

theorem internalHomLineatorInv_naturality_left (m : M) {c c' : C} [HasRightDual c]
    [HasRightDual c'] (f : c ⟶ c') (n : M) :
    (internalHomFunctor C m).map (f ⊵ₗ n) ≫ internalHomLineatorInv C m c' n =
      internalHomLineatorInv C m c n ≫ f ▷ (internalHomFunctor C m).obj n :=
  comp_eq_of_inverse (internalHomLineatorInv_comp_μₗ C m c n)
    (μₗ_comp_internalHomLineatorInv C m c' n)
    (μₗ_naturality_left (internalHomFunctor C m) f n)

theorem internalHomLineatorInv_naturality_right (m : M) (c : C) [HasRightDual c] {n n' : M}
    (f : n ⟶ n') :
    (internalHomFunctor C m).map (c ⊴ₗ f) ≫ internalHomLineatorInv C m c n' =
      internalHomLineatorInv C m c n ≫ c ◁ (internalHomFunctor C m).map f :=
  comp_eq_of_inverse (internalHomLineatorInv_comp_μₗ C m c n)
    (μₗ_comp_internalHomLineatorInv C m c n')
    (μₗ_naturality_right (internalHomFunctor C m) c f)

theorem internalHomLineatorInv_associativity (m : M) (c c' : C) [HasRightDual c]
    [HasRightDual c'] [HasRightDual (c ⊗ c')] (n : M) :
    internalHomLineatorInv C m (c ⊗ c') n ≫ (α_ c c' ((internalHomFunctor C m).obj n)).hom =
      (internalHomFunctor C m).map (αₗ c c' n).hom ≫ internalHomLineatorInv C m c (c' ⊙ₗ n) ≫
        c ◁ internalHomLineatorInv C m c' n := by
  refine (comp_eq_of_inverse (internalHomLineatorInv_comp_μₗ C m (c ⊗ c') n) ?_
    (μₗ_associativity (internalHomFunctor C m) c c' n).symm).symm
  simp only [Category.assoc]
  rw [reassoc_of% (μₗ_comp_internalHomLineatorInv C m c (c' ⊙ₗ n))]
  erw [← MonoidalCategory.whiskerLeft_comp,
    μₗ_comp_internalHomLineatorInv, MonoidalCategory.whiskerLeft_id]
  rfl

theorem internalHomLineatorInv_unitality_inv (m : M) [HasRightDual (𝟙_ C)] (n : M) :
    (λ_ ((internalHomFunctor C m).obj n)).inv =
      (internalHomFunctor C m).map (λₗ n).inv ≫ internalHomLineatorInv C m (𝟙_ C) n := by
  erw [← μₗ_unitality_inv_assoc (internalHomFunctor C m) (C := C) n,
    μₗ_comp_internalHomLineatorInv, Category.comp_id]
  rfl

variable [RightRigidCategory C] in
/-- `Hom(m, -) : M ⥤ C` as a `C`-module functor. The lineator at `(c, n)` is transpose to
associator followed by evaluation of `Hom(m, n)`; its inverse `internalHomLineatorInv` uses the
dual of `c`.
Wider than a multitensor category: `C` is any monoidal category with right duals, and `M` any left
module category with internal Homs.
See more: egno-tensor-categories p.166
See more: egno-tensor-categories p.166 -/
@[instance_reducible]
noncomputable def internalHomFunctorLeftLinear (m : M) :
    (internalHomFunctor C m).LeftLinear C where
  toLaxLeftLinear := internalHomFunctorLaxLeftLinear C m
  δₗ c n := internalHomLineatorInv C m c n
  δₗ_naturality_left f n := internalHomLineatorInv_naturality_left C m f n
  δₗ_naturality_right c _ _ f := internalHomLineatorInv_naturality_right C m c f
  δₗ_associativity c c' n := internalHomLineatorInv_associativity C m c c' n
  δₗ_unitality_inv n :=
    @internalHomLineatorInv_unitality_inv C _ _ M _ _ _ m (RightRigidCategory.rightDual _) n
  μₗ_comp_δₗ c n := μₗ_comp_internalHomLineatorInv C m c n
  δₗ_comp_μₗ c n := internalHomLineatorInv_comp_μₗ C m c n

variable [RightRigidCategory C] in
/-- `F = Hom(m, -)` into right modules over the algebra `Hom(m, m)` as a `C`-module functor, `C`
acting on the left factor: the lineators of `internalHomFunctorLeftLinear`, which are maps of right
modules.
Wider than a multitensor category: `C` is any monoidal category with right duals, and `M` any left
module category with internal Homs.
See more: egno-tensor-categories p.166
See more: egno-tensor-categories p.166 -/
@[instance_reducible]
noncomputable def internalHomModFunctorLeftLinear (m : M) :
    (internalHomModFunctor C m).LeftLinear C where
  toLaxLeftLinear := internalHomModFunctorLaxLeftLinear C m
  δₗ c n := RightMod.homMk (internalHomLineatorInv C m c n)
    (internalHomLineatorInv_act C m c n)
  δₗ_naturality_left f n := Mod.hom_ext _ _ (internalHomLineatorInv_naturality_left C m f n)
  δₗ_naturality_right c _ _ f :=
    Mod.hom_ext _ _ (internalHomLineatorInv_naturality_right C m c f)
  δₗ_associativity c c' n := Mod.hom_ext _ _ (internalHomLineatorInv_associativity C m c c' n)
  δₗ_unitality_inv n := Mod.hom_ext _ _
    (@internalHomLineatorInv_unitality_inv C _ _ M _ _ _ m (RightRigidCategory.rightDual _) n)
  μₗ_comp_δₗ c n := Mod.hom_ext _ _ (μₗ_comp_internalHomLineatorInv C m c n)
  δₗ_comp_μₗ c n := Mod.hom_ext _ _ (internalHomLineatorInv_comp_μₗ C m c n)

end MonoidalCategory.MonoidalLeftAction

end CategoryTheory
