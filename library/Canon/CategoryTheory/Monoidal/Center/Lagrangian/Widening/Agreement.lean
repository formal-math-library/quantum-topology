import Canon.CategoryTheory.Monoidal.Center.Lagrangian

universe w v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable (k : Type w) [CommRing k] (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M]
  (A₁ : Type u₂) [Category.{v₂} A₁] [Preadditive A₁] [Linear k A₁]
  (A₂ : Type u₃) [Category.{v₃} A₂] [Preadditive A₂] [Linear k A₂]
  [MonoidalLeftAction M A₁] [MonoidalLeftAction M A₂]

/-- The printed form of a module functor: a `k`-linear functor `F : A₁ ⥤ A₂` with isomorphisms
`f_{V,X} : F(V ⊗ X) ≅ V ⊗ F(X)`, natural in `V` and in `X`, such that the triangle
`F(V ⊗ W ⊗ X) → V ⊗ F(W ⊗ X) → V ⊗ W ⊗ F(X)` against `f_{V⊗W,X}` commutes (with the associators
of the two actions written in). No unit condition is asked.
The structure records the functor, its additivity and `k`-linearity, the isomorphisms `f_{V,X}`
and their conditions.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.1.1, unnumbered. -/
structure PrintedModuleFunctor where
  /-- The functor `F`. -/
  toFunctor : A₁ ⥤ A₂
  /-- `F` is additive. -/
  [additive : toFunctor.Additive]
  /-- `F` is `k`-linear. -/
  [linear : toFunctor.Linear k]
  /-- The isomorphisms `f_{V,X} : F(V ⊗ X) ≅ V ⊗ F(X)`. -/
  f (V : M) (X : A₁) : toFunctor.obj (V ⊙ₗ X) ≅ V ⊙ₗ toFunctor.obj X
  /-- `f_{V,X}` is natural in `V`. -/
  f_naturality_left {V V' : M} (g : V ⟶ V') (X : A₁) :
    toFunctor.map (g ⊵ₗ X) ≫ (f V' X).hom = (f V X).hom ≫ g ⊵ₗ toFunctor.obj X
  /-- `f_{V,X}` is natural in `X`. -/
  f_naturality_right (V : M) {X X' : A₁} (g : X ⟶ X') :
    toFunctor.map (V ⊴ₗ g) ≫ (f V X').hom = (f V X).hom ≫ V ⊴ₗ toFunctor.map g
  /-- The printed triangle: `f_{V⊗W,X}` equals `(id_V ⊗ f_{W,X}) ∘ f_{V,W⊗X}` up to the
  associators. -/
  f_triangle (V W : M) (X : A₁) :
    (f (V ⊗ W) X).hom ≫ (αₗ V W (toFunctor.obj X)).hom =
      toFunctor.map (αₗ V W X).hom ≫ (f V (W ⊙ₗ X)).hom ≫ V ⊴ₗ (f W X).hom

attribute [instance] PrintedModuleFunctor.additive PrintedModuleFunctor.linear

variable {k M A₁ A₂}

namespace PrintedModuleFunctor

/-- The unit compatibility `F(λ_X) = λ_{F(X)} ∘ f_{𝟙,X}` of the printed data, derived from the
printed triangle at `V = W = 𝟙` and the invertibility of `f`. -/
theorem unitality (P : PrintedModuleFunctor k M A₁ A₂) (X : A₁) :
    (P.f (𝟙_ M) X).hom ≫ (λₗ (P.toFunctor.obj X)).hom = P.toFunctor.map (λₗ X).hom := by
  have h := P.f_triangle (𝟙_ M) (𝟙_ M) X =≫ (𝟙_ M) ⊴ₗ (λₗ (P.toFunctor.obj X)).hom
  simp only [Category.assoc] at h
  rw [← rightUnitor_actionHom, ← P.f_naturality_left, rightUnitor_actionHom, Functor.map_comp,
    Category.assoc, P.f_naturality_right] at h
  have h' := (cancel_epi _).1 ((cancel_epi _).1 h)
  rw [← actionHomRight_comp, unit_actionHomRight, unit_actionHomRight] at h'
  have h'' : P.toFunctor.map (λₗ X).hom ≫ (λₗ (P.toFunctor.obj X)).inv =
      (P.f (𝟙_ M) X).hom := by
    simpa using h'
  rw [← h'', Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `f_{𝟙,X}` in terms of the unitors: `f_{𝟙,X} = λ_{F(X)}⁻¹ ∘ F(λ_X)`. -/
theorem f_unit_hom (P : PrintedModuleFunctor k M A₁ A₂) (X : A₁) :
    (P.f (𝟙_ M) X).hom = P.toFunctor.map (λₗ X).hom ≫ (λₗ (P.toFunctor.obj X)).inv := by
  rw [← P.unitality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The module functor structure of the printed data: `δₗ = f` and `μₗ = f⁻¹`, the unit
compatibility coming from `unitality`. -/
@[instance_reducible]
def leftLinear (P : PrintedModuleFunctor k M A₁ A₂) : P.toFunctor.LeftLinear M where
  μₗ V X := (P.f V X).inv
  δₗ V X := (P.f V X).hom
  μₗ_naturality_left g X := by
    rw [Iso.comp_inv_eq, Category.assoc, P.f_naturality_left, Iso.inv_hom_id_assoc]
  μₗ_naturality_right V _ _ g := by
    rw [Iso.comp_inv_eq, Category.assoc, P.f_naturality_right, Iso.inv_hom_id_assoc]
  μₗ_associativity V W X := by
    rw [Iso.inv_comp_eq, reassoc_of% (P.f_triangle V W X), actionHomRight_hom_inv_assoc,
      Iso.hom_inv_id, Category.comp_id]
  μₗ_unitality X := by
    rw [← P.unitality, Iso.inv_hom_id_assoc]
  δₗ_naturality_left g X := P.f_naturality_left g X
  δₗ_naturality_right V _ _ g := P.f_naturality_right V g
  δₗ_associativity V W X := P.f_triangle V W X
  δₗ_unitality_inv X := by
    rw [f_unit_hom, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.id_comp]
  μₗ_comp_δₗ V X := (P.f V X).inv_hom_id
  δₗ_comp_μₗ V X := (P.f V X).hom_inv_id

/-- The constructor of `LinearModuleFunctor` from the printed data: the same `k`-linear functor,
with `δₗ = f`. -/
def toLinearModuleFunctor (P : PrintedModuleFunctor k M A₁ A₂) :
    LinearModuleFunctor k M A₁ A₂ where
  toFunctor := P.toFunctor
  leftLinear := P.leftLinear

/-- The constructed module functor has the printed functor. -/
@[simp]
theorem toLinearModuleFunctor_toFunctor (P : PrintedModuleFunctor k M A₁ A₂) :
    P.toLinearModuleFunctor.toFunctor = P.toFunctor :=
  rfl

/-- The constructed module functor has `δₗ = f`. -/
theorem δₗ_toLinearModuleFunctor (P : PrintedModuleFunctor k M A₁ A₂) (V : M) (X : A₁) :
    δₗ P.toLinearModuleFunctor.toFunctor V X = (P.f V X).hom :=
  rfl

/-- The constructed module functor has `μₗ = f⁻¹`. -/
theorem μₗ_toLinearModuleFunctor (P : PrintedModuleFunctor k M A₁ A₂) (V : M) (X : A₁) :
    μₗ P.toLinearModuleFunctor.toFunctor V X = (P.f V X).inv :=
  rfl

end PrintedModuleFunctor

namespace LinearModuleFunctor

/-- Conversely, `δₗ` of a module functor satisfies the printed triangle:
`δₗ_{V⊗W,X}` equals `(id_V ⊗ δₗ_{W,X}) ∘ δₗ_{V,W⊗X}` up to the associators. -/
theorem δₗ_printed_triangle (F : LinearModuleFunctor k M A₁ A₂) (V W : M) (X : A₁) :
    δₗ F.toFunctor (V ⊗ W) X ≫ (αₗ V W (F.toFunctor.obj X)).hom =
      F.toFunctor.map (αₗ V W X).hom ≫ δₗ F.toFunctor V (W ⊙ₗ X) ≫
        V ⊴ₗ δₗ F.toFunctor W X :=
  δₗ_associativity F.toFunctor V W X

/-- The printed data of a module functor: its `k`-linear functor with `f = δₗ`. -/
def toPrinted (F : LinearModuleFunctor k M A₁ A₂) : PrintedModuleFunctor k M A₁ A₂ where
  toFunctor := F.toFunctor
  f V X := (Functor.LeftLinear.μₗIso F.toFunctor V X).symm
  f_naturality_left g X := δₗ_naturality_left F.toFunctor g X
  f_naturality_right V _ _ g := δₗ_naturality_right F.toFunctor V g
  f_triangle V W X := F.δₗ_printed_triangle V W X

/-- The printed data of a module functor has `f = δₗ`. -/
theorem toPrinted_f_hom (F : LinearModuleFunctor k M A₁ A₂) (V : M) (X : A₁) :
    (F.toPrinted.f V X).hom = δₗ F.toFunctor V X :=
  rfl

/-- `LinearModuleFunctor` agrees with the printed form: module functors `A₁ → A₂` correspond
one to one to the printed data (a `k`-linear functor with natural isomorphisms `f` subject to the
printed triangle only), by `f = δₗ` and the same functor. -/
def equivPrinted : LinearModuleFunctor k M A₁ A₂ ≃ PrintedModuleFunctor k M A₁ A₂ where
  toFun F := F.toPrinted
  invFun P := P.toLinearModuleFunctor
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence keeps the functor and sends `δₗ` to `f`. -/
theorem equivPrinted_apply_f_hom (F : LinearModuleFunctor k M A₁ A₂) (V : M) (X : A₁) :
    (equivPrinted F).toFunctor = F.toFunctor ∧
      ((equivPrinted F).f V X).hom = δₗ F.toFunctor V X :=
  ⟨rfl, rfl⟩

/-- The inverse correspondence keeps the functor and sends `f` to `δₗ`. -/
theorem equivPrinted_symm_apply_δₗ (P : PrintedModuleFunctor k M A₁ A₂) (V : M) (X : A₁) :
    (equivPrinted.symm P).toFunctor = P.toFunctor ∧
      δₗ (equivPrinted.symm P).toFunctor V X = (P.f V X).hom :=
  ⟨rfl, rfl⟩

end LinearModuleFunctor

end CategoryTheory
