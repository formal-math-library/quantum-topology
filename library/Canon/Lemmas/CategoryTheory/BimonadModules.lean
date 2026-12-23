/-
Bimonad structures on a monad and monoidal structures on its category of modules.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Bimonad structures from tensor products of modules

A monoidal structure on the modules of a monad `T` over which the forgetful functor is strict
monoidal is the same as an action of `T` on `M ⊗ N` for all modules `M`, `N` and one on `𝟙`, for
which tensor products of linear maps, the associators and the unitors are linear
(`CategoryTheory.Monad.IsModuleTensor`).

## Main statements

* `CategoryTheory.Monad.IsModuleTensor.exists_bimonad`: such actions are `(r ⊗ s) T₂(M, N)` and
  `T₀` for a bimonad structure on `T`.
* `CategoryTheory.Monad.isModuleTensor_of_bimonad`: the tensor product of modules of a bimonad
  consists of such actions.
* `CategoryTheory.Monad.bimonad_comul_eq`: a bimonad structure is determined by these actions.
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : Monad C)

/-- Actions of a monad on the tensor products of modules and on the unit object with which the
modules form a monoidal category over `C`: the actions satisfy the laws of a module, tensor
products of linear maps are linear, and so are the associators and the unitors of `C`. -/
structure IsModuleTensor (ten : ∀ M N : T.Algebra, T.obj (M.A ⊗ N.A) ⟶ M.A ⊗ N.A)
    (u : T.obj (𝟙_ C) ⟶ 𝟙_ C) : Prop where
  /-- The action on a tensor product is unital. -/
  unit : ∀ M N : T.Algebra, T.η.app _ ≫ ten M N = 𝟙 _
  /-- The action on a tensor product is associative. -/
  assoc : ∀ M N : T.Algebra, T.μ.app _ ≫ ten M N = T.map (ten M N) ≫ ten M N
  /-- The action on the unit object is unital. -/
  unit_unit : T.η.app _ ≫ u = 𝟙 _
  /-- The action on the unit object is associative. -/
  unit_assoc : T.μ.app _ ≫ u = T.map u ≫ u
  /-- Tensor products of linear maps are linear. -/
  natural : ∀ {M M' N N' : T.Algebra} (f : M ⟶ M') (g : N ⟶ N'),
    T.map (f.f ⊗ₘ g.f) ≫ ten M' N' = ten M N ≫ (f.f ⊗ₘ g.f)
  /-- The associators are linear. -/
  associator : ∀ M N P : T.Algebra,
    T.map (α_ M.A N.A P.A).hom ≫ ten M ⟨_, ten N P, unit N P, assoc N P⟩ =
      ten ⟨_, ten M N, unit M N, assoc M N⟩ P ≫ (α_ M.A N.A P.A).hom
  /-- The left unitors are linear. -/
  leftUnitor : ∀ M : T.Algebra,
    T.map (λ_ M.A).hom ≫ M.a = ten ⟨_, u, unit_unit, unit_assoc⟩ M ≫ (λ_ M.A).hom
  /-- The right unitors are linear. -/
  rightUnitor : ∀ M : T.Algebra,
    T.map (ρ_ M.A).hom ≫ M.a = ten M ⟨_, u, unit_unit, unit_assoc⟩ ≫ (ρ_ M.A).hom

omit [MonoidalCategory C] in
/-- The extension of a morphism to the free module is linear. -/
theorem extension_mul {Z : C} (P : T.Algebra) (g : Z ⟶ P.A) :
    T.μ.app Z ≫ T.map g ≫ P.a = T.map (T.map g ≫ P.a) ≫ P.a := by
  have e : T.μ.app Z ≫ T.map g = T.map (T.map g) ≫ T.μ.app P.A := (T.μ.naturality g).symm
  rw [← Category.assoc, e, Category.assoc, P.assoc, T.map_comp_assoc]

omit [MonoidalCategory C] in
/-- The extension of a morphism to the free module restricts to it along the unit. -/
theorem extension_unit {Z : C} (P : T.Algebra) (g : Z ⟶ P.A) :
    T.η.app Z ≫ T.map g ≫ P.a = g := by
  have e : g ≫ T.η.app P.A = T.η.app Z ≫ T.map g := T.η.naturality g
  rw [← Category.assoc, ← e, Category.assoc, P.unit, Category.comp_id]

omit [MonoidalCategory C] in
/-- The identity of a free module is linear. -/
theorem id_linear (W : C) : T.map (𝟙 (T.obj W)) ≫ T.μ.app W = T.μ.app W ≫ 𝟙 (T.obj W) := by
  rw [Category.comp_id]
  exact (congrArg (· ≫ _) (T.map_id _)).trans (Category.id_comp _)

namespace IsModuleTensor

variable {T} {ten : ∀ M N : T.Algebra, T.obj (M.A ⊗ N.A) ⟶ M.A ⊗ N.A}
  {u : T.obj (𝟙_ C) ⟶ 𝟙_ C} (h : T.IsModuleTensor ten u)

include h

/-- The comultiplication of a tensor product of modules, `T(η ⊗ η)` followed by the action on
two free modules. -/
abbrev comul (_ : T.IsModuleTensor ten u) (X Y : C) : T.obj (X ⊗ Y) ⟶ T.obj X ⊗ T.obj Y :=
  T.map (T.η.app X ⊗ₘ T.η.app Y) ≫ ten (T.free.obj X) (T.free.obj Y)

/-- The comultiplication is linear from the free module. -/
theorem mul_comul (X Y : C) :
    T.μ.app (X ⊗ Y) ≫ h.comul X Y =
      T.map (h.comul X Y) ≫ ten (T.free.obj X) (T.free.obj Y) :=
  T.extension_mul ⟨_, ten (T.free.obj X) (T.free.obj Y), h.unit _ _, h.assoc _ _⟩
    (T.η.app X ⊗ₘ T.η.app Y)

/-- The comultiplication extends `η ⊗ η`. -/
theorem unit_comul (X Y : C) :
    T.η.app (X ⊗ Y) ≫ h.comul X Y = T.η.app X ⊗ₘ T.η.app Y :=
  T.extension_unit ⟨_, ten (T.free.obj X) (T.free.obj Y), h.unit _ _, h.assoc _ _⟩
    (T.η.app X ⊗ₘ T.η.app Y)

/-- A comultiplication followed by linear maps is the action on their targets. -/
theorem comul_comp {X Y : C} {M N : T.Algebra} (f : T.obj X ⟶ M.A) (g : T.obj Y ⟶ N.A)
    (hf : T.map f ≫ M.a = T.μ.app X ≫ f) (hg : T.map g ≫ N.a = T.μ.app Y ≫ g)
    {f₀ : X ⟶ M.A} {g₀ : Y ⟶ N.A} (hf₀ : T.η.app X ≫ f = f₀) (hg₀ : T.η.app Y ≫ g = g₀) :
    h.comul X Y ≫ (f ⊗ₘ g) = T.map (f₀ ⊗ₘ g₀) ≫ ten M N := by
  subst hf₀ hg₀
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (h.natural (M := T.free.obj X) (N := T.free.obj Y) ⟨f, hf⟩ ⟨g, hg⟩).symm)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (T.map_comp _ _).symm.trans (congrArg T.map (tensorHom_comp_tensorHom _ _ _ _))

/-- The action on a tensor product is the comultiplication followed by the two actions. -/
theorem comul_action (M N : T.Algebra) : h.comul M.A N.A ≫ (M.a ⊗ₘ N.a) = ten M N := by
  refine (h.comul_comp M.a N.a M.assoc.symm N.assoc.symm M.unit N.unit).trans ?_
  simp

/-- A comultiplication is natural. -/
theorem comul_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    h.comul X Y ≫ (T.map f ⊗ₘ T.map g) = T.map (f ⊗ₘ g) ≫ h.comul X' Y' := by
  refine (h.comul_comp (M := T.free.obj X') (N := T.free.obj Y') (T.map f) (T.map g)
    (T.μ.naturality f) (T.μ.naturality g) (T.η.naturality f).symm
    (T.η.naturality g).symm).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) (Eq.trans ?_ (T.map_comp _ _))
  exact congrArg T.map (tensorHom_comp_tensorHom _ _ _ _).symm

/-- The comultiplications satisfy the associativity of an opmonoidal functor. -/
theorem comul_assoc (X Y Z : C) :
    h.comul (X ⊗ Y) Z ≫ h.comul X Y ▷ T.obj Z ≫ (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom =
      T.map (α_ X Y Z).hom ≫ h.comul X (Y ⊗ Z) ≫ T.obj X ◁ h.comul Y Z := by
  let A := T.free.obj X
  let B := T.free.obj Y
  let D := T.free.obj Z
  let AB : T.Algebra := ⟨_, ten A B, h.unit A B, h.assoc A B⟩
  let BD : T.Algebra := ⟨_, ten B D, h.unit B D, h.assoc B D⟩
  have e₁ := h.comul_comp (M := AB) (N := D) (h.comul X Y) (𝟙 (T.obj Z))
    (h.mul_comul X Y).symm (T.id_linear Z) (h.unit_comul X Y) (Category.comp_id _)
  have e₂ := h.comul_comp (M := A) (N := BD) (𝟙 (T.obj X)) (h.comul Y Z)
    (T.id_linear X) (h.mul_comul Y Z).symm (Category.comp_id _) (h.unit_comul Y Z)
  have e₃ := h.associator A B D
  replace e₁ := (congrArg (h.comul (X ⊗ Y) Z ≫ ·) (tensorHom_id _ _).symm).trans e₁
  replace e₂ := (congrArg (h.comul X (Y ⊗ Z) ≫ ·) (id_tensorHom _ _).symm).trans e₂
  refine Eq.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)) ?_
  refine Eq.trans ?_ (congrArg (T.map (α_ X Y Z).hom ≫ ·) e₂).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₃.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ?_
  refine (T.map_comp _ _).symm.trans (Eq.trans ?_ (T.map_comp _ _))
  exact congrArg T.map (associator_naturality _ _ _)

/-- The counit is a unit for the comultiplications on the left. -/
theorem comul_counit_left (X : C) :
    T.map (λ_ X).inv ≫ h.comul (𝟙_ C) X ≫ u ▷ T.obj X ≫ (λ_ (T.obj X)).hom = 𝟙 _ := by
  let U : T.Algebra := ⟨_, u, h.unit_unit, h.unit_assoc⟩
  have e := h.comul_comp (M := U) (N := T.free.obj X) u (𝟙 (T.obj X)) h.unit_assoc.symm
    (T.id_linear X) h.unit_unit (Category.comp_id _)
  replace e := (congrArg (h.comul (𝟙_ C) X ≫ ·) (tensorHom_id _ _).symm).trans e
  refine (congrArg (T.map (λ_ X).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (h.leftUnitor (T.free.obj X)).symm))))).trans ?_
  let η' : X ⟶ T.obj X := T.η.app X
  change T.map (λ_ X).inv ≫ T.map (𝟙 (𝟙_ C) ⊗ₘ η') ≫ T.map (λ_ (T.obj X)).hom ≫ T.μ.app X =
      𝟙 (T.obj X)
  rw [← T.map_comp_assoc, ← T.map_comp_assoc]
  refine (congrArg (fun f => T.map f ≫ T.μ.app X) ?_).trans (T.right_unit X)
  show _ = η'
  simp

/-- The counit is a unit for the comultiplications on the right. -/
theorem comul_counit_right (X : C) :
    T.map (ρ_ X).inv ≫ h.comul X (𝟙_ C) ≫ T.obj X ◁ u ≫ (ρ_ (T.obj X)).hom = 𝟙 _ := by
  let U : T.Algebra := ⟨_, u, h.unit_unit, h.unit_assoc⟩
  have e := h.comul_comp (M := T.free.obj X) (N := U) (𝟙 (T.obj X)) u
    (T.id_linear X) h.unit_assoc.symm (Category.comp_id _) h.unit_unit
  replace e := (congrArg (h.comul X (𝟙_ C) ≫ ·) (id_tensorHom _ _).symm).trans e
  refine (congrArg (T.map (ρ_ X).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (h.rightUnitor (T.free.obj X)).symm))))).trans ?_
  let η' : X ⟶ T.obj X := T.η.app X
  change T.map (ρ_ X).inv ≫ T.map (η' ⊗ₘ 𝟙 (𝟙_ C)) ≫ T.map (ρ_ (T.obj X)).hom ≫ T.μ.app X =
      𝟙 (T.obj X)
  rw [← T.map_comp_assoc, ← T.map_comp_assoc]
  refine (congrArg (fun f => T.map f ≫ T.μ.app X) ?_).trans (T.right_unit X)
  show _ = η'
  simp

/-- The opmonoidal structure of the actions. -/
abbrev oplax : T.toFunctor.OplaxMonoidal where
  η := u
  δ := h.comul
  δ_natural_left {X X'} f Y := by simpa using h.comul_natural f (𝟙 Y)
  δ_natural_right {Y Y'} X f := by simpa using h.comul_natural (𝟙 X) f
  oplax_associativity := h.comul_assoc
  oplax_left_unitality X := by
    rw [← cancel_mono (λ_ (T.obj X)).hom, Iso.inv_hom_id]
    simpa using (h.comul_counit_left X).symm
  oplax_right_unitality X := by
    rw [← cancel_mono (ρ_ (T.obj X)).hom, Iso.inv_hom_id]
    simpa using (h.comul_counit_right X).symm

/-- The actions are those of a bimonad structure: `(r ⊗ s) T₂(M, N)` on tensor products and `T₀`
on the unit object. -/
theorem exists_bimonad :
    ∃ _ : T.toFunctor.OplaxMonoidal, T.IsBimonad ∧ Functor.OplaxMonoidal.η T.toFunctor = u ∧
      ∀ M N : T.Algebra,
        Functor.OplaxMonoidal.δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a) = ten M N := by
  let _ := h.oplax
  exact ⟨h.oplax,
    { unit_δ := h.unit_comul
      unit_counit := h.unit_unit
      mul_δ := fun X Y => (h.mul_comul X Y).trans
        (congrArg (T.map (h.comul X Y) ≫ ·) (h.comul_action (T.free.obj X) (T.free.obj Y)).symm)
      mul_counit := h.unit_assoc },
    rfl, h.comul_action⟩

end IsModuleTensor

/-- The comultiplication of a bimonad is recovered from the action on tensor products of free
modules. -/
theorem bimonad_comul_eq [T.toFunctor.OplaxMonoidal] (X Y : C) :
    Functor.OplaxMonoidal.δ T.toFunctor X Y =
      T.map (T.η.app X ⊗ₘ T.η.app Y) ≫
        Functor.OplaxMonoidal.δ T.toFunctor (T.obj X) (T.obj Y) ≫
          (T.μ.app X ⊗ₘ T.μ.app Y) := by
  rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, T.right_unit,
    T.right_unit, id_tensorHom_id, Category.comp_id]
  rfl

/-- The tensor product and the unit of the modules of a bimonad are actions of this kind. -/
theorem isModuleTensor_of_bimonad [T.toFunctor.OplaxMonoidal] [T.IsBimonad] :
    T.IsModuleTensor (fun M N => (Algebra.monoidalCategory.tensorObj M N).a)
        ((Algebra.monoidalCategory (T := T)).tensorUnit).a where
  unit M N := (Algebra.monoidalCategory.tensorObj M N).unit
  assoc M N := (Algebra.monoidalCategory.tensorObj M N).assoc
  unit_unit := ((Algebra.monoidalCategory (T := T)).tensorUnit).unit
  unit_assoc := ((Algebra.monoidalCategory (T := T)).tensorUnit).assoc
  natural f g := ((Algebra.monoidalCategory (T := T)).tensorHom f g).h
  associator M N P := ((Algebra.monoidalCategory (T := T)).associator M N P).hom.h
  leftUnitor M := ((Algebra.monoidalCategory (T := T)).leftUnitor M).hom.h
  rightUnitor M := ((Algebra.monoidalCategory (T := T)).rightUnitor M).hom.h

end CategoryTheory.Monad
