/-
Right modules as a pseudofunctor from algebras to module categories.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.DefectTQFT.ModuleCategory.Bicategory
import Canon.Lemmas.DefectTQFT.BicategoryWhiskering
import Canon.Lemmas.DefectTQFT.BimodTensor
import Canon.TensorCat.RightModule.LeftAction
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Right modules over algebras

An algebra of a linear monoidal category gives the module category of its right modules, an
`A`–`B`-bimodule `P` the module functor `N ↦ N ⊗_A P`, and a morphism `g` of bimodules the
transformation with components `N ⊗_A g`.  These form a pseudofunctor.

* `DefectTQFT.RightModules.tensorObj P N`: the right module `N ⊗_A P`.
* `DefectTQFT.rightModules k C`: the pseudofunctor.
-/

universe w v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory Limits MonObj MonoidalLeftAction TensorCat BimodTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

namespace RightModules

variable {A B D : AlgebraBicat C}

/-- The trivial algebra, as an object of the bicategory. -/
abbrev unitAlgebra (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] : AlgebraBicat C :=
  ⟨Mon.trivial C⟩

/-- A right module as a bimodule whose left algebra is trivial. -/
abbrev asBimod (N : RightMod A.toMon.X) : Bimod (unitAlgebra C).toMon A.toMon where
  X := N.X
  actLeft := (λ_ N.X).hom
  one_actLeft := by
    change (𝟙 (𝟙_ C)) ▷ N.X ≫ (λ_ N.X).hom = (λ_ N.X).hom
    simp
  left_assoc := by
    change (λ_ (𝟙_ C)).hom ▷ N.X ≫ (λ_ N.X).hom =
      (α_ (𝟙_ C) (𝟙_ C) N.X).hom ≫ 𝟙_ C ◁ (λ_ N.X).hom ≫ (λ_ N.X).hom
    monoidal
  actRight := N.act
  actRight_one := N.act_one
  right_assoc := N.act_mul
  middle_assoc := by
    change (λ_ N.X).hom ▷ A.toMon.X ≫ N.act =
      (α_ (𝟙_ C) N.X A.toMon.X).hom ≫ 𝟙_ C ◁ N.act ≫ (λ_ N.X).hom
    rw [leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc]
    simp

/-- A morphism of right modules as a morphism of bimodules. -/
def asBimodMap {N N' : RightMod A.toMon.X} (f : N ⟶ N') : asBimod N ⟶ asBimod N' where
  hom := f.1
  left_act_hom := (leftUnitor_naturality f.1).symm
  right_act_hom := f.2

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The right `B`-module `N ⊗_A P` of a right `A`-module and an `A`–`B`-bimodule. -/
noncomputable abbrev tensorObj (P : A ⟶ B) (N : RightMod A.toMon.X) : RightMod B.toMon.X where
  X := ((asBimod N).tensorBimod P).X
  act := ((asBimod N).tensorBimod P).actRight
  act_one := ((asBimod N).tensorBimod P).actRight_one
  act_mul := ((asBimod N).tensorBimod P).right_assoc

/-- The projection `N ⊗ P ⟶ N ⊗_A P`. -/
noncomputable def projection (P : A ⟶ B) (N : RightMod A.toMon.X) :
    N.X ⊗ P.X ⟶ (tensorObj P N).X :=
  Bimod.tensorπ (asBimod N) P

/-- The projection is an epimorphism. -/
instance epi_projection (P : A ⟶ B) (N : RightMod A.toMon.X) : Epi (projection P N) :=
  Bimod.epi_tensorπ (asBimod N) P

/-- The projection tensored from the left is an epimorphism. -/
instance epi_whiskerLeft_projection (P : A ⟶ B) (N : RightMod A.toMon.X) (c : C) :
    Epi (c ◁ projection P N) :=
  Bimod.epi_whiskerLeft_tensorπ (asBimod N) P c

/-- The projection coequalises the two actions of `A`. -/
@[reassoc]
theorem projection_condition (P : A ⟶ B) (N : RightMod A.toMon.X) :
    N.act ▷ P.X ≫ projection P N =
      ((α_ _ _ _).hom ≫ N.X ◁ P.actLeft) ≫ projection P N :=
  (Bimod.tensorπ_condition (asBimod N) P).trans (Category.assoc _ _ _).symm

/-- The action of `B` on `N ⊗_A P`. -/
@[reassoc]
theorem projection_act (P : A ⟶ B) (N : RightMod A.toMon.X) :
    projection P N ▷ B.toMon.X ≫ (tensorObj P N).act =
      (α_ _ _ _).hom ≫ N.X ◁ P.actRight ≫ projection P N :=
  Bimod.tensorπ_whiskerRight_actRight (asBimod N) P

/-- The morphism `f ⊗_A P`. -/
noncomputable abbrev tensorMap (P : A ⟶ B) {N N' : RightMod A.toMon.X} (f : N ⟶ N') :
    tensorObj P N ⟶ tensorObj P N' :=
  ⟨(Bimod.whiskerRight (asBimodMap f) P).hom,
    (Bimod.whiskerRight (asBimodMap f) P).right_act_hom⟩

/-- The projection after `f ⊗_A P`. -/
@[reassoc]
theorem projection_map (P : A ⟶ B) {N N' : RightMod A.toMon.X} (f : N ⟶ N') :
    projection P N ≫ (tensorMap P f).1 = f.1 ▷ P.X ≫ projection P N' :=
  Bimod.tensorπ_whiskerRight_hom (asBimodMap f) P

/-- `𝟙 ⊗_A P` is an identity. -/
theorem tensorMap_id (P : A ⟶ B) (N : RightMod A.toMon.X) : tensorMap P (𝟙 N) = 𝟙 _ :=
  RightMod.hom_ext ((cancel_epi (projection P N)).1 (by
    rw [projection_map, RightMod.id_val, RightMod.id_val, id_whiskerRight]
    exact (Category.id_comp _).trans (Category.comp_id _).symm))

/-- `(f ≫ g) ⊗_A P` is a composite. -/
theorem tensorMap_comp (P : A ⟶ B) {N N' N'' : RightMod A.toMon.X} (f : N ⟶ N') (g : N' ⟶ N'') :
    tensorMap P (f ≫ g) = tensorMap P f ≫ tensorMap P g :=
  RightMod.hom_ext ((cancel_epi (projection P _)).1 (by
    rw [projection_map, RightMod.comp_val, RightMod.comp_val, projection_map_assoc,
      projection_map, comp_whiskerRight, Category.assoc]))

/-- The functor `N ↦ N ⊗_A P` from right `A`-modules to right `B`-modules. -/
noncomputable abbrev tensor (P : A ⟶ B) : RightMod A.toMon.X ⥤ RightMod B.toMon.X where
  obj := tensorObj P
  map := tensorMap P
  map_id := tensorMap_id P
  map_comp := tensorMap_comp P

/-- The map defining the lineator coequalises the two actions of `A`. -/
theorem lineator_condition (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    c ◁ (N.act ▷ P.X) ≫ (α_ c N.X P.X).inv ≫ projection P (c ⊙ₗ N) =
      c ◁ ((α_ _ _ _).hom ≫ N.X ◁ P.actLeft) ≫ (α_ c N.X P.X).inv ≫ projection P (c ⊙ₗ N) := by
  have h := projection_condition P (c ⊙ₗ N)
  change c ◁ (N.act ▷ P.X) ≫ (α_ c N.X P.X).inv ≫ projection P (c ⊙ₗ N) =
    c ◁ ((α_ _ _ _).hom ≫ N.X ◁ P.actLeft) ≫ (α_ c N.X P.X).inv ≫ projection P (c ⊙ₗ N)
  change ((α_ c N.X A.toMon.X).hom ≫ c ◁ N.act) ▷ P.X ≫ projection P (c ⊙ₗ N) =
    ((α_ (c ⊗ N.X) A.toMon.X P.X).hom ≫ (c ⊗ N.X) ◁ P.actLeft) ≫ projection P (c ⊙ₗ N) at h
  rw [← cancel_epi ((α_ c (N.X ⊗ A.toMon.X) P.X).hom),
    ← cancel_epi ((α_ c N.X A.toMon.X).hom ▷ P.X)]
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [comp_whiskerRight, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc]
  · simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, tensor_whiskerLeft]
    monoidal

/-- The morphism `c ⊗ (N ⊗_A P) ⟶ (c ⊗ N) ⊗_A P`. -/
noncomputable def lineator (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    c ⊗ (tensorObj P N).X ⟶ (tensorObj P (c ⊙ₗ N)).X :=
  whiskerLeftDesc (asBimod N) P c ((α_ c N.X P.X).inv ≫ projection P (c ⊙ₗ N))
    (lineator_condition P c N)

/-- The lineator on the projections. -/
@[reassoc]
theorem projection_lineator (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    c ◁ projection P N ≫ lineator P c N = (α_ c N.X P.X).inv ≫ projection P (c ⊙ₗ N) :=
  tensorπ_whiskerLeftDesc (asBimod N) P c _ _

/-- The map defining the inverse lineator coequalises the two actions of `A`. -/
theorem lineatorInv_condition (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    ((α_ c N.X A.toMon.X).hom ≫ c ◁ N.act) ▷ P.X ≫ (α_ c N.X P.X).hom ≫ c ◁ projection P N =
      (α_ (c ⊗ N.X) A.toMon.X P.X).hom ≫ (c ⊗ N.X) ◁ P.actLeft ≫
        (α_ c N.X P.X).hom ≫ c ◁ projection P N := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, projection_condition]
  simp only [MonoidalCategory.whiskerLeft_comp, tensor_whiskerLeft, Category.assoc]
  monoidal

/-- The morphism `(c ⊗ N) ⊗_A P ⟶ c ⊗ (N ⊗_A P)`. -/
noncomputable def lineatorInv (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    (tensorObj P (c ⊙ₗ N)).X ⟶ c ⊗ (tensorObj P N).X :=
  Bimod.tensorDesc (asBimod (c ⊙ₗ N)) P ((α_ c N.X P.X).hom ≫ c ◁ projection P N)
    (lineatorInv_condition P c N)

/-- The inverse lineator on the projection. -/
@[reassoc]
theorem projection_lineatorInv (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    projection P (c ⊙ₗ N) ≫ lineatorInv P c N = (α_ c N.X P.X).hom ≫ c ◁ projection P N :=
  Bimod.tensorπ_tensorDesc (asBimod (c ⊙ₗ N)) P _ _

/-- The lineator is a morphism of right modules. -/
theorem lineator_intertwine (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    (c ⊙ₗ tensorObj P N).act ≫ lineator P c N =
      lineator P c N ▷ B.toMon.X ≫ (tensorObj P (c ⊙ₗ N)).act := by
  have : Epi ((c ◁ projection P N) ▷ B.toMon.X) :=
    epi_whiskerRight_whiskerLeft_tensorπ (asBimod N) P c B.toMon.X
  refine (cancel_epi ((c ◁ projection P N) ▷ B.toMon.X)).1 ?_
  change (c ◁ projection P N) ▷ B.toMon.X ≫
      ((α_ c (tensorObj P N).X B.toMon.X).hom ≫ c ◁ (tensorObj P N).act) ≫ lineator P c N = _
  rw [← comp_whiskerRight_assoc, projection_lineator, comp_whiskerRight]
  simp only [Category.assoc]
  rw [projection_act, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, projection_act,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, projection_lineator]
  change _ = _ ≫ (α_ (c ⊗ N.X) P.X B.toMon.X).hom ≫ (c ⊗ N.X) ◁ P.actRight ≫ _
  simp only [tensor_whiskerLeft, Category.assoc]
  monoidal

/-- The two lineators compose to the identity of `c ⊗ (N ⊗_A P)`. -/
theorem lineator_lineatorInv (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    lineator P c N ≫ lineatorInv P c N = 𝟙 _ := by
  refine (cancel_epi (c ◁ projection P N)).1 ?_
  rw [projection_lineator_assoc, projection_lineatorInv, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The two lineators compose to the identity of `(c ⊗ N) ⊗_A P`. -/
theorem lineatorInv_lineator (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    lineatorInv P c N ≫ lineator P c N = 𝟙 _ := by
  refine (cancel_epi (projection P (c ⊙ₗ N))).1 ?_
  rw [projection_lineatorInv_assoc, projection_lineator, Iso.hom_inv_id_assoc, Category.comp_id]

/-- The inverse lineator is a morphism of right modules. -/
theorem lineatorInv_intertwine (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    (tensorObj P (c ⊙ₗ N)).act ≫ lineatorInv P c N =
      lineatorInv P c N ▷ B.toMon.X ≫ (c ⊙ₗ tensorObj P N).act := by
  have : IsIso (lineator P c N) :=
    ⟨lineatorInv P c N, lineator_lineatorInv P c N, lineatorInv_lineator P c N⟩
  rw [← cancel_epi (lineator P c N ▷ B.toMon.X), ← Category.assoc, ← lineator_intertwine,
    Category.assoc, lineator_lineatorInv, ← comp_whiskerRight_assoc,
    lineator_lineatorInv, id_whiskerRight]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The lineator, as an isomorphism of right modules. -/
noncomputable def lineatorIso (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X) :
    c ⊙ₗ tensorObj P N ≅ tensorObj P (c ⊙ₗ N) where
  hom := ⟨lineator P c N, lineator_intertwine P c N⟩
  inv := ⟨lineatorInv P c N, lineatorInv_intertwine P c N⟩
  hom_inv_id := RightMod.hom_ext (lineator_lineatorInv P c N)
  inv_hom_id := RightMod.hom_ext (lineatorInv_lineator P c N)

/-- The lineators are natural in the acting object. -/
theorem lineator_natural_left (P : A ⟶ B) {c c' : C} (f : c ⟶ c') (N : RightMod A.toMon.X) :
    f ▷ (tensorObj P N).X ≫ lineator P c' N =
      lineator P c N ≫ (tensorMap P (f ⊵ₗ N)).1 := by
  refine (cancel_epi (c ◁ projection P N)).1 ?_
  rw [whisker_exchange_assoc, projection_lineator, projection_lineator_assoc, projection_map,
    associator_inv_naturality_left_assoc]
  rfl

/-- The lineators are natural in the module. -/
theorem lineator_natural_right (P : A ⟶ B) (c : C) {N N' : RightMod A.toMon.X} (g : N ⟶ N') :
    c ◁ (tensorMap P g).1 ≫ lineator P c N' =
      lineator P c N ≫ (tensorMap P (c ⊴ₗ g)).1 := by
  refine (cancel_epi (c ◁ projection P N)).1 ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, projection_map,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, projection_lineator,
    projection_lineator_assoc, projection_map, associator_inv_naturality_middle_assoc]
  rfl

/-- The lineators respect the associators of the actions. -/
theorem lineator_assoc (P : A ⟶ B) (c c' : C) (N : RightMod A.toMon.X) :
    lineator P (c ⊗ c') N ≫ (tensorMap P (αₗ c c' N).hom).1 =
      (α_ c c' (tensorObj P N).X).hom ≫ c ◁ lineator P c' N ≫ lineator P c (c' ⊙ₗ N) := by
  refine (cancel_epi ((c ⊗ c') ◁ projection P N)).1 ?_
  rw [projection_lineator_assoc, projection_map, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, projection_lineator,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, projection_lineator]
  change (α_ (c ⊗ c') N.X P.X).inv ≫ (α_ c c' N.X).hom ▷ P.X ≫
      projection P (c ⊙ₗ c' ⊙ₗ N) =
    (α_ c c' (N.X ⊗ P.X)).hom ≫ c ◁ (α_ c' N.X P.X).inv ≫
      (α_ c (c' ⊗ N.X) P.X).inv ≫ projection P (c ⊙ₗ c' ⊙ₗ N)
  monoidal

/-- The lineators respect the unit of the action. -/
theorem lineator_unit (P : A ⟶ B) (N : RightMod A.toMon.X) :
    (λ_ (tensorObj P N).X).hom = lineator P (𝟙_ C) N ≫ (tensorMap P (λₗ N).hom).1 := by
  refine (cancel_epi (𝟙_ C ◁ projection P N)).1 ?_
  rw [projection_lineator_assoc, projection_map, leftUnitor_naturality]
  change _ = (α_ (𝟙_ C) N.X P.X).inv ≫ (λ_ N.X).hom ▷ P.X ≫ projection P N
  rw [leftUnitor_tensor_hom, Category.assoc]

/-- The inverse lineators are natural in the acting object. -/
theorem lineatorInv_natural_left (P : A ⟶ B) {c c' : C} (f : c ⟶ c') (N : RightMod A.toMon.X) :
    (tensor P).map (f ⊵ₗ N) ≫ (lineatorIso P c' N).inv =
      (lineatorIso P c N).inv ≫ f ⊵ₗ tensorObj P N := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (RightMod.hom_ext (lineator_natural_left P f N)).symm

/-- The inverse lineators are natural in the module. -/
theorem lineatorInv_natural_right (P : A ⟶ B) (c : C) {N N' : RightMod A.toMon.X} (g : N ⟶ N') :
    (tensor P).map (c ⊴ₗ g) ≫ (lineatorIso P c N').inv =
      (lineatorIso P c N).inv ≫ c ⊴ₗ (tensor P).map g := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (RightMod.hom_ext (lineator_natural_right P c g)).symm

/-- The inverse lineators respect the associators of the actions. -/
theorem lineatorInv_assoc (P : A ⟶ B) (c c' : C) (N : RightMod A.toMon.X) :
    (lineatorIso P (c ⊗ c') N).inv ≫ (αₗ c c' (tensorObj P N)).hom =
      (tensor P).map (αₗ c c' N).hom ≫ (lineatorIso P c (c' ⊙ₗ N)).inv ≫
        c ⊴ₗ (lineatorIso P c' N).inv := by
  rw [← cancel_epi (lineatorIso P (c ⊗ c') N).hom, Iso.hom_inv_id_assoc, ← Category.assoc,
    show (lineatorIso P (c ⊗ c') N).hom ≫ (tensor P).map (αₗ c c' N).hom =
      (αₗ c c' (tensorObj P N)).hom ≫ c ⊴ₗ (lineatorIso P c' N).hom ≫
        (lineatorIso P c (c' ⊙ₗ N)).hom from RightMod.hom_ext (lineator_assoc P c c' N)]
  simp [← actionHomRight_comp]

/-- The inverse lineators respect the unit of the action. -/
theorem lineatorInv_unit (P : A ⟶ B) (N : RightMod A.toMon.X) :
    (λₗ (tensorObj P N)).inv = (tensor P).map (λₗ N).inv ≫ (lineatorIso P (𝟙_ C) N).inv := by
  rw [← cancel_mono (lineatorIso P (𝟙_ C) N).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_comp_eq,
    show (λₗ (tensorObj P N)).hom =
      (lineatorIso P (𝟙_ C) N).hom ≫ (tensor P).map (λₗ N).hom from
        RightMod.hom_ext (lineator_unit P N),
    Category.assoc, ← (tensor P).map_comp, Iso.hom_inv_id, (tensor P).map_id]
  exact (Category.comp_id _).symm

/-- `N ↦ N ⊗_A P` is a module functor. -/
noncomputable instance tensor_leftLinear (P : A ⟶ B) : (tensor P).LeftLinear C where
  μₗ c N := (lineatorIso P c N).hom
  δₗ c N := (lineatorIso P c N).inv
  μₗ_naturality_left f N := RightMod.hom_ext (lineator_natural_left P f N)
  μₗ_naturality_right c _ _ g := RightMod.hom_ext (lineator_natural_right P c g)
  μₗ_associativity c c' N := RightMod.hom_ext (lineator_assoc P c c' N)
  μₗ_unitality N := RightMod.hom_ext (lineator_unit P N)
  δₗ_naturality_left f N := lineatorInv_natural_left P f N
  δₗ_naturality_right c _ _ g := lineatorInv_natural_right P c g
  δₗ_associativity c c' N := lineatorInv_assoc P c c' N
  δₗ_unitality_inv N := lineatorInv_unit P N
  μₗ_comp_δₗ c N := (lineatorIso P c N).hom_inv_id
  δₗ_comp_μₗ c N := (lineatorIso P c N).inv_hom_id

/-- A right module as a 1-morphism from the trivial algebra. -/
abbrev asHom (N : RightMod A.toMon.X) : unitAlgebra C ⟶ A := asBimod N

/-- The morphisms `N ⊗_A g` commute with the lineators. -/
theorem whiskerLeft_lineatorInv {P Q : A ⟶ B} (g : P ⟶ Q) (c : C) (N : RightMod A.toMon.X) :
    lineatorInv P c N ≫ c ◁ (Bimod.whiskerLeft (asBimod N) g).hom =
      (Bimod.whiskerLeft (asBimod (c ⊙ₗ N)) g).hom ≫ lineatorInv Q c N := by
  refine (cancel_epi (projection P (c ⊙ₗ N))).1 ?_
  rw [projection_lineatorInv_assoc, ← MonoidalCategory.whiskerLeft_comp]
  change (α_ c N.X P.X).hom ≫ c ◁ (Bimod.tensorπ (asBimod N) P ≫ _) =
    Bimod.tensorπ (asBimod (c ⊙ₗ N)) P ≫ (Bimod.whiskerLeft (asBimod (c ⊙ₗ N)) g).hom ≫ _
  rw [Bimod.tensorπ_whiskerLeft_hom, Bimod.tensorπ_whiskerLeft_hom_assoc]
  change _ = (c ⊗ N.X) ◁ g.hom ≫ projection Q (c ⊙ₗ N) ≫ lineatorInv Q c N
  rw [projection_lineatorInv, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  rfl

/-- The morphism `N ⊗_A g` of right modules. -/
noncomputable abbrev tensorLeftMap {P Q : A ⟶ B} (g : P ⟶ Q) (N : RightMod A.toMon.X) :
    tensorObj P N ⟶ tensorObj Q N :=
  ⟨(Bimod.whiskerLeft (asBimod N) g).hom, (Bimod.whiskerLeft (asBimod N) g).right_act_hom⟩

/-- The morphisms `N ⊗_A g` are natural in `N`. -/
theorem tensorLeftMap_natural {P Q : A ⟶ B} (g : P ⟶ Q) {N N' : RightMod A.toMon.X} (f : N ⟶ N') :
    tensorMap P f ≫ tensorLeftMap g N' = tensorLeftMap g N ≫ tensorMap Q f :=
  RightMod.hom_ext (congrArg Bimod.Hom.hom (Bimod.whisker_exchange_bimod (asBimodMap f) g)).symm

/-- The isomorphism `N ⊗_A A ≅ N` of right modules. -/
noncomputable def tensorUnitIso (N : RightMod A.toMon.X) : tensorObj (𝟙 A) N ≅ N :=
  { hom := ⟨(Bimod.rightUnitorBimod (asBimod N)).hom.hom,
      (Bimod.rightUnitorBimod (asBimod N)).hom.right_act_hom⟩
    inv := ⟨(Bimod.rightUnitorBimod (asBimod N)).inv.hom,
      (Bimod.rightUnitorBimod (asBimod N)).inv.right_act_hom⟩
    hom_inv_id := RightMod.hom_ext
      (congrArg Bimod.Hom.hom (Bimod.rightUnitorBimod (asBimod N)).hom_inv_id)
    inv_hom_id := RightMod.hom_ext
      (congrArg Bimod.Hom.hom (Bimod.rightUnitorBimod (asBimod N)).inv_hom_id) }

/-- The isomorphisms `N ⊗_A A ≅ N` are natural. -/
theorem tensorUnitIso_natural {N N' : RightMod A.toMon.X} (f : N ⟶ N') :
    tensorMap (𝟙 A) f ≫ (tensorUnitIso N').hom = (tensorUnitIso N).hom ≫ f :=
  RightMod.hom_ext ((cancel_epi (projection (𝟙 A) N)).1 (by
      change projection (𝟙 A) N ≫ (tensorMap (𝟙 A) f).1 ≫
          (Bimod.rightUnitorBimod (asBimod N')).hom.hom =
        Bimod.tensorπ (asBimod N) (Bimod.regular A.toMon) ≫
          (Bimod.rightUnitorBimod (asBimod N)).hom.hom ≫ f.1
      rw [projection_map_assoc, reassoc_of% (Bimod.tensorπ_rightUnitor_hom (asBimod N))]
      exact (congrArg (f.1 ▷ A.toMon.X ≫ ·)
        (Bimod.tensorπ_rightUnitor_hom (asBimod N'))).trans f.2.symm))

/-- The isomorphisms `N ⊗_A A ≅ N` commute with the lineators. -/
theorem tensorUnitIso_lineator (c : C) (N : RightMod A.toMon.X) :
    (lineatorIso (𝟙 A) c N).inv ≫ c ⊴ₗ (tensorUnitIso N).hom =
      (tensorUnitIso (c ⊙ₗ N)).hom ≫ 𝟙 (c ⊙ₗ N) :=
  RightMod.hom_ext (by
    change lineatorInv (𝟙 A) c N ≫ c ◁ (Bimod.rightUnitorBimod (asBimod N)).hom.hom =
      (Bimod.rightUnitorBimod (asBimod (c ⊙ₗ N))).hom.hom ≫ 𝟙 (c ⊗ N.X)
    refine (cancel_epi (projection (𝟙 A) (c ⊙ₗ N))).1 ?_
    rw [projection_lineatorInv_assoc, ← MonoidalCategory.whiskerLeft_comp]
    refine Eq.trans ?_ (congrArg (projection (𝟙 A) (c ⊙ₗ N) ≫ ·) (Category.comp_id _)).symm
    change (α_ c N.X A.toMon.X).hom ≫ c ◁ (Bimod.tensorπ (asBimod N) (Bimod.regular A.toMon) ≫ _) =
      Bimod.tensorπ (asBimod (c ⊙ₗ N)) (Bimod.regular A.toMon) ≫ _
    refine Eq.trans ?_ (Bimod.tensorπ_rightUnitor_hom (asBimod (c ⊙ₗ N))).symm
    exact congrArg (fun t => (α_ c N.X A.toMon.X).hom ≫ c ◁ t)
      (Bimod.tensorπ_rightUnitor_hom (asBimod N)))

/-- The isomorphism `N ⊗_A (P ⊗_B Q) ≅ (N ⊗_A P) ⊗_B Q` of right modules. -/
noncomputable def tensorCompIso (P : A ⟶ B) (Q : B ⟶ D) (N : RightMod A.toMon.X) :
    tensorObj (P ≫ Q) N ≅ tensorObj Q (tensorObj P N) :=
  { hom := ⟨(Bimod.associatorBimod (asBimod N) P Q).inv.hom,
      (Bimod.associatorBimod (asBimod N) P Q).inv.right_act_hom⟩
    inv := ⟨(Bimod.associatorBimod (asBimod N) P Q).hom.hom,
      (Bimod.associatorBimod (asBimod N) P Q).hom.right_act_hom⟩
    hom_inv_id := RightMod.hom_ext
      (congrArg Bimod.Hom.hom (Bimod.associatorBimod (asBimod N) P Q).inv_hom_id)
    inv_hom_id := RightMod.hom_ext
      (congrArg Bimod.Hom.hom (Bimod.associatorBimod (asBimod N) P Q).hom_inv_id) }

/-- The associators are natural in the module. -/
theorem tensorCompIso_natural (P : A ⟶ B) (Q : B ⟶ D) {N N' : RightMod A.toMon.X} (f : N ⟶ N') :
    tensorMap (P ≫ Q) f ≫ (tensorCompIso P Q N').hom =
      (tensorCompIso P Q N).hom ≫ tensorMap Q (tensorMap P f) :=
  RightMod.hom_ext (by
      have h := congrArg Bimod.Hom.hom
        (Bimod.whiskerRight_comp_bimod (asBimodMap f) P Q)
      change (Bimod.whiskerRight (asBimodMap f) (P.tensorBimod Q)).hom = _ at h
      change (Bimod.whiskerRight (asBimodMap f) (P.tensorBimod Q)).hom ≫
          (Bimod.associatorBimod (asBimod N') P Q).inv.hom =
        (Bimod.associatorBimod (asBimod N) P Q).inv.hom ≫
          (Bimod.whiskerRight (Bimod.whiskerRight (asBimodMap f) P) Q).hom
      rw [h]
      simp only [Bimod.comp_hom', Category.assoc]
      rw [← Bimod.comp_hom' (Bimod.associatorBimod (asBimod N') P Q).hom, Iso.hom_inv_id,
        Bimod.id_hom', Category.comp_id])

/-- The associators commute with the lineators. -/
theorem tensorCompIso_lineator (P : A ⟶ B) (Q : B ⟶ D) (c : C) (N : RightMod A.toMon.X) :
    (lineatorIso (P ≫ Q) c N).inv ≫ c ⊴ₗ (tensorCompIso P Q N).hom =
      (tensorCompIso P Q (c ⊙ₗ N)).hom ≫
        tensorMap Q (lineatorIso P c N).inv ≫ (lineatorIso Q c (tensorObj P N)).inv :=
  RightMod.hom_ext (by
    change lineatorInv (P ≫ Q) c N ≫ c ◁ (Bimod.associatorBimod (asBimod N) P Q).inv.hom =
      (Bimod.associatorBimod (asBimod (c ⊙ₗ N)) P Q).inv.hom ≫
        (tensorMap Q (lineatorIso P c N).inv).1 ≫ lineatorInv Q c (tensorObj P N)
    have : Epi ((c ⊗ N.X) ◁ projection Q (tensorObj P N) ) :=
      Bimod.epi_whiskerLeft_tensorπ _ Q _
    have : Epi ((c ⊗ N.X) ◁ Bimod.tensorπ P Q) := Bimod.epi_whiskerLeft_tensorπ P Q _
    refine (cancel_epi (projection (P ≫ Q) (c ⊙ₗ N))).1 ?_
    refine (cancel_epi ((c ⊗ N.X) ◁ Bimod.tensorπ P Q)).1 ?_
    rw [projection_lineatorInv_assoc, ← MonoidalCategory.whiskerLeft_comp]
    change (c ⊗ N.X) ◁ Bimod.tensorπ P Q ≫ (α_ c N.X (P.tensorBimod Q).X).hom ≫
        c ◁ (Bimod.tensorπ (asBimod N) (P.tensorBimod Q) ≫ _) =
      (c ⊗ N.X) ◁ Bimod.tensorπ P Q ≫ Bimod.tensorπ (asBimod (c ⊙ₗ N)) (P.tensorBimod Q) ≫ _ ≫ _
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
    change (α_ c N.X (P.X ⊗ Q.X)).hom ≫ c ◁ ((asBimod N).X ◁ Bimod.tensorπ P Q ≫
        Bimod.tensorπ (asBimod N) (P.tensorBimod Q) ≫ _) =
      (asBimod (c ⊙ₗ N)).X ◁ Bimod.tensorπ P Q ≫
        Bimod.tensorπ (asBimod (c ⊙ₗ N)) (P.tensorBimod Q) ≫ _ ≫ _
    refine Eq.trans (congrArg (fun t => (α_ c N.X (P.X ⊗ Q.X)).hom ≫ c ◁ t)
      (tensorπ_associator_inv (asBimod N) P Q)) (Eq.trans ?_
        (tensorπ_associator_inv_assoc (asBimod (c ⊙ₗ N)) P Q _).symm)
    change _ = (α_ (c ⊗ N.X) P.X Q.X).inv ≫ projection P (c ⊙ₗ N) ▷ Q.X ≫
      projection Q (tensorObj P (c ⊙ₗ N)) ≫ _ ≫ _
    refine Eq.trans ?_ (congrArg
      (fun t => (α_ (c ⊗ N.X) P.X Q.X).inv ≫ projection P (c ⊙ₗ N) ▷ Q.X ≫ t)
      (projection_map_assoc Q (lineatorIso P c N).inv _)).symm
    change _ = _ ≫ projection P (c ⊙ₗ N) ▷ Q.X ≫ lineatorInv P c N ▷ Q.X ≫ _
    rw [← comp_whiskerRight_assoc, projection_lineatorInv]
    refine Eq.trans ?_ (congrArg (fun t => (α_ (c ⊗ N.X) P.X Q.X).inv ≫
      ((α_ c N.X P.X).hom ≫ c ◁ projection P N) ▷ Q.X ≫ t)
      (projection_lineatorInv Q c (tensorObj P N))).symm
    change (α_ c N.X (P.X ⊗ Q.X)).hom ≫ c ◁ ((α_ N.X P.X Q.X).inv ≫
        projection P N ▷ Q.X ≫ projection Q (tensorObj P N)) =
      (α_ (c ⊗ N.X) P.X Q.X).inv ≫ ((α_ c N.X P.X).hom ≫ c ◁ projection P N) ▷ Q.X ≫
        (α_ c (tensorObj P N).X Q.X).hom ≫ c ◁ projection Q (tensorObj P N)
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp]
    monoidal)

variable [Preadditive C] [MonoidalPreadditive C]

/-- `N ↦ N ⊗_A P` is additive. -/
instance tensor_additive (P : A ⟶ B) : (tensor P).Additive where
  map_add {N N'} {f g} := RightMod.hom_ext ((cancel_epi (projection P N)).1 (by
    change projection P N ≫ (tensorMap P (f + g)).1 =
      projection P N ≫ ((tensorMap P f).1 + (tensorMap P g).1)
    rw [projection_map, RightMod.add_val, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, projection_map, projection_map]))

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- `N ↦ N ⊗_A P` is linear. -/
instance tensor_linear (P : A ⟶ B) : (tensor P).Linear k where
  map_smul {N N'} f r := RightMod.hom_ext ((cancel_epi (projection P N)).1 (by
    change projection P N ≫ (tensorMap P (r • f)).1 =
      projection P N ≫ (r • (tensorMap P f).1)
    rw [projection_map, RightMod.smul_val, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, projection_map]))

/-- The module category of right modules over an algebra. -/
abbrev category (A : AlgebraBicat C) : LinearModuleCat.{w, v, max u v} k C where
  carrier := RightMod A.toMon.X
  actionLinear := RightMod.actionLinear k A.toMon.X

/-- The module functor `- ⊗_A P`. -/
noncomputable def functor (P : A ⟶ B) : category k A ⟶ category k B :=
  { functor := tensor P }

/-- The transformation `N ↦ N ⊗_A g` of a morphism of bimodules. -/
noncomputable def transformation {P Q : A ⟶ B} (g : P ⟶ Q) : functor k P ⟶ functor k Q :=
  ⟨{ app := fun N => tensorLeftMap g N
     naturality := fun _ _ f => tensorLeftMap_natural g f },
    fun c N => RightMod.hom_ext (whiskerLeft_lineatorInv g c N)⟩

/-- `- ⊗_A A` is the identity module functor. -/
noncomputable def unitIso (A : AlgebraBicat C) : functor k (𝟙 A) ≅ 𝟙 (category k A) :=
  LinearModuleCat.Hom.isoMk (NatIso.ofComponents tensorUnitIso tensorUnitIso_natural)
    tensorUnitIso_lineator

/-- `- ⊗_A (P ⊗_B Q)` is the composite of `- ⊗_A P` and `- ⊗_B Q`. -/
noncomputable def compIso (P : A ⟶ B) (Q : B ⟶ D) :
    functor k (P ≫ Q) ≅ functor k P ≫ functor k Q :=
  LinearModuleCat.Hom.isoMk
    (NatIso.ofComponents (tensorCompIso P Q) (tensorCompIso_natural P Q))
    (tensorCompIso_lineator P Q)

/-- Whiskering from the left agrees through the coherences. -/
theorem transformation_whiskerLeft (f : A ⟶ B) {g h : B ⟶ D} (τ : g ⟶ h) :
    transformation k (Bicategory.whiskerLeft f τ) =
      (compIso k f g).hom ≫ Bicategory.whiskerLeft (functor k f) (transformation k τ) ≫
        (compIso k f h).inv :=
  LinearModuleCat.Hom.ext_app fun N => RightMod.hom_ext
    (congrArg Bimod.Hom.hom (whiskerLeft_whiskerLeft_conj (asHom N) f τ))

/-- Whiskering from the right agrees through the coherences. -/
theorem transformation_whiskerRight {f g : A ⟶ B} (τ : f ⟶ g) (h : B ⟶ D) :
    transformation k (Bicategory.whiskerRight τ h) =
      (compIso k f h).hom ≫ Bicategory.whiskerRight (transformation k τ) (functor k h) ≫
        (compIso k g h).inv :=
  LinearModuleCat.Hom.ext_app fun N => RightMod.hom_ext
    (congrArg Bimod.Hom.hom (whiskerLeft_whiskerRight_conj (asHom N) τ h))

/-- The associators agree through the coherences. -/
theorem transformation_associator {E : AlgebraBicat C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) :
    transformation k (Bicategory.associator f g h).hom =
      (compIso k (f ≫ g) h).hom ≫ Bicategory.whiskerRight (compIso k f g).hom (functor k h) ≫
        (Bicategory.associator (functor k f) (functor k g) (functor k h)).hom ≫
          Bicategory.whiskerLeft (functor k f) (compIso k g h).inv ≫
            (compIso k f (g ≫ h)).inv :=
  LinearModuleCat.Hom.ext_app fun N => RightMod.hom_ext
    (congrArg Bimod.Hom.hom (whiskerLeft_associator_conj (asHom N) f g h))

/-- The left unitors agree through the coherences. -/
theorem transformation_leftUnitor (f : A ⟶ B) :
    transformation k (Bicategory.leftUnitor f).hom =
      (compIso k (𝟙 A) f).hom ≫ Bicategory.whiskerRight (unitIso k A).hom (functor k f) ≫
        (Bicategory.leftUnitor (functor k f)).hom :=
  LinearModuleCat.Hom.ext_app fun N => RightMod.hom_ext
    (congrArg Bimod.Hom.hom (whiskerLeft_leftUnitor_conj (asHom N) f))

/-- The right unitors agree through the coherences. -/
theorem transformation_rightUnitor (f : A ⟶ B) :
    transformation k (Bicategory.rightUnitor f).hom =
      (compIso k f (𝟙 B)).hom ≫ Bicategory.whiskerLeft (functor k f) (unitIso k B).hom ≫
        (Bicategory.rightUnitor (functor k f)).hom :=
  LinearModuleCat.Hom.ext_app fun N => RightMod.hom_ext
    (congrArg Bimod.Hom.hom (whiskerLeft_rightUnitor_conj (asHom N) f))

end RightModules

open RightModules

variable (k : Type w) [Field k] (C) [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **Right modules**, as a pseudofunctor from algebras and bimodules to module categories: an
algebra `A` goes to the module category of right `A`-modules, an `A`–`B`-bimodule `P` to
`N ↦ N ⊗_A P` and a morphism `g` to the family `N ⊗_A g`.

See more: kmrs-domain-walls-between p.21
Convention: defined on all algebras of a linear monoidal category whose tensor product preserves coequalisers; the relative product is Mathlib's chosen coequaliser. -/
noncomputable def rightModules :
    Pseudofunctor (AlgebraBicat C) (LinearModuleCat.{w, v, max u v} k C) where
  obj A := category k A
  map P := functor k P
  map₂ g := transformation k g
  map₂_id P := LinearModuleCat.Hom.ext_app fun N => RightMod.hom_ext
    (congrArg Bimod.Hom.hom (Bimod.whiskerLeft_id_bimod (M := asBimod N) (N := P)))
  map₂_comp g g' := LinearModuleCat.Hom.ext_app fun N => RightMod.hom_ext
    (congrArg Bimod.Hom.hom (Bimod.whiskerLeft_comp_bimod (asBimod N) g g'))
  mapId := unitIso k
  mapComp := compIso k
  map₂_whisker_left f _ _ τ := transformation_whiskerLeft k f τ
  map₂_whisker_right τ h := transformation_whiskerRight k τ h
  map₂_associator f g h := transformation_associator k f g h
  map₂_left_unitor f := transformation_leftUnitor k f
  map₂_right_unitor f := transformation_rightUnitor k f

end DefectTQFT
