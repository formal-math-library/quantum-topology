import Canon.CategoryTheory.Monoidal.Module.RelativeTensor
import Canon.CategoryTheory.Monoidal.TensorOver
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for tensoring with a bimodule

Tensoring with the regular bimodule is the identity functor, in every way of presenting it;
over the trivial algebra the tensor product is the tensor product of `A`; tensoring with a free right module `Y ⊗ R` is
tensoring with `Y`; a functor with only
one-point values, or tensoring with the two-point set, is no tensoring with a regular bimodule of
sets; and two functors with data
for one bimodule are isomorphic by a unique module isomorphism under the projections when
tensoring preserves coequalizers.
-/

namespace Bimod.TensorFunctorDataSanity

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
open scoped MonObj

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {R S : Mon A}

section Projection

variable {N : Bimod S R} {G : Mod A R.X ⥤ Mod A S.X} [G.RightLinear A]

/-- The map out of the tensor product of a map that identifies the two actions. -/
noncomputable def desc (T : TensorFunctorData N G) (X : Mod A R.X) {Z : A} (f : N.X ⊗ X.X ⟶ Z)
    (hf : N.actRight ▷ X.X ≫ f =
      ((α_ N.X R.X X.X).hom ≫ N.X ◁ (ModObj.smul (M := R.X) (X := X.X))) ≫ f) :
    (G.obj X).X ⟶ Z :=
  Cofork.IsColimit.desc (T.isColimit X) f hf

/-- The map out of the tensor product composes with the projection to the given map. -/
theorem π_desc (T : TensorFunctorData N G) (X : Mod A R.X) {Z : A} (f : N.X ⊗ X.X ⟶ Z)
    (hf : N.actRight ▷ X.X ≫ f =
      ((α_ N.X R.X X.X).hom ≫ N.X ◁ (ModObj.smul (M := R.X) (X := X.X))) ≫ f) :
    T.π X ≫ desc T X f hf = f :=
  Cofork.IsColimit.π_desc' (T.isColimit X) f hf

/-- The projection is an epimorphism. -/
theorem epi_π (T : TensorFunctorData N G) (X : Mod A R.X) : Epi (T.π X) :=
  ⟨fun _ _ h => Cofork.IsColimit.hom_ext (T.isColimit X) h⟩

/-- The values are the tensor products over `R` of `CategoryTheory.MonoidalCategory.TensorOver`:
any such product is isomorphic to the value by a unique isomorphism under the projections. -/
theorem existsUnique_iso_tensorOver (T : TensorFunctorData N G) (X : Mod A R.X)
    (o : TensorOver N.actRight (ModObj.smul (M := R.X) (X := X.X))) :
    ∃! e : o.pt ≅ (G.obj X).X, o.π ≫ e.hom = T.π X := by
  obtain ⟨f, hf, -⟩ := o.existsUnique_desc (T.π X) ((T.balanced X).trans (Category.assoc _ _ _))
  let g := desc T X o.π (o.condition.trans (Category.assoc _ _ _).symm)
  have hg : T.π X ≫ g = o.π := π_desc T X _ _
  obtain ⟨_, -, hu⟩ := o.existsUnique_desc o.π o.condition
  have h1 : f ≫ g = 𝟙 _ := (hu _ (by simp only [reassoc_of% hf, hg])).trans
    (hu _ (Category.comp_id _)).symm
  have := epi_π T X
  have h2 : g ≫ f = 𝟙 _ :=
    (cancel_epi (T.π X)).1 (((reassoc_of% hg) f).trans (hf.trans (Category.comp_id _).symm))
  refine ⟨⟨f, g, h1, h2⟩, hf, fun e he => ?_⟩
  obtain ⟨_, -, hv⟩ := o.existsUnique_desc (T.π X) ((T.balanced X).trans (Category.assoc _ _ _))
  exact Iso.ext ((hv _ he).trans (hv _ hf).symm)

end Projection

section Regular

/-- The action on a left module, between tensor products of `A`. -/
def act (X : Mod A R.X) : R.X ⊗ X.X ⟶ X.X := ModObj.smul (M := R.X) (X := X.X)

/-- The unit law of the action. -/
theorem one_act (X : Mod A R.X) : η[R.X] ▷ X.X ≫ act X = (λ_ X.X).hom :=
  ModObj.one_smul_self R.X X.X

/-- The associativity of the action. -/
theorem mul_act (X : Mod A R.X) :
    μ[R.X] ▷ X.X ≫ act X = (α_ R.X R.X X.X).hom ≫ R.X ◁ act X ≫ act X :=
  ModObj.mul_smul_self R.X X.X

/-- A module map commutes with the action. -/
theorem act_comp {X Y : Mod A R.X} (f : X ⟶ Y) : act X ≫ f.hom = R.X ◁ f.hom ≫ act Y :=
  f.isModHom.smul_hom

/-- The two actions on `R ⊗ X` agree after the action. -/
theorem act_balanced (X : Mod A R.X) :
    (Bimod.regular R).actRight ▷ X.X ≫ act X =
      ((α_ R.X R.X X.X).hom ≫ R.X ◁ act X) ≫ act X :=
  (mul_act X).trans (Category.assoc _ _ _).symm

/-- The unit followed by a map that identifies the two actions factors it through the action. -/
theorem act_unit_comp (X : Mod A R.X) {Z : A} (f : R.X ⊗ X.X ⟶ Z)
    (hf : μ[R.X] ▷ X.X ≫ f = ((α_ R.X R.X X.X).hom ≫ R.X ◁ act X) ≫ f) :
    act X ≫ (λ_ X.X).inv ≫ η[R.X] ▷ X.X ≫ f = f := by
  have h : R.X ◁ act X ≫ f = (α_ R.X R.X X.X).inv ≫ μ[R.X] ▷ X.X ≫ f := by
    rw [hf, Category.assoc, Iso.inv_hom_id_assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, h,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, MonObj.one_mul]
  monoidal

/-- The action exhibits the identity functor as tensoring with the regular bimodule. -/
noncomputable def regularData (R : Mon A) :
    TensorFunctorData (Bimod.regular R) (𝟭 (Mod A R.X)) where
  π X := act X
  balanced X := act_balanced X
  isColimit X := Cofork.IsColimit.mk _
    (fun s => (λ_ X.X).inv ≫ η[R.X] ▷ X.X ≫ s.π)
    (fun s => act_unit_comp X s.π s.condition)
    (fun s m hm => by
      have h : act X ≫ m = s.π := hm
      rw [← h]
      exact ((Iso.inv_hom_id_assoc _ _).symm.trans
        (congrArg ((λ_ X.X).inv ≫ ·) ((reassoc_of% (one_act X)) m).symm)))
  π_smul X :=
    (Iso.eq_inv_comp (α_ R.X R.X X.X)).2 (mul_act X).symm
  naturality f := (act_comp f).symm
  π_μᵣ X a := by
    change (α_ R.X X.X a).inv ≫ act X ▷ a ≫ 𝟙 _ = (α_ R.X X.X a).inv ≫ act X ▷ a
    rw [Category.comp_id]

/-- Every presentation of tensoring with the regular bimodule is the identity functor, by a
module isomorphism that takes the projection to the action. -/
theorem exists_regular_iso {G : Mod A R.X ⥤ Mod A R.X} [G.RightLinear A]
    (T : TensorFunctorData (Bimod.regular R) G) :
    ∃ e : G ≅ 𝟭 (Mod A R.X), NatTrans.IsRightLinear A e.hom ∧
      ∀ X, T.π X ≫ (e.hom.app X).hom = ModObj.smul (M := R.X) (X := X.X) := by
  let d (X : Mod A R.X) : (G.obj X).X ⟶ X.X := desc T X (act X) (act_balanced X)
  have hd (X : Mod A R.X) : T.π X ≫ d X = act X := π_desc T X (act X) (act_balanced X)
  let i (X : Mod A R.X) : X.X ⟶ (G.obj X).X := (λ_ X.X).inv ≫ η[R.X] ▷ X.X ≫ T.π X
  have hi (X : Mod A R.X) : act X ≫ i X = T.π X := act_unit_comp X (T.π X) (T.balanced X)
  have hds (X : Mod A R.X) : d X ≫ i X = 𝟙 _ := by
    have := epi_π T X
    exact (cancel_epi (T.π X)).1 (((reassoc_of% (hd X)) (i X)).trans
      ((hi X).trans (Category.comp_id _).symm))
  have hsd (X : Mod A R.X) : i X ≫ d X = 𝟙 _ := by
    have h : η[R.X] ▷ X.X ≫ T.π X ≫ d X = (λ_ X.X).hom :=
      (congrArg (η[R.X] ▷ X.X ≫ ·) (hd X)).trans (one_act X)
    exact (Category.assoc _ _ _).trans ((congrArg ((λ_ X.X).inv ≫ ·)
      ((Category.assoc _ _ _).trans h)).trans (Iso.inv_hom_id _))
  have hsplit (X : Mod A R.X) : IsSplitEpi (T.π X) :=
    IsSplitEpi.mk' ⟨d X ≫ (λ_ X.X).inv ≫ η[R.X] ▷ X.X,
      (Category.assoc _ _ _).trans ((congrArg (d X ≫ ·) (Category.assoc _ _ _)).trans (hds X))⟩
  have hlin (X : Mod A R.X) :
      act (G.obj X) ≫ d X = R.X ◁ d X ≫ act X := by
    have := hsplit X
    have : Epi (R.X ◁ T.π X) := inferInstanceAs (Epi ((tensorLeft R.X).map (T.π X)))
    have h1 : R.X ◁ T.π X ≫ act (G.obj X) = (α_ R.X R.X X.X).inv ≫ μ[R.X] ▷ X.X ≫ T.π X :=
      T.π_smul X
    refine (cancel_epi (R.X ◁ T.π X)).1 (((reassoc_of% h1) (d X)).trans
      ((Category.assoc _ _ _).trans ((congrArg ((α_ R.X R.X X.X).inv ≫ ·)
        (Category.assoc _ _ _)).trans ?_)))
    refine ((congrArg (fun g => (α_ R.X R.X X.X).inv ≫ μ[R.X] ▷ X.X ≫ g) (hd X)).trans ?_).trans
      ((congrArg (fun g => R.X ◁ g ≫ act X) (hd X)).symm.trans ?_)
    · rw [mul_act, Iso.inv_hom_id_assoc]
      rfl
    · exact (whiskerLeft_comp_assoc _ _ _ _)
  have hlin' (X : Mod A R.X) :
      act X ≫ i X = R.X ◁ i X ≫ act (G.obj X) := by
    rw [← Category.comp_id (R.X ◁ i X ≫ act (G.obj X)), ← hds X, Category.assoc,
      reassoc_of% (hlin X), ← whiskerLeft_comp_assoc, hsd X, whiskerLeft_id, Category.id_comp]
  let e (X : Mod A R.X) : G.obj X ≅ X :=
    { hom := Mod.Hom.mk' (d X) (hlin X)
      inv := Mod.Hom.mk' (i X) (hlin' X)
      hom_inv_id := Mod.hom_ext _ _ (hds X)
      inv_hom_id := Mod.hom_ext _ _ (hsd X) }
  refine ⟨NatIso.ofComponents e fun {X Y} f => Mod.hom_ext _ _ ?_, fun X a => Mod.hom_ext _ _ ?_,
    hd⟩
  · have := epi_π T X
    change (G.map f).hom ≫ d Y = d X ≫ f.hom
    have hn : R.X ◁ f.hom ≫ T.π Y = T.π X ≫ (G.map f).hom := T.naturality f
    refine (cancel_epi (T.π X)).1 ((Category.assoc _ _ _).symm.trans
      (((reassoc_of% hn) (d Y)).symm.trans ?_))
    exact ((Category.assoc _ _ _).trans (congrArg (R.X ◁ f.hom ≫ ·) (hd Y))).trans
      ((act_comp f).symm.trans ((reassoc_of% (hd X)) f.hom).symm)
  · have := hsplit X
    have : Epi (T.π X ▷ a) := inferInstanceAs (Epi ((tensorRight a).map (T.π X)))
    change d X ▷ a ≫ 𝟙 _ = (μᵣ G X a).hom ≫ d (X ⊙ᵣ a)
    have h1 : (α_ R.X X.X a).inv ≫ T.π X ▷ a ≫ (μᵣ G X a).hom = T.π (X ⊙ᵣ a) := T.π_μᵣ X a
    have h2 : T.π (X ⊙ᵣ a) ≫ d (X ⊙ᵣ a) = (α_ R.X X.X a).inv ≫ act X ▷ a := hd (X ⊙ᵣ a)
    refine (cancel_epi (T.π X ▷ a)).1 ((cancel_epi (α_ R.X X.X a).inv).1 ?_)
    refine ((congrArg (fun g => (α_ R.X X.X a).inv ≫ g) ?_).trans h2.symm).trans
      (((reassoc_of% h1) (d (X ⊙ᵣ a))).symm.trans
        (congrArg ((α_ R.X X.X a).inv ≫ ·) (Category.assoc _ _ _)))
    rw [Category.comp_id]
    exact (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ a) (hd X))

end Regular

section Free

/-- The free right module `Y ⊗ R` on an object, as a bimodule over the trivial algebra and `R`. -/
def freeBimod (R : Mon A) (Y : A) : Bimod (Mon.trivial A) R where
  X := Y ⊗ R.X
  actLeft := (λ_ (Y ⊗ R.X)).hom
  one_actLeft := by
    change 𝟙 (𝟙_ A) ▷ (Y ⊗ R.X) ≫ (λ_ (Y ⊗ R.X)).hom = (λ_ (Y ⊗ R.X)).hom
    rw [id_whiskerRight, Category.id_comp]
  left_assoc := by
    change (λ_ (𝟙_ A)).hom ▷ (Y ⊗ R.X) ≫ (λ_ (Y ⊗ R.X)).hom =
      (α_ (𝟙_ A) (𝟙_ A) (Y ⊗ R.X)).hom ≫ 𝟙_ A ◁ (λ_ (Y ⊗ R.X)).hom ≫ (λ_ (Y ⊗ R.X)).hom
    monoidal
  actRight := (α_ Y R.X R.X).hom ≫ Y ◁ μ[R.X]
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one]
    monoidal
  right_assoc := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp, ← whiskerLeft_comp, MonObj.mul_assoc]
    monoidal
  middle_assoc := by
    change (λ_ (Y ⊗ R.X)).hom ▷ R.X ≫ (α_ Y R.X R.X).hom ≫ Y ◁ μ[R.X] =
      (α_ (𝟙_ A) (Y ⊗ R.X) R.X).hom ≫
        𝟙_ A ◁ ((α_ Y R.X R.X).hom ≫ Y ◁ μ[R.X]) ≫ (λ_ (Y ⊗ R.X)).hom
    rw [leftUnitor_naturality]
    monoidal

/-- An object as a module over the trivial algebra. -/
def trivialMod (Z : A) : Mod A (Mon.trivial A).X where
  X := Z
  mod :=
    { smul := (λ_ Z).hom
      one_smul := by
        change 𝟙 (𝟙_ A) ▷ Z ≫ (λ_ Z).hom = (λ_ Z).hom
        rw [id_whiskerRight, Category.id_comp]
      mul_smul := by
        change (λ_ (𝟙_ A)).hom ▷ Z ≫ (λ_ Z).hom =
          (α_ (𝟙_ A) (𝟙_ A) Z).hom ≫ 𝟙_ A ◁ (λ_ Z).hom ≫ (λ_ Z).hom
        monoidal }

/-- The functor that forgets the action and tensors with `Y` on the left. -/
def freeFunctor (R : Mon A) (Y : A) : Mod A R.X ⥤ Mod A (Mon.trivial A).X where
  obj X := trivialMod (Y ⊗ X.X)
  map f := Mod.Hom.mk' (Y ◁ f.hom) (leftUnitor_naturality (Y ◁ f.hom)).symm
  map_id X := Mod.hom_ext _ _ (whiskerLeft_id Y X.X)
  map_comp f g := Mod.hom_ext _ _ (whiskerLeft_comp Y f.hom g.hom)

/-- The functor that tensors with `Y` commutes with the action of `A` by the associator. -/
@[instance_reducible]
def freeLinear (R : Mon A) (Y : A) : (freeFunctor R Y).RightLinear A :=
  TensorCat.FiniteModules.rightLinearOfLineator (freeFunctor R Y)
    (fun X a =>
      { hom := Mod.Hom.mk' (α_ Y X.X a).hom (by
          change ((α_ (𝟙_ A) (Y ⊗ X.X) a).inv ≫ (λ_ (Y ⊗ X.X)).hom ▷ a) ≫ (α_ Y X.X a).hom =
            𝟙_ A ◁ (α_ Y X.X a).hom ≫ (λ_ (Y ⊗ X.X ⊗ a)).hom
          monoidal)
        inv := Mod.Hom.mk' (α_ Y X.X a).inv (by
          change (λ_ (Y ⊗ X.X ⊗ a)).hom ≫ (α_ Y X.X a).inv =
            𝟙_ A ◁ (α_ Y X.X a).inv ≫ (α_ (𝟙_ A) (Y ⊗ X.X) a).inv ≫ (λ_ (Y ⊗ X.X)).hom ▷ a
          monoidal)
        hom_inv_id := Mod.hom_ext _ _ (Iso.hom_inv_id _)
        inv_hom_id := Mod.hom_ext _ _ (Iso.inv_hom_id _) })
    (fun X _ _ f => Mod.hom_ext _ _ (associator_naturality_right Y X.X f))
    (fun f a => Mod.hom_ext _ _ (associator_naturality_middle Y f.hom a))
    (fun X a b => Mod.hom_ext _ _ (by
      change (α_ Y X.X (a ⊗ b)).hom ≫ Y ◁ (α_ X.X a b).inv =
        (α_ (Y ⊗ X.X) a b).inv ≫ (α_ Y X.X a).hom ▷ b ≫ (α_ Y (X.X ⊗ a) b).hom
      monoidal))
    (fun X => Mod.hom_ext _ _ (by
      change (ρ_ (Y ⊗ X.X)).hom = (α_ Y X.X (𝟙_ A)).hom ≫ Y ◁ (ρ_ X.X).hom
      monoidal))

attribute [local instance] freeLinear

/-- The inclusion of `Y ⊗ X` into `(Y ⊗ R) ⊗ X` by the unit of `R`. -/
def freeUnit (Y : A) (X : Mod A R.X) : Y ⊗ X.X ⟶ (Y ⊗ R.X) ⊗ X.X :=
  Y ◁ ((λ_ X.X).inv ≫ η[R.X] ▷ X.X) ≫ (α_ Y R.X X.X).inv

/-- The inclusion is a section of the action. -/
theorem freeUnit_comp (Y : A) (X : Mod A R.X) :
    freeUnit Y X ≫ (α_ Y R.X X.X).hom ≫ Y ◁ act X = 𝟙 _ := by
  rw [freeUnit, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Category.assoc, one_act,
    Iso.inv_hom_id, whiskerLeft_id]

/-- A map that identifies the two actions on `(Y ⊗ R) ⊗ X` factors through the action. -/
theorem free_fac (Y : A) (X : Mod A R.X) {Z : A} (f : (Y ⊗ R.X) ⊗ X.X ⟶ Z)
    (hf : ((α_ Y R.X R.X).hom ≫ Y ◁ μ[R.X]) ▷ X.X ≫ f =
      ((α_ (Y ⊗ R.X) R.X X.X).hom ≫ (Y ⊗ R.X) ◁ act X) ≫ f) :
    ((α_ Y R.X X.X).hom ≫ Y ◁ act X) ≫ freeUnit Y X ≫ f = f := by
  let t := (Y ◁ ((λ_ R.X).inv ≫ η[R.X] ▷ R.X) ≫ (α_ Y R.X R.X).inv) ▷ X.X
  have h1 : t ≫ ((α_ Y R.X R.X).hom ≫ Y ◁ μ[R.X]) ▷ X.X = 𝟙 _ := by
    rw [← comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp,
      Category.assoc, MonObj.one_mul]
    monoidal
  have h2 : t ≫ (α_ (Y ⊗ R.X) R.X X.X).hom ≫ (Y ⊗ R.X) ◁ act X =
      ((α_ Y R.X X.X).hom ≫ Y ◁ act X) ≫ freeUnit Y X := by
    rw [freeUnit, Category.assoc, ← whiskerLeft_comp_assoc, leftUnitor_inv_naturality_assoc,
      whisker_exchange]
    monoidal
  have h := congrArg (t ≫ ·) hf
  simp only [← Category.assoc] at h h2 ⊢
  rw [← h2, ← h, h1, Category.id_comp]

/-- The two actions agree after the action. -/
theorem free_balanced (Y : A) (X : Mod A R.X) :
    ((α_ Y R.X R.X).hom ≫ Y ◁ μ[R.X]) ▷ X.X ≫ (α_ Y R.X X.X).hom ≫ Y ◁ act X =
      ((α_ (Y ⊗ R.X) R.X X.X).hom ≫ (Y ⊗ R.X) ◁ act X) ≫ (α_ Y R.X X.X).hom ≫ Y ◁ act X := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp, mul_act]
  monoidal

/-- Tensoring over `R` with the free right module `Y ⊗ R` is tensoring with `Y`. -/
noncomputable def freeData (R : Mon A) (Y : A) :
    TensorFunctorData (freeBimod R Y) (freeFunctor R Y) where
  π X := (α_ Y R.X X.X).hom ≫ Y ◁ act X
  balanced X := free_balanced Y X
  isColimit X := Cofork.IsColimit.mk _ (fun s => freeUnit Y X ≫ s.π)
    (fun s => free_fac Y X s.π s.condition)
    (fun s m hm => (Category.id_comp m).symm.trans
      ((congrArg (· ≫ m) (freeUnit_comp Y X)).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (freeUnit Y X ≫ ·) hm))))
  π_smul X := by
    change 𝟙_ A ◁ ((α_ Y R.X X.X).hom ≫ Y ◁ act X) ≫ (λ_ (Y ⊗ X.X)).hom =
      (α_ (𝟙_ A) (Y ⊗ R.X) X.X).inv ≫ (λ_ (Y ⊗ R.X)).hom ▷ X.X ≫
        (α_ Y R.X X.X).hom ≫ Y ◁ act X
    monoidal
  naturality {X Z} f := by
    change (Y ⊗ R.X) ◁ f.hom ≫ (α_ Y R.X Z.X).hom ≫ Y ◁ act Z =
      ((α_ Y R.X X.X).hom ≫ Y ◁ act X) ≫ Y ◁ f.hom
    rw [Category.assoc, associator_naturality_right_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
      act_comp]
  π_μᵣ X a := by
    change (α_ (Y ⊗ R.X) X.X a).inv ≫ ((α_ Y R.X X.X).hom ≫ Y ◁ act X) ▷ a ≫
        (α_ Y X.X a).hom =
      (α_ Y R.X (X.X ⊗ a)).hom ≫ Y ◁ ((α_ R.X X.X a).inv ≫ act X ▷ a)
    monoidal

end Free

/-- Over the trivial algebra the projection from the tensor product of `A` is invertible. -/
theorem isIso_π_trivial {S : Mon A} {N : Bimod S (Mon.trivial A)}
    {G : Mod A (Mon.trivial A).X ⥤ Mod A S.X} [G.RightLinear A]
    (T : TensorFunctorData N G) (X : Mod A (Mon.trivial A).X) : IsIso (T.π X) := by
  have h1 : N.actRight = (ρ_ N.X).hom := by
    have := N.actRight_one
    change N.X ◁ 𝟙 _ ≫ N.actRight = _ at this
    rwa [whiskerLeft_id, Category.id_comp] at this
  have h2 : (ModObj.smul (M := (Mon.trivial A).X) (X := X.X)) = (λ_ X.X).hom := by
    have := ModObj.one_smul_self (Mon.trivial A).X X.X
    change 𝟙 (𝟙_ A) ▷ X.X ≫ _ = _ at this
    rw [id_whiskerRight] at this
    exact (Category.id_comp _).symm.trans this
  have he : N.actRight ▷ X.X =
      (α_ N.X (Mon.trivial A).X X.X).hom ≫
        N.X ◁ (ModObj.smul (M := (Mon.trivial A).X) (X := X.X)) := by
    rw [h1, h2]
    exact (triangle N.X X.X).symm
  let d := desc T X (𝟙 _) (congrArg (· ≫ 𝟙 _) he)
  have hd : T.π X ≫ d = 𝟙 _ := π_desc T X (𝟙 _) (congrArg (· ≫ 𝟙 _) he)
  have := epi_π T X
  exact ⟨d, hd, by rw [← cancel_epi (T.π X), reassoc_of% hd, Category.comp_id]⟩

/-- In sets a functor with one-point values is no tensoring with the regular bimodule of the
trivial monoid. -/
theorem isEmpty_of_subsingleton
    (G : Mod (Type) (Mon.trivial (Type)).X ⥤ Mod (Type) (Mon.trivial (Type)).X)
    [G.RightLinear (Type)] (hG : ∀ X, Subsingleton (G.obj X).X) :
    IsEmpty (TensorFunctorData (Bimod.regular (Mon.trivial (Type))) G) := by
  refine ⟨fun T => ?_⟩
  let X : Mod (Type) (Mon.trivial (Type)).X :=
    { X := Bool, mod := { smul := (λ_ (Bool : Type)).hom } }
  have hiso := isIso_π_trivial T X
  have := hG X
  have hinj := ((CategoryTheory.isIso_iff_bijective (T.π X)).1 hiso).1
  exact Bool.noConfusion (congrArg Prod.snd
    (hinj (Subsingleton.elim (T.π X (PUnit.unit, true)) (T.π X (PUnit.unit, false)))))

/-- In sets tensoring with the two-point set is no tensoring with the regular bimodule of the
trivial monoid. -/
theorem isEmpty_free_bool :
    IsEmpty (@TensorFunctorData (Type) _ _ (Mon.trivial (Type)) (Mon.trivial (Type))
      (Bimod.regular (Mon.trivial (Type))) (freeFunctor (Mon.trivial (Type)) Bool)
      (freeLinear (Mon.trivial (Type)) Bool)) := by
  let _ := freeLinear (Mon.trivial (Type)) Bool
  refine ⟨fun T => ?_⟩
  let X : Mod (Type) (Mon.trivial (Type)).X := trivialMod PUnit.{1}
  have h := (CategoryTheory.isIso_iff_bijective (T.π X)).1 (isIso_π_trivial T X)
  obtain ⟨p, hp⟩ := h.2 ((true, PUnit.unit) : Bool × PUnit.{1})
  obtain ⟨q, hq⟩ := h.2 ((false, PUnit.unit) : Bool × PUnit.{1})
  have hpq : p = q := @Subsingleton.elim (PUnit.{1} × PUnit.{1}) _ p q
  rw [hpq, hq] at hp
  exact Bool.noConfusion (congrArg Prod.fst hp)

section Unique

variable [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {N : Bimod S R}
  {G G' : Mod A R.X ⥤ Mod A S.X} [G.RightLinear A] [G'.RightLinear A]

/-- Where tensoring preserves coequalizers, two functors with data for one bimodule are
isomorphic by a unique isomorphism under the projections, and it is a module transformation. -/
theorem existsUnique_iso (T : TensorFunctorData N G) (T' : TensorFunctorData N G') :
    ∃ e : G ≅ G', (NatTrans.IsRightLinear A e.hom ∧ ∀ X, T.π X ≫ (e.hom.app X).hom = T'.π X) ∧
      ∀ e' : G ≅ G', (∀ X, T.π X ≫ (e'.hom.app X).hom = T'.π X) → e' = e := by
  have hl (T : TensorFunctorData N G) (X : Mod A R.X) (Y : A) : Epi (Y ◁ T.π X) :=
    have := epi_π T X
    inferInstanceAs (Epi ((tensorLeft Y).map (T.π X)))
  have hl' (X : Mod A R.X) (Y : A) : Epi (Y ◁ T'.π X) :=
    have := epi_π T' X
    inferInstanceAs (Epi ((tensorLeft Y).map (T'.π X)))
  let m (X : Mod A R.X) : G.obj X ⟶ G'.obj X :=
    Mod.Hom.mk' (desc T X (T'.π X) (T'.balanced X)) (by
      have := hl T X S.X
      rw [← cancel_epi (S.X ◁ T.π X)]
      change S.X ◁ T.π X ≫ ModObj.smul (M := S.X) (X := (G.obj X).X) ≫ _ =
        S.X ◁ T.π X ≫ S.X ◁ _ ≫ ModObj.smul (M := S.X) (X := (G'.obj X).X)
      rw [reassoc_of% (T.π_smul X), ← whiskerLeft_comp_assoc, π_desc, T'.π_smul])
  let n (X : Mod A R.X) : G'.obj X ⟶ G.obj X :=
    Mod.Hom.mk' (desc T' X (T.π X) (T.balanced X)) (by
      have := hl' X S.X
      rw [← cancel_epi (S.X ◁ T'.π X)]
      change S.X ◁ T'.π X ≫ ModObj.smul (M := S.X) (X := (G'.obj X).X) ≫ _ =
        S.X ◁ T'.π X ≫ S.X ◁ _ ≫ ModObj.smul (M := S.X) (X := (G.obj X).X)
      rw [reassoc_of% (T'.π_smul X), ← whiskerLeft_comp_assoc, π_desc, T.π_smul])
  have hm (X : Mod A R.X) : T.π X ≫ (m X).hom = T'.π X := π_desc T X _ _
  have hn (X : Mod A R.X) : T'.π X ≫ (n X).hom = T.π X := π_desc T' X _ _
  let e (X : Mod A R.X) : G.obj X ≅ G'.obj X :=
    { hom := m X
      inv := n X
      hom_inv_id := Mod.hom_ext _ _ <| by
        have := epi_π T X
        change (m X).hom ≫ (n X).hom = 𝟙 _
        rw [← cancel_epi (T.π X), reassoc_of% (hm X), hn, Category.comp_id]
      inv_hom_id := Mod.hom_ext _ _ <| by
        have := epi_π T' X
        change (n X).hom ≫ (m X).hom = 𝟙 _
        rw [← cancel_epi (T'.π X), reassoc_of% (hn X), hm, Category.comp_id] }
  refine ⟨NatIso.ofComponents e fun {X Y} f => Mod.hom_ext _ _ ?_,
    ⟨fun X a => Mod.hom_ext _ _ ?_, hm⟩,
    fun e' he' => Iso.ext (NatTrans.ext (funext fun X => Mod.hom_ext _ _ ?_))⟩
  · have := epi_π T X
    change (G.map f).hom ≫ (m Y).hom = (m X).hom ≫ (G'.map f).hom
    rw [← cancel_epi (T.π X), ← reassoc_of% (T.naturality f), hm, reassoc_of% (hm X),
      T'.naturality]
  · have := epi_π T X
    have : Epi (T.π X ▷ a) := inferInstanceAs (Epi ((tensorRight a).map (T.π X)))
    change (m X).hom ▷ a ≫ (μᵣ G' X a).hom = (μᵣ G X a).hom ≫ (m (X ⊙ᵣ a)).hom
    rw [← cancel_epi (T.π X ▷ a), ← comp_whiskerRight_assoc, hm,
      ← cancel_epi (α_ N.X X.X a).inv, T'.π_μᵣ, reassoc_of% (T.π_μᵣ X a), hm]
  · have := epi_π T X
    rw [← cancel_epi (T.π X), he']
    exact (hm X).symm

end Unique

end Bimod.TensorFunctorDataSanity
