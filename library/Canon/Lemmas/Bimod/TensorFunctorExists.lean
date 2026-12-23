/-
The tensor functor of a bimodule exists.
-/
import Canon.CategoryTheory.Monoidal.Module.RelativeTensor
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# The functor `N ⊗_R -`

In a monoidal category with coequalizers preserved by the tensor products, every `S`-`R`-bimodule
`N` has a functor from left `R`-modules to left `S`-modules, commuting with the right actions,
that is exhibited as `N ⊗_R -`.

* `Bimod.leftModTensor N`: the functor, with underlying objects the coequalizers.
* `Bimod.leftModTensorRightLinear N`: its lineators, induced by the associator.
* `Bimod.leftModTensorData N`: the projections.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
open scoped MonObj

namespace Bimod

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {R S : Mon A} (N : Bimod S R)

section Obj

variable [HasCoequalizers A]

/-- The object `N ⊗_R X`. -/
noncomputable def leftModTensorX (X : Mod A R.X) : A :=
  coequalizer (N.actRight ▷ X.X)
    ((α_ N.X R.X X.X).hom ≫ N.X ◁ ModObj.smul (M := R.X) (X := X.X))

/-- The projection `N ⊗ X ⟶ N ⊗_R X`. -/
noncomputable def leftModTensorπ (X : Mod A R.X) : N.X ⊗ X.X ⟶ leftModTensorX N X :=
  coequalizer.π _ _

/-- The projection identifies the two actions of `R`. -/
@[reassoc]
theorem leftModTensorπ_balanced (X : Mod A R.X) :
    N.actRight ▷ X.X ≫ leftModTensorπ N X =
      ((α_ N.X R.X X.X).hom ≫ N.X ◁ ModObj.smul (M := R.X) (X := X.X)) ≫ leftModTensorπ N X :=
  coequalizer.condition _ _

instance (X : Mod A R.X) : Epi (leftModTensorπ N X) := coequalizer.π_epi

/-- The projection is a coequalizer. -/
noncomputable def leftModTensorIsColimit (X : Mod A R.X) :
    IsColimit (Cofork.ofπ (leftModTensorπ N X) (leftModTensorπ_balanced N X)) :=
  coequalizerIsCoequalizer _ _

variable [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]

instance (X : Mod A R.X) (a : A) : Epi (a ◁ leftModTensorπ N X) :=
  (tensorLeft a).map_epi (leftModTensorπ N X)

instance (X : Mod A R.X) (a b : A) : Epi (a ◁ b ◁ leftModTensorπ N X) :=
  (tensorLeft a).map_epi (b ◁ leftModTensorπ N X)

/-- The action of `S` on `N ⊗_R X`. -/
noncomputable def leftModTensorAct (X : Mod A R.X) :
    S.X ⊗ leftModTensorX N X ⟶ leftModTensorX N X :=
  Cofork.IsColimit.desc
    (isColimitCoforkMapOfIsColimit (tensorLeft S.X) _ (leftModTensorIsColimit N X))
    ((α_ S.X N.X X.X).inv ≫ N.actLeft ▷ X.X ≫ leftModTensorπ N X) (by
      change S.X ◁ (N.actRight ▷ X.X) ≫
          (α_ S.X N.X X.X).inv ≫ N.actLeft ▷ X.X ≫ leftModTensorπ N X =
        S.X ◁ ((α_ N.X R.X X.X).hom ≫ N.X ◁ ModObj.smul (M := R.X) (X := X.X)) ≫
          (α_ S.X N.X X.X).inv ≫ N.actLeft ▷ X.X ≫ leftModTensorπ N X
      calc S.X ◁ (N.actRight ▷ X.X) ≫
            (α_ S.X N.X X.X).inv ≫ N.actLeft ▷ X.X ≫ leftModTensorπ N X
          = (α_ S.X (N.X ⊗ R.X) X.X).inv ≫ (α_ S.X N.X R.X).inv ▷ X.X ≫
              ((α_ S.X N.X R.X).hom ≫ S.X ◁ N.actRight ≫ N.actLeft) ▷ X.X ≫
                leftModTensorπ N X := by monoidal
        _ = (α_ S.X (N.X ⊗ R.X) X.X).inv ≫ (α_ S.X N.X R.X).inv ▷ X.X ≫
              N.actLeft ▷ R.X ▷ X.X ≫ (N.actRight ▷ X.X ≫ leftModTensorπ N X) := by
            rw [← N.middle_assoc, comp_whiskerRight_assoc]
        _ = (α_ S.X (N.X ⊗ R.X) X.X).inv ≫ (α_ S.X N.X R.X).inv ▷ X.X ≫
              (α_ (S.X ⊗ N.X) R.X X.X).hom ≫ (N.actLeft ▷ (R.X ⊗ X.X) ≫
                N.X ◁ ModObj.smul (M := R.X) (X := X.X)) ≫ leftModTensorπ N X := by
            rw [leftModTensorπ_balanced]; monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal)

@[reassoc]
theorem whiskerLeft_π_leftModTensorAct (X : Mod A R.X) :
    S.X ◁ leftModTensorπ N X ≫ leftModTensorAct N X =
      (α_ S.X N.X X.X).inv ≫ N.actLeft ▷ X.X ≫ leftModTensorπ N X :=
  Cofork.IsColimit.π_desc'
    (isColimitCoforkMapOfIsColimit (tensorLeft S.X) _ (leftModTensorIsColimit N X)) _ _

/-- The left `S`-module `N ⊗_R X`. -/
@[reducible]
noncomputable def leftModTensorObj (X : Mod A R.X) : Mod A S.X :=
  letI : ModObj S.X (leftModTensorX N X) :=
    { smul := leftModTensorAct N X
      one_smul := by
        change η[S.X] ▷ leftModTensorX N X ≫ leftModTensorAct N X = (λ_ _).hom
        rw [← cancel_epi (𝟙_ A ◁ leftModTensorπ N X), whisker_exchange_assoc,
          whiskerLeft_π_leftModTensorAct, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc, N.one_actLeft, leftUnitor_naturality]
        monoidal
      mul_smul := by
        change μ[S.X] ▷ leftModTensorX N X ≫ leftModTensorAct N X =
          (α_ S.X S.X (leftModTensorX N X)).hom ≫ S.X ◁ leftModTensorAct N X ≫
            leftModTensorAct N X
        have : Epi ((S.X ⊗ S.X) ◁ leftModTensorπ N X) := inferInstance
        rw [← cancel_epi ((S.X ⊗ S.X) ◁ leftModTensorπ N X), whisker_exchange_assoc,
          whiskerLeft_π_leftModTensorAct, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc, N.left_assoc,
          associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          whiskerLeft_π_leftModTensorAct, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
          Category.assoc, whiskerLeft_π_leftModTensorAct]
        monoidal }
  ⟨leftModTensorX N X⟩

/-- The map `N ⊗_R X ⟶ N ⊗_R Y` induced by a map of modules. -/
noncomputable def leftModTensorMap {X Y : Mod A R.X} (f : X ⟶ Y) :
    leftModTensorX N X ⟶ leftModTensorX N Y :=
  coequalizer.desc (N.X ◁ f.hom ≫ leftModTensorπ N Y) (by
    rw [← whisker_exchange_assoc, leftModTensorπ_balanced, Category.assoc, Category.assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    erw [← f.isModHom.smul_hom])

omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
@[reassoc]
theorem π_leftModTensorMap {X Y : Mod A R.X} (f : X ⟶ Y) :
    leftModTensorπ N X ≫ leftModTensorMap N f = N.X ◁ f.hom ≫ leftModTensorπ N Y :=
  coequalizer.π_desc _ _

/-- The functor `N ⊗_R -` from left `R`-modules to left `S`-modules. -/
noncomputable def leftModTensor : Mod A R.X ⥤ Mod A S.X where
  obj X := leftModTensorObj N X
  map {X Y} f := Mod.Hom.mk' (leftModTensorMap N f) (by
    change leftModTensorAct N X ≫ leftModTensorMap N f =
      S.X ◁ leftModTensorMap N f ≫ leftModTensorAct N Y
    rw [← cancel_epi (S.X ◁ leftModTensorπ N X), whiskerLeft_π_leftModTensorAct_assoc,
      π_leftModTensorMap, ← whiskerLeft_comp_assoc, π_leftModTensorMap, whiskerLeft_comp_assoc,
      whiskerLeft_π_leftModTensorAct, ← whisker_exchange_assoc,
      associator_inv_naturality_right_assoc])
  map_id X := Mod.hom_ext _ _ (by
    change leftModTensorMap N (𝟙 X) = 𝟙 _
    rw [← cancel_epi (leftModTensorπ N X), π_leftModTensorMap, Mod.id_hom', whiskerLeft_id,
      Category.id_comp, Category.comp_id])
  map_comp {X Y Z} f g := Mod.hom_ext _ _ (by
    change leftModTensorMap N (f ≫ g) = leftModTensorMap N f ≫ leftModTensorMap N g
    rw [← cancel_epi (leftModTensorπ N X), π_leftModTensorMap, π_leftModTensorMap_assoc,
      π_leftModTensorMap, Mod.comp_hom', whiskerLeft_comp_assoc])

variable [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

instance (X : Mod A R.X) (a : A) : Epi (leftModTensorπ N X ▷ a) :=
  (tensorRight a).map_epi (leftModTensorπ N X)

/-- The lineator `(N ⊗_R X) ⊗ a ⟶ N ⊗_R (X ⊗ a)`. -/
noncomputable def leftModTensorLineatorHom (X : Mod A R.X) (a : A) :
    leftModTensorX N X ⊗ a ⟶ leftModTensorX N (X ⊙ᵣ a) :=
  Cofork.IsColimit.desc
    (isColimitCoforkMapOfIsColimit (tensorRight a) _ (leftModTensorIsColimit N X))
    ((α_ N.X X.X a).hom ≫ leftModTensorπ N (X ⊙ᵣ a)) (by
      change N.actRight ▷ X.X ▷ a ≫ (α_ N.X X.X a).hom ≫ leftModTensorπ N (X ⊙ᵣ a) =
        ((α_ N.X R.X X.X).hom ≫ N.X ◁ ModObj.smul (M := R.X) (X := X.X)) ▷ a ≫
          (α_ N.X X.X a).hom ≫ leftModTensorπ N (X ⊙ᵣ a)
      have h := leftModTensorπ_balanced N (X ⊙ᵣ a)
      change N.actRight ▷ (X.X ⊗ a) ≫ leftModTensorπ N (X ⊙ᵣ a) =
        ((α_ N.X R.X (X.X ⊗ a)).hom ≫ N.X ◁ ((α_ R.X X.X a).inv ≫
          ModObj.smul (M := R.X) (X := X.X) ▷ a)) ≫ leftModTensorπ N (X ⊙ᵣ a) at h
      rw [associator_naturality_left_assoc]
      erw [h]
      monoidal)

omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
@[reassoc]
theorem π_leftModTensorLineatorHom (X : Mod A R.X) (a : A) :
    leftModTensorπ N X ▷ a ≫ leftModTensorLineatorHom N X a =
      (α_ N.X X.X a).hom ≫ leftModTensorπ N (X ⊙ᵣ a) :=
  Cofork.IsColimit.π_desc'
    (isColimitCoforkMapOfIsColimit (tensorRight a) _ (leftModTensorIsColimit N X)) _ _

/-- The inverse lineator. -/
noncomputable def leftModTensorLineatorInv (X : Mod A R.X) (a : A) :
    leftModTensorX N (X ⊙ᵣ a) ⟶ leftModTensorX N X ⊗ a :=
  coequalizer.desc ((α_ N.X X.X a).inv ≫ leftModTensorπ N X ▷ a) (by
    change N.actRight ▷ (X.X ⊗ a) ≫ (α_ N.X X.X a).inv ≫ leftModTensorπ N X ▷ a =
      ((α_ N.X R.X (X.X ⊗ a)).hom ≫ N.X ◁ ((α_ R.X X.X a).inv ≫
        ModObj.smul (M := R.X) (X := X.X) ▷ a)) ≫ (α_ N.X X.X a).inv ≫ leftModTensorπ N X ▷ a
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, leftModTensorπ_balanced]
    monoidal)

omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
@[reassoc]
theorem π_leftModTensorLineatorInv (X : Mod A R.X) (a : A) :
    leftModTensorπ N (X ⊙ᵣ a) ≫ leftModTensorLineatorInv N X a =
      (α_ N.X X.X a).inv ≫ leftModTensorπ N X ▷ a :=
  coequalizer.π_desc _ _

/-- The lineator commutes with the actions of `S`. -/
theorem smul_leftModTensorLineatorHom (X : Mod A R.X) (a : A) :
    ((α_ S.X (leftModTensorX N X) a).inv ≫ leftModTensorAct N X ▷ a) ≫
        leftModTensorLineatorHom N X a =
      S.X ◁ leftModTensorLineatorHom N X a ≫ leftModTensorAct N (X ⊙ᵣ a) := by
  have : Epi (S.X ◁ leftModTensorπ N X ▷ a) :=
    (tensorLeft S.X).map_epi (leftModTensorπ N X ▷ a)
  rw [← cancel_epi (S.X ◁ leftModTensorπ N X ▷ a), Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_π_leftModTensorAct, ← whiskerLeft_comp_assoc, π_leftModTensorLineatorHom,
    whiskerLeft_comp_assoc]
  erw [whiskerLeft_π_leftModTensorAct]
  simp only [comp_whiskerRight, Category.assoc]
  rw [π_leftModTensorLineatorHom]
  monoidal

/-- The lineator of `N ⊗_R -`. -/
noncomputable def leftModTensorLineator (X : Mod A R.X) (a : A) :
    (leftModTensor N).obj X ⊙ᵣ a ≅ (leftModTensor N).obj (X ⊙ᵣ a) :=
  letI e : leftModTensorX N X ⊗ a ≅ leftModTensorX N (X ⊙ᵣ a) :=
    { hom := leftModTensorLineatorHom N X a
      inv := leftModTensorLineatorInv N X a
      hom_inv_id := by
        rw [← cancel_epi (leftModTensorπ N X ▷ a), π_leftModTensorLineatorHom_assoc,
          π_leftModTensorLineatorInv, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (leftModTensorπ N (X ⊙ᵣ a)), π_leftModTensorLineatorInv_assoc,
          π_leftModTensorLineatorHom, Iso.inv_hom_id_assoc, Category.comp_id] }
  { hom := Mod.Hom.mk' e.hom (smul_leftModTensorLineatorHom N X a)
    inv := Mod.Hom.mk' e.inv (by
      have h := smul_leftModTensorLineatorHom N X a
      change leftModTensorAct N (X ⊙ᵣ a) ≫ e.inv =
        S.X ◁ e.inv ≫ (α_ S.X (leftModTensorX N X) a).inv ≫ leftModTensorAct N X ▷ a
      rw [Iso.comp_inv_eq, Category.assoc]
      refine Eq.trans ?_ (congrArg (S.X ◁ e.inv ≫ ·) h.symm)
      rw [← whiskerLeft_comp_assoc]
      change _ = S.X ◁ (e.inv ≫ e.hom) ≫ leftModTensorAct N (X ⊙ᵣ a)
      rw [e.inv_hom_id, whiskerLeft_id, Category.id_comp])
    hom_inv_id := Mod.hom_ext _ _ e.hom_inv_id
    inv_hom_id := Mod.hom_ext _ _ e.inv_hom_id }

/-- `N ⊗_R -` commutes with the right actions. -/
@[instance_reducible]
noncomputable def leftModTensorRightLinear : (leftModTensor N).RightLinear A :=
  TensorCat.FiniteModules.rightLinearOfLineator (leftModTensor N) (leftModTensorLineator N)
    (fun X {a b} f => Mod.hom_ext _ _ (by
      change leftModTensorX N X ◁ f ≫ leftModTensorLineatorHom N X b =
        leftModTensorLineatorHom N X a ≫ leftModTensorMap N (X ⊴ᵣ f)
      rw [← cancel_epi (leftModTensorπ N X ▷ a), ← whisker_exchange_assoc,
        π_leftModTensorLineatorHom, π_leftModTensorLineatorHom_assoc, π_leftModTensorMap,
        associator_naturality_right_assoc]
      rfl))
    (fun {X Y} f a => Mod.hom_ext _ _ (by
      change leftModTensorMap N f ▷ a ≫ leftModTensorLineatorHom N Y a =
        leftModTensorLineatorHom N X a ≫ leftModTensorMap N (f ⊵ᵣ a)
      rw [← cancel_epi (leftModTensorπ N X ▷ a), ← comp_whiskerRight_assoc, π_leftModTensorMap,
        comp_whiskerRight_assoc, π_leftModTensorLineatorHom, π_leftModTensorLineatorHom_assoc,
        π_leftModTensorMap, associator_naturality_middle_assoc]
      rfl))
    (fun X a b => Mod.hom_ext _ _ (by
      change leftModTensorLineatorHom N X (a ⊗ b) ≫ leftModTensorMap N (αᵣ X a b).hom =
        (α_ (leftModTensorX N X) a b).inv ≫ leftModTensorLineatorHom N X a ▷ b ≫
          leftModTensorLineatorHom N (X ⊙ᵣ a) b
      rw [← cancel_epi (leftModTensorπ N X ▷ (a ⊗ b)), π_leftModTensorLineatorHom_assoc,
        π_leftModTensorMap, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        π_leftModTensorLineatorHom, comp_whiskerRight_assoc, π_leftModTensorLineatorHom]
      change (α_ N.X X.X (a ⊗ b)).hom ≫ N.X ◁ (α_ X.X a b).inv ≫
          leftModTensorπ N ((X ⊙ᵣ a) ⊙ᵣ b) =
        (α_ (N.X ⊗ X.X) a b).inv ≫ (α_ N.X X.X a).hom ▷ b ≫
          (α_ N.X (X.X ⊗ a) b).hom ≫ leftModTensorπ N ((X ⊙ᵣ a) ⊙ᵣ b)
      monoidal))
    (fun X => Mod.hom_ext _ _ (by
      change (ρ_ (leftModTensorX N X)).hom =
        leftModTensorLineatorHom N X (𝟙_ A) ≫ leftModTensorMap N (ρᵣ X).hom
      rw [← cancel_epi (leftModTensorπ N X ▷ 𝟙_ A), π_leftModTensorLineatorHom_assoc,
        π_leftModTensorMap, rightUnitor_naturality]
      change (ρ_ (N.X ⊗ X.X)).hom ≫ _ =
        (α_ N.X X.X (𝟙_ A)).hom ≫ N.X ◁ (ρ_ X.X).hom ≫ _
      monoidal))

/-- The functor is exhibited as `N ⊗_R -` by the projections. -/
noncomputable def leftModTensorData :
    letI := leftModTensorRightLinear N
    TensorFunctorData N (leftModTensor N) :=
  letI := leftModTensorRightLinear N
  { π := leftModTensorπ N
    balanced := leftModTensorπ_balanced N
    isColimit := leftModTensorIsColimit N
    π_smul := whiskerLeft_π_leftModTensorAct N
    naturality := fun f => (π_leftModTensorMap N f).symm
    π_μᵣ := fun X a => by
      change (α_ N.X X.X a).inv ≫ leftModTensorπ N X ▷ a ≫ leftModTensorLineatorHom N X a =
        leftModTensorπ N (X ⊙ᵣ a)
      rw [π_leftModTensorLineatorHom, Iso.inv_hom_id_assoc] }

end Obj

end Bimod
