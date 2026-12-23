import Canon.CategoryTheory.Monoidal.Braided.Centered
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Data.ZMod.Basic


universe w v u u₁ v₁

noncomputable section

namespace CategoryTheory.Pr.CharTwoWidening

open Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction Functor.LaxMonoidal Functor.OplaxMonoidal Opposite

section ModuleCatPresentable

variable (k : Type u) [CommRing k]

attribute [local instance] Cardinal.fact_isRegular_aleph0

def coyonedaUnitIso :
    coyoneda.obj (op (ModuleCat.of k k)) ≅ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)).toEquiv.toIso)
    (by intros; rfl)

theorem isFinitelyPresentable_self : IsFinitelyPresentable.{u} (ModuleCat.of k k) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaUnitIso k).symm⟩

theorem isSeparating_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsSeparating := by
  intro X Y f g hfg
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h1 : f.hom (LinearMap.toSpanSingleton k X x 1) =
      g.hom (LinearMap.toSpanSingleton k X x 1) :=
    congrArg (fun h : ModuleCat.of k k ⟶ Y => h.hom 1)
      (hfg _ ((ObjectProperty.singleton_iff _ _).2 rfl)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k X x)))
  rwa [LinearMap.toSpanSingleton_apply_one] at h1

theorem isStrongGenerator_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨isSeparating_singleton_self k, fun X Y i _ hi => ?_⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
  obtain ⟨f, hf⟩ := hi _ ((ObjectProperty.singleton_iff _ _).2 rfl)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k Y y))
  refine ⟨f.hom 1, ?_⟩
  show i.hom (f.hom 1) = y
  exact (congrArg (fun g : ModuleCat.of k k ⟶ Y => g.hom 1) hf).trans
    (LinearMap.toSpanSingleton_apply_one k Y y)

theorem moduleCat_isLocallyFinitelyPresentable :
    IsCardinalLocallyPresentable (ModuleCat.{u} k) Cardinal.aleph0.{u} :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{u} k)
    Cardinal.aleph0.{u}).2
    ⟨ObjectProperty.singleton (ModuleCat.of k k), inferInstance,
      isStrongGenerator_singleton_self k,
      ObjectProperty.singleton_le_iff.2 (isFinitelyPresentable_self k)⟩

instance moduleCat_isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} k) where
  exists_cardinal :=
    ⟨_, Cardinal.fact_isRegular_aleph0, moduleCat_isLocallyFinitelyPresentable k⟩

abbrev vect : Pr.{u, u, u + 1} k := ⟨ModuleCat.{u} k⟩

instance vect_isTensorCategory : IsTensorCategory k (vect k) where
  isBilinearCocontinuous_tensor :=
    ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun Y => ⟨inferInstance, inferInstance,
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩⟩

end ModuleCatPresentable

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

theorem tensorμ_braiding (a b a' b' : C) :
    tensorμ a b a' b' ≫ ((β_ a a').hom ⊗ₘ (β_ b b').hom) =
      (β_ (a ⊗ b) (a' ⊗ b')).hom ≫ tensorμ a' b' a b := by
  calc tensorμ a b a' b' ≫ ((β_ a a').hom ⊗ₘ (β_ b b').hom)
      = 𝟙 _ ⊗≫ a ◁ (β_ b a').hom ▷ b' ⊗≫ a ◁ a' ◁ (β_ b b').hom ⊗≫
          (β_ a a').hom ▷ b' ▷ b ⊗≫ 𝟙 _ := by
        rw [tensorHom_def']; dsimp only [tensorμ]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (β_ b a').hom ▷ b' ⊗≫ a ◁ a' ◁ (β_ b b').hom ⊗≫
          (β_ a a').hom ▷ b' ▷ b ⊗≫ (a' ◁ ((β_ a b').hom ≫ (β_ b' a).hom)) ▷ b ⊗≫ 𝟙 _ := by
        simp only [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id,
          MonoidalCategory.id_whiskerRight]
        monoidal
    _ = (β_ (a ⊗ b) (a' ⊗ b')).hom ≫ tensorμ a' b' a b := by
        rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_hom]
        dsimp only [tensorμ]; monoidal

theorem tensorμ_braiding_inv (a b a' b' : C) :
    ((β_ a a').hom ⊗ₘ (β_ b' b).inv) =
      tensorδ a b a' b' ≫ (β_ (a ⊗ b) (a' ⊗ b')).hom ≫ tensorμ a' b' a b := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, ← tensorμ_braiding,
    tensorδ_tensorμ_assoc]

end Symmetric

theorem center_braiding_hom_f {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (X Y : Center C) : (β_ X Y).hom.f = (X.2.β Y.1).hom :=
  Center.braiding_hom_f X Y

section Central

variable (k : Type u) [CommRing k]

abbrev centralFunctor : ModuleCat.{u} k × ModuleCat.{u} k ⥤ Center (ModuleCat.{u} k) :=
  tensor (ModuleCat.{u} k) ⋙ Center.ofBraided (ModuleCat.{u} k)

def curryCentralIsoLeft (a : ModuleCat.{u} k) :
    (Functor.curryObj (centralFunctor k ⋙ Center.forget _)).obj a ≅ tensorLeft a :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} g => by
    change (𝟙 a ⊗ₘ g) ≫ 𝟙 _ = 𝟙 _ ≫ a ◁ g; simp)

def curryCentralIsoRight (b : ModuleCat.{u} k) :
    (Functor.curryObj (centralFunctor k ⋙ Center.forget _)).flip.obj b ≅ tensorRight b :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} f => by
    change (f ⊗ₘ 𝟙 b) ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ b; simp)

theorem tensorCentral_map_braiding (x y : vect k × vect k) :
    (centralFunctor k).map (Prod.mk (β_ x.1 y.1).hom (β_ y.2 x.2).inv : x ⊗ y ⟶ y ⊗ x) =
      δ (centralFunctor k) x y ≫
        (β_ ((centralFunctor k).obj x) ((centralFunctor k).obj y)).hom ≫
          μ (centralFunctor k) y x := by
  ext
  simp only [Functor.comp_map, Center.comp_f, Functor.OplaxMonoidal.comp_δ,
    Functor.LaxMonoidal.comp_μ, Center.ofBraided_map_f, Center.ofBraided_δ_f,
    Center.ofBraided_μ_f, tensor_map, tensor_δ, tensor_μ, center_braiding_hom_f]
  first
  | exact tensorμ_braiding_inv x.1 x.2 y.1 y.2
  | (rw [tensorμ_braiding_inv x.1 x.2 y.1 y.2]; rfl)

def tensorCentral : CentralStructure (vect k) (vect k) (vect k) where
  functor := centralFunctor k
  monoidal := inferInstance
  map_braiding x y := tensorCentral_map_braiding k x y
  isBilinearCocontinuous :=
    ⟨fun a => ⟨Functor.additive_of_iso (curryCentralIsoLeft k a).symm,
        Functor.linear_of_iso (R := k) (curryCentralIsoLeft k a).symm,
        preservesColimits_of_natIso (curryCentralIsoLeft k a).symm⟩,
      fun b => ⟨Functor.additive_of_iso (curryCentralIsoRight k b).symm,
        Functor.linear_of_iso (R := k) (curryCentralIsoRight k b).symm,
        preservesColimits_of_natIso ((BraidedCategory.tensorLeftIsoTensorRight b).trans
          (curryCentralIsoRight k b).symm)⟩⟩

instance tensorCentral_functor_monoidal : (tensorCentral k).functor.Monoidal :=
  (tensorCentral k).monoidal

end Central

section Regular

variable {k : Type w} [CommRing k] {A B C : Pr.{w, v, u} k} [MonoidalCategory A]
  [BraidedCategory A] [IsTensorCategory k A] [MonoidalCategory B] [BraidedCategory B]
  [IsTensorCategory k B] [MonoidalCategory C] [IsTensorCategory k C]

abbrev regularBimodule : BimoduleCategory C C C where
  isBilinearCocontinuous_leftAction := IsTensorCategory.isBilinearCocontinuous_tensor
  isBilinearCocontinuous_rightAction := IsTensorCategory.isBilinearCocontinuous_tensor
  middleAssoc := fun a m b => α_ a m b
  middleAssoc_naturality_left := by intros; simp
  middleAssoc_naturality_mid := by intros; simp
  middleAssoc_naturality_right := by intros; simp
  pentagon_left := by intros; simp
  pentagon_right := by intros; simp
  triangle_left := by intros; simp
  triangle_right := by intros; simp

attribute [local instance] regularBimodule

def regularCentered (σ : CentralStructure A B C) : CenteredStructure σ.functor σ.functor C where
  η x c := (σ.functor.obj x).2.β c
  naturality_left f m := (σ.functor.map f).comm m
  naturality_right x _ _ g := (σ.functor.obj x).2.naturality g
  action_left x c m := (σ.functor.obj x).2.monoidal c m
  action_right x m d := (σ.functor.obj x).2.monoidal m d
  tensor x y c := by
    change ((σ.functor.obj (x ⊗ y)).2.β c).hom = (δ σ.functor x y).f ▷ c ≫
      (α_ (σ.functor.obj x).1 (σ.functor.obj y).1 c).hom ≫
      (σ.functor.obj x).1 ◁ ((σ.functor.obj y).2.β c).hom ≫
      (α_ (σ.functor.obj x).1 c (σ.functor.obj y).1).inv ≫
      ((σ.functor.obj x).2.β c).hom ▷ (σ.functor.obj y).1 ≫
      (α_ c (σ.functor.obj x).1 (σ.functor.obj y).1).hom ≫ c ◁ (μ σ.functor x y).f
    have h1 := (δ σ.functor x y).comm c
    have h2 : (δ σ.functor x y).f ≫ (μ σ.functor x y).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.δ_μ, Center.id_f]
    calc ((σ.functor.obj (x ⊗ y)).2.β c).hom
        = ((σ.functor.obj (x ⊗ y)).2.β c).hom ≫ c ◁ (δ σ.functor x y).f ≫
            c ◁ (μ σ.functor x y).f := by
          rw [← whiskerLeft_comp, h2, whiskerLeft_id, Category.comp_id]
      _ = (δ σ.functor x y).f ▷ c ≫ ((σ.functor.obj x ⊗ σ.functor.obj y).2.β c).hom ≫
            c ◁ (μ σ.functor x y).f := by
          rw [← reassoc_of% h1]
      _ = _ := by simp [Center.tensor_β]

end Regular

section CharTwo

attribute [local instance] regularBimodule

abbrev planeTwo : vect (ZMod 2) := ModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)

theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_self, Nat.cast_zero]
  exact two_ne_zero (Nat.cast_injective h2)

end CharTwo

end CategoryTheory.Pr.CharTwoWidening
