import Canon.CategoryTheory.Monoidal.Graphical.Pivotal.Widening.Agreement
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Rigid.FunctorCategory


namespace CategoryTheory

namespace ForgetRepPivotal

open MonoidalCategory BraidedCategory PivotalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section General

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] [PivotalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [LeftRigidCategory D] [PivotalCategory D]

theorem isPivotal_of_braided (F : C ⥤ D) [F.Braided]
    (hC : ∀ A : C, (ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA) = (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A)
    (hD : ∀ B : D, (ᘁB) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB)) (ᘁB) = (β_ (ᘁB) B).hom ≫ ε_ (ᘁB) B) :
    F.IsPivotal := by
  intro A
  apply PivotalAgreement.pairing_hom_ext
    (inferInstance : ExactPairing (ᘁ(ᘁ(F.obj A))) (ᘁ(F.obj A)))
  rw [hD]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, whisker_exchange_assoc, whisker_exchange_assoc,
    PivotalAgreement.mapLeftDualIso_evaluation F (ᘁA), μ_natural_right_assoc,
    ← F.map_comp_assoc, hC A, F.map_comp, Category.assoc, Functor.LaxBraided.braided_assoc,
    ← PivotalAgreement.mapLeftDualIso_evaluation F A, braiding_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

end General

section Rep

attribute [local instance] PivotalAgreement.vecLeftRigid PivotalAgreement.vecPivotal

abbrev Z2 : Type := Multiplicative (ZMod 2)

abbrev RepZ2 : Type 1 := SingleObj Z2 ⥤ FGModuleCat.{0} ℚ

noncomputable def canonicalPivot (V : RepZ2) : V ≅ ᘁ(ᘁV) :=
  NatIso.ofComponents (fun X => PivotalAgreement.canonicalDoubleDual (V.obj X)) (by
    intro X Y f
    change V.map f ≫ _ = _ ≫ ᘁ(ᘁ(V.map (inv (inv f))))
    rw [IsIso.inv_inv]
    exact PivotalCategory.pivot_naturality (V.map f))

theorem canonicalPivot_transpose (V : RepZ2) :
    (ᘁV) ◁ (canonicalPivot V).hom ≫ ε_ (ᘁ(ᘁV)) (ᘁV) = (β_ (ᘁV) V).hom ≫ ε_ (ᘁV) V := by
  apply NatTrans.ext
  funext X
  exact PivotalAgreement.canonicalDoubleDual_transpose (V.obj X)

noncomputable local instance repPivotal : PivotalCategory RepZ2 where
  pivot := canonicalPivot
  pivot_naturality f := PivotalAgreement.pivot_naturality_of_transpose
    (fun A => (canonicalPivot A).hom) canonicalPivot_transpose f
  pivot_tensor A B := PivotalAgreement.pivot_tensor_of_transpose
    (fun A => (canonicalPivot A).hom) canonicalPivot_transpose A B

abbrev underlying : RepZ2 ⥤ FGModuleCat.{0} ℚ :=
  (evaluation (SingleObj Z2) (FGModuleCat.{0} ℚ)).obj (SingleObj.star Z2)

noncomputable local instance underlyingMonoidal : underlying.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

noncomputable local instance underlyingBraided : underlying.Braided where

theorem underlying_isPivotal : underlying.IsPivotal :=
  isPivotal_of_braided underlying canonicalPivot_transpose
    PivotalAgreement.canonicalDoubleDual_transpose

noncomputable def swap : PivotalAgreement.plane ⟶ PivotalAgreement.plane :=
  FGModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (Equiv.swap (0 : Fin 2) 1))

theorem swap_comp_swap : swap ≫ swap = 𝟙 _ := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext i
  change v (Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 i)) = v i
  rw [Equiv.swap_apply_self]

theorem swap_ne_id : swap ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (fun g : PivotalAgreement.plane ⟶ PivotalAgreement.plane =>
    g.hom.hom (![1, 0] : Fin 2 → ℚ) 1) h
  change (![1, 0] : Fin 2 → ℚ) (Equiv.swap (0 : Fin 2) 1 1) = (![1, 0] : Fin 2 → ℚ) 1 at h'
  simp at h'

noncomputable def regularHom : Z2 →* End PivotalAgreement.plane where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else swap
  map_one' := by simp
  map_mul' a b := by
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases h01 (Multiplicative.toAdd a) with ha | ha <;>
      rcases h01 (Multiplicative.toAdd b) with hb | hb <;>
      simp [toAdd_mul, ha, hb, h11, h10, End.mul_def, swap_comp_swap, End.one_def]

noncomputable abbrev regular : RepZ2 := SingleObj.functor regularHom

theorem regular_map_generator :
    regular.map (X := SingleObj.star Z2) (Y := SingleObj.star Z2)
        (Multiplicative.ofAdd (1 : ZMod 2)) = swap ∧
      regular.map (X := SingleObj.star Z2) (Y := SingleObj.star Z2)
        (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 𝟙 _ := by
  have h : regular.map (X := SingleObj.star Z2) (Y := SingleObj.star Z2)
      (Multiplicative.ofAdd (1 : ZMod 2)) = swap := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then
      (1 : End PivotalAgreement.plane) else swap) = swap
    rw [toAdd_ofAdd, if_neg h10]
  exact ⟨h, h ▸ swap_ne_id⟩

theorem underlying_obj_regular :
    underlying.obj regular = PivotalAgreement.plane ∧
      (Module.finrank ℚ (underlying.obj regular) : ℚ) = 2 :=
  ⟨rfl, PivotalAgreement.finrank_plane⟩

theorem underlying_map_pivot_regular_apply (v : Fin 2 → ℚ) (φ : Module.Dual ℚ (Fin 2 → ℚ)) :
    (show Module.Dual ℚ (Module.Dual ℚ (Fin 2 → ℚ)) from
      (underlying.map (pivot regular).hom).hom.hom v) φ = φ v :=
  rfl

theorem underlying_map_pivot_regular_ne_zero :
    (show Module.Dual ℚ (Module.Dual ℚ (Fin 2 → ℚ)) from
      (underlying.map (pivot regular).hom).hom.hom (Pi.single 0 1))
        (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0) = 1 := by
  change (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0) (Pi.single 0 1) = 1
  simp

theorem underlying_mapExactPairing_regular_coevaluation :
    @ExactPairing.coevaluation (FGModuleCat.{0} ℚ) _ _ _ _
        (underlying.mapExactPairing (ᘁregular) regular) =
      η_ (ᘁ(underlying.obj regular)) (underlying.obj regular) := by
  rw [PivotalAgreement.mapExactPairing_coevaluation]
  rfl

theorem underlying_mapLeftDualIso_regular :
    (underlying.mapLeftDualIso regular).hom = 𝟙 _ := by
  symm
  apply PivotalAgreement.mapLeftDualIso_hom_unique
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

def generator : Z2 := Multiplicative.ofAdd 1

theorem generator_mul_self : generator * generator = 1 := by decide

def generatorAction (V : RepZ2) : V ⟶ V where
  app X := V.map (X := X) (Y := X) generator
  naturality X Y f := by
    rw [← V.map_comp, ← V.map_comp, SingleObj.comp_as_mul, SingleObj.comp_as_mul]
    congr 1
    exact mul_comm (G := Z2) _ _

theorem generatorAction_comp_self (V : RepZ2) : generatorAction V ≫ generatorAction V = 𝟙 V := by
  apply NatTrans.ext
  funext X
  change V.map (X := X) (Y := X) generator ≫ V.map (X := X) (Y := X) generator = 𝟙 (V.obj X)
  rw [← V.map_comp, SingleObj.comp_as_mul, generator_mul_self, ← SingleObj.id_as_one, V.map_id]

theorem generatorAction_naturality {A B : RepZ2} (f : A ⟶ B) :
    f ≫ generatorAction B = generatorAction A ≫ f := by
  apply NatTrans.ext
  funext X
  exact (f.naturality _).symm

@[instance_reducible]
noncomputable def twistedPivotal : PivotalCategory RepZ2 where
  pivot V := { hom := generatorAction V, inv := generatorAction V,
                hom_inv_id := generatorAction_comp_self V,
                inv_hom_id := generatorAction_comp_self V } ≪≫ canonicalPivot V
  pivot_naturality {A B} f := by
    simp only [Iso.trans_hom]
    have h := PivotalCategory.pivot_naturality (self := repPivotal) f
    change f ≫ (canonicalPivot B).hom = (canonicalPivot A).hom ≫ _ at h
    rw [← Category.assoc, generatorAction_naturality, Category.assoc, h, Category.assoc]
  pivot_tensor A B := by
    simp only [Iso.trans_hom]
    have h := PivotalCategory.pivot_tensor (self := repPivotal) A B
    change generatorAction (A ⊗ B) ≫ (canonicalPivot (A ⊗ B)).hom = _
    change (canonicalPivot (A ⊗ B)).hom = _ at h
    rw [h, ← Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
    rfl

theorem underlying_not_isPivotal_twisted :
    ¬ @Functor.IsPivotal RepZ2 _ _ (FGModuleCat.{0} ℚ) _ _ _ twistedPivotal _ _ underlying _ := by
  intro h
  have h1 := h regular
  have h2 := underlying_isPivotal regular
  change underlying.map (generatorAction regular ≫ (canonicalPivot regular).hom) ≫ _ = _ at h1
  rw [Functor.map_comp, Category.assoc] at h1
  change _ ≫ underlying.map (pivot regular).hom ≫ _ = _ at h1
  rw [h2] at h1
  have h3 : underlying.map (generatorAction regular) = 𝟙 _ :=
    (cancel_mono _).1 (h1.trans (Category.id_comp _).symm)
  exact regular_map_generator.2 h3

end Rep

end ForgetRepPivotal

end CategoryTheory
