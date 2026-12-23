import Canon.CategoryTheory.Monoidal.Braided.Centered


universe w v u

namespace CategoryTheory.Pr.CenteredAgreement

open Limits MonoidalCategory

variable {k : Type w} [CommRing k] {C : Pr.{w, v, u} k} [MonoidalCategory C]
  [IsTensorCategory k C]

theorem additive_tensorLeft (U : C) : (tensorLeft U).Additive := by
  obtain ⟨h, -, -⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).1 U
  exact h

theorem additive_tensorRight (U : C) : (tensorRight U).Additive := by
  obtain ⟨h, -, -⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).2 U
  exact h

theorem linear_tensorLeft (U : C) :
    letI := additive_tensorLeft U
    (tensorLeft U).Linear k := by
  obtain ⟨-, h, -⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).1 U
  exact h

theorem linear_tensorRight (U : C) :
    letI := additive_tensorRight U
    (tensorRight U).Linear k := by
  obtain ⟨-, h, -⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).2 U
  exact h

theorem preservesColimits_tensorLeft (U : C) : PreservesColimitsOfSize.{v, v} (tensorLeft U) := by
  obtain ⟨-, -, h⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).1 U
  exact h

theorem preservesColimits_tensorRight (U : C) :
    PreservesColimitsOfSize.{v, v} (tensorRight U) := by
  obtain ⟨-, -, h⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := C)).2 U
  exact h

theorem hasColimitsOfSize (C : Pr.{w, v, u} k) : HasColimitsOfSize.{v, v} C := by
  obtain ⟨κ, _, h⟩ := IsLocallyPresentable.exists_cardinal C
  exact h.toHasColimitsOfSize

theorem monoidalPreadditive : MonoidalPreadditive C where
  whiskerLeft_zero {X _ _} := by
    have := additive_tensorLeft X
    exact (tensorLeft X).map_zero _ _
  zero_whiskerRight {X _ _} := by
    have := additive_tensorRight X
    exact (tensorRight X).map_zero _ _
  whiskerLeft_add {X _ _} f g := by
    have := additive_tensorLeft X
    exact (tensorLeft X).map_add (f := f) (g := g)
  add_whiskerRight {X _ _} f g := by
    have := additive_tensorRight X
    exact (tensorRight X).map_add (f := f) (g := g)

attribute [local instance] monoidalPreadditive

theorem monoidalLinear : MonoidalLinear k C where
  whiskerLeft_smul X _ _ r f := by
    have := linear_tensorLeft X
    exact (tensorLeft X).map_smul r f
  smul_whiskerRight r _ _ f X := by
    have := linear_tensorRight X
    exact (tensorRight X).map_smul r f

attribute [local instance] monoidalLinear


instance (X Y : Center C) : Zero (X ⟶ Y) :=
  ⟨⟨0, fun U => by simp only [MonoidalPreadditive.zero_whiskerRight,
    MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]⟩⟩

instance (X Y : Center C) : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨f.f + g.f, fun U => by
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, Center.Hom.comm]⟩⟩

instance (X Y : Center C) : Neg (X ⟶ Y) :=
  ⟨fun f => ⟨-f.f, fun U => by
    have h₁ : (-f.f) ▷ U = -(f.f ▷ U) := (tensorRight U).map_neg
    have h₂ : U ◁ (-f.f) = -(U ◁ f.f) := (tensorLeft U).map_neg
    rw [h₁, h₂, Preadditive.neg_comp, Preadditive.comp_neg, Center.Hom.comm]⟩⟩

instance (X Y : Center C) : Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨f.f - g.f, fun U => by
    have h₁ : (f.f - g.f) ▷ U = f.f ▷ U - g.f ▷ U := (tensorRight U).map_sub
    have h₂ : U ◁ (f.f - g.f) = U ◁ f.f - U ◁ g.f := (tensorLeft U).map_sub
    rw [h₁, h₂, Preadditive.sub_comp, Preadditive.comp_sub, Center.Hom.comm,
      Center.Hom.comm]⟩⟩

instance (X Y : Center C) : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.f, fun U => by
    have h₁ : (n • f.f) ▷ U = n • (f.f ▷ U) := (tensorRight U).map_nsmul
    have h₂ : U ◁ (n • f.f) = n • (U ◁ f.f) := (tensorLeft U).map_nsmul
    rw [h₁, h₂, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Center.Hom.comm]⟩⟩

instance (X Y : Center C) : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.f, fun U => by
    have h₁ : (n • f.f) ▷ U = n • (f.f ▷ U) := (tensorRight U).map_zsmul
    have h₂ : U ◁ (n • f.f) = n • (U ◁ f.f) := (tensorLeft U).map_zsmul
    rw [h₁, h₂, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Center.Hom.comm]⟩⟩

instance preadditive : Preadditive (Center C) where
  homGroup X Y := Function.Injective.addCommGroup Center.Hom.f (fun f g h => Center.ext f g h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp X Y Z f f' g := by
    ext; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add X Y Z f g g' := by
    ext; exact Preadditive.comp_add _ _ _ _ _ _

instance (X Y : Center C) : SMul k (X ⟶ Y) :=
  ⟨fun c f => ⟨c • f.f, fun U => by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, Center.Hom.comm]⟩⟩

instance linear : Linear k (Center C) where
  homModule X Y := Function.Injective.module k
    ⟨⟨Center.Hom.f, rfl⟩, fun _ _ => rfl⟩ (fun f g h => Center.ext f g h) (fun _ _ => rfl)
  smul_comp X Y Z c f g := by ext; exact Linear.smul_comp _ _ _ _ _ _
  comp_smul X Y Z f c g := by ext; exact Linear.comp_smul _ _ _ _ _ _


instance faithful_forget : (Center.forget C).Faithful where
  map_injective h := Center.ext _ _ h

instance additive_forget : (Center.forget C).Additive where
  map_add := rfl

instance linear_forget : (Center.forget C).Linear k where
  map_smul _ _ := rfl

section Legs

variable {X Y : Center C} {L : C} (ι : X.1 ⟶ L) (b : ∀ U, L ⊗ U ≅ U ⊗ L)
  (h : ∀ U, ι ▷ U ≫ (b U).hom = (X.2.β U).hom ≫ U ◁ ι)
include h

omit [IsTensorCategory k C] in
theorem ι_comp_β_monoidal (U U' : C) :
    ι ▷ (U ⊗ U') ≫ (α_ L U U').inv ≫ (b U).hom ▷ U' ≫ (α_ U L U').hom ≫ U ◁ (b U').hom ≫
        (α_ U U' L).inv =
      (X.2.β (U ⊗ U')).hom ≫ (U ⊗ U') ◁ ι := by
  rw [HalfBraiding.monoidal]
  simp only [Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right]

omit [IsTensorCategory k C] in
theorem ι_comp_β_naturality {U U' : C} (g : U ⟶ U') :
    ι ▷ U ≫ L ◁ g ≫ (b U').hom = ι ▷ U ≫ (b U).hom ≫ g ▷ L := by
  rw [← whisker_exchange_assoc, h, HalfBraiding.naturality_assoc, ← Category.assoc (ι ▷ U), h,
    Category.assoc, whisker_exchange]

omit [IsTensorCategory k C] in
theorem ι_comp_β_desc (d : L ⟶ Y.1) (g : X ⟶ Y) (hd : ι ≫ d = g.f) (U : C) :
    ι ▷ U ≫ d ▷ U ≫ (Y.2.β U).hom = ι ▷ U ≫ (b U).hom ≫ U ◁ d := by
  rw [← comp_whiskerRight_assoc, hd, Center.Hom.comm, ← Category.assoc (ι ▷ U), h,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hd]

end Legs

section Colimits

variable {J : Type v} [Category.{v} J] {K : J ⥤ Center C} {c : Cocone (K ⋙ Center.forget C)}
  (t : IsColimit c)

noncomputable def liftβ (U : C) : c.pt ⊗ U ≅ U ⊗ c.pt :=
  haveI := preservesColimits_tensorRight U
  haveI := preservesColimits_tensorLeft U
  IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves (tensorRight U) t) (isColimitOfPreserves (tensorLeft U) t)
    (NatIso.ofComponents (fun j => (K.obj j).2.β U) (fun f => (K.map f).comm U))

@[reassoc]
theorem ι_liftβ_hom (U : C) (j : J) :
    c.ι.app j ▷ U ≫ (liftβ t U).hom = ((K.obj j).2.β U).hom ≫ U ◁ c.ι.app j := by
  have := preservesColimits_tensorRight U
  have := preservesColimits_tensorLeft U
  exact IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimitOfPreserves (tensorRight U) t)
    (isColimitOfPreserves (tensorLeft U) t)
    (NatIso.ofComponents (fun j => (K.obj j).2.β U) (fun f => (K.map f).comm U)) j

noncomputable def liftHalfBraiding : HalfBraiding c.pt where
  β := liftβ t
  monoidal U U' := by
    have := preservesColimits_tensorRight (U ⊗ U')
    apply (isColimitOfPreserves (tensorRight (U ⊗ U')) t).hom_ext
    intro j
    change c.ι.app j ▷ (U ⊗ U') ≫ _ = c.ι.app j ▷ (U ⊗ U') ≫ _
    rw [ι_liftβ_hom]
    exact (ι_comp_β_monoidal (X := K.obj j) (c.ι.app j) (liftβ t)
      (fun U => ι_liftβ_hom t U j) U U').symm
  naturality {U U'} g := by
    have := preservesColimits_tensorRight U
    apply (isColimitOfPreserves (tensorRight U) t).hom_ext
    intro j
    change c.ι.app j ▷ U ≫ _ = c.ι.app j ▷ U ≫ _
    exact ι_comp_β_naturality (X := K.obj j) (c.ι.app j) (liftβ t)
      (fun U => ι_liftβ_hom t U j) g

noncomputable def liftCocone : Cocone K where
  pt := ⟨c.pt, liftHalfBraiding t⟩
  ι :=
    { app j := ⟨c.ι.app j, fun U => ι_liftβ_hom t U j⟩
      naturality i j f := by
        ext
        exact (c.w f).trans (Category.comp_id _).symm }

noncomputable def isColimitLiftCocone : IsColimit (liftCocone t) where
  desc s := ⟨t.desc ((Center.forget C).mapCocone s), fun U => by
    have := preservesColimits_tensorRight U
    apply (isColimitOfPreserves (tensorRight U) t).hom_ext
    intro j
    change c.ι.app j ▷ U ≫ _ = c.ι.app j ▷ U ≫ _
    exact ι_comp_β_desc (X := K.obj j) (Y := s.pt) (c.ι.app j) (liftβ t)
      (fun U => ι_liftβ_hom t U j) _ (s.ι.app j) (t.fac _ j) U⟩
  fac s j := by
    ext
    exact t.fac _ j
  uniq s m hm := by
    ext
    exact t.uniq ((Center.forget C).mapCocone s) m.f (fun j => congrArg Center.Hom.f (hm j))

end Colimits

noncomputable instance createsColimits_forget : CreatesColimitsOfSize.{v, v} (Center.forget C) where
  CreatesColimitsOfShape :=
    { CreatesColimit := createsColimitOfReflectsIso fun _ t =>
        { liftedCocone := liftCocone t
          validLift := Cocone.ext (Iso.refl _) (fun _ => Category.comp_id _)
          makesColimit := isColimitLiftCocone t } }

theorem preservesColimits_forget : PreservesColimitsOfSize.{v, v} (Center.forget C) := by
  have := hasColimitsOfSize C
  infer_instance

theorem linear_preservesColimits_iff {A : Pr.{w, v, u} k} (F : A ⥤ Center C) :
    (∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) ↔
      ∃ _ : (F ⋙ Center.forget C).Additive, (F ⋙ Center.forget C).Linear k ∧
        PreservesColimitsOfSize.{v, v} (F ⋙ Center.forget C) := by
  have := preservesColimits_forget (C := C)
  constructor
  · rintro ⟨_, _, _⟩
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · rintro ⟨_, _, _⟩
    have hadd : F.Additive :=
      ⟨fun {_ _ f g} => Center.ext _ _ ((F ⋙ Center.forget C).map_add (f := f) (g := g))⟩
    exact ⟨hadd, ⟨fun f r => Center.ext _ _ ((F ⋙ Center.forget C).map_smul r f)⟩,
      preservesColimits_of_reflects_of_preserves F (Center.forget C)⟩

omit [IsTensorCategory k C] in
theorem braiding_hom_f (X Y : Center C.carrier) : (β_ X Y).hom.f = (X.2.β Y.1).hom :=
  rfl

structure PrintedCentralStructure (A C : Pr.{w, v, u} k) [MonoidalCategory A]
    [BraidedCategory A] [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C] where
  functor : A ⥤ Center C
  [braided : functor.Braided]
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [preservesColimits : PreservesColimitsOfSize.{v, v} functor]

noncomputable def printedEquiv (A C : Pr.{w, v, u} k) [MonoidalCategory A] [BraidedCategory A]
    [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C] :
    PrintedCentralStructure A C ≃ CentralAlgebraStructure A C where
  toFun P :=
    haveI := P.braided
    haveI := P.additive
    haveI := P.linear
    haveI := P.preservesColimits
    haveI := preservesColimits_forget (C := C)
    { functor := P.functor
      map_braiding := fun a b => Functor.map_braiding P.functor a b }
  invFun S :=
    have h := (linear_preservesColimits_iff S.functor).2
      ⟨S.additive, S.linear, S.preservesColimits⟩
    { functor := S.functor
      braided :=
        { S.monoidal with
          braided := fun a b => by
            rw [S.map_braiding]
            simp }
      additive := h.fst
      linear := h.snd.1
      preservesColimits := h.snd.2 }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem printedEquiv_apply_functor (A C : Pr.{w, v, u} k) [MonoidalCategory A]
    [BraidedCategory A] [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C]
    (P : PrintedCentralStructure A C) : (printedEquiv A C P).functor = P.functor :=
  rfl

end CategoryTheory.Pr.CenteredAgreement
