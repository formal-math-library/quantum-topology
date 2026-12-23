/-
The cells of the axiom of two objects moving past two, in both encodings.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.Breen
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.ShuffleExchange

/-!
# Cells of (SM4)

Each composite cell that (SM4) names for the unbundled data, written with the cells of the bundle.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (M : SymMonBicat.{w, v, u})

/-- A triangle identity, read backwards. -/
theorem leftZigzag_inv {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b)
    (h : leftZigzag η.hom ε.hom = (λ_ f).hom ≫ (ρ_ f).inv) :
    f ◁ ε.inv ⊗≫ η.inv ▷ f = (ρ_ f).hom ≫ (λ_ f).inv := by
  have e : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm := Iso.ext h
  have e' := congrArg Iso.inv e
  simp only [leftZigzagIso_inv, Iso.trans_inv, Iso.symm_inv] at e'
  exact e'

/-- A cell whiskered on the left joins the last cell of a pasting. -/
theorem join_whiskerLeft {B : Type u} [Bicategory.{w, v} B] {x y z : B} {f : x ⟶ y} {ai : y ⟶ x}
    {b : x ⟶ z} {g h : y ⟶ z} (e : 𝟙 x ⟶ f ≫ ai) (P : ai ≫ b ⟶ g) (Q : g ⟶ h) :
    (𝟙 b ⊗≫ e ▷ b ⊗≫ f ◁ P) ≫ f ◁ Q = 𝟙 b ⊗≫ e ▷ b ⊗≫ f ◁ (P ≫ Q) := by
  bicategory

/-- A unit tensored with an object on the left is the unit of the tensored inverse. -/
theorem whiskerTensorLeft_eq (Z : M.carrier) {a b : M.carrier} {f : a ⟶ b} {g : b ⟶ a}
    (i : WeakInverse f g) :
    M.monoidal.whiskerTensorLeft Z i.unit =
      (@WeakInverse.tensorLeft M.carrier _ a b (symMonData M) Z f g i).unit := by
  ext
  simp [TensorAssociator.whiskerTensorLeft, TensorAssociator.tensorHomIso,
    TensorAssociator.tensorIdIso, tensorator, symMonData_tensor]
  erw [← M.monoidal.tensor.map₂_comp_assoc]
  congr 3
  apply Prod.ext <;> simp

/-- An inverted counit tensored with an object on the right is the inverted counit of the
tensored inverse. -/
theorem whiskerTensorRight_eq {a b : M.carrier} {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g)
    (Z : M.carrier) :
    M.monoidal.whiskerTensorRight i.counit.symm Z =
      (@WeakInverse.tensorRight M.carrier _ a b (symMonData M) f g i Z).counit.symm := by
  ext
  simp [TensorAssociator.whiskerTensorRight, TensorAssociator.tensorHomIso,
    TensorAssociator.tensorIdIso, tensorator, symMonData_tensor]
  erw [← M.monoidal.tensor.map₂_comp_assoc]
  congr 3
  apply Prod.ext <;> simp

/-- The pentagonator with three edges inverted, through the mate `leftMate`. -/
theorem pentagonatorMixed_hom (a b c d : M.carrier) :
    @Eq ((M.monoidal.assocInvApp a (M.monoidal.tensorObj b c) d ≫
          M.monoidal.tensorHom (M.monoidal.assocInvApp a b c) (𝟙 d) ≫
          M.monoidal.assocApp (M.monoidal.tensorObj a b) c d) ⟶
        (M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp b c d) ≫
          M.monoidal.assocInvApp a b (M.monoidal.tensorObj c d)))
      (@SymmetricMonoidalBicategoryData.pentagonatorMixed M.carrier _ (symMonData M) a b c d).hom <|
      𝟙 _ ⊗≫ M.monoidal.assocInvApp a (M.monoidal.tensorObj b c) d ◁
          M.monoidal.pentagonator.leftMate a b c d ⊗≫
        (M.monoidal.assocCounitIso a (M.monoidal.tensorObj b c) d).hom ▷
          (M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp b c d) ≫
            M.monoidal.assocInvApp a b (M.monoidal.tensorObj c d)) ⊗≫ 𝟙 _ := by
  have e := congrArg Iso.inv (whiskerTensorRight_eq M
    (WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((a, b), c))) d)
  simp only [SymmetricMonoidalBicategoryData.pentagonatorMixed, Pentagonator.leftMate,
    bicategoricalIsoComp, symMonData_tensorHom, symMonData_tensorObj, symMonData_associator_hom,
    symMonData_associator_inv, symMonData_associator_unit, symMonData_associator_counit,
    symMonData_pentagonator]
  erw [e]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv]
  bicategory

/-- The mate `rightMate`, through the pentagonator with one edge reversed. -/
theorem rightMate_eq (a b c d : M.carrier) :
    M.monoidal.pentagonator.rightMate a b c d =
      𝟙 _ ⊗≫ ((show M.monoidal.assocApp a b (M.monoidal.tensorObj c d) ≅
            M.monoidal.assocInvApp (M.monoidal.tensorObj a b) c d ≫
              M.monoidal.tensorHom (M.monoidal.assocApp a b c) (𝟙 d) ≫
              M.monoidal.assocApp a (M.monoidal.tensorObj b c) d ≫
              M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp b c d) from
          @SymmetricMonoidalBicategoryData.pentagonatorSplit M.carrier _ (symMonData M)
            a b c d)).hom ▷ M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocInvApp b c d) ⊗≫
        (M.monoidal.assocInvApp (M.monoidal.tensorObj a b) c d ≫
          M.monoidal.tensorHom (M.monoidal.assocApp a b c) (𝟙 d) ≫
          M.monoidal.assocApp a (M.monoidal.tensorObj b c) d) ◁
            (M.monoidal.whiskerTensorLeft a (M.monoidal.assocUnitIso b c d)).inv ⊗≫ 𝟙 _ := by
  simp only [SymmetricMonoidalBicategoryData.pentagonatorSplit, Pentagonator.rightMate,
    symMonData_tensorHom, symMonData_tensorObj, symMonData_associator_hom,
    symMonData_associator_inv, symMonData_associator_counit, symMonData_pentagonator,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The inverse of a mate of a square, expanded. -/
theorem mate_inv {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B} {e : a ≌ b} {e' : a' ≌ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} (s : BicatSquare e.hom e'.hom f g) :
    s.mate.inv = 𝟙 _ ⊗≫ (e.inv ≫ f) ◁ e'.unit.hom ⊗≫ e.inv ◁ s.hom ▷ e'.inv ⊗≫
      e.counit.hom ▷ (g ≫ e'.inv) ⊗≫ 𝟙 _ := by
  simp only [BicatSquare.mate, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Iso.symm_inv]
  bicategory

/-- A mate preceded by a change of its side, expanded. -/
theorem mate_hom_of_iso {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B} {e : a ≌ b}
    {e' : a' ≌ b'} {f : a ⟶ a'} {g g₀ : b ⟶ b'} (s : BicatSquare e.hom e'.hom f g)
    (θ : g₀ ≅ g) :
    θ.hom ▷ e'.inv ≫ s.mate.hom = 𝟙 _ ⊗≫ e.counit.inv ▷ (g₀ ≫ e'.inv) ⊗≫
      e.inv ◁ (s ≪≫ whiskerLeftIso e.hom θ.symm).inv ▷ e'.inv ⊗≫
      (e.inv ≫ f) ◁ e'.unit.inv ⊗≫ 𝟙 _ := by
  simp only [BicatSquare.mate, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 b ◁ θ.hom ▷ e'.inv ≫ e.counit.inv ▷ (g ≫ e'.inv)) ⊗≫
        e.inv ◁ s.inv ▷ e'.inv ⊗≫ (e.inv ≫ f) ◁ e'.unit.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [Bicategory.whisker_exchange]
      bicategory

/-- The mixed pentagonator read backwards, through the conjugate of the pentagonator. -/
theorem pentagonatorMixed_inv (a b c d : M.carrier) :
    @Eq ((M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp b c d) ≫
          M.monoidal.assocInvApp a b (M.monoidal.tensorObj c d)) ⟶
        (M.monoidal.assocInvApp a (M.monoidal.tensorObj b c) d ≫
          M.monoidal.tensorHom (M.monoidal.assocInvApp a b c) (𝟙 d) ≫
          M.monoidal.assocApp (M.monoidal.tensorObj a b) c d))
      (@SymmetricMonoidalBicategoryData.pentagonatorMixed M.carrier _ (symMonData M) a b c d).inv <|
      𝟙 _ ⊗≫ (M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp b c d) ≫
          M.monoidal.assocInvApp a b (M.monoidal.tensorObj c d)) ◁
            (M.monoidal.assocCounitIso (M.monoidal.tensorObj a b) c d).inv ⊗≫
        M.monoidal.tensorHom (𝟙 a) (M.monoidal.assocApp b c d) ◁
          (M.monoidal.pentagonator.conjApp a b c d).inv ▷
            M.monoidal.assocApp (M.monoidal.tensorObj a b) c d ⊗≫
        (M.monoidal.whiskerTensorLeft a (M.monoidal.assocUnitIso b c d)).inv ▷
          (M.monoidal.assocInvApp a (M.monoidal.tensorObj b c) d ≫
            M.monoidal.tensorHom (M.monoidal.assocInvApp a b c) (𝟙 d) ≫
            M.monoidal.assocApp (M.monoidal.tensorObj a b) c d) ⊗≫ 𝟙 _ := by
  let := symMonData M
  let i₁ := (WeakInverse.ofEquivalence
    (SymmetricMonoidalBicategoryData.associator a b c)).tensorRight d
  let i₂ := WeakInverse.ofEquivalence
    (SymmetricMonoidalBicategoryData.associator a (M.monoidal.tensorObj b c) d)
  let i₃ := WeakInverse.tensorLeft a (WeakInverse.ofEquivalence
    (SymmetricMonoidalBicategoryData.associator b c d))
  have hc : (M.monoidal.pentagonator.conjApp a b c d).inv =
      (SymmetricMonoidalBicategoryData.pentagonatorInv a b c d).inv ≫ (α_ _ _ _).inv :=
    congrArg Iso.inv (Iso.ext (conjApp_eq_pentagonatorInv M a b c d) :
      M.monoidal.pentagonator.conjApp a b c d =
        α_ _ _ _ ≪≫ SymmetricMonoidalBicategoryData.pentagonatorInv a b c d)
  have hw := congrArg Iso.inv (whiskerTensorLeft_eq M a
    (WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((b, c), d))))
  erw [hc, hw]
  have key := mixed_inv_eq i₃.unit i₁.counit i₂.counit i₃.counit
    (M.monoidal.assocUnitIso (M.monoidal.tensorObj a b) c d)
    (M.monoidal.assocCounitIso (M.monoidal.tensorObj a b) c d)
    (M.monoidal.assocUnitIso a b (M.monoidal.tensorObj c d))
    (M.monoidal.pentagonator.app a b c d) ?_ ?_
  · refine Eq.trans ?_ (Eq.trans key.symm ?_)
    · simp only [SymmetricMonoidalBicategoryData.pentagonatorMixed, bicategoricalIsoComp,
        symMonData_tensorHom, symMonData_tensorObj, symMonData_associator_hom,
        symMonData_associator_inv, symMonData_associator_unit, symMonData_associator_counit,
        symMonData_pentagonator, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
        Iso.symm_inv, i₁, i₂]
      bicategory
    · simp only [SymmetricMonoidalBicategoryData.pentagonatorInv, WeakInverse.isoInv,
        symMonData_tensorHom, symMonData_tensorObj, symMonData_associator_hom,
        symMonData_associator_inv, symMonData_associator_unit, symMonData_associator_counit,
        symMonData_pentagonator, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
        whiskerRightIso_inv, Iso.symm_inv,
        Iso.symm_hom, i₁, i₂, i₃]
      bicategory
  · refine leftZigzag_inv _ _ ?_
    have e := (M.monoidal.tensorAdjunction (Bicategory.Adjunction.id a)
      (M.monoidal.assocAdjunction b c d)).left_triangle
    exact (congrArg₂ leftZigzag
      (tensorAdjunction_unit_left M (WeakInverse.ofEquivalence
        (appEquiv M.monoidal.associator ((b, c), d))) (M.monoidal.assocAdjunction b c d) rfl a).symm
      (tensorAdjunction_counit_left M (WeakInverse.ofEquivalence
        (appEquiv M.monoidal.associator ((b, c), d))) (M.monoidal.assocAdjunction b c d) rfl a).symm
      ).trans e
  · exact leftZigzag_inv _ _
      (M.monoidal.assocAdjunction (M.monoidal.tensorObj a b) c d).left_triangle

/-- The hexagonator `S` with its last edge moved, tensored with an object on the right. -/
theorem shift_tensorRight (a b c d : M.carrier) :
    @Eq ((M.monoidal.tensorHom (M.monoidal.assocInvApp a b c) (𝟙 d) ≫
          M.monoidal.tensorHom (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) c) (𝟙 d)) ⟶
        (M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) (M.symmetric.braiding.bApp b c)) (𝟙 d) ≫
          M.monoidal.tensorHom (M.monoidal.assocInvApp a c b) (𝟙 d) ≫
          M.monoidal.tensorHom (M.monoidal.tensorHom (M.symmetric.braiding.bApp a c) (𝟙 b))
            (𝟙 d)) ≫ M.monoidal.tensorHom (M.monoidal.assocApp c a b) (𝟙 d))
      (letI := symMonData M;
        (SymmetricMonoidalBicategoryData.compTensorRight
            (SymmetricMonoidalBicategoryData.associator a b c).inv
            (SymmetricMonoidalBicategoryData.braiding
              (SymmetricMonoidalBicategoryData.tensorObj a b) c) d).hom ≫
          SymmetricMonoidalBicategoryData.tensorHom₂
            (SymmetricMonoidalBicategoryData.hexagonatorShift a b c).hom (𝟙 (𝟙 d)) ≫
          (SymmetricMonoidalBicategoryData.compTensorRight _
            (SymmetricMonoidalBicategoryData.associator c a b).hom d).inv ≫
          (SymmetricMonoidalBicategoryData.comp₃TensorRight _ _ _ d).inv ▷ _) <|
      𝟙 _ ⊗≫ (M.monoidal.tensorHom (M.monoidal.assocInvApp a b c) (𝟙 d) ≫
          M.monoidal.tensorHom (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) c) (𝟙 d)) ◁
            (M.monoidal.whiskerTensorRight (M.monoidal.assocCounitIso c a b).symm d).hom ⊗≫
        (M.monoidal.tensorRightIso3 (M.symmetric.hexagonators.hexS a b c) d).hom ▷
          M.monoidal.tensorHom (M.monoidal.assocApp c a b) (𝟙 d) ⊗≫ 𝟙 _ := by
  let F := (Bicategory.Prod.sectL M.carrier d).toPseudofunctor.comp M.monoidal.tensor
  have key := map₂_shift F (M.monoidal.assocCounitIso c a b).inv
    (M.symmetric.hexagonators.hexS a b c).hom
  have hF : ∀ {x y z : M.carrier} (f : x ⟶ y) (g : y ⟶ z), (F.mapComp f g).inv =
      (@SymmetricMonoidalBicategoryData.compTensorRight M.carrier _ (symMonData M) x y z f g d).hom :=
    fun f g => by
      simp [F, Pseudofunctor.comp, symMonData_tensor, unitors_equal, Bicategory.Prod.sectL,
        StrictlyUnitaryPseudofunctor.mk']
      erw [Iso.trans_inv]
      simp [unitors_equal]
      rfl
  have hF' : ∀ {x y z : M.carrier} (f : x ⟶ y) (g : y ⟶ z), (F.mapComp f g).hom =
      (@SymmetricMonoidalBicategoryData.compTensorRight M.carrier _ (symMonData M) x y z f g d).inv :=
    fun f g => congrArg Iso.inv (Iso.ext (hF f g) : (F.mapComp f g).symm = _)
  have hI : ∀ x : M.carrier, (F.mapId x).inv = (M.monoidal.tensorIdIso x d).inv := fun x => by
    simp [F, Pseudofunctor.comp, Bicategory.Prod.sectL, StrictlyUnitaryPseudofunctor.mk',
      TensorAssociator.tensorIdIso]
    erw [Iso.trans_inv]
    exact Category.comp_id _
  have hw : (M.monoidal.whiskerTensorRight (M.monoidal.assocCounitIso c a b).symm d).hom =
      (F.mapId _).inv ≫ F.map₂ (M.monoidal.assocCounitIso c a b).inv ≫
        (F.mapComp (M.monoidal.assocInvApp c a b) (M.monoidal.assocApp c a b)).hom := by
    rw [hI, hF']
    simp [TensorAssociator.whiskerTensorRight, TensorAssociator.tensorHomIso,
      TensorAssociator.tensorIdIso, tensorator, symMonData_tensor]
    erw [← M.monoidal.tensor.map₂_comp_assoc]
    congr 3
    apply Prod.ext
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).symm
  rw [hw]
  have e₃ : (M.monoidal.tensorRightIso3 (M.symmetric.hexagonators.hexS a b c) d).hom =
      F.map (M.monoidal.assocInvApp a b c) ◁ (F.mapComp _ _).inv ≫
        (F.mapComp (M.monoidal.assocInvApp a b c)
          (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) c ≫
            M.monoidal.assocInvApp c a b)).inv ≫
        F.map₂ (M.symmetric.hexagonators.hexS a b c).hom ≫
        (F.mapComp (M.monoidal.tensorHom (𝟙 a) (M.symmetric.braiding.bApp b c))
          (M.monoidal.assocInvApp a c b ≫
            M.monoidal.tensorHom (M.symmetric.braiding.bApp a c) (𝟙 b))).hom ≫
        F.map (M.monoidal.tensorHom (𝟙 a) (M.symmetric.braiding.bApp b c)) ◁
          (F.mapComp _ _).hom := by
    rw [hF, hF, hF', hF']
    exact (tensorRightIso3_eq M _ _).trans (Category.assoc _ _ _)
  rw [e₃]
  rw [hF, hF', hF', hF', hF, hF, hF'] at key
  erw [Bicategory.comp_whiskerRight]
  rw [hF, hF, hF', hF', hF']
  exact key

/-- The braiding split by the hexagonator `S`, tensored with an object on the left. -/
theorem split_tensorLeft (a b c d : M.carrier) :
    @Eq (M.monoidal.tensorHom (𝟙 c) (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) d) ⟶
        M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocApp a b d) ≫
          (M.monoidal.tensorHom (𝟙 c) (M.monoidal.tensorHom (𝟙 a) (M.symmetric.braiding.bApp b d)) ≫
            M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocInvApp a d b) ≫
            M.monoidal.tensorHom (𝟙 c) (M.monoidal.tensorHom (M.symmetric.braiding.bApp a d) (𝟙 b))) ≫
          M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocApp d a b))
      (letI := symMonData M;
        SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 c))
            (SymmetricMonoidalBicategoryData.hexagonatorSplit a b d).hom ≫
          (SymmetricMonoidalBicategoryData.compTensorLeft c
            (SymmetricMonoidalBicategoryData.associator a b d).hom _).inv ≫
          _ ◁ ((SymmetricMonoidalBicategoryData.compTensorLeft c _
              (SymmetricMonoidalBicategoryData.associator d a b).hom).inv ≫
            (SymmetricMonoidalBicategoryData.comp₃TensorLeft c _ _ _).inv ▷ _)) <|
      𝟙 _ ⊗≫ (M.monoidal.whiskerTensorLeft c (M.monoidal.assocUnitIso a b d)).hom ▷
          M.monoidal.tensorHom (𝟙 c) (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) d) ⊗≫
        M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocApp a b d) ◁
          (𝟙 (M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocInvApp a b d) ≫
              M.monoidal.tensorHom (𝟙 c) (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) d)) ⊗≫
            (M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocInvApp a b d) ≫
              M.monoidal.tensorHom (𝟙 c) (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) d)) ◁
              (show 𝟙 (M.monoidal.tensorObj c (M.monoidal.tensorObj d (M.monoidal.tensorObj a b))) ⟶
                  M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocInvApp d a b) ≫
                    M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocApp d a b) from
                (@WeakInverse.tensorLeft M.carrier _ _ _ (symMonData M) c _ _
                  (WeakInverse.ofEquivalence
                    (appEquiv M.monoidal.associator ((d, a), b)))).counit.inv) ⊗≫
            (M.monoidal.tensorLeftIso3 c (M.symmetric.hexagonators.hexS a b d)).hom ▷
              M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocApp d a b) ⊗≫
            𝟙 ((M.monoidal.tensorHom (𝟙 c)
                  (M.monoidal.tensorHom (𝟙 a) (M.symmetric.braiding.bApp b d)) ≫
                M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocInvApp a d b) ≫
                M.monoidal.tensorHom (𝟙 c)
                  (M.monoidal.tensorHom (M.symmetric.braiding.bApp a d) (𝟙 b))) ≫
              M.monoidal.tensorHom (𝟙 c) (M.monoidal.assocApp d a b))) ⊗≫ 𝟙 _ := by
  let F := (Bicategory.Prod.sectR c M.carrier).toPseudofunctor.comp M.monoidal.tensor
  have hF : ∀ {x y z : M.carrier} (f : x ⟶ y) (g : y ⟶ z), (F.mapComp f g).inv =
      (@SymmetricMonoidalBicategoryData.compTensorLeft M.carrier _ (symMonData M)
        c x y z f g).hom :=
    fun f g => by
      simp [F, Pseudofunctor.comp, symMonData_tensor, Bicategory.Prod.sectR,
        StrictlyUnitaryPseudofunctor.mk']
      erw [Iso.trans_inv]
      simp
      rfl
  have hF' : ∀ {x y z : M.carrier} (f : x ⟶ y) (g : y ⟶ z), (F.mapComp f g).hom =
      (@SymmetricMonoidalBicategoryData.compTensorLeft M.carrier _ (symMonData M)
        c x y z f g).inv :=
    fun f g => congrArg Iso.inv (Iso.ext (hF f g) : (F.mapComp f g).symm = _)
  have hI : ∀ x : M.carrier, (F.mapId x).inv = (M.monoidal.tensorIdIso c x).inv := fun x => by
    simp [F, Pseudofunctor.comp, Bicategory.Prod.sectR, StrictlyUnitaryPseudofunctor.mk',
      TensorAssociator.tensorIdIso]
    erw [Iso.trans_inv]
    exact Category.comp_id _
  have key₁ := map₂_split F (M.monoidal.assocUnitIso a b d).hom
    ((M.monoidal.assocInvApp a b d ◁ ((ρ_ _).inv ≫
        M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) d ◁
          (M.monoidal.assocCounitIso d a b).inv)) ⊗≫
      (M.symmetric.hexagonators.hexS a b d).hom ▷ M.monoidal.assocApp d a b)
  have key₂ := map₂_shift F (M.monoidal.assocCounitIso d a b).inv
    (M.symmetric.hexagonators.hexS a b d).hom
  have hu : (M.monoidal.whiskerTensorLeft c (M.monoidal.assocUnitIso a b d)).hom =
      (F.mapId _).inv ≫ F.map₂ (M.monoidal.assocUnitIso a b d).hom ≫
        (F.mapComp (M.monoidal.assocApp a b d) (M.monoidal.assocInvApp a b d)).hom := by
    rw [hI, hF']
    exact congrArg Iso.hom (whiskerTensorLeft_eq M c
      (WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((a, b), d))))
  have hε : (@WeakInverse.tensorLeft M.carrier _ _ _ (symMonData M) c _ _
      (WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((d, a), b)))).counit.inv =
      (F.mapId _).inv ≫ F.map₂ (M.monoidal.assocCounitIso d a b).inv ≫
        (F.mapComp (M.monoidal.assocInvApp d a b) (M.monoidal.assocApp d a b)).hom := by
    rw [hI, hF']
    exact Category.assoc _ _ _
  have e₃ : (M.monoidal.tensorLeftIso3 c (M.symmetric.hexagonators.hexS a b d)).hom =
      F.map (M.monoidal.assocInvApp a b d) ◁ (F.mapComp _ _).inv ≫
        (F.mapComp (M.monoidal.assocInvApp a b d)
          (M.symmetric.braiding.bApp (M.monoidal.tensorObj a b) d ≫
            M.monoidal.assocInvApp d a b)).inv ≫
        F.map₂ (M.symmetric.hexagonators.hexS a b d).hom ≫
        (F.mapComp (M.monoidal.tensorHom (𝟙 a) (M.symmetric.braiding.bApp b d))
          (M.monoidal.assocInvApp a d b ≫
            M.monoidal.tensorHom (M.symmetric.braiding.bApp a d) (𝟙 b))).hom ≫
        F.map (M.monoidal.tensorHom (𝟙 a) (M.symmetric.braiding.bApp b d)) ◁
          (F.mapComp _ _).hom := by
    rw [hF, hF, hF', hF']
    exact (tensorLeftIso3_eq M _ _).trans (Category.assoc _ _ _)
  rw [hu, hε, e₃]
  rw [hF', hF] at key₁
  rw [hF, hF', hF', hF'] at key₂
  erw [Bicategory.comp_whiskerRight]
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker key₁ _).trans ?_)
  refine (join_whiskerLeft _ _ _).trans (Eq.trans (congrArg (fun m => 𝟙 _ ⊗≫ _ ⊗≫
    F.map (M.monoidal.assocApp a b d) ◁ m) ((Category.assoc _ _ _).trans key₂)) ?_)
  simp only [← hF']
  bicategory

end Canon.Bridge
