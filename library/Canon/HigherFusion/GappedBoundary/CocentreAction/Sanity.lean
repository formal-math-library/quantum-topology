import Canon.HigherFusion.GappedBoundary.CocentreAction
import Canon.HigherFusion.GappedBoundary.CocentreModule
import Canon.HigherFusion.GappedBoundary.Fus.Sanity
import Canon.HigherFusion.GappedBoundary.LoopValues.Sanity
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreNondegenerate
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreModuleExists
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.VecG.CharacterHalfBraiding
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.DrinfeldCocenter.Sanity

/-!
# Tests for the action of the centre on the cocentre

* The centre acts on the objects with a twisted half-braiding by tensoring. For a pivotal fusion
  category, graded vector spaces over the group of order two say, this is the centre acting on
  itself.
* For a pivotal fusion category the category acted on is equivalent to the one that acts, the
  action becoming the tensor product, and only the unit acts trivially. So the centre acting
  through a functor that forgets the half-braidings is something else.
* The category of objects with half-braidings is not the category itself: no action on the vector
  spaces graded by a group of order two is that of their centre on their cocentre. Neither is one
  on a category in which parallel morphisms agree.
* The category that acts is the centre; so it is never the semion category.
* With such an action a category is a cocentre module, `HigherFusion.IsCocentreModule`.
-/

noncomputable section

namespace HigherFusion.CocentreActionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
  DrinfeldCocenterSanity FieldTheoryResults.TVRT

universe v u

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]
  [MonoidalLeftAction B A] {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- The category that acts is braided equivalent to the centre. -/
theorem isCentreOf_of_isCocentreAction (h : IsCocentreAction B A Φ) : IsCentreOf B Φ := by
  obtain ⟨_, _, G, hG, _, -, hT, hE, -⟩ := h
  exact ⟨G, hG, hT, hE⟩

/-- The category is equivalent to that of the objects with a twisted half-braiding. -/
theorem nonempty_equivalence_of_isCocentreAction (h : IsCocentreAction B A Φ) :
    ∃ (_ : RightRigidCategory Φ.carrier),
      Nonempty (A ≌ (DrinfeldCocenter.ofRigid Φ.carrier : Type 1)) :=
  have ⟨r, e, _⟩ := h
  ⟨r, ⟨e⟩⟩

attribute [local instance] cocentrePreadditive cocentreLinear centreAction in
/-- The centre acts on the objects with a twisted half-braiding by tensoring. -/
theorem isCocentreAction_ofRigid (Φ : FinTensorCat.{0, 0, 1} ℂ) [RigidCategory Φ.carrier] :
    IsCocentreAction (DrinfeldCenter Φ.carrier) (DrinfeldCocenter.ofRigid Φ.carrier) Φ := by
  have hM := isModuleCategory_cocentre_of_isLocallyFinite ℂ Φ.carrier
  refine ⟨inferInstance, CategoryTheory.Equivalence.refl, 𝟭 _, inferInstance,
    fun b a => Iso.refl _, ⟨forget_additive, forget_linear⟩, IsTensorFunctor.id ℂ _, inferInstance,
    hM, fun {b b' a a'} f g => ?_, fun b a U => ?_, fun b b' a => ?_, fun a => ?_⟩
  · change ((DrinfeldCenter.forget Φ.carrier).map f ▷ _ ≫
        _ ◁ (DrinfeldCocenter.forget Φ.carrier).map g) ≫ 𝟙 _ =
      𝟙 _ ≫ ((DrinfeldCenter.forget Φ.carrier).map f ⊗ₘ (DrinfeldCocenter.forget Φ.carrier).map g)
    simp [MonoidalCategory.tensorHom_def]
  · change (productBraiding b a U).hom ≫ _ ◁ 𝟙 _ = 𝟙 _ ▷ U ≫ _
    simp [productBraiding]
    exact (Category.id_comp _).symm
  · change (α_ _ _ _).hom ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom
    simp
  · change (λ_ _).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom
    simp

/-- For a pivotal fusion category this is the centre acting on itself. -/
theorem isCocentreAction_drinfeldCenter (Φ : FinTensorCat.{0, 0, 1} ℂ) (hΦ : IsFusionCat Φ)
    [RightRigidCategory Φ.carrier] [PivotalCategoryB Φ.carrier] :
    IsCocentreAction (DrinfeldCenter Φ.carrier) (DrinfeldCenter Φ.carrier) Φ := by
  have : IsMultifusion ℂ (DrinfeldCenter Φ.carrier) :=
    (LoopValuesTests.isCentreOf_drinfeldCenter Φ).isMultifusion hΦ
  have : (ofCenter Φ.carrier).IsEquivalence := ofCenter_isEquivalence
  refine ⟨inferInstance, (ofCenter Φ.carrier).asEquivalence, 𝟭 _, inferInstance,
    fun b a => Iso.refl _, ⟨inferInstanceAs (DrinfeldCenter.forget Φ.carrier).Additive,
      inferInstanceAs ((DrinfeldCenter.forget Φ.carrier).Linear ℂ)⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance,
    isModuleCategory_self ℂ _, fun {b b' a a'} f g => ?_, fun b a U => ?_, fun b b' a => ?_,
    fun a => ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change ((DrinfeldCenter.halfBraiding (b ⊗ a) U).hom ≫
          (PivotalCategoryB.pivotalIso U).hom ▷
            ((DrinfeldCenter.forget Φ.carrier).obj b ⊗ (DrinfeldCenter.forget Φ.carrier).obj a)) ≫
        ((Uᘁ : Φ.carrier)ᘁ : Φ.carrier) ◁ 𝟙 _ =
      (𝟙 _) ▷ U ≫ (α_ _ _ _).hom ≫ (DrinfeldCenter.forget Φ.carrier).obj b ◁
          ((DrinfeldCenter.halfBraiding a U).hom ≫
            (PivotalCategoryB.pivotalIso U).hom ▷ (DrinfeldCenter.forget Φ.carrier).obj a) ≫
        (α_ _ _ _).inv ≫ (DrinfeldCenter.halfBraiding b _).hom ▷ _ ≫ (α_ _ _ _).hom
    rw [DrinfeldCenter.halfBraiding_tensorObj, whiskerRight_tensor,
      MonoidalCategory.whiskerLeft_comp, Category.assoc ((DrinfeldCenter.forget Φ.carrier).obj b ◁ _),
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      DrinfeldCenter.halfBraiding_naturality]
    simp
  · change (α_ _ _ _).hom ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom
    simp
  · change (λ_ _).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom
    simp

/-- The centre of the vector spaces graded by the group of order two acts on itself as on the
cocentre. -/
theorem isCocentreAction_vecG :
    IsCocentreAction
      (DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)))
      (DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)))
      (FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)) :=
  @isCocentreAction_drinfeldCenter _ FusTests.isFusionCat_vecG
    (inferInstanceAs (RightRigidCategory (VecG ℂ _))) (VecG.characterPivotal 1)

/-- The categories acted on are equivalent for one fusion category. -/
theorem nonempty_equivalence_of_isCocentreAction₂ {B' : Type 1} [Category.{0} B'] [Preadditive B']
    [Linear ℂ B'] [MonoidalCategory B'] [BraidedCategory B'] {A' : Type 1} [Category.{0} A']
    [Preadditive A'] [Linear ℂ A'] [MonoidalLeftAction B' A'] (h : IsCocentreAction B A Φ)
    (h' : IsCocentreAction B' A' Φ) :
    Nonempty (A ≌ A') := by
  obtain ⟨r, ⟨e⟩⟩ := nonempty_equivalence_of_isCocentreAction h
  obtain ⟨r', ⟨e'⟩⟩ := nonempty_equivalence_of_isCocentreAction h'
  obtain ⟨F, hF, -⟩ := exists_isEquivalence_ofDuals r r'
  exact ⟨e.trans (F.asEquivalence.trans e'.symm)⟩

/-- The cocentre of a pivotal fusion category is no category in which parallel morphisms agree. -/
theorem not_isCocentreAction_of_subsingleton (hΦ : IsFusionCat Φ)
    [RightRigidCategory Φ.carrier] [PivotalCategoryB Φ.carrier]
    [∀ X Y : A, Subsingleton (X ⟶ Y)] : ¬ IsCocentreAction B A Φ := fun h => by
  obtain ⟨e⟩ := nonempty_equivalence_of_isCocentreAction₂ h
    (isCocentreAction_drinfeldCenter Φ hΦ)
  have hz := (LoopValuesTests.isCentreOf_drinfeldCenter Φ).not_isZero_unit hΦ
  exact hz ((IsZero.iff_id_eq_zero _).2 (e.inverse.map_injective (Subsingleton.elim _ _)))

/-- For a pivotal fusion category the centre is equivalent to the objects with a twisted
half-braiding, tensoring by a central object corresponding to the action. -/
theorem exists_centre_functor {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (r : RightRigidCategory C) [d : RightRigidCategory C] [PivotalCategoryB C] :
    ∃ T : DrinfeldCenter C ⥤ @DrinfeldCocenter.ofRigid C _ _ r, T.IsEquivalence ∧
      ∀ c x : DrinfeldCenter C, Nonempty (T.obj (c ⊗ x) ≅ @centreSMul C _ _ r c (T.obj x)) := by
  refine ⟨ofCenter C ⋙ changeDualsFunctor d r, @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    ofCenter_isEquivalence (changeDualsFunctor_isEquivalence d r), fun c x =>
    ⟨@cocentreIsoMk C _ _ r _ _ (Iso.refl _) fun U => ?_⟩⟩
  let X := (DrinfeldCenter.forget C).obj x
  let Y := (DrinfeldCenter.forget C).obj c
  let p : U ⟶ d.dual (d.dual U) := (PivotalCategoryB.pivotalIso U).hom
  let q : d.dual (d.dual U) ⟶ r.dual (r.dual U) := RightRigidCategory.doubleDualChange d r U
  have h := DrinfeldCenter.halfBraiding_naturality c (p ≫ q)
  have h' : (DrinfeldCenter.halfBraiding (c ⊗ x) U).hom = (α_ Y X U).hom ≫
      Y ◁ (DrinfeldCenter.halfBraiding x U).hom ≫ (α_ Y U X).inv ≫
        (DrinfeldCenter.halfBraiding c U).hom ▷ X ≫ (α_ U Y X).hom :=
    DrinfeldCenter.halfBraiding_tensorObj c x U
  change 𝟙 (Y ⊗ X) ▷ U ≫ (α_ Y X U).hom ≫
      Y ◁ (((DrinfeldCenter.halfBraiding x U).hom ≫ p ▷ X) ≫ q ▷ X) ≫ (α_ _ _ _).inv ≫
        (DrinfeldCenter.halfBraiding c (r.dual (r.dual U))).hom ▷ X ≫ (α_ _ _ _).hom =
    (((DrinfeldCenter.halfBraiding (c ⊗ x) U).hom ≫ p ▷ (Y ⊗ X)) ≫ q ▷ (Y ⊗ X)) ≫
      r.dual (r.dual U) ◁ 𝟙 (Y ⊗ X)
  rw [h', Category.assoc (DrinfeldCenter.halfBraiding x U).hom, ← comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, h]
  simp
  rfl

/-- For a pivotal fusion category the category acted on is the one that acts, acting on itself. -/
theorem exists_equivalence_tensor_of_pivotal [RightRigidCategory Φ.carrier]
    [PivotalCategoryB Φ.carrier] (h : IsCocentreAction B A Φ) :
    ∃ S : A ≌ B, ∀ (b : B) (a : A), Nonempty (S.functor.obj (b ⊙ₗ a) ≅ b ⊗ S.functor.obj a) := by
  have key := fun r => exists_centre_functor (C := Φ.carrier) r
  obtain ⟨r, e, G, hG, ι, -, -, hGe, -, -, hι, -, -⟩ := h
  obtain ⟨T, hT, hc⟩ := key r
  let S : A ≌ B := e.trans (T.asEquivalence.symm.trans G.asEquivalence.symm)
  refine ⟨S, fun b a => ?_⟩
  let x := T.inv.obj (e.functor.obj a)
  have i₁ : e.functor.obj (b ⊙ₗ a) ≅ @centreSMul Φ.carrier _ _ r (G.obj b) (e.functor.obj a) :=
    @cocentreIsoMk Φ.carrier _ _ r _ _ (ι b a) fun U => (hι b a U).symm
  have i₂ : @centreSMul Φ.carrier _ _ r (G.obj b) (T.obj x) ≅
      @centreSMul Φ.carrier _ _ r (G.obj b) (e.functor.obj a) :=
    letI := @centreAction Φ.carrier _ _ r
    (actionLeft (@DrinfeldCocenter.ofRigid Φ.carrier _ _ r) (G.obj b)).mapIso
      (T.asEquivalence.counitIso.app (e.functor.obj a))
  obtain ⟨i₃⟩ := hc (G.obj b) x
  have i₄ : T.inv.obj (e.functor.obj (b ⊙ₗ a)) ≅ G.obj b ⊗ x :=
    T.preimageIso (T.asEquivalence.counitIso.app _ ≪≫ i₁ ≪≫ i₂.symm ≪≫ i₃.symm)
  exact ⟨G.preimageIso (G.asEquivalence.counitIso.app _ ≪≫ i₄ ≪≫
    whiskerLeftIso (G.obj b) (G.asEquivalence.counitIso.app x).symm ≪≫
      Functor.Monoidal.μIso G b (G.inv.obj x))⟩

/-- For a pivotal fusion category only the unit acts trivially. -/
theorem nonempty_iso_unit_of_forall_iso [RightRigidCategory Φ.carrier]
    [PivotalCategoryB Φ.carrier] (h : IsCocentreAction B A Φ) {b : B}
    (hb : ∀ a : A, Nonempty (b ⊙ₗ a ≅ a)) : Nonempty (b ≅ 𝟙_ B) := by
  obtain ⟨S, hS⟩ := exists_equivalence_tensor_of_pivotal h
  let k : S.functor.obj (S.inverse.obj (𝟙_ B)) ≅ 𝟙_ B := S.counitIso.app _
  obtain ⟨i⟩ := hS b (S.inverse.obj (𝟙_ B))
  obtain ⟨j⟩ := hb (S.inverse.obj (𝟙_ B))
  exact ⟨(ρ_ b).symm ≪≫ whiskerLeftIso b k.symm ≪≫ i.symm ≪≫ S.functor.mapIso j ≪≫ k⟩

/-- The centre of the vector spaces graded by the group of order two has more simple objects
than they have. -/
theorem not_nonempty_equivalence_drinfeldCenter_vecG :
    ¬ Nonempty (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) ≌
      DrinfeldCenter
        (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
  rintro ⟨e⟩
  obtain ⟨X, hX, huniq, -⟩ := VecG.exists_toric_simples_drinfeldCenter ℂ two_ne_zero
  have hs : ∀ t, Simple (e.inverse.obj (X t)) := fun t => by
    have := hX t
    exact simple_obj e.inverse (X t)
  let f : ZMod 2 × ZMod 2 → Multiplicative (ZMod 2) := fun t =>
    (VecG.simpleClassEquiv ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)).symm
      (have := hs t; SimpleClass.mk (e.inverse.obj (X t)))
  have hf : Function.Injective f := fun s t hst => by
    have := hs s
    have := hs t
    obtain ⟨i⟩ := (SimpleClass.mk_eq_mk_iff _ _).mp ((Equiv.symm _).injective hst)
    obtain ⟨u, -, hu⟩ := huniq (X s) (hX s)
    exact (hu s ⟨Iso.refl _⟩).trans (hu t ⟨e.inverse.preimageIso i⟩).symm
  have := Fintype.card_le_of_injective f hf
  simp at this

/-- The vector spaces graded by the group of order two, with their half-braidings forgotten, are
not their cocentre. -/
theorem not_isCocentreAction_vecG_self [MonoidalLeftAction B
    (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))] :
    ¬ IsCocentreAction B (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) :=
  fun h => by
  let Φ := FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
  have hΦ : IsFusionCat Φ :=
    have h1 : IsFusion ℂ Φ.carrier := VecG.isFusion (k := ℂ) (ω := 1)
    ⟨h1.toIsMultifusion, fun hz => one_ne_zero (h1.unit_end.1 (hz.eq_of_src _ _))⟩
  let _ : RightRigidCategory Φ.carrier := inferInstanceAs (RightRigidCategory (VecG ℂ _))
  let _ : PivotalCategoryB Φ.carrier := VecG.characterPivotal 1
  have e := nonempty_equivalence_of_isCocentreAction₂ h (isCocentreAction_drinfeldCenter Φ hΦ)
  exact not_nonempty_equivalence_drinfeldCenter_vecG e

/-- A non-trivial character of the group gives an object of the centre that lies over the unit
and is not the unit. -/
theorem exists_centre_over_unit {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G ℂˣ) {χ : G →* ℂˣ} (hχ : χ ≠ 1) :
    ∃ b : DrinfeldCenter (VecG ℂ ω),
      Nonempty ((DrinfeldCenter.forget (VecG ℂ ω)).obj b ≅ 𝟙_ (VecG ℂ ω)) ∧
        ¬ Nonempty (b ≅ 𝟙_ (DrinfeldCenter (VecG ℂ ω))) := by
  obtain ⟨β, hβ⟩ := VecG.exists_halfBraiding_unit (k := ℂ) (ω := ω) χ
  refine ⟨DrinfeldCenter.mk _ β, ⟨Iso.refl _⟩, fun ⟨i⟩ => hχ ?_⟩
  let f : 𝟙_ (VecG ℂ ω) ⟶ 𝟙_ (VecG ℂ ω) := (DrinfeldCenter.forget (VecG ℂ ω)).map i.hom
  have hf : IsIso f := inferInstanceAs (IsIso ((DrinfeldCenter.forget (VecG ℂ ω)).map i.hom))
  obtain ⟨c, hc⟩ := (VecG.isFusion (k := ℂ) (ω := ω)).unit_end.2 f
  have hc' : f = c • 𝟙 (𝟙_ (VecG ℂ ω)) := hc.symm.trans (Algebra.algebraMap_eq_smul_one c)
  ext g
  let S := VecG.single ℂ ω g
  let l : 𝟙_ (VecG ℂ ω) ⊗ S ≅ S ⊗ 𝟙_ (VecG ℂ ω) := λ_ S ≪≫ (ρ_ S).symm
  have h : f ▷ S ≫ l.hom = (((χ g : ℂˣ) : ℂ) • l.hom) ≫ S ◁ f :=
    (DrinfeldCenter.halfBraiding_comm i.hom S).trans (congrArg (· ≫ _) (hβ g))
  rw [hc', MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id, smul_smul] at h
  have hl : l.hom ≠ 0 := fun h0 => id_nonzero S (by
    rw [← cancel_epi (λ_ S).hom, ← cancel_mono (ρ_ S).inv, Category.comp_id, comp_zero, zero_comp]
    exact h0)
  have h1 := smul_left_injective ℂ hl h
  have hc0 : c ≠ 0 := fun h0 => by
    obtain ⟨f', hf', -⟩ := hf.out
    rw [hc', h0, zero_smul, zero_comp] at hf'
    exact one_ne_zero ((VecG.isFusion (k := ℂ) (ω := ω)).unit_end.1
      (((map_one _).trans hf'.symm).trans (map_zero _).symm))
  exact mul_left_cancel₀ hc0 (h1.symm.trans (mul_one c).symm)

open TensorCat.VecG groupCohomology groupCohomology.mulAbelianCocycles₃ in
/-- The centre of the semion category, acting on itself through the functor that forgets the
half-braidings and puts those of the semion category in their place, does not act as on the
cocentre. -/
theorem not_isCocentreAction_forget :
    ¬ IsCocentreAction (DrinfeldCenter (VecG ℂ (toCocycle semion)))
      (RestrictAlong (DrinfeldCenter.forget (VecG ℂ (toCocycle semion)) ⋙
        DrinfeldCenter.ofBraided (VecG ℂ (toCocycle semion)))
          (DrinfeldCenter (VecG ℂ (toCocycle semion))))
      (FinTensorCat.vecG ℂ (toCocycle semion)) := by
  intro h
  let _ : RightRigidCategory (FinTensorCat.vecG ℂ (toCocycle semion)).carrier :=
    inferInstanceAs (RightRigidCategory (VecG ℂ _))
  let _ : PivotalCategoryB (FinTensorCat.vecG ℂ (toCocycle semion)).carrier :=
    VecG.characterPivotal 1
  obtain ⟨b, ⟨i⟩, hb⟩ := exists_centre_over_unit (toCocycle semion)
    (χ := (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)).comp DrinfeldCocenterSanity.signCharacter)
    fun hχ => by
      have h1 := congrArg (Units.val : ℂˣ → ℂ) (DFunLike.congr_fun hχ (Multiplicative.ofAdd 1))
      norm_num [DrinfeldCocenterSanity.signCharacter] at h1
  let j : (DrinfeldCenter.ofBraided (VecG ℂ (toCocycle semion))).obj
      ((DrinfeldCenter.forget (VecG ℂ (toCocycle semion))).obj b) ≅ 𝟙_ _ :=
    (DrinfeldCenter.ofBraided _).mapIso i ≪≫
      (Functor.Monoidal.εIso (DrinfeldCenter.ofBraided (VecG ℂ (toCocycle semion)))).symm
  have hj (a : DrinfeldCenter (VecG ℂ (toCocycle semion))) :
      Nonempty ((DrinfeldCenter.ofBraided (VecG ℂ (toCocycle semion))).obj
        ((DrinfeldCenter.forget (VecG ℂ (toCocycle semion))).obj b) ⊗ a ≅ a) :=
    ⟨whiskerRightIso j a ≪≫ λ_ a⟩
  exact hb (nonempty_iso_unit_of_forall_iso h hj)

open TensorCat.VecG groupCohomology groupCohomology.mulAbelianCocycles₃ in
/-- The semion category is no centre, so it does not act in this way. -/
theorem not_isCocentreAction_semion {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]
    [MonoidalLeftAction (VecG ℂ (toCocycle semion)) A] (hΦ : IsFusionCat Φ) :
    ¬ IsCocentreAction (VecG ℂ (toCocycle semion)) A Φ :=
  fun h => LoopValuesTests.not_isCentreOf_semion Φ hΦ (isCentreOf_of_isCocentreAction h)

/-- A cocentre module is a category with such an action. -/
theorem isCocentreModule_iff {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]
    [m : MonoidalLeftAction B A] : IsCocentreModule B A Φ m ↔ IsCocentreAction B A Φ :=
  Iff.rfl

end HigherFusion.CocentreActionSanity

end
