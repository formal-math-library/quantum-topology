import Canon.HigherFusion.GappedBoundary.CocentreAction.Sanity
import Canon.HigherFusion.GappedBoundary.CocentreModule
import Canon.HigherFusion.GappedBoundary.Fus.Sanity
import Canon.HigherFusion.GappedBoundary.LoopValues.Sanity
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreNondegenerate
import Canon.Lemmas.FurtherNotions.HigherFusion.CocentreModuleTransport
import Canon.Lemmas.FurtherNotions.HigherFusion.CocentreModuleUnique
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
# Tests for the cocentre as a module category over the centre

* Every fusion category has a cocentre module over its centre: the objects with a twisted
  half-braiding, on which central objects act by tensoring.
* For a pivotal fusion category, graded vector spaces over the group of order two say, the
  centre acting on itself is the cocentre as a module; so cocentre modules of such a category
  are equivalent to the centre, the action becoming the tensor product, and no category in which
  parallel morphisms agree is one.
* The category of objects with half-braidings is not the category itself: over the vector
  spaces graded by a group of order two the category itself is no cocentre module.
* The category that acts is the centre; so the semion category has no cocentre module.
* Morphisms of the module are those of the cocentre: their images in `Φ` determine them, and
  acting by the unit is, through the comparison, the unit isomorphism of `Φ`.
-/

noncomputable section

namespace HigherFusion.CocentreModuleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
  DrinfeldCocenterSanity FieldTheoryResults.TVRT

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]
  {m : MonoidalLeftAction B A} {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- The category that acts is braided equivalent to the centre. -/
theorem isCentreOf_of_isCocentreModule (h : IsCocentreModule B A Φ m) : IsCentreOf B Φ := by
  obtain ⟨_, _, G, hG, _, -, hT, hE, -⟩ := h
  exact ⟨G, hG, hT, hE⟩

/-- The category is equivalent to that of the objects with a twisted half-braiding. -/
theorem nonempty_equivalence_of_isCocentreModule (h : IsCocentreModule B A Φ m) :
    ∃ (_ : RightRigidCategory Φ.carrier),
      Nonempty (A ≌ (DrinfeldCocenter.ofRigid Φ.carrier : Type 1)) :=
  have ⟨r, e, _⟩ := h
  ⟨r, ⟨e⟩⟩

attribute [local instance] cocentrePreadditive cocentreLinear in
/-- The objects with a twisted half-braiding, on which the centre acts by tensoring, are the
cocentre as a module. -/
theorem isCocentreModule_ofRigid (Φ : FinTensorCat.{0, 0, 1} ℂ) [RigidCategory Φ.carrier] :
    IsCocentreModule (DrinfeldCenter Φ.carrier) (DrinfeldCocenter.ofRigid Φ.carrier) Φ
      (centreAction Φ.carrier) := by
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

/-- For a pivotal fusion category the centre, acting on itself, is the cocentre as a module. -/
theorem isCocentreModule_drinfeldCenter (Φ : FinTensorCat.{0, 0, 1} ℂ) (hΦ : IsFusionCat Φ)
    [RightRigidCategory Φ.carrier] [PivotalCategoryB Φ.carrier] :
    IsCocentreModule (DrinfeldCenter Φ.carrier) (DrinfeldCenter Φ.carrier) Φ
      (selfLeftAction _) := by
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
      MonoidalCategory.whiskerLeft_comp,
      Category.assoc ((DrinfeldCenter.forget Φ.carrier).obj b ◁ _),
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      DrinfeldCenter.halfBraiding_naturality]
    simp
  · change (α_ _ _ _).hom ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom
    simp
  · change (λ_ _).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom
    simp

/-- The centre of the vector spaces graded by the group of order two, acting on itself, is their
cocentre as a module category. -/
theorem isCocentreModule_vecG :
    IsCocentreModule
      (DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)))
      (DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)))
      (FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)) (selfLeftAction _) :=
  @isCocentreModule_drinfeldCenter _ FusTests.isFusionCat_vecG
    (inferInstanceAs (RightRigidCategory (VecG ℂ _))) (VecG.characterPivotal 1)

/-- Two cocentre modules of one category are equivalent as module categories, through a braided
linear equivalence of the categories that act. -/
theorem exists_equivalence_of_isCocentreModule₂ {B' : Type 1} [Category.{0} B'] [Preadditive B']
    [Linear ℂ B'] [MonoidalCategory B'] [BraidedCategory B'] {A' : Type 1} [Category.{0} A']
    [Preadditive A'] [Linear ℂ A'] {m' : MonoidalLeftAction B' A'} (h : IsCocentreModule B A Φ m)
    (h' : IsCocentreModule B' A' Φ m') :
    ∃ (U : B ⥤ B') (_ : U.Braided) (F : A ⥤ A') (_ : F.Additive), IsTensorFunctor ℂ U ∧
      U.IsEquivalence ∧ F.Linear ℂ ∧ F.IsEquivalence ∧ Nonempty (LeftLinearOver U F) :=
  FurtherNotions.exists_equivalence_of_isCocentreModule h h'

/-- The cocentre of a pivotal fusion category is no category in which parallel morphisms agree. -/
theorem not_isCocentreModule_of_subsingleton (hΦ : IsFusionCat Φ)
    [RightRigidCategory Φ.carrier] [PivotalCategoryB Φ.carrier]
    [∀ X Y : A, Subsingleton (X ⟶ Y)] : ¬ IsCocentreModule B A Φ m := fun h => by
  obtain ⟨_, _, F, _, -, -, -, hF, -⟩ :=
    exists_equivalence_of_isCocentreModule₂ (isCocentreModule_drinfeldCenter Φ hΦ) h
  have hz := (LoopValuesTests.isCentreOf_drinfeldCenter Φ).not_isZero_unit hΦ
  exact hz ((IsZero.iff_id_eq_zero _).2 (F.map_injective (Subsingleton.elim _ _)))

/-- A cocentre module of a pivotal fusion category is the category that acts, acting on itself. -/
theorem exists_equivalence_tensor_of_pivotal (hΦ : IsFusionCat Φ) [RightRigidCategory Φ.carrier]
    [PivotalCategoryB Φ.carrier] (h : IsCocentreModule B A Φ m) :
    ∃ S : A ≌ B, ∀ (b : B) (a : A), Nonempty (S.functor.obj (b ⊙ₗ a) ≅ b ⊗ S.functor.obj a) := by
  obtain ⟨U, _, F, -, -, hU, -, hF, ⟨l⟩⟩ :=
    exists_equivalence_of_isCocentreModule₂ h (isCocentreModule_drinfeldCenter Φ hΦ)
  refine ⟨F.asEquivalence.trans U.asEquivalence.symm, fun b a => ⟨U.preimageIso ?_⟩⟩
  let k (x : DrinfeldCenter Φ.carrier) : U.obj (U.inv.obj x) ≅ x := U.asEquivalence.counitIso.app x
  exact k _ ≪≫ l.iso b a ≪≫ whiskerLeftIso (U.obj b) (k (F.obj a)).symm ≪≫
    Functor.Monoidal.μIso U b (U.inv.obj (F.obj a))

/-- On a cocentre module of a pivotal fusion category only the unit acts trivially. -/
theorem nonempty_iso_unit_of_forall_iso (hΦ : IsFusionCat Φ) [RightRigidCategory Φ.carrier]
    [PivotalCategoryB Φ.carrier] (h : IsCocentreModule B A Φ m) {b : B}
    (hb : ∀ a : A, Nonempty (b ⊙ₗ a ≅ a)) : Nonempty (b ≅ 𝟙_ B) := by
  obtain ⟨S, hS⟩ := exists_equivalence_tensor_of_pivotal hΦ h
  let k : S.functor.obj (S.inverse.obj (𝟙_ B)) ≅ 𝟙_ B := S.counitIso.app _
  obtain ⟨i⟩ := hS b (S.inverse.obj (𝟙_ B))
  obtain ⟨j⟩ := hb (S.inverse.obj (𝟙_ B))
  exact ⟨(ρ_ b).symm ≪≫ whiskerLeftIso b k.symm ≪≫ i.symm ≪≫ S.functor.mapIso j ≪≫ k⟩

/-- Over a pivotal fusion category the cocentre module is the regular module: `B` acts on it as on
the cocentre, and an equivalence with `B` turns this action into the tensor product. -/
theorem exists_action_equivalence_tensor_of_pivotal [RightRigidCategory Φ.carrier]
    [PivotalCategoryB Φ.carrier] (h : ∃ m, IsCocentreModule B A Φ m) :
    ∃ (_ : MonoidalLeftAction B A) (S : A ≌ B), IsCocentreAction B A Φ ∧
      ∀ (b : B) (a : A), Nonempty (S.functor.obj (b ⊙ₗ a) ≅ b ⊗ S.functor.obj a) := by
  obtain ⟨m, h'⟩ := h
  replace h' := CocentreActionSanity.isCocentreModule_iff.1 h'
  obtain ⟨S, hS⟩ := CocentreActionSanity.exists_equivalence_tensor_of_pivotal h'
  exact ⟨m, S, h', hS⟩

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

/-- No action on the vector spaces graded by the group of order two, with their half-braidings
forgotten, makes them their own cocentre. -/
theorem not_isCocentreModule_vecG_self {m : MonoidalLeftAction B
    (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))} :
    ¬ IsCocentreModule B (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) m :=
  fun h => by
  let Φ := FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
  have hΦ : IsFusionCat Φ :=
    have h1 : IsFusion ℂ Φ.carrier := VecG.isFusion (k := ℂ) (ω := 1)
    ⟨h1.toIsMultifusion, fun hz => one_ne_zero (h1.unit_end.1 (hz.eq_of_src _ _))⟩
  let _ : RightRigidCategory Φ.carrier := inferInstanceAs (RightRigidCategory (VecG ℂ _))
  let _ : PivotalCategoryB Φ.carrier := VecG.characterPivotal 1
  obtain ⟨_, _, F, _, -, -, -, hF, -⟩ :=
    exists_equivalence_of_isCocentreModule₂ h (isCocentreModule_drinfeldCenter Φ hΦ)
  exact not_nonempty_equivalence_drinfeldCenter_vecG ⟨F.asEquivalence⟩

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

section semion

open TensorCat.VecG groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The action matters: acting on itself by the tensor product the centre of the semion category is
the cocentre as a module. It is not when it acts on itself through the functor that forgets the
half-braidings and puts those of the semion category in their place. -/
theorem isCocentreModule_and_not_isCocentreModule_forget :
    IsCocentreModule (DrinfeldCenter (VecG ℂ (toCocycle semion)))
        (DrinfeldCenter (VecG ℂ (toCocycle semion))) (FinTensorCat.vecG ℂ (toCocycle semion))
        (selfLeftAction _) ∧
      ¬ IsCocentreModule (DrinfeldCenter (VecG ℂ (toCocycle semion)))
        (RestrictAlong (DrinfeldCenter.forget (VecG ℂ (toCocycle semion)) ⋙
          DrinfeldCenter.ofBraided (VecG ℂ (toCocycle semion)))
            (DrinfeldCenter (VecG ℂ (toCocycle semion))))
        (FinTensorCat.vecG ℂ (toCocycle semion)) RestrictAlong.restrictAction := by
  let C := VecG ℂ (toCocycle semion : mulCocycles₃ _ ℂˣ)
  let Φ := FinTensorCat.vecG ℂ (toCocycle semion : mulCocycles₃ _ ℂˣ)
  have hΦ : IsFusionCat Φ :=
    have h1 : IsFusion ℂ Φ.carrier := VecG.isFusion (k := ℂ) (ω := toCocycle semion)
    ⟨h1.toIsMultifusion, fun hz => one_ne_zero (h1.unit_end.1 (hz.eq_of_src _ _))⟩
  let _ : RightRigidCategory Φ.carrier := inferInstanceAs (RightRigidCategory (VecG ℂ _))
  let _ : PivotalCategoryB Φ.carrier := VecG.characterPivotal 1
  refine ⟨isCocentreModule_drinfeldCenter Φ hΦ, fun h => ?_⟩
  obtain ⟨b, ⟨i⟩, hb⟩ := exists_centre_over_unit (toCocycle semion)
    (χ := (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)).comp DrinfeldCocenterSanity.signCharacter)
    fun hχ => by
      have h1 := congrArg (Units.val : ℂˣ → ℂ) (DFunLike.congr_fun hχ (Multiplicative.ofAdd 1))
      norm_num [DrinfeldCocenterSanity.signCharacter] at h1
  let j : (DrinfeldCenter.ofBraided C).obj ((DrinfeldCenter.forget C).obj b) ≅ 𝟙_ _ :=
    (DrinfeldCenter.ofBraided _).mapIso i ≪≫
      (Functor.Monoidal.εIso (DrinfeldCenter.ofBraided C)).symm
  have hj (a : DrinfeldCenter C) :
      Nonempty ((DrinfeldCenter.ofBraided C).obj ((DrinfeldCenter.forget C).obj b) ⊗ a ≅ a) :=
    ⟨whiskerRightIso j a ≪≫ λ_ a⟩
  exact hb (nonempty_iso_unit_of_forall_iso hΦ h hj)

/-- The semion category is no centre, so it has no cocentre module. -/
theorem not_isCocentreModule_semion {m : MonoidalLeftAction (VecG ℂ (toCocycle semion)) A}
    (hΦ : IsFusionCat Φ) : ¬ IsCocentreModule (VecG ℂ (toCocycle semion)) A Φ m :=
  fun h => LoopValuesTests.not_isCentreOf_semion Φ hΦ (isCentreOf_of_isCocentreModule h)

end semion

attribute [local instance] cocentrePreadditive cocentreLinear in
/-- Some action makes `A` a cocentre module exactly when `B` is the centre and `A` is, as a linear
category, the cocentre. -/
theorem exists_isCocentreModule_iff : (∃ m, IsCocentreModule B A Φ m) ↔ IsCentreOf B Φ ∧
    ∃ (_ : RightRigidCategory Φ.carrier) (e : A ≌ (DrinfeldCocenter.ofRigid Φ.carrier : Type 1))
      (_ : e.functor.Additive), e.functor.Linear ℂ := by
  refine ⟨fun ⟨m, h⟩ => ⟨isCentreOf_of_isCocentreModule h, ?_⟩, fun ⟨hB, r, e, _, _⟩ => ?_⟩
  · obtain ⟨r, e, _, _, _, ⟨_, _⟩, -⟩ := h
    have := forget_additive (C := Φ.carrier)
    exact ⟨r, e, e.functor.additive_of_comp_faithful (DrinfeldCocenter.forget Φ.carrier),
      ⟨fun f r => (DrinfeldCocenter.forget Φ.carrier).map_injective <|
        (e.functor ⋙ DrinfeldCocenter.forget Φ.carrier).map_smul r f⟩⟩
  · obtain ⟨d⟩ := Φ.rigid
    let _ : RigidCategory Φ.carrier := { d with toRightRigidCategory := r }
    exact FurtherNotions.exists_isCocentreModule_of_isBraidedEquivalent hB
      (FurtherNotions.isCocentreModule_of_equivalence e (isCocentreModule_ofRigid Φ))

end HigherFusion.CocentreModuleSanity

end
