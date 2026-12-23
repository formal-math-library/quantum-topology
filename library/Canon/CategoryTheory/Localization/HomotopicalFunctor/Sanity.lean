import Canon.CategoryTheory.Localization.HomotopicalFunctor
import Canon.CategoryTheory.Localization.Deformation
import Canon.CategoryTheory.Linear.QuasiIsomorphism
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HomotopicalAlgebra.HomotopicalFunctorSanity

section Helpers

variable {C : Type u} [Category.{v} C] [HomotopicalCategory C]

/-- 2-of-6 applied to `(𝟙, f, g)`: if `f` and `f ≫ g` are weak equivalences, so is `g`. -/
lemma weq_of_comp_left {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : weakEquivalences C f)
    (hfg : weakEquivalences C (f ≫ g)) : weakEquivalences C g :=
  (HasTwoOutOfSixProperty.of_twoOutOfSix (W := weakEquivalences C) (𝟙 X) f g
    (by simpa using hf) hfg).2.2.1

/-- 2-of-6 applied to `(f, g, 𝟙)`: if `g` and `f ≫ g` are weak equivalences, so is `f`. -/
lemma weq_of_comp_right {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hg : weakEquivalences C g)
    (hfg : weakEquivalences C (f ≫ g)) : weakEquivalences C f :=
  (HasTwoOutOfSixProperty.of_twoOutOfSix (W := weakEquivalences C) f g (𝟙 Z)
    hfg (by simpa using hg)).1

/-- In a homotopical category every isomorphism is a weak equivalence (2-of-6 on `f, f⁻¹, f`). -/
lemma weq_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : weakEquivalences C f :=
  (HasTwoOutOfSixProperty.of_twoOutOfSix (W := weakEquivalences C) f (inv f) f
    (by rw [IsIso.hom_inv_id]; exact id_mem _ _)
    (by rw [IsIso.inv_hom_id]; exact id_mem _ _)).1

end Helpers

/-- `C` with every morphism a weak equivalence. -/
def AllW (C : Type u) : Type u := C

/-- `C` with the isomorphisms as weak equivalences. -/
def IsoW (C : Type u) : Type u := C

instance (C : Type u) [Category.{v} C] : Category.{v} (AllW C) := inferInstanceAs (Category C)

instance (C : Type u) [Category.{v} C] : Category.{v} (IsoW C) := inferInstanceAs (Category C)

instance (C : Type u) [Category.{v} C] : HomotopicalCategory (AllW C) where
  weakEquivalences := ⊤
  isMultiplicative := inferInstanceAs (⊤ : MorphismProperty (AllW C)).IsMultiplicative
  twoOutOfSix := ⟨fun _ _ _ _ _ => ⟨trivial, trivial, trivial, trivial⟩⟩

/-- The isomorphisms have the 2-of-6 property. -/
lemma isomorphisms_twoOutOfSix {C : Type u} [Category.{v} C] {X Y Z T : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : Z ⟶ T) (hfg : IsIso (f ≫ g)) (hgh : IsIso (g ≫ h)) :
    IsIso f ∧ IsIso g ∧ IsIso h ∧ IsIso (f ≫ g ≫ h) := by
  have hl : (inv (f ≫ g) ≫ f) ≫ g = 𝟙 _ := by rw [Category.assoc, IsIso.inv_hom_id]
  have hr : g ≫ (h ≫ inv (g ≫ h)) = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
  have he : inv (f ≫ g) ≫ f = h ≫ inv (g ≫ h) := by
    calc inv (f ≫ g) ≫ f = (inv (f ≫ g) ≫ f) ≫ g ≫ (h ≫ inv (g ≫ h)) := by
          rw [hr, Category.comp_id]
      _ = h ≫ inv (g ≫ h) := by rw [← Category.assoc, hl, Category.id_comp]
  have : IsIso g := ⟨⟨_, hr, by rw [← he]; exact hl⟩⟩
  have : IsIso f := by
    have : f = (f ≫ g) ≫ inv g := by simp
    rw [this]; infer_instance
  have : IsIso h := by
    have : h = inv g ≫ (g ≫ h) := by simp
    rw [this]; infer_instance
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

instance (C : Type u) [Category.{v} C] : HomotopicalCategory (IsoW C) where
  weakEquivalences := isomorphisms (IsoW C)
  isMultiplicative := inferInstanceAs (isomorphisms (IsoW C)).IsMultiplicative
  twoOutOfSix := ⟨fun f g h hfg hgh => isomorphisms_twoOutOfSix f g h hfg hgh⟩

/-- The identity of `C`, from all maps to isomorphisms as weak equivalences. -/
def idAllIso (C : Type u) [Category.{v} C] : AllW C ⥤ IsoW C := 𝟭 C

/-- The localization functor `γ : C ⥤ Ho C`, the isomorphisms of `Ho C` as weak equivalences. -/
def localizationIsoW (C : Type u) [Category.{v} C] [HomotopicalCategory C] :
    C ⥤ IsoW (weakEquivalences C).Localization :=
  (weakEquivalences C).Q

/-- The object `false` of `AllW Bool`. -/
def falseW : AllW Bool := false

/-- The object `true` of `AllW Bool`. -/
def trueW : AllW Bool := true

/-- The constant functor at `true` on `AllW Bool`. -/
def constTrue : AllW Bool ⥤ AllW Bool := (Functor.const (AllW Bool)).obj trueW

/-- The poset `ℕ`, with weak equivalences the identities and `0 ⟶ 2`. -/
def NatW : Type := ℕ

namespace NatW

instance : LinearOrder NatW := inferInstanceAs (LinearOrder ℕ)

instance : OrderBot NatW := inferInstanceAs (OrderBot ℕ)

/-- The natural number underlying an object. -/
def val (X : NatW) : ℕ := X

/-- The object `k`. -/
def of (k : ℕ) : NatW := k

@[simp] lemma val_of (k : ℕ) : (of k).val = k := rfl

lemma val_le_of_hom {X Y : NatW} (f : X ⟶ Y) : X.val ≤ Y.val := leOfHom f

/-- The arrow `a ⟶ b` for `a ≤ b`. -/
def hom (a b : ℕ) (h : a ≤ b) : of a ⟶ of b := homOfLE h

/-- An upper bound `k` of `X`, as a morphism `X ⟶ k`. -/
def toOf {X : NatW} (k : ℕ) (h : X.val ≤ k) : X ⟶ of k := homOfLE h

/-- The weak equivalences: identities and `0 ⟶ 2`. -/
def W : MorphismProperty NatW := fun X Y _ => X.val = Y.val ∨ (X.val = 0 ∧ Y.val = 2)

instance : HomotopicalCategory NatW where
  weakEquivalences := W
  isMultiplicative :=
    { id_mem := fun _ => Or.inl rfl
      comp_mem := fun {X Y Z} f g hf hg => by
        have := val_le_of_hom f; have := val_le_of_hom g
        simp only [W] at hf hg ⊢; omega }
  twoOutOfSix := ⟨fun {X Y Z T} f g h hfg hgh => by
    have := val_le_of_hom f; have := val_le_of_hom g; have := val_le_of_hom h
    simp only [W] at hfg hgh ⊢; omega⟩

/-- The cocartesian monoidal structure `⊗ = ⊔`, unit `0`. -/
noncomputable instance : MonoidalCategory NatW := monoidalOfHasFiniteCoproducts NatW

end NatW

section Homotopical

variable {C : Type u₁} [Category.{v₁} C] [HomotopicalCategory C]

/-- The identity functor of a homotopical category is homotopical.
Catalogue: ht-def-homotopical-functor-sanity. -/
theorem preservesWeakEquivalences_id : (𝟭 C).PreservesWeakEquivalences :=
  fun _ _ _ hf => hf

/-- The localization functor `γ : C ⥤ Ho C`, with the isomorphisms of `Ho C` as its weak
equivalences, is homotopical.
Catalogue: ht-def-homotopical-functor-sanity. -/
theorem preservesWeakEquivalences_localization :
    (localizationIsoW C).PreservesWeakEquivalences :=
  fun _ _ f hf => Localization.inverts (weakEquivalences C).Q (weakEquivalences C) f hf

/-- An endofunctor `F` of `C` related to the identity functor by a natural transformation (in
either direction) whose components are all weak equivalences is homotopical: it preserves weak
equivalences.
Catalogue: ht-def-homotopical-functor-sanity. -/
theorem preservesWeakEquivalences_of_natWeq (F : C ⥤ C)
    (h : (∃ α : F ⟶ 𝟭 C, ∀ X, weakEquivalences C (α.app X)) ∨
      (∃ α : 𝟭 C ⟶ F, ∀ X, weakEquivalences C (α.app X))) :
    F.PreservesWeakEquivalences := by
  intro X Y f hf
  rcases h with ⟨α, hα⟩ | ⟨α, hα⟩
  · refine weq_of_comp_right (F.map f) (α.app Y) (hα Y) ?_
    rw [α.naturality]
    exact comp_mem _ _ _ (hα X) hf
  · refine weq_of_comp_left (α.app X) (F.map f) (hα X) ?_
    rw [← α.naturality]
    exact comp_mem _ _ _ hf (hα Y)

/-- The identity of the poset `Bool`, from all maps to isomorphisms as weak equivalences, is
not homotopical: `false ⟶ true` is not invertible.
Catalogue: ht-def-homotopical-functor-sanity. -/
theorem not_preservesWeakEquivalences_idAllIso :
    ¬ (idAllIso Bool).PreservesWeakEquivalences := by
  intro h
  have hf := h
    (show falseW ⟶ trueW from homOfLE (X := Bool) (x := false) (y := true) (by decide)) trivial
  obtain ⟨⟨g, -, -⟩⟩ := hf
  exact absurd (leOfHom (show (true : Bool) ⟶ false from g)) (by decide)

end Homotopical

section Agreement

variable {C : Type u₁} [Category.{v₁} C] [CategoryWithWeakEquivalences C]
  {D : Type u₂} [Category.{v₂} D] [CategoryWithWeakEquivalences D]

/-- `Functor.PreservesWeakEquivalences` agrees with the qt predicate `Functor.IsHomotopical`
(`Canon.CategoryTheory.Linear.QuasiIsomorphism`) for the weak equivalences of `C` and `D`.
Catalogue: ht-def-homotopical-functor-sanity. -/
theorem preservesWeakEquivalences_iff_isHomotopical (F : C ⥤ D) :
    F.PreservesWeakEquivalences ↔
      F.IsHomotopical (weakEquivalences C) (weakEquivalences D) :=
  Iff.rfl

end Agreement

/-- The identity functor of a category with weak equivalences is flat.
Catalogue: ht-def-flat-functor-sanity. -/
theorem isHomotopicallyFlat_id (C : Type u₁) [Category.{v₁} C] [CategoryWithWeakEquivalences C] :
    (𝟭 C).IsHomotopicallyFlat :=
  ⟨fun _ _ _ hf => hf, inferInstance⟩

/-- The identity `AllW Bool ⥤ IsoW Bool` preserves colimits but is not flat (not homotopical).
Catalogue: ht-def-flat-functor-sanity. -/
theorem preservesColimits_and_not_isHomotopicallyFlat_idAllIso :
    PreservesColimits (idAllIso Bool) ∧ ¬ (idAllIso Bool).IsHomotopicallyFlat :=
  ⟨inferInstanceAs (PreservesColimits (𝟭 Bool)),
    fun h => not_preservesWeakEquivalences_idAllIso h.1⟩

/-- The constant functor at `true` on `AllW Bool` is homotopical but not flat: it does not
preserve the initial object `false`.
Catalogue: ht-def-flat-functor-sanity. -/
theorem not_isHomotopicallyFlat_const :
    constTrue.PreservesWeakEquivalences ∧ ¬ constTrue.IsHomotopicallyFlat := by
  refine ⟨fun _ _ _ _ => trivial, fun h => ?_⟩
  have := h.2
  have hI : IsInitial falseW := isInitialBot (α := Bool)
  have hT := hI.isInitialObj constTrue
  exact absurd (leOfHom (show (true : Bool) ⟶ false from hT.to falseW)) (by decide)

/-- Identities are flat maps in any homotopical category with pushouts.
Catalogue: ht-def-flat-map-sanity. -/
theorem mem_flatMaps_id {C : Type u₁} [Category.{v₁} C] [HomotopicalCategory C] [HasPushouts C]
    (A : C) : flatMaps C (𝟙 A) := by
  intro B B' g w hw
  refine weq_of_comp_left (pushout.inr (𝟙 A) g) _ (weq_of_isIso _) ?_
  simp only [pushout.inr_desc]
  exact comp_mem _ _ _ hw (weq_of_isIso _)

/-- In `NatW` the map `0 ⟶ 1` is not flat: cobase change along it sends the weak equivalence
`0 ⟶ 2` to `1 ⟶ 2`.
Catalogue: ht-def-flat-map-sanity. -/
theorem not_mem_flatMaps_natW : ¬ flatMaps NatW (NatW.hom 0 1 (by decide)) := by
  intro h
  have hw := h (𝟙 (NatW.of 0)) (NatW.hom 0 2 (by decide)) (Or.inr ⟨rfl, rfl⟩)
  have hw' : (pushout (NatW.hom 0 1 (by decide)) (𝟙 (NatW.of 0))).val =
        (pushout (NatW.hom 0 1 (by decide)) (𝟙 (NatW.of 0) ≫ NatW.hom 0 2 (by decide))).val ∨
      ((pushout (NatW.hom 0 1 (by decide)) (𝟙 (NatW.of 0))).val = 0 ∧
        (pushout (NatW.hom 0 1 (by decide))
          (𝟙 (NatW.of 0) ≫ NatW.hom 0 2 (by decide))).val = 2) := hw
  have h1 := NatW.val_le_of_hom (pushout.desc (NatW.toOf 1 le_rfl)
    (NatW.toOf 1 (by simp)) (Subsingleton.elim _ _) :
      pushout (NatW.hom 0 1 (by decide)) (𝟙 (NatW.of 0)) ⟶ NatW.of 1)
  have h2 := NatW.val_le_of_hom (pushout.inl (NatW.hom 0 1 (by decide)) (𝟙 (NatW.of 0)))
  have h3 := NatW.val_le_of_hom (pushout.desc (NatW.toOf 2 (by simp))
    (NatW.toOf 2 le_rfl) (Subsingleton.elim _ _) :
      pushout (NatW.hom 0 1 (by decide)) (𝟙 (NatW.of 0) ≫ NatW.hom 0 2 (by decide)) ⟶ NatW.of 2)
  have h4 := NatW.val_le_of_hom
    (pushout.inr (NatW.hom 0 1 (by decide)) (𝟙 (NatW.of 0) ≫ NatW.hom 0 2 (by decide)))
  simp only [NatW.val_of] at h1 h2 h3 h4
  omega

/-- The unit of a monoidal homotopical category is a flat object.
Catalogue: ht-def-flat-object-sanity. -/
theorem mem_flatObjects_unit (C : Type u₁) [Category.{v₁} C] [HomotopicalCategory C]
    [MonoidalCategory C] : flatObjects C (𝟙_ C) := by
  refine ⟨fun X Y f hf => ?_, ?_⟩
  · show weakEquivalences C (𝟙_ C ◁ f)
    rw [id_whiskerLeft]
    exact comp_mem _ _ _ (weq_of_isIso _) (comp_mem _ _ _ hf (weq_of_isIso _))
  · exact preservesColimits_of_natIso
      (NatIso.ofComponents (fun X => (λ_ X).symm) (by simp) : 𝟭 C ≅ tensorLeft (𝟙_ C))

/-- In `NatW` with `⊗ = ⊔`, the object `1` is not flat: `1 ⊔ -` sends `0 ⟶ 2` to `1 ⟶ 2`.
Catalogue: ht-def-flat-object-sanity. -/
theorem not_mem_flatObjects_natW : ¬ flatObjects NatW (NatW.of 1) := by
  intro h
  have hw := h.1 (NatW.hom 0 2 (by decide)) (Or.inr ⟨rfl, rfl⟩)
  have hw' : (NatW.of 1 ⨿ NatW.of 0).val = (NatW.of 1 ⨿ NatW.of 2).val ∨
      ((NatW.of 1 ⨿ NatW.of 0).val = 0 ∧ (NatW.of 1 ⨿ NatW.of 2).val = 2) := hw
  have h1 := NatW.val_le_of_hom (coprod.desc (NatW.toOf 1 le_rfl) (NatW.toOf 1 (by simp)) :
    NatW.of 1 ⨿ NatW.of 0 ⟶ NatW.of 1)
  have h2 := NatW.val_le_of_hom (coprod.inr : NatW.of 2 ⟶ NatW.of 1 ⨿ NatW.of 2)
  have h3 := NatW.val_le_of_hom (coprod.inl : NatW.of 1 ⟶ NatW.of 1 ⨿ NatW.of 0)
  simp only [NatW.val_of] at h1 h2 h3
  omega

section Derived

variable {C : Type u₁} [Category.{v₁} C] [HomotopicalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HomotopicalCategory D]
  {H₁ : Type u₃} [Category.{v₃} H₁] {H₂ : Type u₄} [Category.{v₄} H₂]

/-- A homotopical functor has a total right derived functor: the functor induced on
localizations, with the canonical isomorphism.
Catalogue: ht-def-right-deformable-functor-sanity. -/
theorem exists_isTotalRightDerivedFunctor_lift (F : C ⥤ D) (hF : F.PreservesWeakEquivalences)
    (L₁ : C ⥤ H₁) (L₂ : D ⥤ H₂) [L₁.IsLocalization (weakEquivalences C)]
    [L₂.IsLocalization (weakEquivalences D)] :
    ∃ hF' : (weakEquivalences C).IsInvertedBy (F ⋙ L₂),
      Functor.IsTotalRightDerivedFunctor (Localization.lift (F ⋙ L₂) hF' L₁)
        (Localization.fac (F ⋙ L₂) hF' L₁).inv :=
  ⟨fun _ _ f hf => Localization.inverts L₂ (weakEquivalences D) _ (hF f hf),
    Functor.isRightDerivedFunctor_of_inverts (weakEquivalences C) _ _⟩

/-- Total right derived functors are unique up to natural isomorphism.
Catalogue: ht-def-right-deformable-functor-sanity. -/
theorem nonempty_iso_of_isTotalRightDerivedFunctor {F : C ⥤ D} {L₁ : C ⥤ H₁} {L₂ : D ⥤ H₂}
    [L₁.IsLocalization (weakEquivalences C)] [L₂.IsLocalization (weakEquivalences D)]
    (RF RF' : H₁ ⥤ H₂) (α : F ⋙ L₂ ⟶ L₁ ⋙ RF) (α' : F ⋙ L₂ ⟶ L₁ ⋙ RF')
    (h : Functor.IsTotalRightDerivedFunctor RF α)
    (h' : Functor.IsTotalRightDerivedFunctor RF' α') :
    Nonempty (RF ≅ RF') := by
  have : RF.IsRightDerivedFunctor α (weakEquivalences C) := h
  have : RF'.IsRightDerivedFunctor α' (weakEquivalences C) := h'
  exact ⟨Functor.rightDerivedUnique RF RF' α α' (weakEquivalences C)⟩

/-- A homotopical functor is right deformable (identity deformation, every object fibrant).
Catalogue: ht-def-right-deformable-functor-sanity. -/
theorem isRightDeformable_of_preservesWeakEquivalences (F : C ⥤ D)
    (hF : F.PreservesWeakEquivalences) : F.IsRightDeformable :=
  ⟨{ deformation := { functor := 𝟭 C, ι := 𝟙 _, weakEquivalence_ι_app := fun X => id_mem _ X }
     fibrantObjects := fun _ => True
     isFibrantObjects := fun _ => trivial
     map_weakEquivalence := fun f _ _ hf => hF f hf }⟩

end Derived

/-- The identity `AllW Bool ⥤ IsoW Bool` is right deformable (deformation `r : X ⟶ true`,
fibrant object `true`) but not homotopical.
Catalogue: ht-def-right-deformable-functor-sanity. -/
theorem isRightDeformable_idAllIso_and_not_preservesWeakEquivalences :
    (idAllIso Bool).IsRightDeformable ∧ ¬ (idAllIso Bool).PreservesWeakEquivalences := by
  refine ⟨⟨{ deformation :=
                { functor := constTrue,
                  ι := { app := fun b =>
                    homOfLE (X := Bool) (x := b) (y := true) (by cases b <;> decide) },
                  weakEquivalence_ι_app := fun _ => trivial },
              fibrantObjects := fun X => X = trueW,
              isFibrantObjects := fun _ => rfl,
              map_weakEquivalence := ?_ }⟩, not_preservesWeakEquivalences_idAllIso⟩
  intro X Y f hX hY _
  subst hX hY
  exact ⟨⟨(idAllIso Bool).map f, Subsingleton.elim (α := (true : Bool) ⟶ true) _ _,
    Subsingleton.elim (α := (true : Bool) ⟶ true) _ _⟩⟩

end HomotopicalAlgebra.HomotopicalFunctorSanity
