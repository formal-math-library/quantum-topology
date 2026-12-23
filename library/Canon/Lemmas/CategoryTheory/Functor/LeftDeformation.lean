import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Left derived functors from functorial zigzag resolutions

Let `L : C ⥤ D` be a localization at `W`, `P` a property of objects and `r : R ⟶ S`, `t : 𝟭 C ⟶ S`
natural transformations with components in `W`, such that `R` takes values in `P` and `S` keeps
`P`. Then the objects with the property `P` see the whole localization. A natural transformation
`α : L ⋙ LF ⟶ F` invertible on `P` makes `LF` a left derived functor of `F` as soon as `F` inverts
`t`, also after postcomposition; and `LF` exists if moreover `F` inverts `W` between objects
with the property `P`.

This is the situation of unbounded derived functors where resolutions are not given by maps
`R K ⟶ K`, but by natural zigzags `R K ⟶ S K ⟵ K`.

## Main results

* `CategoryTheory.Functor.isLocalization_ι_comp_of_zigzag`
* `CategoryTheory.Functor.isLeftDerivedFunctor_of_zigzag`,
  `CategoryTheory.Functor.isLeftDerivedFunctor_whiskerRight_of_zigzag`
* `CategoryTheory.Functor.zigzagCounit` and its invertibility.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H] {L : C ⥤ D} {W : MorphismProperty C} [L.IsLocalization W]
  {P : ObjectProperty C} {R S : C ⥤ C} {r : R ⟶ S} {t : 𝟭 C ⟶ S}

/-- Objects with a property see the whole localization if every object is joined to one of them
by a functorial zigzag. -/
theorem isLocalization_ι_comp_of_zigzag [W.HasTwoOutOfThreeProperty] (hR : ∀ K, P (R.obj K))
    (hS : ∀ K, P K → P (S.obj K)) (hr : ∀ K, W (r.app K)) (ht : ∀ K, W (t.app K)) :
    (P.ι ⋙ L).IsLocalization (W.inverseImage P.ι) := by
  let W₀ := W.inverseImage P.ι
  let R₀ : C ⥤ P.FullSubcategory := P.lift R hR
  let S₀ : P.FullSubcategory ⥤ P.FullSubcategory := P.lift (P.ι ⋙ S) fun K ↦ hS _ K.property
  have hRW : W.IsInvertedBy (R₀ ⋙ W₀.Q) := fun K K' φ hφ ↦ by
    have h₁ : W (S.map φ) :=
      W.of_precomp (t.app K) (S.map φ) (ht K) (t.naturality φ ▸ W.comp_mem _ _ hφ (ht K'))
    exact Localization.inverts W₀.Q W₀ (R₀.map φ)
      (W.of_postcomp (R.map φ) (r.app K') (hr K')
        ((r.naturality φ).symm ▸ W.comp_mem _ _ (hr K) h₁))
  have hGW : W₀.IsInvertedBy (P.ι ⋙ L) := fun _ _ φ hφ ↦ Localization.inverts L W _ hφ
  let σ : P.ι ⋙ R₀ ⟶ S₀ :=
    { app := fun K ↦ P.homMk (r.app K.obj)
      naturality := fun _ _ φ ↦ InducedCategory.hom_ext (r.naturality φ.hom) }
  let τ : 𝟭 P.FullSubcategory ⟶ S₀ :=
    { app := fun K ↦ P.homMk (t.app K.obj)
      naturality := fun _ _ φ ↦ InducedCategory.hom_ext (t.naturality φ.hom) }
  have (K : P.FullSubcategory) : IsIso ((whiskerRight σ W₀.Q).app K) :=
    Localization.inverts W₀.Q W₀ (σ.app K) (hr K.obj)
  have (K : P.FullSubcategory) : IsIso ((whiskerRight τ W₀.Q).app K) :=
    Localization.inverts W₀.Q W₀ (τ.app K) (ht K.obj)
  have (K : C) : IsIso ((whiskerRight r L).app K) := Localization.inverts L W _ (hr K)
  have (K : C) : IsIso ((whiskerRight t L).app K) := Localization.inverts L W _ (ht K)
  have := NatIso.isIso_of_isIso_app (whiskerRight σ W₀.Q)
  have := NatIso.isIso_of_isIso_app (whiskerRight τ W₀.Q)
  have := NatIso.isIso_of_isIso_app (whiskerRight r L)
  have := NatIso.isIso_of_isIso_app (whiskerRight t L)
  let G := Localization.lift (P.ι ⋙ L) hGW W₀.Q
  let G' := Localization.lift (R₀ ⋙ W₀.Q) hRW L
  let α : (P.ι ⋙ L) ⋙ G' ≅ W₀.Q :=
    associator _ _ _ ≪≫ isoWhiskerLeft P.ι (Localization.fac _ hRW L) ≪≫
      (associator _ _ _).symm ≪≫ asIso (whiskerRight σ W₀.Q) ≪≫
      (asIso (whiskerRight τ W₀.Q)).symm ≪≫ leftUnitor _
  let β : (R₀ ⋙ W₀.Q) ⋙ G ≅ L :=
    associator _ _ _ ≪≫ isoWhiskerLeft R₀ (Localization.fac _ hGW W₀.Q) ≪≫
      asIso (whiskerRight r L) ≪≫ (asIso (whiskerRight t L)).symm ≪≫ leftUnitor _
  have : G.IsEquivalence :=
    Localization.isEquivalence W₀.Q W₀ L W (P.ι ⋙ L) G (R₀ ⋙ W₀.Q) G' α β
  exact Functor.IsLocalization.of_equivalence_target W₀.Q W₀ _ G.asEquivalence
    (Localization.fac _ hGW W₀.Q)

variable {F : C ⥤ H}

section

variable {LF : D ⥤ H} (α : L ⋙ LF ⟶ F)

/-- A natural transformation invertible on the objects of the resolutions exhibits a left derived
functor of a functor that inverts the maps to the middle of the zigzags. -/
theorem isLeftDerivedFunctor_of_zigzag (r : R ⟶ S) (t : 𝟭 C ⟶ S) (hr : ∀ K, W (r.app K))
    (ht : ∀ K, W (t.app K)) (hF : ∀ K, IsIso (F.map (t.app K)))
    (hα : ∀ K, IsIso (α.app (R.obj K))) : LF.IsLeftDerivedFunctor α W := by
  have hLr (K : C) : IsIso (L.map (r.app K)) := Localization.inverts L W _ (hr K)
  have hLt (K : C) : IsIso (L.map (t.app K)) := Localization.inverts L W _ (ht K)
  have (K : C) : IsIso ((whiskerRight r L).app K) := hLr K
  have (K : C) : IsIso ((whiskerRight t L).app K) := hLt K
  have (K : C) : IsIso ((whiskerLeft R α).app K) := hα K
  have := NatIso.isIso_of_isIso_app (whiskerRight r L)
  have := NatIso.isIso_of_isIso_app (whiskerRight t L)
  have := NatIso.isIso_of_isIso_app (whiskerLeft R α)
  -- every object is isomorphic to a resolved one in `D`
  let z : L ≅ R ⋙ L :=
    L.leftUnitor.symm ≪≫ asIso (whiskerRight t L) ≪≫ (asIso (whiskerRight r L)).symm
  -- the component at `L.obj K` of the map into `LF`
  let τ (G : D ⥤ H) (β : L ⋙ G ⟶ F) : L ⋙ G ⟶ L ⋙ LF :=
    whiskerRight z.hom G ≫ (associator _ _ _).hom ≫ whiskerLeft R β ≫
      CategoryTheory.inv (whiskerLeft R α) ≫ (associator _ _ _).inv ≫ whiskerRight z.inv LF
  have hτ (G : D ⥤ H) (β : L ⋙ G ⟶ F) (K : C) : (τ G β).app K =
      G.map (L.map (t.app K) ≫ CategoryTheory.inv (L.map (r.app K))) ≫ β.app (R.obj K) ≫
        CategoryTheory.inv (α.app (R.obj K)) ≫
          LF.map (L.map (r.app K) ≫ CategoryTheory.inv (L.map (t.app K))) := by
    simp [τ, z]
  refine ⟨⟨⟨IsTerminal.ofUniqueHom (fun Y ↦ CostructuredArrow.homMk
    (Localization.liftNatTrans L W (L ⋙ Y.left) (L ⋙ LF) Y.left LF (τ Y.left Y.hom)) ?_)
    fun Y m ↦ ?_⟩⟩⟩
  · ext K
    change (Localization.liftNatTrans L W (L ⋙ Y.left) (L ⋙ LF) Y.left LF
      (τ Y.left Y.hom)).app (L.obj K) ≫ α.app K = Y.hom.app K
    simp only [Localization.liftNatTrans_app, Localization.Lifting.iso]
    simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id]
    rw [hτ]
    simp only [Category.assoc]
    have := hF K
    have h₁ : LF.map (CategoryTheory.inv (L.map (t.app K))) ≫ α.app K =
        α.app (S.obj K) ≫ CategoryTheory.inv (F.map (t.app K)) := by
      rw [IsIso.eq_comp_inv, Category.assoc, ← α.naturality, ← Category.assoc]
      change (LF.map _ ≫ LF.map (L.map (t.app K))) ≫ _ = _
      rw [← LF.map_comp, IsIso.inv_hom_id, LF.map_id, Category.id_comp]
    rw [LF.map_comp, Category.assoc, h₁]
    erw [reassoc_of% (α.naturality (r.app K))]
    rw [IsIso.inv_hom_id_assoc, ← reassoc_of% (Y.hom.naturality (r.app K))]
    change Y.left.map (L.map (t.app K) ≫ CategoryTheory.inv (L.map (r.app K))) ≫
      Y.left.map (L.map (r.app K)) ≫ _ = _
    rw [← Y.left.map_comp_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    erw [reassoc_of% (Y.hom.naturality (t.app K))]
    rw [IsIso.hom_inv_id]
    exact Category.comp_id _
  · refine CostructuredArrow.ext _ _ (Localization.natTrans_ext L W fun K ↦ ?_)
    change m.left.app (L.obj K) = (Localization.liftNatTrans L W (L ⋙ Y.left) (L ⋙ LF) Y.left LF
      (τ Y.left Y.hom)).app (L.obj K)
    simp only [Localization.liftNatTrans_app, Localization.Lifting.iso]
    simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id]
    rw [hτ]
    let u : Y.left ⟶ LF := m.left
    change u.app (L.obj K) = _
    have hw : u.app (L.obj (R.obj K)) ≫ α.app (R.obj K) = Y.hom.app (R.obj K) :=
      NatTrans.congr_app (CostructuredArrow.w m) (R.obj K)
    rw [← hw, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, u.naturality,
      Category.assoc, ← LF.map_comp]
    simp

/-- Such a derived functor is absolute: it stays one after postcomposition. -/
theorem isLeftDerivedFunctor_whiskerRight_of_zigzag {E : Type u₄} [Category.{v₄} E] (G : H ⥤ E)
    (r : R ⟶ S) (t : 𝟭 C ⟶ S) (hr : ∀ K, W (r.app K)) (ht : ∀ K, W (t.app K))
    (hF : ∀ K, IsIso (F.map (t.app K))) (hα : ∀ K, IsIso (α.app (R.obj K))) :
    (LF ⋙ G).IsLeftDerivedFunctor ((associator _ _ _).inv ≫ whiskerRight α G) W :=
  isLeftDerivedFunctor_of_zigzag _ r t hr ht
    (fun K ↦ have := hF K; (inferInstance : IsIso (G.map (F.map (t.app K))))) fun K ↦ by
    have := hα K
    simp only [NatTrans.comp_app, whiskerRight_app, associator_inv_app]
    infer_instance

end

variable (W) (r) (t) (LF : D ⥤ H) [Localization.Lifting L W (R ⋙ F) LF]
  [∀ K, IsIso (F.map (t.app K))]

/-- For `LF` induced by `R ⋙ F`, the map to `F`: the image of the zigzag. -/
noncomputable def zigzagCounit : L ⋙ LF ⟶ F :=
  have : ∀ K, IsIso ((whiskerRight t F).app K) := fun K ↦
    inferInstanceAs (IsIso (F.map (t.app K)))
  have := NatIso.isIso_of_isIso_app (whiskerRight t F)
  (Localization.Lifting.iso L W (R ⋙ F) LF).hom ≫ whiskerRight r F ≫
    CategoryTheory.inv (whiskerRight t F) ≫ F.leftUnitor.hom

omit [L.IsLocalization W] in
lemma zigzagCounit_app (K : C) : (zigzagCounit W r t LF).app K =
    (Localization.Lifting.iso L W (R ⋙ F) LF).hom.app K ≫ F.map (r.app K) ≫
      CategoryTheory.inv (F.map (t.app K)) := by
  simp [zigzagCounit]

omit [L.IsLocalization W] in
/-- The map to `F` is invertible where `F` inverts the first map of the zigzag. -/
lemma isIso_zigzagCounit_app (K : C) (hK : IsIso (F.map (r.app K))) :
    IsIso ((zigzagCounit (L := L) (F := F) W r t LF).app K) := by
  rw [zigzagCounit_app]
  infer_instance

end CategoryTheory.Functor
