import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductCoherent
import Canon.Lemmas.Algebra.Homology.TruncationDevissage
import Canon.Lemmas.Homology.MapBifunctorCone
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# External products of bounded coherent objects are bounded coherent

The external product commutes with cones in each variable, so by truncation in the first and then
in the second variable the question reduces to modules in single degrees.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_derivedExternalProduct`
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

section Devissage

variable {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasDerivedCategory.{w} D]
  (P : ObjectProperty (DerivedCategory D)) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
  [P.IsTriangulatedClosed₂]
  {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  (E : A ⥤ B ⥤ D) [E.Additive] [∀ a, (E.obj a).Additive]
  [∀ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ), HasMapBifunctor K L E (up ℤ)]

/-- A bifunctor keeping quasi-isomorphisms in the first variable gives total complexes with a
triangulated property on a complex with bounded cohomology if it does on the cohomology objects. -/
theorem prop_Q_leftObj (L : CochainComplex B ℤ)
    (hq : ∀ {K K' : CochainComplex A ℤ} (φ : K ⟶ K'), QuasiIso φ →
      QuasiIso (CochainComplex.leftMap E L φ))
    {a b : ℤ} (K : CochainComplex A ℤ) [K.IsGE a] [K.IsLE b]
    (hK : ∀ (p : ℤ) (H : A), Nonempty (H ≅ K.homology p) →
      P (DerivedCategory.Q.obj
        (CochainComplex.leftObj E L ((single A (up ℤ) p).obj H)))) :
    P (DerivedCategory.Q.obj (CochainComplex.leftObj E L K)) := by
  let e {K K' : CochainComplex A ℤ} (φ : K ⟶ K') (hφ : QuasiIso φ) :
      DerivedCategory.Q.obj (CochainComplex.leftObj E L K) ≅
        DerivedCategory.Q.obj (CochainComplex.leftObj E L K') :=
    have := hq φ hφ
    have : IsIso (DerivedCategory.Q.map (CochainComplex.leftMap E L φ)) :=
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ)) _
        ((HomologicalComplex.mem_quasiIso_iff _).2 (hq φ hφ))
    asIso (DerivedCategory.Q.map (CochainComplex.leftMap E L φ))
  refine CochainComplex.induction_truncation (a := a) (b := b)
    (fun K => P (DerivedCategory.Q.obj (CochainComplex.leftObj E L K))) ?_
    (fun f hf => ⟨fun h => P.prop_of_iso (e f hf) h,
      fun h => P.prop_of_iso (e f hf).symm h⟩)
    (fun S hS h₁ h₃ => ?_) K hK
  · refine P.prop_of_isZero ?_
    refine DerivedCategory.Q.map_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
    refine HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => ?_
    exact (((E.flip.obj (L.X q)).map_isZero
      ((HomologicalComplex.eval A (up ℤ) p).map_isZero (isZero_zero _))).eq_of_src _ _)
  · let T := DerivedCategory.Q.mapTriangle.obj
      (CochainComplex.mappingCone.triangle (CochainComplex.leftMap E L S.f))
    have hT : T ∈ distTriang _ := by
      rw [DerivedCategory.mem_distTriang_iff]
      exact ⟨_, _, _, ⟨Iso.refl _⟩⟩
    refine P.ext_of_isTriangulatedClosed₂ _ hT h₁ (P.prop_of_iso ?_ h₃)
    exact (DerivedCategory.Q.mapIso (CochainComplex.mapBifunctorConeIso E L S.f) ≪≫
      e (CochainComplex.mappingCone.descShortComplex S)
        (CochainComplex.mappingCone.quasiIso_descShortComplex hS)).symm

end Devissage

section Bifunctor

variable {D : Type u₃} [Category.{v₃} D] [Preadditive D]
  {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (E : A ⥤ B ⥤ D) [E.Additive] [∀ a, (E.obj a).Additive]
  [∀ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ), HasMapBifunctor K L E (up ℤ)]

/-- Outside the sum of the degrees the value on single objects vanishes. -/
theorem isZero_mapBifunctor_single {M : A} {N : B} {p q n : ℤ} (hn : n ≠ p + q) :
    IsZero ((mapBifunctor ((single A (up ℤ) p).obj M) ((single B (up ℤ) q).obj N)
      E (up ℤ)).X n) := by
  refine (IsZero.iff_id_eq_zero _).2 (mapBifunctor.hom_ext fun i j h => ?_)
  change i + j = n at h
  by_cases hi : i = p
  · exact ((E.obj _).map_isZero
      (isZero_single_obj_X (up ℤ) q N j (by omega))).eq_of_src _ _
  · exact ((E.flip.obj _).map_isZero (isZero_single_obj_X (up ℤ) p M i hi)).eq_of_src _ _

/-- The value on single objects, in the sum of their degrees. -/
def mapBifunctorSingleIso (M : A) (N : B) (p q : ℤ) :
    (mapBifunctor ((single A (up ℤ) p).obj M) ((single B (up ℤ) q).obj N) E (up ℤ)).X (p + q) ≅
      (E.obj M).obj N where
  hom := mapBifunctorDesc fun i j h =>
    if e : i = p then
      (E.map ((XIsoOfEq _ e).hom ≫ (singleObjXSelf (up ℤ) p M).hom)).app _ ≫
        (E.obj M).map ((XIsoOfEq _ (show j = q by
          change i + j = p + q at h; omega)).hom ≫ (singleObjXSelf (up ℤ) q N).hom)
    else 0
  inv := (E.map (singleObjXSelf (up ℤ) p M).inv).app N ≫
    (E.obj _).map (singleObjXSelf (up ℤ) q N).inv ≫
      ιMapBifunctor _ _ E (up ℤ) p q (p + q) rfl
  hom_inv_id := by
    refine mapBifunctor.hom_ext fun i j h => ?_
    change i + j = p + q at h
    by_cases hi : i = p
    · subst hi
      obtain rfl : j = q := by omega
      rw [ι_mapBifunctorDesc_assoc, dif_pos rfl]
      simp only [XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp, Category.assoc, Category.comp_id]
      rw [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp, ← NatTrans.comp_app_assoc,
        ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp]
    · exact ((E.flip.obj _).map_isZero
        (isZero_single_obj_X (up ℤ) p M i hi)).eq_of_src _ _
  inv_hom_id := by
    rw [Category.assoc, Category.assoc, ι_mapBifunctorDesc, dif_pos rfl]
    simp only [XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

end Bifunctor

section DerivedBifunctor

variable {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasDerivedCategory.{w} D]
  (P : ObjectProperty (DerivedCategory D)) [P.IsClosedUnderIsomorphisms]
  {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (E : A ⥤ B ⥤ D) [E.Additive] [∀ a, (E.obj a).Additive]
  [∀ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ), HasMapBifunctor K L E (up ℤ)]

/-- The value on single objects has a property if its object in the sum of the degrees does. -/
theorem prop_Q_mapBifunctor_single (M : A) (N : B) (p q : ℤ)
    (hMN : P ((DerivedCategory.singleFunctor D (p + q)).obj ((E.obj M).obj N))) :
    P (DerivedCategory.Q.obj
      (mapBifunctor ((single A (up ℤ) p).obj M) ((single B (up ℤ) q).obj N) E (up ℤ))) := by
  let C := mapBifunctor ((single A (up ℤ) p).obj M) ((single B (up ℤ) q).obj N) E (up ℤ)
  have : CochainComplex.IsStrictlyGE C (p + q) :=
    (CochainComplex.isStrictlyGE_iff C _).2 fun n hn => isZero_mapBifunctor_single E (by omega)
  have : CochainComplex.IsStrictlyLE C (p + q) :=
    (CochainComplex.isStrictlyLE_iff C _).2 fun n hn => isZero_mapBifunctor_single E (by omega)
  obtain ⟨W, ⟨i⟩⟩ := CochainComplex.exists_iso_single C (p + q)
  exact P.prop_of_iso
    ((DerivedCategory.singleFunctor D (p + q)).mapIso
        ((mapBifunctorSingleIso E M N p q).symm ≪≫
          (HomologicalComplex.eval _ _ (p + q)).mapIso i ≪≫ singleObjXSelf (up ℤ) (p + q) W) ≪≫
      (DerivedCategory.singleFunctorIsoCompQ _ (p + q)).app W ≪≫
      DerivedCategory.Q.mapIso i.symm) hMN

end DerivedBifunctor

/-- A bifunctor keeping quasi-isomorphisms in both variables gives total complexes with a
triangulated property if the values on cohomology objects, in single degrees, have it.  The zero
morphisms of the two sources may be given by any instance. -/
theorem prop_Q_mapBifunctor {D : Type u₃} [Category.{v₃} D] [Abelian D]
    [HasDerivedCategory.{w} D] (P : ObjectProperty (DerivedCategory D))
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] [P.IsTriangulatedClosed₂]
    {A : Type u₁} [Category.{v₁} A] {hA : HasZeroMorphisms A} (_ : Abelian A)
    [CategoryWithHomology A] {B : Type u₂} [Category.{v₂} B] {hB : HasZeroMorphisms B}
    (_ : Abelian B) [CategoryWithHomology B] (E : A ⥤ B ⥤ D) [E.PreservesZeroMorphisms]
    [∀ a, (E.obj a).PreservesZeroMorphisms] [E.Additive] [∀ a, (E.obj a).Additive]
    [∀ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ), HasMapBifunctor K L E (up ℤ)]
    (hq : ∀ {K K' : CochainComplex A ℤ} {L L' : CochainComplex B ℤ} (φ : K ⟶ K') (ψ : L ⟶ L'),
      QuasiIso φ → QuasiIso ψ → QuasiIso (mapBifunctorMap φ ψ E (up ℤ)))
    {a b a' b' : ℤ} (K : CochainComplex A ℤ) [K.IsGE a] [K.IsLE b] (L : CochainComplex B ℤ)
    [L.IsGE a'] [L.IsLE b']
    (h : ∀ p q M N, Nonempty (M ≅ K.homology p) → Nonempty (N ≅ L.homology q) →
      P ((DerivedCategory.singleFunctor D (p + q)).obj ((E.obj M).obj N))) :
    P (DerivedCategory.Q.obj (mapBifunctor K L E (up ℤ))) := by
  obtain rfl : hA = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  obtain rfl : hB = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  have : E.flip.Additive := ⟨by intros; ext a; simp [Functor.map_add]⟩
  have : ∀ c, (E.flip.obj c).Additive := fun _ => ⟨by intros; simp [Functor.map_add]⟩
  have : ∀ (L : CochainComplex B ℤ) (K : CochainComplex A ℤ),
      HasMapBifunctor L K E.flip (up ℤ) := fun L K => inferInstance
  refine prop_Q_leftObj P (a := a) (b := b) E L
    (fun φ hφ => hq φ (𝟙 L) hφ inferInstance) K fun p M hM => ?_
  refine P.prop_of_iso
    (DerivedCategory.Q.mapIso (mapBifunctorFlipIso _ L E (up ℤ))) ?_
  refine prop_Q_leftObj P (a := a') (b := b') E.flip _
    (fun φ hφ => (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (mapBifunctorFlipIso _ _ E (up ℤ)) (mapBifunctorFlipIso _ _ E (up ℤ))
        (mapBifunctorFlipIso_hom_naturality (𝟙 _) φ E _).symm)).2
      (hq (𝟙 _) φ inferInstance hφ)) L fun q N hN => ?_
  exact P.prop_of_iso
    (DerivedCategory.Q.mapIso (mapBifunctorFlipIso _ _ E (up ℤ)).symm)
    (prop_Q_mapBifunctor_single P E M N p q (h p q M N hM hN))

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- **The external product of complexes with bounded coherent cohomology has bounded coherent
cohomology.** -/
theorem isBoundedCoherent_Q_externalTotal [IsLocalizing X] [IsLocalizing Y]
    (K : CochainComplex X.Modules ℤ) (L : CochainComplex Y.Modules ℤ)
    (hK : isBoundedCoherent X (DerivedCategory.Q.obj K))
    (hL : isBoundedCoherent Y (DerivedCategory.Q.obj L)) :
    isBoundedCoherent (X.prod Y) (DerivedCategory.Q.obj
      (mapBifunctor K L (externalProduct X Y) (up ℤ))) := by
  obtain ⟨⟨a, b, hab⟩, hKc⟩ := hK
  obtain ⟨⟨a', b', hab'⟩, hLc⟩ := hL
  have hK' (p : ℤ) := (DerivedCategory.homologyFunctorFactors X.Modules p).app K
  have hL' (p : ℤ) := (DerivedCategory.homologyFunctorFactors Y.Modules p).app L
  have : K.IsGE a := (K.isGE_iff a).2 fun p hp => by
    rw [exactAt_iff_isZero_homology]
    exact (hab p (Or.inl hp)).of_iso (hK' p).symm
  have : K.IsLE b := (K.isLE_iff b).2 fun p hp => by
    rw [exactAt_iff_isZero_homology]
    exact (hab p (Or.inr hp)).of_iso (hK' p).symm
  have : L.IsGE a' := (L.isGE_iff a').2 fun p hp => by
    rw [exactAt_iff_isZero_homology]
    exact (hab' p (Or.inl hp)).of_iso (hL' p).symm
  have : L.IsLE b' := (L.isLE_iff b').2 fun p hp => by
    rw [exactAt_iff_isZero_homology]
    exact (hab' p (Or.inr hp)).of_iso (hL' p).symm
  exact prop_Q_mapBifunctor (a := a) (b := b) (a' := a') (b' := b')
    (isBoundedCoherent (X.prod Y)) inferInstance inferInstance
    (externalProduct X Y) (fun φ ψ _ _ => quasiIso_externalTotal_map φ ψ) K L
    fun p q M N ⟨eM⟩ ⟨eN⟩ => isBoundedCoherent_singleFunctor
      ((((hKc p).of_iso (hK' p)).of_iso eM.symm).externalProduct
        (((hLc q).of_iso (hL' q)).of_iso eN.symm)) (p + q)

/-- **The derived external product of bounded coherent objects is bounded coherent.** -/
theorem isBoundedCoherent_derivedExternalProduct [IsLocalizing X] [IsLocalizing Y]
    {A : DerivedCategory X.Modules} {B : DerivedCategory Y.Modules}
    (hA : isBoundedCoherent X A) (hB : isBoundedCoherent Y B) :
    isBoundedCoherent (X.prod Y) (((derivedExternalProduct X Y).obj A).obj B) := by
  let i := DerivedCategory.Q.objObjPreimageIso A
  let j := DerivedCategory.Q.objObjPreimageIso B
  exact (isBoundedCoherent _).prop_of_iso
    ((((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
        (HomologicalComplex.quasiIso X.Modules (up ℤ))
        (HomologicalComplex.quasiIso Y.Modules (up ℤ))
        (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
        (Localization.lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q
          DerivedCategory.Q)).app _).app _).symm ≪≫
      ((derivedExternalProduct X Y).mapIso i).app _ ≪≫
      ((derivedExternalProduct X Y).obj A).mapIso j)
    (isBoundedCoherent_Q_externalTotal _ _
      ((isBoundedCoherent X).prop_of_iso i.symm hA)
      ((isBoundedCoherent Y).prop_of_iso j.symm hB))

end AlgebraicGeometry.GradedRingDiagram
