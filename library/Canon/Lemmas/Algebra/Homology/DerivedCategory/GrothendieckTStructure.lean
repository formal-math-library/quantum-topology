import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

/-!
# The derived category of a Grothendieck abelian category

Degree zero homology identifies the heart of the canonical t-structure with the abelian category.
For a Grothendieck abelian category the derived category is the homotopy category of K-injective
complexes of injectives; it has small morphism types and coproducts, computed on complexes, with
which homology commutes, and the two halves of the t-structure are closed under coproducts.
-/

open CategoryTheory Category Limits Triangulated DerivedCategory ZeroObject

universe w' w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

/-- The heart of the canonical t-structure consists of the objects isomorphic to an object of
the abelian category in degree zero. -/
lemma heart_eq_essImage :
    (TStructure.t : TStructure (DerivedCategory C)).heart = (singleFunctor C 0).essImage := by
  ext X
  rw [TStructure.mem_heart_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨Y, ⟨e⟩⟩ := @exists_iso_singleFunctor_obj_of_isGE_of_isLE C _ _ _ X 0 h₂ h₁
    exact ⟨Y, ⟨e.symm⟩⟩
  · rintro ⟨Y, ⟨e⟩⟩
    exact ⟨TStructure.t.isLE_of_iso e 0, TStructure.t.isGE_of_iso e 0⟩

/-- The embedding of the abelian category into the heart. -/
noncomputable def toHeart :
    C ⥤ (TStructure.t : TStructure (DerivedCategory C)).heart.FullSubcategory :=
  ObjectProperty.lift _ (singleFunctor C 0) fun X ↦ by
    rw [heart_eq_essImage]
    exact ⟨X, ⟨Iso.refl _⟩⟩

instance : (toHeart (C := C)).Full :=
  inferInstanceAs (ObjectProperty.lift _ (singleFunctor C 0) _).Full

instance : (toHeart (C := C)).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ (singleFunctor C 0) _).Faithful

instance : (toHeart (C := C)).EssSurj where
  mem_essImage := fun ⟨X, hX⟩ ↦ by
    rw [heart_eq_essImage] at hX
    obtain ⟨Y, ⟨e⟩⟩ := hX
    exact ⟨Y, ⟨ObjectProperty.isoMk _ e⟩⟩

instance : (toHeart (C := C)).IsEquivalence where

/-- Degree zero homology is an equivalence from the heart of the canonical t-structure to the
abelian category. -/
theorem isEquivalence_heart_homologyFunctor :
    ((TStructure.t : TStructure (DerivedCategory C)).heart.ι ⋙ homologyFunctor C 0).IsEquivalence := by
  have : (toHeart (C := C) ⋙
      (TStructure.t : TStructure (DerivedCategory C)).heart.ι ⋙ homologyFunctor C 0).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 C) (singleFunctorCompHomologyFunctorIso C 0).symm
  exact Functor.isEquivalence_of_comp_left (toHeart (C := C)) _

variable (C) in
/-- The K-injective complexes of injective objects, in the homotopy category. -/
def isFibrantObject : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) :=
  fun K ↦ CochainComplex.IsKInjective K.as ∧ ∀ n, Injective (K.as.X n)

instance : ((isFibrantObject C).ι ⋙ Qh).Full where
  map_surjective {K L} f := by
    have := L.property.1
    obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective K.obj L.obj.as).2 f
    exact ⟨ObjectProperty.homMk g, hg⟩

instance : ((isFibrantObject C).ι ⋙ Qh).Faithful where
  map_injective {K L} f g h := by
    have := L.property.1
    exact ObjectProperty.hom_ext _
      ((CochainComplex.IsKInjective.Qh_map_bijective K.obj L.obj.as).1 h)

variable [IsGrothendieckAbelian.{w} C]

/-- Every object of the derived category is a K-injective complex of injective objects. -/
lemma exists_fibrant_iso (X : DerivedCategory C) :
    ∃ (I : CochainComplex C ℤ), I.IsKInjective ∧ (∀ n, Injective (I.X n)) ∧
      Nonempty (X ≅ Q.obj I) := by
  obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution C
  obtain ⟨-, hq, hI, hI'⟩ := h (Q.objPreimage X)
  exact ⟨_, hI, hI', ⟨(Q.objObjPreimageIso X).symm ≪≫ asIso (Q.map (η.app (Q.objPreimage X)))⟩⟩

/-- The derived category is the homotopy category of K-injective complexes of injectives. -/
theorem isEquivalence_isFibrantObject_ι_comp_Qh :
    ((isFibrantObject C).ι ⋙ Qh).IsEquivalence where
  essSurj := ⟨fun X ↦ by
    obtain ⟨I, hI, hI', ⟨e⟩⟩ := exists_fibrant_iso.{w'} X
    exact ⟨⟨(HomotopyCategory.quotient _ _).obj I, hI, hI'⟩,
      ⟨(quotientCompQhIso C).app I ≪≫ e.symm⟩⟩⟩

/-- The morphism types of the derived category are small. -/
instance locallySmall_derivedCategory : LocallySmall.{w} (DerivedCategory C) where
  hom_small X Y := by
    obtain ⟨I, _, _, ⟨eY⟩⟩ := exists_fibrant_iso.{w'} Y
    obtain ⟨K, ⟨eX⟩⟩ : ∃ K, Nonempty (X ≅ Q.obj K) := ⟨_, ⟨(Q.objObjPreimageIso X).symm⟩⟩
    refine small_of_surjective.{w} (f := fun f : K ⟶ I ↦ eX.hom ≫ Q.map f ≫ eY.inv) fun g ↦ ?_
    obtain ⟨g', hg'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient _ _).obj K) I).2
        ((quotientCompQhIso C).hom.app K ≫ eX.inv ≫ g ≫ eY.hom ≫ (quotientCompQhIso C).inv.app I)
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g'
    refine ⟨f, ?_⟩
    have := hg' =≫ (quotientCompQhIso C).hom.app I
    rw [quotientCompQhIso_hom_naturality] at this
    simp only [assoc, Iso.inv_hom_id_app, comp_id, cancel_epi] at this
    simp [this]

/-- Coproducts of complexes are coproducts in the derived category. -/
instance preservesColimitsOfShape_Q_discrete (ι : Type w) :
    PreservesColimitsOfShape (Discrete ι) (Q (C := C)) := by
  suffices ∀ K : ι → CochainComplex C ℤ, PreservesColimit (Discrete.functor K) Q from
    ⟨fun {F} ↦ preservesColimit_of_iso_diagram Q (Discrete.natIsoFunctor (F := F)).symm⟩
  intro K
  suffices hex : (∀ (T : DerivedCategory C) (f : ∀ i, Q.obj (K i) ⟶ T),
        ∃ g : Q.obj (∐ K) ⟶ T, ∀ i, Q.map (Sigma.ι K i) ≫ g = f i) ∧
      ∀ (T : DerivedCategory C) (f g : Q.obj (∐ K) ⟶ T),
        (∀ i, Q.map (Sigma.ι K i) ≫ f = Q.map (Sigma.ι K i) ≫ g) → f = g from
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct K)
      ((isColimitMapCoconeCofanMkEquiv Q K _).symm
        (Cofan.IsColimit.mk _ (fun t ↦ (hex.1 t.pt t.inj).choose)
          (fun t i ↦ (hex.1 t.pt t.inj).choose_spec i)
          (fun t m hm ↦ hex.2 _ _ _ fun i ↦
            (hm i).trans ((hex.1 t.pt t.inj).choose_spec i).symm)))
  refine ⟨fun T f ↦ ?_, fun T f g h ↦ ?_⟩
  · obtain ⟨I, _, _, ⟨e⟩⟩ := exists_fibrant_iso.{w'} T
    choose g hg using fun i ↦ (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient _ _).obj (K i)) I).2
        ((quotientCompQhIso C).hom.app (K i) ≫ f i ≫ e.hom ≫ (quotientCompQhIso C).inv.app I)
    choose g' hg' using fun i ↦ (HomotopyCategory.quotient _ _).map_surjective (g i)
    refine ⟨Q.map (Sigma.desc g') ≫ e.inv, fun i ↦ ?_⟩
    have := hg i =≫ (quotientCompQhIso C).hom.app I
    rw [← hg', quotientCompQhIso_hom_naturality] at this
    simp only [assoc, Iso.inv_hom_id_app, comp_id, cancel_epi] at this
    rw [← assoc, ← Q.map_comp, Sigma.ι_desc, this]
    simp
  · obtain ⟨I, _, _, ⟨e⟩⟩ := exists_fibrant_iso.{w'} T
    rw [← cancel_mono e.hom, ← cancel_epi ((quotientCompQhIso C).hom.app (∐ K)),
      ← cancel_mono ((quotientCompQhIso C).inv.app I)]
    obtain ⟨f', hf'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient _ _).obj (∐ K)) I).2 ((((quotientCompQhIso C).hom.app _) ≫
        f ≫ e.hom) ≫ (quotientCompQhIso C).inv.app I)
    obtain ⟨g', hg'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient _ _).obj (∐ K)) I).2 ((((quotientCompQhIso C).hom.app _) ≫
        g ≫ e.hom) ≫ (quotientCompQhIso C).inv.app I)
    obtain ⟨f', rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f'
    obtain ⟨g', rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g'
    rw [← hf', ← hg']
    congr 1
    have hi (i : ι) : (HomotopyCategory.quotient _ _).map (Sigma.ι K i ≫ f') =
        (HomotopyCategory.quotient _ _).map (Sigma.ι K i ≫ g') := by
      refine (CochainComplex.IsKInjective.Qh_map_bijective _ I).1 ?_
      simp only [Functor.map_comp, hf', hg']
      have hn := (quotientCompQhIso C).hom.naturality (Sigma.ι K i)
      dsimp at hn h
      simp only [← assoc, hn]
      simp only [assoc]
      rw [reassoc_of% (h i)]
    let H := fun i ↦ HomotopyCategory.homotopyOfEq _ _ (hi i)
    let hc (p : ℤ) : IsColimit (Cofan.mk ((∐ K).X p) fun i ↦ (Sigma.ι K i).f p) :=
      isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval C (ComplexShape.up ℤ) p) _ _
        (coproductIsCoproduct K)
    have ext' : ∀ (p : ℤ) {Z : C} (a b : (∐ K).X p ⟶ Z),
        (∀ i, (Sigma.ι K i).f p ≫ a = (Sigma.ι K i).f p ≫ b) → a = b :=
      fun p _ a b hab ↦ Cofan.IsColimit.hom_ext (hc p) a b hab
    let D (p q : ℤ) : (∐ K).X p ⟶ I.X q :=
      Cofan.IsColimit.desc (hc p) fun i ↦ (H i).hom p q
    have hD : ∀ p q i, (Sigma.ι K i).f p ≫ D p q = (H i).hom p q :=
      fun p q i ↦ Cofan.IsColimit.fac (hc p) _ i
    refine HomotopyCategory.eq_of_homotopy _ _
      { hom := D
        zero := fun p q hpq ↦ ext' p _ _ fun i ↦ by
          rw [hD, comp_zero]
          exact (H i).zero p q hpq
        comm := fun p ↦ ext' p _ _ fun i ↦ ?_ }
    have := (H i).comm p
    simp only [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p by simp), HomologicalComplex.comp_f,
      Preadditive.comp_add] at this ⊢
    rw [HomologicalComplex.Hom.comm_assoc, hD, reassoc_of% (hD p (p - 1) i)]
    exact this

instance hasCoproducts_derivedCategory : HasCoproducts.{w} (DerivedCategory C) := fun ι ↦ by
  refine ⟨fun F ↦ ?_⟩
  have e : Discrete.functor (fun i ↦ Q.objPreimage (F.obj ⟨i⟩)) ⋙ Q ≅ F :=
    Discrete.natIso fun i ↦ Q.objObjPreimageIso _
  exact hasColimit_of_iso e.symm

/-- Homology commutes with coproducts in the derived category. -/
instance preservesColimitsOfShape_homologyFunctor_discrete (ι : Type w) (n : ℤ) :
    PreservesColimitsOfShape (Discrete ι) (homologyFunctor C n) where
  preservesColimit {F} := by
    let G := Discrete.functor fun i ↦ Q.objPreimage (F.obj ⟨i⟩)
    have e : G ⋙ Q ≅ F := Discrete.natIso fun i ↦ Q.objObjPreimageIso _
    suffices PreservesColimit (G ⋙ Q) (homologyFunctor C n) from
      preservesColimit_of_iso_diagram _ e
    refine preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves Q (colimit.isColimit G)) ?_
    exact IsColimit.mapCoconeEquiv (homologyFunctorFactors C n).symm
      (isColimitOfPreserves (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
        (colimit.isColimit G))

/-- Each `le n` of the canonical t-structure is closed under coproducts. -/
theorem isLE_coproduct {ι : Type w} (X : ι → DerivedCategory C) (n : ℤ) (h : ∀ i, (X i).IsLE n) :
    (∐ X).IsLE n := by
  rw [isLE_iff]
  intro j hj
  refine IsZero.of_iso ?_ (PreservesCoproduct.iso (homologyFunctor C j) X)
  exact IsColimit.isZero_pt (colimit.isColimit _)
    (Functor.isZero _ fun ⟨i⟩ ↦ (isLE_iff _ _).1 (h i) j hj)

/-- Each `ge n` of the canonical t-structure is closed under coproducts. -/
theorem isGE_coproduct {ι : Type w} (X : ι → DerivedCategory C) (n : ℤ) (h : ∀ i, (X i).IsGE n) :
    (∐ X).IsGE n := by
  rw [isGE_iff]
  intro j hj
  refine IsZero.of_iso ?_ (PreservesCoproduct.iso (homologyFunctor C j) X)
  exact IsColimit.isZero_pt (colimit.isColimit _)
    (Functor.isZero _ fun ⟨i⟩ ↦ (isGE_iff _ _).1 (h i) j hj)

omit [IsGrothendieckAbelian.{w} C] in
/-- An object lying in every `ge n` is zero. -/
theorem isZero_of_forall_isGE (X : DerivedCategory C) (h : ∀ n, X.IsGE n) : IsZero X := by
  let K := Q.objPreimage X
  suffices IsZero (Q.obj K) from this.of_iso (Q.objObjPreimageIso X).symm
  have hK : ∀ i, K.ExactAt i := fun i ↦ by
    have : (Q.obj K).IsGE (i + 1) :=
      (have := h (i + 1); TStructure.t.isGE_of_iso (Q.objObjPreimageIso X).symm _)
    rw [isGE_Q_obj_iff, CochainComplex.isGE_iff] at this
    exact this i (by omega)
  have : QuasiIso (0 : K ⟶ 0) := by
    rw [quasiIso_iff]
    exact fun i ↦ (quasiIsoAt_iff_exactAt _ i (hK i)).2
      (HomologicalComplex.acyclic_of_isZero _ (isZero_zero _) i)
  exact (Q.map_isZero (isZero_zero (CochainComplex C ℤ))).of_iso (asIso (Q.map (0 : K ⟶ 0)))

end DerivedCategory
