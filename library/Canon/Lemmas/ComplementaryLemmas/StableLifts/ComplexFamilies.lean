import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.StableLift
import Canon.Lemmas.ComplementaryLemmas.StableLifts.FibrantComplexes
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Cocomplete
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.InfinityCat.DerivedRectification.InvertibleEdge
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.LocalizationProducts

/-!
# Lifts of functors of derived categories that come from functors of complexes

If the derived infinity-category of `A` is the localisation of the category of fibrant complexes at
the quasi-isomorphisms, then every functor of complexes that keeps quasi-isomorphisms gives a
functor of derived infinity-categories. The same holds for families of functors.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Nerve InfinityCat
  CobordismGeneral.Localisation FurtherTheory.DerivedInfinityCategory

universe w w' w'' t

noncomputable section

namespace ComplementaryLemmas.StableLift

variable {A B : Type (t + 1)} [Category.{t} A] [Abelian A] [HasDerivedCategory.{w} A]
  [Category.{t} B] [Abelian B] [HasDerivedCategory.{w'} B] {I : Type t} [SmallCategory I]
  (Γ : I ⥤ CochainComplex A ℤ ⥤ CochainComplex B ℤ)

/-- A family of functors of complexes, on the fibrant complexes. -/
def fibrantFamily (R : CochainComplex B ℤ ⥤ (IsFibrantComplex B).FullSubcategory) :
    AsSmall.{t + 1} I ⥤ (IsFibrantComplex A).FullSubcategory ⥤
      (IsFibrantComplex B).FullSubcategory :=
  AsSmall.down ⋙ Γ ⋙ (Functor.whiskeringLeft _ _ _).obj
    ((IsFibrantComplex A).ι ⋙ (ChainComplex.cochainComplexEquivalence A).functor) ⋙
      (Functor.whiskeringRight _ _ _).obj R

variable {Γ} {G : I ⥤ DerivedCategory A ⥤ DerivedCategory B}
  (e : Γ ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q ≅
    G ⋙ (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q)

/-- A composite of functors that come from functors of complexes. -/
def compComplexIso {C : Type (t + 1)} [Category.{t} C] [Abelian C] [HasDerivedCategory.{w''} C]
    {ρ : CochainComplex B ℤ ⥤ CochainComplex C ℤ} {P : DerivedCategory B ⥤ DerivedCategory C}
    (κ : ρ ⋙ DerivedCategory.Q ≅ DerivedCategory.Q ⋙ P) :
    (Γ ⋙ (Functor.whiskeringRight _ _ _).obj ρ) ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q ≅
      (G ⋙ (Functor.whiskeringRight _ _ _).obj P) ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q :=
  Functor.isoWhiskerLeft Γ ((Functor.whiskeringRight _ _ _).mapIso κ) ≪≫
    Functor.isoWhiskerRight e ((Functor.whiskeringRight _ _ _).obj P)

/-- The functors of fibrant complexes, in the derived categories. -/
def fibrantFamilyIso {R : CochainComplex B ℤ ⥤ (IsFibrantComplex B).FullSubcategory}
    (ρ : R ⋙ fibrantToDerived B ≅ DerivedCategory.Q) :
    Functor.uncurry.obj (fibrantFamily Γ R) ⋙ fibrantToDerived B ≅
      AsSmall.down.prod (fibrantToDerived A) ⋙ Functor.uncurry.obj G :=
  let E := (ChainComplex.cochainComplexEquivalence A).functor
  NatIso.ofComponents (fun x => ρ.app ((Γ.obj (AsSmall.down.obj x.1)).obj (E.obj x.2.obj)) ≪≫
    (e.app (AsSmall.down.obj x.1)).app (E.obj x.2.obj)) fun {x y} f => by
    let a := (Γ.map (AsSmall.down.map f.1)).app (E.obj x.2.obj)
    let b := (Γ.obj (AsSmall.down.obj y.1)).map (E.map f.2.hom)
    have h₁ : (fibrantToDerived B).map (R.map a ≫ R.map b) ≫ ρ.hom.app _ =
        ρ.hom.app _ ≫ DerivedCategory.Q.map a ≫ DerivedCategory.Q.map b := by
      rw [← R.map_comp, ← Functor.map_comp]
      exact ρ.hom.naturality (a ≫ b)
    have h₂ : DerivedCategory.Q.map b ≫ (e.hom.app _).app _ =
        (e.hom.app _).app _ ≫ (G.obj _).map (DerivedCategory.Q.map (E.map f.2.hom)) :=
      (e.hom.app (AsSmall.down.obj y.1)).naturality (E.map f.2.hom)
    have h₃ : DerivedCategory.Q.map a ≫ (e.hom.app _).app _ =
        (e.hom.app _).app _ ≫ (G.map (AsSmall.down.map f.1)).app _ :=
      congr_app (e.hom.naturality (AsSmall.down.map f.1)) (E.obj x.2.obj)
    calc (fibrantToDerived B).map (R.map a ≫ R.map b) ≫ ρ.hom.app _ ≫ (e.hom.app _).app _
        = ρ.hom.app _ ≫ DerivedCategory.Q.map a ≫ DerivedCategory.Q.map b ≫
            (e.hom.app _).app _ := by rw [reassoc_of% h₁]
      _ = (ρ.hom.app _ ≫ (e.hom.app _).app _) ≫ (G.map (AsSmall.down.map f.1)).app _ ≫
            (G.obj _).map (DerivedCategory.Q.map (E.map f.2.hom)) := by
          rw [h₂, reassoc_of% h₃, Category.assoc]

include e in
/-- The functors of fibrant complexes keep quasi-isomorphisms. -/
theorem isInvertibleEdge_fibrantFamily
    {R : CochainComplex B ℤ ⥤ (IsFibrantComplex B).FullSubcategory}
    (ρ : R ⋙ fibrantToDerived B ≅ DerivedCategory.Q) (i : AsSmall.{t + 1} I)
    {a : (nerve (IsFibrantComplex A).FullSubcategory) _⦋1⦌}
    (ha : QuasiIso (a : ComposableArrows (IsFibrantComplex A).FullSubcategory 1).hom.hom) :
    (derivedInfinityCategory B).IsInvertibleEdge
      ((nerveFamily (fibrantFamily Γ R) ≫ derivedOfFibrant B).app _
        (a, (nerve (AsSmall.{t + 1} I)).σ 0 (nerveEquiv.symm i))) := by
  let f := (a : ComposableArrows (IsFibrantComplex A).FullSubcategory 1).hom
  have h₀ : IsIso ((fibrantToDerived A).map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    ((quasiIso_cochainComplexEquivalence_functor_map_iff _).2 ha)
  have h₁ : IsIso ((AsSmall.down.prod (fibrantToDerived A)).map (X := (i, _)) (Y := (i, _))
      (𝟙 i, f)) := (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (AsSmall.down.map (𝟙 i))), h₀⟩
  have h := (NatIso.isIso_map_iff (fibrantFamilyIso e ρ) (X := (i, _)) (Y := (i, _)) (𝟙 i, f)).2
    (inferInstanceAs (IsIso ((Functor.uncurry.obj G).map
      ((AsSmall.down.prod (fibrantToDerived A)).map (X := (i, _)) (Y := (i, _)) (𝟙 i, f)))))
  rw [σ_zero_nerveEquiv_symm]
  exact @DerivedRectification.isInvertibleEdge_of_value _ _ _ _ _
    ((ChainComplex.cochainComplexEquivalence B).functor.map _)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 h) rfl

variable [IsGrothendieckAbelian.{t} A] [IsGrothendieckAbelian.{t} B]
  (hA : IsLocalizationAt (nerveEdges ((HomologicalComplex.quasiIso A
    (ComplexShape.down ℤ)).inverseImage (IsFibrantComplex A).ι)) (derivedOfFibrant A))

include e hA in
/-- **A family of functors of derived categories that comes from functors of complexes has a
lift.** -/
theorem nonempty_stableLift : Nonempty (StableLift.{t + 1} G) := by
  obtain ⟨R, ⟨ρ⟩⟩ := exists_fibrant_iso B
  let M := nerve (AsSmall.{t + 1} I)
  let N := nerve (IsFibrantComplex A).FullSubcategory
  have : Quasicategory (derivedInfinityCategory A ⊗ M) := quasicategory_tensorObj _ _
  have : Quasicategory (N ⊗ M) := quasicategory_tensorObj _ _
  obtain ⟨fam, hfam⟩ := exists_extension (isLocalizationAt_whiskerRight (B := M) hA) inferInstance
    (nerveFamily (fibrantFamily Γ R) ≫ derivedOfFibrant B) fun _ ⟨b, a, ha, hab⟩ => by
      obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective b
      exact hab ▸ isInvertibleEdge_fibrantFamily e ρ i ha
  obtain ⟨α⟩ := (areNaturallyEquivalent_of_natEquiv hfam).nonempty_iso_hoFunctor
  have : (DerivedHo.toDerived A).IsEquivalence := DerivedHo.isEquivalence_toDerived.{_, t}
  have : (DerivedHo.toDerived B).IsEquivalence := DerivedHo.isEquivalence_toDerived.{_, t}
  let K := (hoFunctor.map (derivedOfFibrant A ▷ M)).toFunctor
  have := full_hoFunctor_derivedOfFibrant A M
  have := essSurj_hoFunctor_derivedOfFibrant A M
  have comp {X Y Z : SSet.{t + 1}} (f : X ⟶ Y) (g : Y ⟶ Z) : (hoFunctor.map f).toFunctor ⋙
      (hoFunctor.map g).toFunctor ≅ (hoFunctor.map (f ≫ g)).toFunctor :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)).symm
  let P := Functor.prod' ((hoFunctor.map (snd N M)).toFunctor ⋙ hoNerve (AsSmall.{t + 1} I))
    ((hoFunctor.map (fst N M)).toFunctor ⋙ hoNerve _)
  have e₀ : K ⋙ (hoFunctor.map fam).toFunctor ⋙ DerivedHo.toDerived B ≅
      P ⋙ AsSmall.down.prod (fibrantToDerived A) ⋙ Functor.uncurry.obj G :=
    Functor.isoWhiskerRight (comp _ _ ≪≫ α ≪≫ (comp _ _).symm) (DerivedHo.toDerived B) ≪≫
      Functor.isoWhiskerLeft (hoFunctor.map (nerveFamily (fibrantFamily Γ R))).toFunctor
        (hoDerivedOfFibrantIso B) ≪≫ Functor.isoWhiskerRight
          (hoNerveFamilyIso (fibrantFamily Γ R)) (fibrantToDerived B) ≪≫
            Functor.isoWhiskerLeft P (fibrantFamilyIso e ρ)
  have e₁ : K ⋙ (hoFunctor.map (fst (derivedInfinityCategory A) M)).toFunctor ⋙
      DerivedHo.toDerived A ≅ (hoFunctor.map (fst N M)).toFunctor ⋙ hoNerve _ ⋙
        fibrantToDerived A :=
    Functor.isoWhiskerRight (comp _ _ ≪≫ eqToIso (by rw [whiskerRight_fst]) ≪≫ (comp _ _).symm)
      (DerivedHo.toDerived A) ≪≫ Functor.isoWhiskerLeft _ (hoDerivedOfFibrantIso A)
  let S := (nerveAdjunction.counit.app (Cat.of (AsSmall.{t + 1} I))).toFunctor ⋙ AsSmall.down
  have e₂ : K ⋙ (hoFunctor.map (snd (derivedInfinityCategory A) M)).toFunctor ≅
      (hoFunctor.map (snd N M)).toFunctor := comp _ _ ≪≫ eqToIso (by rw [whiskerRight_snd])
  have e₃ : K ⋙ (hoFunctor.map (snd (derivedInfinityCategory A) M)).toFunctor ⋙ S ≅
      (hoFunctor.map (snd N M)).toFunctor ⋙ hoNerve _ ⋙ AsSmall.down :=
    Functor.isoWhiskerRight e₂ S ≪≫ Functor.isoWhiskerLeft (hoFunctor.map (snd N M)).toFunctor
      (Functor.isoWhiskerRight (eqToIso (counit_toFunctor (AsSmall.{t + 1} I))) AsSmall.down)
  have e₄ : K ⋙ Functor.prod' ((hoFunctor.map (snd _ _)).toFunctor ⋙ S)
      ((hoFunctor.map (fst _ _)).toFunctor ⋙ DerivedHo.toDerived A) ≅
        P ⋙ AsSmall.down.prod (fibrantToDerived A) :=
    NatIso.ofComponents (fun x => Iso.prod (e₃.app x) (e₁.app x)) fun f =>
      Prod.ext (e₃.hom.naturality f) (e₁.hom.naturality f)
  exact ⟨{ source := derivedInfinityCategory A
           target := derivedInfinityCategory B
           isStable_source := isStableCategory_derivedInfinityCategory _
           isStable_target := isStableCategory_derivedInfinityCategory _
           hasSmallColimits := fun K hK => isCocomplete_derivedInfinityCategory.{t} _ K fun n =>
             have := hK n; small_lift.{_, t, 0} _
           sourceEquiv := (DerivedHo.toDerived A).asEquivalence
           targetEquiv := (DerivedHo.toDerived B).asEquivalence
           family := fam
           iso := (nonempty_iso_of_comp K
            (e₀ ≪≫ Functor.isoWhiskerRight e₄.symm (Functor.uncurry.obj G) :)).some }⟩

end ComplementaryLemmas.StableLift
