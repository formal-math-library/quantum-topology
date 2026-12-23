import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.IsoOnBounded
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Invertibility of the derived unit

For an exact functor `F` with right adjoint `G` whose unit is invertible, the unit of the
adjunction on derived categories is invertible on bounded objects as soon as every value of `F`
has a K-injective resolution which `G` keeps a resolution: then `F` is fully faithful there.

## Main results

* `CategoryTheory.Adjunction.isIso_unit_app_of_isIso`: it is enough that some natural
  transformation `𝟭 ⟶ RL` is invertible at the object.
* `CategoryTheory.Adjunction.isIso_unit_app_mapDerivedCategory`
* `CategoryTheory.Adjunction.bijective_map_of_isIso_unit_app`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits

namespace CategoryTheory.Adjunction

/-- The unit at `X` is invertible once some natural transformation `𝟭 ⟶ RL` is invertible at
`X`. -/
theorem isIso_unit_app_of_isIso {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (τ : 𝟭 C ⟶ L ⋙ R) (X : C) [IsIso (τ.app X)] : IsIso (adj.unit.app X) := by
  let s : R.obj (L.obj X) ⟶ X :=
    R.map (L.map (τ.app X)) ≫ R.map (adj.counit.app (L.obj X)) ≫ inv (τ.app X)
  have h₁ : adj.unit.app X ≫ s = 𝟙 X := by
    have hτ := adj.unit.naturality (τ.app X)
    dsimp at hτ
    simp only [s]
    erw [← reassoc_of% hτ]
    simp
  let u : X ⟶ X := τ.app X ≫ s
  have h₂ : u ≫ adj.unit.app X ≫ inv (τ.app X) = 𝟙 X := by
    have hη : u ≫ adj.unit.app X = adj.unit.app X ≫ R.map (L.map u) := adj.unit.naturality u
    have hτ : R.map (L.map u) ≫ inv (τ.app X) = inv (τ.app X) ≫ u := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
      exact (τ.naturality u).symm
    rw [← Category.assoc, hη, Category.assoc, hτ, IsIso.inv_hom_id_assoc, h₁]
  have h₃ : (adj.unit.app X ≫ inv (τ.app X)) ≫ u = 𝟙 X := by
    rw [Category.assoc, IsIso.inv_hom_id_assoc, h₁]
  have : IsIso (adj.unit.app X ≫ inv (τ.app X)) := ⟨u, h₃, h₂⟩
  exact IsIso.of_isIso_comp_right (adj.unit.app X) (inv (τ.app X))

/-- The left adjoint is bijective on maps out of an object into one where the unit is invertible. -/
theorem bijective_map_of_isIso_unit_app {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) (X Y : C) [IsIso (adj.unit.app Y)] :
    Function.Bijective (fun f : X ⟶ Y => L.map f) := by
  have h : (fun f : X ⟶ Y => L.map f) =
      (adj.homEquiv X (L.obj Y)).symm ∘ fun f => f ≫ adj.unit.app Y := funext fun f => by
    simp [Adjunction.homEquiv_counit]
  rw [h]
  exact (adj.homEquiv X (L.obj Y)).symm.bijective.comp
    ⟨fun f g hfg => (cancel_mono (adj.unit.app Y)).1 hfg,
      fun g => ⟨g ≫ inv (adj.unit.app Y), by simp⟩⟩

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [(DerivedCategory.Qh (C := D)).IsLeftAdjoint]

/-- The map from a complex to the derived `G` of its image under `F`. -/
def toDerivedRightLeft : DerivedCategory.Q ⟶
    DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ DerivedCategory.kInjectiveDerived G :=
  Functor.whiskerRight adj.mapComplexes.unit DerivedCategory.Q ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (DerivedCategory.toKInjectiveDerived G) ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight F.mapDerivedCategoryFactors.inv _ ≫ (Functor.associator _ _ _).hom

variable [IsIso adj.unit]
  (hres : ∀ M : C, ∃ (I : CochainComplex D ℤ)
    (ε : (CochainComplex.singleFunctor D 0).obj (F.obj M) ⟶ I),
    I.IsKInjective ∧ QuasiIso ε ∧ QuasiIso ((G.mapHomologicalComplex _).map ε))

include hres in
theorem isIso_toDerivedRightLeft_app_single (n : ℤ) (M : C) :
    IsIso (adj.toDerivedRightLeft.app ((CochainComplex.singleFunctor C n).obj M)) := by
  have h₁ : IsIso (DerivedCategory.Q.map
      (adj.mapComplexes.unit.app ((CochainComplex.singleFunctor C n).obj M))) := by
    have : ∀ i, IsIso
        ((adj.mapComplexes.unit.app ((CochainComplex.singleFunctor C n).obj M)).f i) :=
      fun i => inferInstanceAs (IsIso (adj.unit.app _))
    have := HomologicalComplex.Hom.isIso_of_components
      (adj.mapComplexes.unit.app ((CochainComplex.singleFunctor C n).obj M))
    infer_instance
  have h₂ : IsIso ((DerivedCategory.toKInjectiveDerived G).app
      ((F.mapHomologicalComplex _).obj ((CochainComplex.singleFunctor C n).obj M))) := by
    obtain ⟨I, ε, hI, hε, hGε⟩ := hres M
    let e : ((CochainComplex.singleFunctor D 0).obj (F.obj M))⟦-n⟧ ≅
        (F.mapHomologicalComplex _).obj ((CochainComplex.singleFunctor C n).obj M) :=
      ((CochainComplex.singleFunctors D).shiftIso (-n) n 0 (by omega)).app (F.obj M) ≪≫
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app M).symm
    let εn := (shiftFunctor (CochainComplex D ℤ) (-n)).map ε
    let f := e.inv ≫ εn
    have : IsIso ((DerivedCategory.toKInjectiveDerived G).app (I⟦-n⟧)) :=
      DerivedCategory.isIso_toKInjectiveDerived_app_of_isKInjective G _
    have hGs : QuasiIso ((G.mapHomologicalComplex _).map εn) :=
      quasiIso_of_arrow_mk_iso
        ((shiftFunctor (CochainComplex C ℤ) (-n)).map ((G.mapHomologicalComplex _).map ε))
        ((G.mapHomologicalComplex _).map εn)
        (Arrow.isoMk (((G.mapHomologicalComplex _).commShiftIso (-n)).app _).symm
          (((G.mapHomologicalComplex _).commShiftIso (-n)).app _).symm
          (((G.mapHomologicalComplex _).commShiftIso (-n)).inv.naturality ε).symm)
    have : IsIso ((G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map f) := by
      rw [Functor.comp_map, Functor.map_comp, Functor.map_comp]
      infer_instance
    have : IsIso ((DerivedCategory.Q ⋙ DerivedCategory.kInjectiveDerived G).map f) := by
      rw [Functor.comp_map, Functor.map_comp, Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_fac_right
      ((DerivedCategory.toKInjectiveDerived G).naturality f).symm
  dsimp [toDerivedRightLeft]
  infer_instance

include hres in
/-- **The derived unit is invertible on bounded objects.** -/
theorem isIso_unit_app_mapDerivedCategory (X : DerivedCategory C)
    (hX : DerivedCategory.TStructure.t.bounded X) :
    IsIso (adj.mapDerivedCategory.unit.app X) := by
  let RG := DerivedCategory.kInjectiveDerived G
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ RG) (F.mapDerivedCategory ⋙ RG) := ⟨Iso.refl _⟩
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) DerivedCategory.Q
      (𝟭 (DerivedCategory C)) := ⟨Functor.rightUnitor _⟩
  let τ : 𝟭 (DerivedCategory C) ⟶ F.mapDerivedCategory ⋙ RG :=
    Localization.liftNatTrans DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) DerivedCategory.Q
      (DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ RG) _ _ adj.toDerivedRightLeft
  let : RG.CommShift ℤ := adj.mapDerivedCategory.rightAdjointCommShift ℤ
  have : adj.mapDerivedCategory.CommShift ℤ := adj.mapDerivedCategory.commShift_of_leftAdjoint ℤ
  have : RG.IsTriangulated := adj.mapDerivedCategory.isTriangulated_rightAdjoint
  have := DerivedCategory.isIso_app_of_boundedHomologyIn τ ⊤ (fun n M _ => by
    rw [NatTrans.isIso_app_iff_of_iso τ ((DerivedCategory.singleFunctorIsoCompQ C n).app M)]
    have := adj.isIso_toDerivedRightLeft_app_single hres n M
    simp only [τ, Functor.comp_obj, Localization.liftNatTrans_app]
    infer_instance) X ⟨hX, fun _ => trivial⟩
  exact adj.mapDerivedCategory.isIso_unit_app_of_isIso τ X

end CategoryTheory.Adjunction
