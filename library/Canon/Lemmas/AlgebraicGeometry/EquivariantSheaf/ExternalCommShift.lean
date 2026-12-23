/-
The shifts of external products and transforms with one object fixed.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleExternal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural
import Canon.Lemmas.CategoryTheory.LocalizationShiftBifunctor
import Canon.Lemmas.Algebra.Homology.TotalisationAdditive

/-!
# The shifts of external products and transforms with one object fixed

With the second complex fixed the derived external product is the derived totalisation of the
external products with that complex, compatibly with shifts and with the shift isomorphism that is
natural in both variables.  Hence the shift isomorphisms of external products, tensor products and
transforms with a fixed object are natural in that object.

## Main results

* `GradedRingDiagram.derivedExternalRightTotalIso`, commuting with shifts
* `GradedRingDiagram.derivedExternalProduct_flip_commShiftIso_hom_app`
* `GradedRingDiagram.commShift_derivedExternalProduct_flip_map`, `commShift_fourierMukai_map`
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace CategoryTheory.Functor

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ X₁ : C₁, (F.obj X₁).Additive]
  [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  (Φ : C₁ ⥤ CochainComplex D ℤ) [Φ.Additive] (L : CochainComplex C₂ ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- A totalisation isomorphic to the bicomplexes of a bifunctor with one complex fixed carries
shifts to the shift isomorphism of their total complexes. -/
theorem totalisation_shift_bifunctor
    (e : Φ.mapHomologicalComplex (up ℤ) ⟶
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).flip.obj L)
    (K : CochainComplex C₁ ℤ) (s : ℤ)
    (he : ∀ p q, ((e.app (K⟦s⟧)).f p).f q = ((e.app K).f (p + s)).f q) :
    ((HomologicalComplex₂.totalisation Φ).commShiftIso s).hom.app K ≫
        (HomologicalComplex₂.total.map (e.app K) (up ℤ))⟦s⟧' =
      HomologicalComplex₂.total.map (e.app (K⟦s⟧)) (up ℤ) ≫
        ((mapBifunctorTotalShiftLeftIso F s).hom.app K).app L := by
  refine HomologicalComplex.hom_ext _ _ fun n =>
    HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
  simp [Functor.commShiftIso_comp_hom_app, mapBifunctorTotalShiftLeftIso,
    mapBifunctorHomologicalComplexShiftLeftIso, HomologicalComplex₂.totalFunctorShiftIso]
  erw [HomologicalComplex₂.ι_totalShift₁Iso_hom_f_assoc _ s p q n h (p + s) rfl (n + s) rfl,
    HomologicalComplex₂.ι_totalShift₁Iso_hom_f _ s p q n h (p + s) rfl (n + s) rfl]
  simp [HomologicalComplex₂.shiftFunctor₁XXIso, CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq, he]
  exact congrArg (_ ≫ ·) (id_comp _).symm

end CategoryTheory.Functor

namespace AlgebraicGeometry.GradedRingDiagram

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

section Products

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q)

/-- **The external product with a fixed complex is a derived totalisation.** -/
def derivedExternalRightTotalIso (L : CochainComplex Y.Modules ℤ) :
    HomologicalComplex₂.derivedTotalisation (externalRight (X := X) L)
        (isInvertedBy_externalRight X Y L) ≅
      (derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L) :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (up ℤ))
      ((externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q)
      ((derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L)) :=
    ⟨derivedExternalProductFlipIso X L⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (up ℤ))
    (HomologicalComplex₂.totalisation (externalRight L) ⋙ DerivedCategory.Q)
    ((externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (externalRightIso L) DerivedCategory.Q)

/-- The comparison of the totalisation with the external product respects the natural shift
isomorphism. -/
theorem derivedExternalRightTotalIso_shift (L : CochainComplex Y.Modules ℤ)
    (A : DerivedCategory X.Modules) (s : ℤ) :
    ((HomologicalComplex₂.derivedTotalisation (externalRight (X := X) L)
          (isInvertedBy_externalRight X Y L)).commShiftIso s).hom.app A ≫
        ((derivedExternalRightTotalIso X Y L).hom.app A)⟦s⟧' =
      (derivedExternalRightTotalIso X Y L).hom.app (A⟦s⟧) ≫
        ((derivedExternalProductShiftLeftIso X Y s).hom.app A).app (DerivedCategory.Q.obj L) :=
  Functor.localisedShift_compatibility (HomologicalComplex.quasiIso X.Modules (up ℤ))
    (HomologicalComplex₂.derivedTotalisationFactors (externalRight (X := X) L)
      (isInvertedBy_externalRight X Y L))
    (externalRightIso L).hom (externalTotalShiftLeftIso X Y s).hom
    (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedExternalProduct X Y))
    (fun K => Functor.totalisation_shift_bifunctor (externalProduct X Y) (externalRight (X := X) L)
      L (NatIso.ofComponents
        (fun K => HomologicalComplex.Hom.isoOfComponents
          (fun i => HomologicalComplex.Hom.isoOfComponents (fun j => Iso.refl _)))
        (fun f => HomologicalComplex.hom_ext _ _ fun i => HomologicalComplex.hom_ext _ _ fun j =>
          (Category.comp_id _).trans (Category.id_comp _).symm)).hom K s fun _ _ => rfl)
    (derivedExternalProductShiftLeftIso X Y s).hom
    (fun K => by
      rw [derivedExternalProductShiftLeftIso]
      dsimp only [Localization.lift₂NatIso, Iso.refl_hom]
      rw [Localization.lift₂NatTrans_app_app]
      dsimp [derivedExternalProductShiftLeftLiftIso, Functor.whiskeringLeft₂CommIso,
        Localization.Lifting₂.iso]
      simp
      rfl)
    (derivedExternalRightTotalIso X Y L).hom
    (fun K =>
      letI : Localization.Lifting DerivedCategory.Q
          (HomologicalComplex.quasiIso X.Modules (up ℤ))
          ((externalTotal X Y).flip.obj L ⋙ DerivedCategory.Q)
          ((derivedExternalProduct X Y).flip.obj (DerivedCategory.Q.obj L)) :=
        ⟨derivedExternalProductFlipIso X L⟩
      Localization.liftNatTrans_app ..)
    A

/-- **The shift isomorphism with a fixed object is the one natural in both variables.** -/
theorem derivedExternalProduct_flip_commShiftIso_hom_app (B : DerivedCategory Y.Modules)
    (A : DerivedCategory X.Modules) (s : ℤ) :
    (((derivedExternalProduct X Y).flip.obj B).commShiftIso s).hom.app A =
      ((derivedExternalProductShiftLeftIso X Y s).hom.app A).app B :=
  Functor.ofIso_commShiftIso_hom_app_eq
    (derivedExternalRightTotalIso X Y (DerivedCategory.Q.objPreimage B))
    (DerivedCategory.Q.objObjPreimageIso B) (derivedExternalProductShiftLeftIso X Y s).hom
    (fun M => derivedExternalRightTotalIso_shift X Y _ M s) A

/-- **External products with a morphism commute with shifts.** -/
theorem commShift_derivedExternalProduct_flip_map {B B' : DerivedCategory Y.Modules}
    (g : B ⟶ B') : NatTrans.CommShift ((derivedExternalProduct X Y).flip.map g) ℤ where
  shift_comm s := by
    ext A
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      derivedExternalProduct_flip_commShiftIso_hom_app]
    exact (((derivedExternalProductShiftLeftIso X Y s).hom.app A).naturality g).symm

/-- The comparison of the totalisation with the external product commutes with shifts. -/
theorem commShift_derivedExternalRightTotalIso (L : CochainComplex Y.Modules ℤ) :
    NatTrans.CommShift (derivedExternalRightTotalIso X Y L).hom ℤ where
  shift_comm s := by
    ext A
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      derivedExternalProduct_flip_commShiftIso_hom_app]
    exact derivedExternalRightTotalIso_shift X Y L A s

/-- Tensor products with a morphism commute with shifts. -/
theorem commShift_derivedTensor_flip_map {B B' : DerivedCategory X.Modules} (g : B ⟶ B') :
    NatTrans.CommShift ((derivedTensor X).flip.map g) ℤ :=
  haveI := commShift_derivedExternalProduct_flip_map X X g
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight
    ((derivedExternalProduct X X).flip.map g) (derivedPullback (Map.diagonal X))) ℤ)

end Products

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- **Transforms of morphisms of kernels commute with shifts.** -/
theorem commShift_fourierMukai_map {K K' : DerivedCategory (X.prod Y).Modules} (g : K ⟶ K') :
    NatTrans.CommShift ((fourierMukai X Y).map g) ℤ := by
  have := commShift_derivedTensor_flip_map (X.prod Y) g
  exact inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (derivedPullback (Map.fst X Y))
    (Functor.whiskerRight ((derivedTensor (X.prod Y)).flip.map g)
      (derivedPushforwardSnd X Y))) ℤ)

end Transform

end AlgebraicGeometry.GradedRingDiagram

end
