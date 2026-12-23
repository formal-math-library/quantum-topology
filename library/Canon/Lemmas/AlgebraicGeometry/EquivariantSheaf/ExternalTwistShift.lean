/-
Twists of the first variable of external products and shifts of the second.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalShiftRight
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistDerivedTensor

/-!
# A twist of the first object and a shift of the second

A twist of the first object and a shift of the second come out of the derived external product in
either order, up to the isomorphism by which twists commute with shifts.

## Main results

* `CategoryTheory.Functor.mapBifunctorTotalTransportLeftIso_exchange`
* `AlgebraicGeometry.GradedRingDiagram.derivedExternalProductTwistLeftIso`
* `AlgebraicGeometry.GradedRingDiagram.derivedExternalProductTwistShiftIso_exchange`
-/

open CategoryTheory ComplexShape Limits

noncomputable section

namespace CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {G₁ : C₁ ⥤ C₁} [G₁.Additive] {G₂ : C₂ ⥤ C₂} [G₂.Additive] {H : D ⥤ D} [H.Additive]
  (e : G₁ ⋙ F ⋙ (whiskeringLeft _ _ _).obj G₂ ≅ F ⋙ (whiskeringRight _ _ _).obj H)
  (z : G₂ ≅ 𝟭 C₂) [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]

/-- Total complexes of bifunctors transported in the first variable, when the functor of the second
is the identity up to `z`. -/
def mapBifunctorTotalTransportLeftIso :
    G₁.mapHomologicalComplex (up ℤ) ⋙
        (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ≅
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ⋙
        (whiskeringRight _ _ _).obj (H.mapHomologicalComplex (up ℤ)) :=
  isoWhiskerLeft (G₁.mapHomologicalComplex (up ℤ) ⋙
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))))
    ((whiskeringLeft _ _ _).mapIso (NatIso.mapHomologicalComplex z (up ℤ) ≪≫
      mapHomologicalComplexIdIso C₂ (up ℤ))).symm ≪≫
    mapBifunctorTotalTransportIso e

set_option backward.isDefEq.respectTransparency false in
/-- On the summands it is `e` after the inverse of `z`. -/
@[reassoc]
theorem ι_mapBifunctorTotalTransportLeftIso_hom (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
    (p q n : ℤ) (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, q) = n) :
    HomologicalComplex₂.ιTotal
        (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
          ((G₁.mapHomologicalComplex (up ℤ)).obj K)).obj L) (up ℤ) p q n h ≫
        (((mapBifunctorTotalTransportLeftIso e z).hom.app K).app L).f n =
      (F.obj (G₁.obj (K.X p))).map (z.inv.app (L.X q)) ≫ (e.hom.app (K.X p)).app (L.X q) ≫
        H.map (HomologicalComplex₂.ιTotal
          (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L) (up ℤ) p q n h) := by
  simp [mapBifunctorTotalTransportLeftIso, mapBifunctorTotalTransportIso, totalFunctorMapIso,
    mapBifunctorHomologicalComplexTransportIso, HomologicalComplex₂.mapTotalIso,
    HomologicalComplex₂.ι_totalMapComparison_f]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- **A twist of the first complex and a shift of the second come out in either order.** -/
theorem mapBifunctorTotalTransportLeftIso_exchange (y : ℤ) :
    ExchangesCommute (mapBifunctorTotalTransportLeftIso e z) (mapBifunctorTotalShiftRightIso F y)
      ((H.mapHomologicalComplex (up ℤ)).commShiftIso y) := by
  intro K L
  refine HomologicalComplex.hom_ext _ _ fun n => HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
  simp only [mapBifunctorTotalShiftRightIso, NatIso.ofComponents_hom_app]
  simp [ι_mapBifunctorTotalTransportLeftIso_hom_assoc, ι_mapBifunctorTotalTransportLeftIso_hom,
    Functor.mapHomologicalComplex_commShiftIso_eq,
    CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ h (q + y) (n + y) rfl rfl,
    HomologicalComplex.XIsoOfEq]
  erw [Category.comp_id, ← H.map_comp,
    CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ h (q + y) (n + y) rfl rfl]
  simp [HomologicalComplex.XIsoOfEq]
  erw [Functor.map_id, Functor.map_id, Category.id_comp, Functor.map_id, Category.id_comp]

end CategoryTheory.Functor

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)
  (m y : ℤ)

/-- The total external product of a twisted complex. -/
def externalTotalTwistLeftIso :
    (X.twist m).mapHomologicalComplex (up ℤ) ⋙ externalTotal X Y ≅
      externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj
        (((X.prod Y).twist m).mapHomologicalComplex (up ℤ)) :=
  Functor.isoWhiskerLeft ((X.twist m).mapHomologicalComplex (up ℤ) ⋙ externalTotal X Y)
    ((Functor.whiskeringLeft _ _ _).mapIso
      (NatIso.mapHomologicalComplex (twistZeroFunctorIso (X := Y)) (up ℤ) ≪≫
        Functor.mapHomologicalComplexIdIso Y.Modules (up ℤ))).symm ≪≫
    externalTotalTwistIso X Y (add_zero m)

/-- **A twist of the first complex and a shift of the second come out of the total external product
in either order.** -/
theorem externalTotalTwistShiftIso_exchange :
    Functor.ExchangesCommute (externalTotalTwistLeftIso X Y m) (externalTotalShiftRightIso X Y y)
      ((((X.prod Y).twist m).mapHomologicalComplex (up ℤ)).commShiftIso y) :=
  Functor.mapBifunctorTotalTransportLeftIso_exchange (externalProductTwistIso X Y (add_zero m))
    (twistZeroFunctorIso (X := Y)) y

/-- **The derived external product of a twisted first object.** -/
def derivedExternalProductTwistLeftIso :
    X.derivedTwist m ⋙ derivedExternalProduct X Y ≅
      derivedExternalProduct X Y ⋙
        (Functor.whiskeringRight _ _ _).obj ((X.prod Y).derivedTwist m) :=
  (Functor.isoWhiskerLeft (X.derivedTwist m ⋙ derivedExternalProduct X Y)
    ((Functor.whiskeringLeft _ _ _).mapIso (derivedTwistZeroIso Y))).symm ≪≫
    derivedExternalProductTwistIso X Y (add_zero m)

set_option backward.isDefEq.respectTransparency false in
/-- The twist by zero on the class of a complex is induced by that on complexes. -/
theorem derivedTwistZeroIso_inv_app (L : CochainComplex Y.Modules ℤ) :
    (derivedTwistZeroIso Y).inv.app (DerivedCategory.Q.obj L) ≫
        (Y.twist 0).mapDerivedCategoryFactors.hom.app L =
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (twistZeroFunctorIso (X := Y)) (up ℤ) ≪≫
        Functor.mapHomologicalComplexIdIso _ _).inv.app L) := by
  simp [derivedTwistZeroIso, CochainComplex.descendMapIso, CochainComplex.descendNatIso,
    CochainComplex.descendId, Localization.Lifting.iso, CochainComplex.descendFactors]

set_option backward.isDefEq.respectTransparency false in
/-- On the classes of complexes it is induced by that of the total complexes. -/
theorem derivedExternalProductTwistLeftIso_hom_app_app (K : CochainComplex X.Modules ℤ)
    (L : CochainComplex Y.Modules ℤ) :
    ((derivedExternalProductTwistLeftIso X Y m).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      ((Functor.whiskeringLeft₂CommIso (X.twist m).mapDerivedCategoryFactors.symm
        (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
          (HomologicalComplex.quasiIso X.Modules (up ℤ))
          (HomologicalComplex.quasiIso Y.Modules (up ℤ))
          (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
          (derivedExternalProduct X Y))
        (externalTotalTwistLeftIso X Y m)
        ((X.prod Y).twist m).mapDerivedCategoryFactors.symm).hom.app K).app L := by
  rw [derivedExternalProductTwistLeftIso, derivedExternalProductTwistIso]
  dsimp only [Localization.lift₂NatIso, Iso.refl_hom, Iso.trans_hom, NatTrans.comp_app]
  rw [Localization.lift₂NatTrans_app_app]
  dsimp [Localization.Lifting₂.iso, derivedExternalProductTwistLiftIso, Functor.exchangeLiftIso,
    Functor.whiskeringLeft₂CommIso, externalTotalTwistLeftIso]
  simp only [Functor.map_comp, Category.assoc, Category.comp_id]
  have hn := (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedExternalProduct X Y)).hom.app (((X.twist m).mapHomologicalComplex (up ℤ)).obj K)
    |>.naturality ((NatIso.mapHomologicalComplex (twistZeroFunctorIso (X := Y)) (up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso Y.Modules (up ℤ)).inv.app L)
  dsimp [Localization.Lifting₂.iso] at hn
  simp only [Functor.map_comp, Category.assoc] at hn
  erw [reassoc_of% ((X.derivedExternalProduct Y).map
    ((X.twist m).mapDerivedCategoryFactors.hom.app K)).naturality]
  rw [← Functor.map_comp_assoc, derivedTwistZeroIso_inv_app]
  dsimp
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn]

/-- **A twist of the first object and a shift of the second come out in either order.** -/
theorem derivedExternalProductTwistShiftIso_exchange (A : DerivedCategory X.Modules)
    (B : DerivedCategory Y.Modules) :
    ((derivedExternalProductTwistLeftIso X Y m).hom.app A).app (B⟦y⟧) ≫
        ((X.prod Y).derivedTwist m).map
          (((derivedExternalProductShiftRightIso X Y y).hom.app A).app B) ≫
          (((X.prod Y).derivedTwist m).commShiftIso y).hom.app
            (((derivedExternalProduct X Y).obj A).obj B) =
      ((derivedExternalProductShiftRightIso X Y y).hom.app ((X.derivedTwist m).obj A)).app B ≫
        (((derivedExternalProductTwistLeftIso X Y m).hom.app A).app B)⟦y⟧' :=
  Functor.whiskeringLeft₂_exchange _ _ _ _ _ _ _ _ _
    ((((X.prod Y).twist m).mapHomologicalComplex (up ℤ)).commShiftIso y)
    (((X.prod Y).derivedTwist m).commShiftIso y).hom
    (derivedExternalProductTwistLeftIso_hom_app_app X Y m)
    (derivedExternalProductShiftRightIso_hom_app_app X Y y)
    (fun Z => by
      have h := NatTrans.shift_app_comm ((X.prod Y).twist m).mapDerivedCategoryFactors.inv y Z
      simp [Functor.commShiftIso_comp_hom_app] at h ⊢
      exact h.symm)
    (externalTotalTwistShiftIso_exchange X Y m y)
    A B

end AlgebraicGeometry.GradedRingDiagram

end
