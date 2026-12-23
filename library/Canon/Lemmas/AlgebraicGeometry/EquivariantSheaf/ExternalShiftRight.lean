/-
Shifts of the second variable of derived external products and tensor products.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural
import Mathlib.Algebra.Homology.BifunctorShift

/-!
# Shifts of the second variable of external products

A shift of the second object comes out of the derived external product, naturally in both objects.
It commutes with a shift of the first object up to the sign of the product of the two numbers, so
strictly when one of them is even; here this is proved for the shift by two of the first object.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.derivedExternalProductShiftRightIso`
* `AlgebraicGeometry.GradedRingDiagram.derivedExternalProductShiftIso_exchange`
-/

open CategoryTheory ComplexShape Limits

noncomputable section

namespace CategoryTheory.Functor

section Lift

variable {A A' B B' D D' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* D] [Category* D'] {Q₁ : A ⥤ A'} {Q₂ : B ⥤ B'} {Q₃ : D ⥤ D'} {S : B ⥤ B} {S' : B' ⥤ B'}
  {T : D ⥤ D} {T' : D' ⥤ D'} {G : A ⥤ B ⥤ D} {G' : A' ⥤ B' ⥤ D'}

/-- A bifunctor lifted along three functors commutes with endofunctors of its second variable that
they respect, on the objects in their images. -/
def whiskeringLeft₂CommRightIso (a : S ⋙ Q₂ ≅ Q₂ ⋙ S')
    (l : (((whiskeringLeft₂ D').obj Q₁).obj Q₂).obj G' ≅ G ⋙ (whiskeringRight _ _ _).obj Q₃)
    (e : G ⋙ (whiskeringLeft _ _ _).obj S ≅ G ⋙ (whiskeringRight _ _ _).obj T)
    (b : T ⋙ Q₃ ≅ Q₃ ⋙ T') :
    (((whiskeringLeft₂ D').obj Q₁).obj Q₂).obj (G' ⋙ (whiskeringLeft _ _ _).obj S') ≅
      (((whiskeringLeft₂ D').obj Q₁).obj Q₂).obj (G' ⋙ (whiskeringRight _ _ _).obj T') :=
  isoWhiskerLeft (Q₁ ⋙ G') ((whiskeringLeft _ _ _).mapIso a.symm) ≪≫
    isoWhiskerRight l ((whiskeringLeft _ _ _).obj S) ≪≫
    isoWhiskerRight e ((whiskeringRight _ _ _).obj Q₃) ≪≫
    isoWhiskerLeft G ((whiskeringRight _ _ _).mapIso b) ≪≫
    isoWhiskerRight l.symm ((whiskeringRight _ _ _).obj T')

end Lift

section Commute

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] {G : A ⥤ B ⥤ D} {S₁ : A ⥤ A}
  {S₂ : B ⥤ B} {T₁ T₂ : D ⥤ D}

/-- Exchanges of `G` with endofunctors of its two variables commute up to `c`. -/
def ExchangesCommute (e₁ : S₁ ⋙ G ≅ G ⋙ (whiskeringRight _ _ _).obj T₁)
    (e₂ : G ⋙ (whiskeringLeft _ _ _).obj S₂ ≅ G ⋙ (whiskeringRight _ _ _).obj T₂)
    (c : T₂ ⋙ T₁ ≅ T₁ ⋙ T₂) : Prop :=
  ∀ K L, (e₁.hom.app K).app (S₂.obj L) ≫ T₁.map ((e₂.hom.app K).app L) ≫
      c.hom.app ((G.obj K).obj L) =
    (e₂.hom.app (S₁.obj K)).app L ≫ T₂.map ((e₁.hom.app K).app L)

end Commute

section Exchange

variable {A A' B B' D D' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* D] [Category* D'] {Q₁ : A ⥤ A'} {Q₂ : B ⥤ B'} {Q₃ : D ⥤ D'} {S₁ : A ⥤ A}
  {S₁' : A' ⥤ A'} {S₂ : B ⥤ B} {S₂' : B' ⥤ B'} {T₁ T₂ : D ⥤ D} {T₁' T₂' : D' ⥤ D'}
  {G : A ⥤ B ⥤ D} {G' : A' ⥤ B' ⥤ D'} [Q₁.EssSurj] [Q₂.EssSurj]

/-- **Exchanges with endofunctors of the two variables commute on a lifted bifunctor** when they
do before lifting. -/
theorem whiskeringLeft₂_exchange (a₁ : S₁ ⋙ Q₁ ≅ Q₁ ⋙ S₁') (a₂ : S₂ ⋙ Q₂ ≅ Q₂ ⋙ S₂')
    (b₁ : T₁ ⋙ Q₃ ≅ Q₃ ⋙ T₁') (b₂ : T₂ ⋙ Q₃ ≅ Q₃ ⋙ T₂')
    (l : (((whiskeringLeft₂ D').obj Q₁).obj Q₂).obj G' ≅ G ⋙ (whiskeringRight _ _ _).obj Q₃)
    (e₁ : S₁ ⋙ G ≅ G ⋙ (whiskeringRight _ _ _).obj T₁)
    (e₂ : G ⋙ (whiskeringLeft _ _ _).obj S₂ ≅ G ⋙ (whiskeringRight _ _ _).obj T₂)
    (t : S₁' ⋙ G' ⟶ G' ⋙ (whiskeringRight _ _ _).obj T₁')
    (r : G' ⋙ (whiskeringLeft _ _ _).obj S₂' ⟶ G' ⋙ (whiskeringRight _ _ _).obj T₂')
    (c : T₂ ⋙ T₁ ≅ T₁ ⋙ T₂) (c' : T₂' ⋙ T₁' ⟶ T₁' ⋙ T₂')
    (ht : ∀ K L, (t.app (Q₁.obj K)).app (Q₂.obj L) =
      ((whiskeringLeft₂CommIso a₁ l e₁ b₁).hom.app K).app L)
    (hr : ∀ K L, (r.app (Q₁.obj K)).app (Q₂.obj L) =
      ((whiskeringLeft₂CommRightIso a₂ l e₂ b₂).hom.app K).app L)
    (hc : ∀ Z, b₁.hom.app (T₂.obj Z) ≫ T₁'.map (b₂.hom.app Z) ≫ c'.app (Q₃.obj Z) =
      Q₃.map (c.hom.app Z) ≫ b₂.hom.app (T₁.obj Z) ≫ T₂'.map (b₁.hom.app Z))
    (he : ExchangesCommute e₁ e₂ c)
    (Y : A') (Z : B') :
    (t.app Y).app (S₂'.obj Z) ≫ T₁'.map ((r.app Y).app Z) ≫ c'.app ((G'.obj Y).obj Z) =
      (r.app (S₁'.obj Y)).app Z ≫ T₂'.map ((t.app Y).app Z) := by
  have hY : ∀ {Y Y' : A'} (f : Y ≅ Y') (Z : B'),
      ((t.app Y).app (S₂'.obj Z) ≫ T₁'.map ((r.app Y).app Z) ≫ c'.app ((G'.obj Y).obj Z) =
        (r.app (S₁'.obj Y)).app Z ≫ T₂'.map ((t.app Y).app Z)) →
      (t.app Y').app (S₂'.obj Z) ≫ T₁'.map ((r.app Y').app Z) ≫ c'.app ((G'.obj Y').obj Z) =
        (r.app (S₁'.obj Y')).app Z ≫ T₂'.map ((t.app Y').app Z) := by
    intro Y Y' f Z h
    have h₁ := NatTrans.congr_app (t.naturality f.hom) (S₂'.obj Z)
    have h₂ := congrArg T₁'.map (NatTrans.congr_app (r.naturality f.hom) Z)
    have h₃ := c'.naturality ((G'.map f.hom).app Z)
    have h₄ := NatTrans.congr_app (r.naturality (S₁'.map f.hom)) Z
    have h₅ := congrArg T₂'.map (NatTrans.congr_app (t.naturality f.hom) Z)
    dsimp at h₁ h₂ h₃ h₄ h₅
    simp only [Functor.map_comp] at h₂ h₅
    rw [← cancel_epi ((G'.map (S₁'.map f.hom)).app (S₂'.obj Z)), reassoc_of% h₁, reassoc_of% h₂,
      h₃, reassoc_of% h₄, h₅, reassoc_of% h]
  have hZ : ∀ (Y : A') {Z Z' : B'} (g : Z ≅ Z'),
      ((t.app Y).app (S₂'.obj Z) ≫ T₁'.map ((r.app Y).app Z) ≫ c'.app ((G'.obj Y).obj Z) =
        (r.app (S₁'.obj Y)).app Z ≫ T₂'.map ((t.app Y).app Z)) →
      (t.app Y).app (S₂'.obj Z') ≫ T₁'.map ((r.app Y).app Z') ≫ c'.app ((G'.obj Y).obj Z') =
        (r.app (S₁'.obj Y)).app Z' ≫ T₂'.map ((t.app Y).app Z') := by
    intro Y Z Z' g h
    have h₁ := (t.app Y).naturality (S₂'.map g.hom)
    have h₂ := congrArg T₁'.map ((r.app Y).naturality g.hom)
    have h₃ := c'.naturality ((G'.obj Y).map g.hom)
    have h₄ := (r.app (S₁'.obj Y)).naturality g.hom
    have h₅ := congrArg T₂'.map ((t.app Y).naturality g.hom)
    dsimp at h₁ h₂ h₃ h₄ h₅
    simp only [Functor.map_comp] at h₂ h₅
    rw [← cancel_epi ((G'.obj (S₁'.obj Y)).map (S₂'.map g.hom)), reassoc_of% h₁, reassoc_of% h₂,
      h₃, reassoc_of% h₄, h₅, reassoc_of% h]
  refine hY (Q₁.objObjPreimageIso Y) Z (hZ _ (Q₂.objObjPreimageIso Z) ?_)
  generalize Q₁.objPreimage Y = K
  generalize Q₂.objPreimage Z = L
  have n₁ := (t.app (Q₁.obj K)).naturality (a₂.hom.app L)
  have n₂ := NatTrans.congr_app (r.naturality (a₁.hom.app K)) (Q₂.obj L)
  dsimp at n₁ n₂
  rw [← cancel_epi ((G'.map (a₁.hom.app K)).app (S₂'.obj (Q₂.obj L))),
    ← cancel_epi ((G'.obj (Q₁.obj (S₁.obj K))).map (a₂.hom.app L))]
  have n₃ := (G'.map (a₁.hom.app K)).naturality (a₂.hom.app L)
  dsimp at n₃
  rw [reassoc_of% n₃, reassoc_of% n₁, ht, reassoc_of% n₂, hr, ht, hr]
  dsimp [whiskeringLeft₂CommIso, whiskeringLeft₂CommRightIso]
  have m₂ := b₁.hom.naturality ((e₂.hom.app K).app L)
  have m₃ := b₂.hom.naturality ((e₁.hom.app K).app L)
  have m₄ := c'.naturality ((l.inv.app K).app L)
  have hl₁ : (l.inv.app K).app (S₂.obj L) ≫ (l.hom.app K).app (S₂.obj L) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id_app]; rfl
  have he' := congrArg Q₃.map (he K L)
  have hcc := hc ((G.obj K).obj L)
  dsimp at m₂ m₃ m₄ he' hcc hl₁ ⊢
  simp only [Functor.map_comp, Category.assoc] at he' hcc ⊢
  have hi₁ : ∀ {W : B'}, (G'.map (a₁.hom.app K)).app W ≫ (G'.map (a₁.inv.app K)).app W = 𝟙 _ := by
    intro W
    rw [← NatTrans.comp_app, ← G'.map_comp, Iso.hom_inv_id_app]
    simp
  have hi₂ : ∀ {W : A'}, (G'.obj W).map (a₂.hom.app L) ≫ (G'.obj W).map (a₂.inv.app L) = 𝟙 _ := by
    intro W
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  have hl₂ : (l.inv.app (S₁.obj K)).app L ≫ (l.hom.app (S₁.obj K)).app L = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id_app]; rfl
  dsimp at hi₁ hi₂ hl₂
  simp only [reassoc_of% hi₁, reassoc_of% hi₂, ← Functor.map_comp_assoc, reassoc_of% hl₁,
    reassoc_of% hl₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% m₂, m₄, reassoc_of% hcc, reassoc_of% he', reassoc_of% m₃]

end Exchange

section Bifunctor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ X₁ : C₁, (F.obj X₁).Additive] [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  (y : ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- **The total complexes of a bifunctor at a shifted second complex.** -/
def mapBifunctorTotalShiftRightIso :
    (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ⋙
        (whiskeringLeft _ _ _).obj (shiftFunctor (CochainComplex C₂ ℤ) y) ≅
      (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ⋙
        (whiskeringRight _ _ _).obj (shiftFunctor (CochainComplex D ℤ) y) :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun L => CochainComplex.mapBifunctorShift₂Iso K L F y)
      fun {L L'} g => HomologicalComplex.hom_ext _ _ fun n =>
        HomologicalComplex₂.total.hom_ext _ fun p q h => by
          simp [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ h (q + y) (n + y) rfl rfl,
            CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ h (q + y) (n + y) rfl
              rfl, HomologicalComplex.XIsoOfEq]
          erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.id_comp])
    fun {K K'} f => NatTrans.ext <| funext fun L => HomologicalComplex.hom_ext _ _ fun n =>
      HomologicalComplex₂.total.hom_ext _ fun p q h => by
        simp [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ h (q + y) (n + y) rfl rfl,
          CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ h (q + y) (n + y) rfl rfl,
          HomologicalComplex.XIsoOfEq]
        erw [Functor.map_id, Category.id_comp]
        rfl

set_option backward.isDefEq.respectTransparency false in
/-- **A shift by two of the first complex and a shift of the second come out in either order.** -/
theorem mapBifunctorTotalShiftIso_exchange :
    ExchangesCommute (mapBifunctorTotalShiftLeftIso F 2) (mapBifunctorTotalShiftRightIso F y)
      (shiftFunctorComm (CochainComplex D ℤ) y 2) := by
  intro K L
  have h₁ (M : CochainComplex C₂ ℤ) : ((mapBifunctorTotalShiftLeftIso F 2).hom.app K).app M =
      (CochainComplex.mapBifunctorShift₁Iso K M F 2).hom := by
    simp [mapBifunctorTotalShiftLeftIso, mapBifunctorHomologicalComplexShiftLeftIso,
      CochainComplex.mapBifunctorShift₁Iso, HomologicalComplex₂.totalFunctorShiftIso]
  have h₂ (M : CochainComplex C₁ ℤ) : ((mapBifunctorTotalShiftRightIso F y).hom.app M).app L =
      (CochainComplex.mapBifunctorShift₂Iso M L F y).hom := rfl
  have h := congrArg Iso.hom
    (CochainComplex.mapBifunctorShift₁Iso_trans_mapBifunctorShift₂Iso K L F 2 y)
  simp only [Int.negOnePow_even _ (even_two.mul_right y)] at h
  dsimp at h
  simp only [one_smul] at h
  rw [h₁, h₁, h₂, h₂]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  simp only [Category.assoc, ← shiftFunctorComm_symm _ (2 : ℤ) y, Iso.symm_hom]
  erw [Iso.hom_inv_id_app, Category.comp_id]

end Bifunctor

end CategoryTheory.Functor

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)
  (y : ℤ)

/-- The total external product with a shifted second complex. -/
def externalTotalShiftRightIso :
    externalTotal X Y ⋙ (Functor.whiskeringLeft _ _ _).obj (shiftFunctor _ y) ≅
      externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y) :=
  Functor.mapBifunctorTotalShiftRightIso (externalProduct X Y) y

/-- The external product with a shifted second object, on the classes of complexes. -/
def derivedExternalProductShiftRightLiftIso :
    (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (derivedExternalProduct X Y ⋙
          (Functor.whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory Y.Modules) y)) ≅
      (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
        (derivedExternalProduct X Y ⋙
          (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y)) :=
  Functor.whiskeringLeft₂CommRightIso ((DerivedCategory.Q (C := Y.Modules)).commShiftIso y)
    (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedExternalProduct X Y))
    (externalTotalShiftRightIso X Y y)
    ((DerivedCategory.Q (C := (X.prod Y).Modules)).commShiftIso y)

/-- **The derived external product with a shifted second object**, natural in both variables. -/
def derivedExternalProductShiftRightIso :
    derivedExternalProduct X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory Y.Modules) y) ≅
      derivedExternalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y) :=
  let F := (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj
    (derivedExternalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y))
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      F (derivedExternalProduct X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj (shiftFunctor (DerivedCategory Y.Modules) y)) :=
    ⟨derivedExternalProductShiftRightLiftIso X Y y⟩
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      F (derivedExternalProduct X Y ⋙
        (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y)) :=
    ⟨Iso.refl _⟩
  Localization.lift₂NatIso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
    F F _ _ (Iso.refl F)

/-- On the classes of complexes it is induced by that of the total complexes. -/
theorem derivedExternalProductShiftRightIso_hom_app_app (K : CochainComplex X.Modules ℤ)
    (L : CochainComplex Y.Modules ℤ) :
    ((derivedExternalProductShiftRightIso X Y y).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      ((derivedExternalProductShiftRightLiftIso X Y y).hom.app K).app L := by
  rw [derivedExternalProductShiftRightIso]
  dsimp only [Localization.lift₂NatIso, Iso.refl_hom]
  rw [Localization.lift₂NatTrans_app_app]
  dsimp [Localization.Lifting₂.iso]
  simp

/-- On the classes of complexes the shift of the first object is induced by that of the total
complexes. -/
theorem derivedExternalProductShiftLeftIso_hom_app_app (s : ℤ) (K : CochainComplex X.Modules ℤ)
    (L : CochainComplex Y.Modules ℤ) :
    ((derivedExternalProductShiftLeftIso X Y s).hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      ((derivedExternalProductShiftLeftLiftIso X Y s).hom.app K).app L := by
  rw [derivedExternalProductShiftLeftIso]
  dsimp only [Localization.lift₂NatIso, Iso.refl_hom]
  rw [Localization.lift₂NatTrans_app_app]
  dsimp [Localization.Lifting₂.iso]
  simp

/-- **A shift by two of the first complex and a shift of the second come out of the total external
product in either order.** -/
theorem externalTotalShiftIso_exchange :
    Functor.ExchangesCommute (externalTotalShiftLeftIso X Y 2) (externalTotalShiftRightIso X Y y)
      (shiftFunctorComm _ y 2) :=
  Functor.mapBifunctorTotalShiftIso_exchange (externalProduct X Y) y

set_option backward.isDefEq.respectTransparency false in
/-- **A shift by two of the first object and a shift of the second come out in either order.** -/
theorem derivedExternalProductShiftIso_exchange (A : DerivedCategory X.Modules)
    (B : DerivedCategory Y.Modules) :
    ((derivedExternalProductShiftLeftIso X Y 2).hom.app A).app (B⟦y⟧) ≫
        (((derivedExternalProductShiftRightIso X Y y).hom.app A).app B)⟦(2 : ℤ)⟧' ≫
          (shiftFunctorComm _ y 2).hom.app (((derivedExternalProduct X Y).obj A).obj B) =
      ((derivedExternalProductShiftRightIso X Y y).hom.app (A⟦(2 : ℤ)⟧)).app B ≫
        (((derivedExternalProductShiftLeftIso X Y 2).hom.app A).app B)⟦y⟧' :=
  Functor.whiskeringLeft₂_exchange _ _ _ _ _ _ _ _ _ (shiftFunctorComm _ y 2)
    (shiftFunctorComm _ y 2).hom (derivedExternalProductShiftLeftIso_hom_app_app X Y 2)
    (derivedExternalProductShiftRightIso_hom_app_app X Y y)
    (fun Z => by
      simp [Functor.map_shiftFunctorComm_hom_app, ← Functor.map_comp])
    (externalTotalShiftIso_exchange X Y y)
    A B

end AlgebraicGeometry.GradedRingDiagram

end
