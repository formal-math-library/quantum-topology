/-
Shifts of the kernel of a transform and shifts and twists of the object.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalTwistShift
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformExchange
import Canon.Lemmas.Algebra.Homology.IteratedTotal
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural

/-!
# Shifts of the kernel of a transform

The transform of `K[y]` is that of `K`, shifted by `y`, naturally in the kernel and the object.
Under this identification the isomorphism by which a twist and a shift by two of the object come out
of the transform of `K[y]` is the shift of that for `K`.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.fourierMukaiKernelShiftIso`
* `AlgebraicGeometry.GradedRingDiagram.fourierMukaiKernelShiftIso_exchange`
-/

open CategoryTheory ComplexShape Limits

noncomputable section

namespace CategoryTheory.Functor

/-- An isomorphism that commutes with shifts exchanges them. -/
theorem exchange_of_commShift {D E : Type*} [Category* D] [Category* E] [HasShift D ℤ]
    [HasShift E ℤ] {Φ : D ⥤ E} [Φ.CommShift ℤ] {T : D ⥤ D} [T.CommShift ℤ] {T' : E ⥤ E}
    [T'.CommShift ℤ] (q : T ⋙ Φ ≅ Φ ⋙ T') [NatTrans.CommShift q.hom ℤ] (y : ℤ) (Z : D) :
    q.hom.app (Z⟦y⟧) ≫ T'.map ((Φ.commShiftIso y).hom.app Z) ≫
        (T'.commShiftIso y).hom.app (Φ.obj Z) =
      Φ.map ((T.commShiftIso y).hom.app Z) ≫ (Φ.commShiftIso y).hom.app (T.obj Z) ≫
        (q.hom.app Z)⟦y⟧' := by
  have h := NatTrans.shift_app_comm q.hom y Z
  simp [commShiftIso_comp_hom_app] at h
  exact h.symm

/-- The shift isomorphisms of a functor for two numbers exchange. -/
theorem commShiftIso_exchange {D E : Type*} [Category* D] [Category* E] [HasShift D ℤ]
    [HasShift E ℤ] (Φ : D ⥤ E) [Φ.CommShift ℤ] (s y : ℤ) (Z : D) :
    (Φ.commShiftIso s).hom.app (Z⟦y⟧) ≫ ((Φ.commShiftIso y).hom.app Z)⟦s⟧' ≫
        (shiftFunctorComm E y s).hom.app (Φ.obj Z) =
      Φ.map ((shiftFunctorComm D y s).hom.app Z) ≫ (Φ.commShiftIso y).hom.app (Z⟦s⟧) ≫
        ((Φ.commShiftIso s).hom.app Z)⟦y⟧' := by
  simp [map_shiftFunctorComm_hom_app, ← Functor.map_comp]

/-- Exchanges of a bifunctor followed by a functor commute when both pairs do. -/
theorem exchange_comp {A B D E : Type*} [Category* A] [Category* B] [Category* D] [Category* E]
    (G : A ⥤ B ⥤ D) (Φ : D ⥤ E) {S₁ : A ⥤ A} {S₂ : B ⥤ B} {T₁ T₂ : D ⥤ D} {T₁' T₂' : E ⥤ E}
    (t : S₁ ⋙ G ⟶ G ⋙ (whiskeringRight _ _ _).obj T₁)
    (r : G ⋙ (whiskeringLeft _ _ _).obj S₂ ⟶ G ⋙ (whiskeringRight _ _ _).obj T₂)
    (c : T₂ ⋙ T₁ ⟶ T₁ ⋙ T₂) (q₁ : T₁ ⋙ Φ ⟶ Φ ⋙ T₁') (q₂ : T₂ ⋙ Φ ⟶ Φ ⋙ T₂')
    (c' : T₂' ⋙ T₁' ⟶ T₁' ⋙ T₂') (X : A) (K : B)
    (hG : (t.app X).app (S₂.obj K) ≫ T₁.map ((r.app X).app K) ≫ c.app ((G.obj X).obj K) =
      (r.app (S₁.obj X)).app K ≫ T₂.map ((t.app X).app K))
    (hΦ : ∀ Z, q₁.app (T₂.obj Z) ≫ T₁'.map (q₂.app Z) ≫ c'.app (Φ.obj Z) =
      Φ.map (c.app Z) ≫ q₂.app (T₁.obj Z) ≫ T₂'.map (q₁.app Z)) :
    (Φ.map ((t.app X).app (S₂.obj K)) ≫ q₁.app ((G.obj X).obj (S₂.obj K))) ≫
        T₁'.map (Φ.map ((r.app X).app K) ≫ q₂.app ((G.obj X).obj K)) ≫
          c'.app (Φ.obj ((G.obj X).obj K)) =
      (Φ.map ((r.app (S₁.obj X)).app K) ≫ q₂.app ((G.obj (S₁.obj X)).obj K)) ≫
        T₂'.map (Φ.map ((t.app X).app K) ≫ q₁.app ((G.obj X).obj K)) := by
  have h₁ := q₁.naturality ((r.app X).app K)
  have h₂ := q₂.naturality ((t.app X).app K)
  have hf := hΦ ((G.obj X).obj K)
  dsimp at h₁ h₂ hG hf ⊢
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, hf, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, Category.assoc, hG,
    Φ.map_comp, Category.assoc, reassoc_of% h₂]

end CategoryTheory.Functor

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (H : C ⥤ D) [H.Additive]
  [Limits.PreservesFiniteLimits H] [Limits.PreservesFiniteColimits H]

instance : NatTrans.CommShift (descendMapIso H).hom ℤ := by
  apply commShift_of_whiskerLeft_Q
  rw [show Functor.whiskerLeft DerivedCategory.Q (descendMapIso H).hom =
    (descendFactors (H.mapHomologicalComplex (up ℤ))).hom ≫ H.mapDerivedCategoryFactors.inv from by
      ext K
      simp [descendMapIso, Localization.Lifting.iso, descendFactors]]
  infer_instance

/-- An exchange of a functor of complexes with exact functors applied termwise commutes with shifts
on derived categories when it does on complexes. -/
theorem commShift_descendExchange (H₁ : C ⥤ C) [H₁.Additive] [Limits.PreservesFiniteLimits H₁]
    [Limits.PreservesFiniteColimits H₁] (H₂ : D ⥤ D) [H₂.Additive]
    [Limits.PreservesFiniteLimits H₂] [Limits.PreservesFiniteColimits H₂]
    (G : CochainComplex C ℤ ⥤ CochainComplex D ℤ) [G.CommShift ℤ] [MapsQuasiIsos G]
    (e : H₁.mapHomologicalComplex (up ℤ) ⋙ G ≅ G ⋙ H₂.mapHomologicalComplex (up ℤ))
    [NatTrans.CommShift e.hom ℤ] :
    NatTrans.CommShift (Functor.isoWhiskerRight (descendMapIso H₁).symm (descend G) ≪≫
      (descendComp _ G).symm ≪≫ descendNatIso e ≪≫ descendComp G _ ≪≫
      Functor.isoWhiskerLeft _ (descendMapIso H₂)).hom ℤ := by
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

end CochainComplex

namespace AlgebraicGeometry.GradedRingDiagram

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

section Pullback

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (φ : Map X Y) (m : ℤ)

/-- The twist isomorphism of a derived pullback commutes with shifts. -/
instance commShift_derivedTwistPullbackIso :
    NatTrans.CommShift (derivedTwistPullbackIso φ m).hom ℤ := by
  have : NatTrans.CommShift (twistTotalisationBarIso φ m).hom ℤ := by
    unfold twistTotalisationBarIso
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  exact CochainComplex.commShift_descendExchange _ _ _ (twistTotalisationBarIso φ m)

end Pullback

section Pushforward

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q) (m : ℤ)

/-- The twist isomorphism of a derived pushforward commutes with shifts. -/
instance commShift_derivedTwistPushforwardSndIso :
    NatTrans.CommShift (derivedTwistPushforwardSndIso m X Y).hom ℤ := by
  have : NatTrans.CommShift (twistPushforwardComplexIso m X Y).hom ℤ := by
    unfold twistPushforwardComplexIso
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  exact CochainComplex.commShift_descendExchange _ _ _ (twistPushforwardComplexIso m X Y)

end Pushforward

section Tensor

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) (m y : ℤ)

/-- **The derived tensor product with a shifted second object**, natural in both variables. -/
def derivedTensorShiftRightIso :
    derivedTensor X ⋙ (Functor.whiskeringLeft _ _ _).obj (shiftFunctor _ y) ≅
      derivedTensor X ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y) :=
  Functor.isoWhiskerRight (derivedExternalProductShiftRightIso X X y)
      ((Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.diagonal X))) ≪≫
    Functor.isoWhiskerLeft (derivedExternalProduct X X) ((Functor.whiskeringRight _ _ _).mapIso
      ((derivedPullback (Map.diagonal X)).commShiftIso y))

/-- A shift by two of the first factor and a shift of the second come out of a tensor product in
either order. -/
theorem derivedTensorShiftIso_exchange (A B : DerivedCategory X.Modules) :
    ((derivedTensorShiftLeftIso X 2).hom.app A).app (B⟦y⟧) ≫
        (((derivedTensorShiftRightIso X y).hom.app A).app B)⟦(2 : ℤ)⟧' ≫
          (shiftFunctorComm _ y 2).hom.app (((derivedTensor X).obj A).obj B) =
      ((derivedTensorShiftRightIso X y).hom.app (A⟦(2 : ℤ)⟧)).app B ≫
        (((derivedTensorShiftLeftIso X 2).hom.app A).app B)⟦y⟧' :=
  Functor.exchange_comp (derivedExternalProduct X X) (derivedPullback (Map.diagonal X))
    (derivedExternalProductShiftLeftIso X X 2).hom (derivedExternalProductShiftRightIso X X y).hom
    (shiftFunctorComm _ y 2).hom ((derivedPullback (Map.diagonal X)).commShiftIso (2 : ℤ)).hom
    ((derivedPullback (Map.diagonal X)).commShiftIso y).hom (shiftFunctorComm _ y 2).hom A B
    (derivedExternalProductShiftIso_exchange X X y A B)
    (Functor.commShiftIso_exchange _ 2 y)

/-- A twist of the first factor and a shift of the second come out of a tensor product in either
order. -/
theorem derivedTensorTwistShiftIso_exchange (A B : DerivedCategory X.Modules) :
    ((derivedTensorTwistLeftIso X m).hom.app A).app (B⟦y⟧) ≫
        (X.derivedTwist m).map (((derivedTensorShiftRightIso X y).hom.app A).app B) ≫
          ((X.derivedTwist m).commShiftIso y).hom.app (((derivedTensor X).obj A).obj B) =
      ((derivedTensorShiftRightIso X y).hom.app ((X.derivedTwist m).obj A)).app B ≫
        (((derivedTensorTwistLeftIso X m).hom.app A).app B)⟦y⟧' := by
  have h (A B : DerivedCategory X.Modules) : ((derivedTensorTwistLeftIso X m).hom.app A).app B =
      (derivedPullback (Map.diagonal X)).map
          (((derivedExternalProductTwistLeftIso X X m).hom.app A).app B) ≫
        (derivedTwistPullbackIso (Map.diagonal X) m).hom.app
          (((derivedExternalProduct X X).obj A).obj B) := by
    simp [derivedTensorTwistLeftIso, derivedTensorTwistIso, derivedExternalProductTwistLeftIso,
      derivedTensor]
  rw [h, h]
  exact Functor.exchange_comp (derivedExternalProduct X X) (derivedPullback (Map.diagonal X))
    (derivedExternalProductTwistLeftIso X X m).hom (derivedExternalProductShiftRightIso X X y).hom
    (((X.prod X).derivedTwist m).commShiftIso y).hom
    (derivedTwistPullbackIso (Map.diagonal X) m).hom
    ((derivedPullback (Map.diagonal X)).commShiftIso y).hom
    ((X.derivedTwist m).commShiftIso y).hom A B
    (derivedExternalProductTwistShiftIso_exchange X X m y A B)
    (Functor.exchange_of_commShift _ y)

end Tensor

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q) (m y : ℤ)

/-- **A shift of the kernel comes out of a transform**, naturally in the kernel and the object. -/
def fourierMukaiKernelShiftIso :
    shiftFunctor (DerivedCategory (X.prod Y).Modules) y ⋙ fourierMukai X Y ≅
      fourierMukai X Y ⋙ (Functor.whiskeringRight _ _ _).obj (shiftFunctor _ y) :=
  Functor.transformKernelIso (derivedTensor (X.prod Y))
    (derivedTensorShiftRightIso (X.prod Y) y) ((derivedPushforwardSnd X Y).commShiftIso y)

variable (K : DerivedCategory (X.prod Y).Modules) (A : DerivedCategory X.Modules)

/-- A shift by two of the object and a shift of the kernel come out in either order. -/
theorem fourierMukaiKernelShiftIso_exchange_shift :
    ((fourierMukaiObjectShiftIso 2 X Y).hom.app (K⟦y⟧)).app A ≫
        (((fourierMukaiKernelShiftIso X Y y).hom.app K).app A)⟦(2 : ℤ)⟧' ≫
          (shiftFunctorComm _ y 2).hom.app (((fourierMukai X Y).obj K).obj A) =
      ((fourierMukaiKernelShiftIso X Y y).hom.app K).app (A⟦(2 : ℤ)⟧) ≫
        (((fourierMukaiObjectShiftIso 2 X Y).hom.app K).app A)⟦y⟧' :=
  Functor.transformKernelIso_exchange (derivedTensor (X.prod Y)) _ _ _ _ _
    (shiftFunctorComm _ y 2).hom (shiftFunctorComm _ y 2).hom
    (derivedTensorShiftIso_exchange (X.prod Y) y) (Functor.commShiftIso_exchange _ 2 y) K A

/-- A twist of the object and a shift of the kernel come out in either order. -/
theorem fourierMukaiKernelShiftIso_exchange_twist :
    ((fourierMukaiObjectTwistIso m X Y).hom.app (K⟦y⟧)).app A ≫
        (Y.derivedTwist m).map (((fourierMukaiKernelShiftIso X Y y).hom.app K).app A) ≫
          ((Y.derivedTwist m).commShiftIso y).hom.app (((fourierMukai X Y).obj K).obj A) =
      ((fourierMukaiKernelShiftIso X Y y).hom.app K).app ((X.derivedTwist m).obj A) ≫
        (((fourierMukaiObjectTwistIso m X Y).hom.app K).app A)⟦y⟧' :=
  Functor.transformKernelIso_exchange (derivedTensor (X.prod Y)) _ _ _ _ _
    (((X.prod Y).derivedTwist m).commShiftIso y).hom ((Y.derivedTwist m).commShiftIso y).hom
    (derivedTensorTwistShiftIso_exchange (X.prod Y) m y) (Functor.exchange_of_commShift _ y) K A

/-- **The twist and shift by two of the object come out of the transform of a shifted kernel as
the shift of how they come out of that of the kernel.** -/
theorem fourierMukaiKernelShiftIso_exchange :
    ((fourierMukaiObjectTwistShiftIso 2 m X Y).hom.app (K⟦y⟧)).app A ≫
        (Y.derivedTwist m ⋙ shiftFunctor (DerivedCategory Y.Modules) (2 : ℤ)).map
          (((fourierMukaiKernelShiftIso X Y y).hom.app K).app A) ≫
          (((Y.derivedTwist m).commShiftIso y).hom.app (((fourierMukai X Y).obj K).obj A))⟦(2 : ℤ)⟧' ≫
            (shiftFunctorComm _ y 2).hom.app
              ((Y.derivedTwist m).obj (((fourierMukai X Y).obj K).obj A)) =
      ((fourierMukaiKernelShiftIso X Y y).hom.app K).app
          ((X.derivedTwist m ⋙ shiftFunctor (DerivedCategory X.Modules) (2 : ℤ)).obj A) ≫
        (((fourierMukaiObjectTwistShiftIso 2 m X Y).hom.app K).app A)⟦y⟧' := by
  have hs := fourierMukaiKernelShiftIso_exchange_shift X Y y K ((X.derivedTwist m).obj A)
  have ht := congrArg (shiftFunctor (DerivedCategory Y.Modules) (2 : ℤ)).map
    (fourierMukaiKernelShiftIso_exchange_twist X Y m y K A)
  have hn := (shiftFunctorComm (DerivedCategory Y.Modules) y 2).hom.naturality
    (((fourierMukaiObjectTwistIso m X Y).hom.app K).app A)
  simp only [Functor.map_comp] at ht
  dsimp at hs ht hn ⊢
  rw [fourierMukaiObjectTwistShiftIso_hom_app_app, fourierMukaiObjectTwistShiftIso_hom_app_app,
    Functor.map_comp, Category.assoc, reassoc_of% ht, ← reassoc_of% hs]
  exact congrArg (fun t => _ ≫ _ ≫ t) hn

end Transform

end AlgebraicGeometry.GradedRingDiagram

end
