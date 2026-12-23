/-
Composition and associativity of kernels.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorSymmetry
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.MapIdentities
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectionFormula
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackComp
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackExternal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardBaseChange
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardComposite

/-!
# Composition and associativity of kernels

The transform of a convolution is the composite of the transforms, and convolution is associative.
The isomorphisms are stated for families of kernels and objects indexed by an auxiliary category,
so they are natural in all arguments at once.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.transformConvolutionIso`: `Φ_{Q * P} ≅ Φ_Q ∘ Φ_P`.
* `AlgebraicGeometry.GradedRingDiagram.convolutionFamilyAssocIso`: `R * (Q * P) ≅ (R * Q) * P`.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

universe w w'

variable {A : Type w} [Category.{w'} A]

/-- A transformation of trifunctors commutes with maps in the three variables at once. -/
theorem trifunctor_naturality {C₁ C₂ C₃ D : Type*} [Category C₁] [Category C₂] [Category C₃]
    [Category D] {T T' : C₁ ⥤ C₂ ⥤ C₃ ⥤ D} (τ : T ⟶ T') {x x' : C₁} (f : x ⟶ x') {y y' : C₂}
    (g : y ⟶ y') {z z' : C₃} (h : z ⟶ z') :
    (((T.map f).app y).app z ≫ ((T.obj x').map g).app z ≫ ((T.obj x').obj y').map h) ≫
        ((τ.app x').app y').app z' =
      ((τ.app x).app y).app z ≫
        ((T'.map f).app y).app z ≫ ((T'.obj x').map g).app z ≫ ((T'.obj x').obj y').map h := by
  have h₁ := NatTrans.congr_app ((τ.app x').naturality g) z
  have h₂ := NatTrans.congr_app (NatTrans.congr_app (τ.naturality f) y) z
  simp only [NatTrans.comp_app] at h₁ h₂
  simp only [Category.assoc, NatTrans.naturality]
  rw [reassoc_of% h₁, reassoc_of% h₂]

section Families

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The derived tensor product of two families. -/
abbrev tenFamily (F G : A ⥤ DerivedCategory X.Modules) : A ⥤ DerivedCategory X.Modules :=
  F.prod' G ⋙ Functor.uncurry.obj (derivedTensor X)

/-- The tensor product respects isomorphisms of families. -/
def tenFamilyCongr {F F' G G' : A ⥤ DerivedCategory X.Modules} (e : F ≅ F') (e' : G ≅ G') :
    tenFamily F G ≅ tenFamily F' G' :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun a => Iso.prod (e.app a) (e'.app a))
    fun f => Prod.ext (e.hom.naturality f) (e'.hom.naturality f)) _

/-- The derived tensor product of families is symmetric. -/
def tenFamilyComm (F G : A ⥤ DerivedCategory X.Modules) : tenFamily F G ≅ tenFamily G F :=
  Functor.isoWhiskerLeft (F.prod' G) (Functor.uncurry.mapIso (derivedTensorSymmetry X)) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact ((derivedTensor X).map (G.map f)).naturality (F.map f)

/-- Two pullbacks compose along any factorisation. -/
def pullPullFamily {R : Type} [Preorder R] {Z : GradedRingDiagram R} {φ : Map X Y} {ψ : Map Y Z}
    {χ : Map X Z} (h : φ.comp ψ = χ) (F : A ⥤ DerivedCategory Z.Modules) :
    (F ⋙ derivedPullback ψ) ⋙ derivedPullback φ ≅ F ⋙ derivedPullback χ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F (derivedPullbackCompIso φ ψ ≪≫ eqToIso (congrArg derivedPullback h))

end Families

section Structure

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The pullback of a tensor product of families. -/
def pullTenFamily (φ : Map X Y) (F G : A ⥤ DerivedCategory Y.Modules) :
    tenFamily F G ⋙ derivedPullback φ ≅
      tenFamily (F ⋙ derivedPullback φ) (G ⋙ derivedPullback φ) :=
  NatIso.ofComponents (fun a => ((derivedPullbackTensorIso φ).app (F.obj a)).app (G.obj a))
    fun {a b} f => by
      have h₁ := NatTrans.congr_app ((derivedPullbackTensorIso φ).hom.naturality (F.map f))
        (G.obj a)
      have h₂ := ((derivedPullbackTensorIso φ).hom.app (F.obj b)).naturality (G.map f)
      simp at h₁ h₂ ⊢
      rw [h₂, reassoc_of% h₁]

/-- The tensor product of families is associative. -/
def tenFamilyAssoc (F G H : A ⥤ DerivedCategory X.Modules) :
    tenFamily (tenFamily F G) H ≅ tenFamily F (tenFamily G H) :=
  NatIso.ofComponents
    (fun a => (((derivedTensorAssoc X).app (F.obj a)).app (G.obj a)).app (H.obj a))
    fun {a b} f => by
      simp
      exact trifunctor_naturality (derivedTensorAssoc X).hom (F.map f) (G.map f) (H.map f)

end Structure

/-- The projection formula for families. -/
def pushTenFamily {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
    (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) {Y : GradedRingDiagram Q}
    (F : A ⥤ DerivedCategory (X.prod Y).Modules) (G : A ⥤ DerivedCategory Y.Modules) :
    tenFamily F (G ⋙ derivedPullback (Map.snd X Y)) ⋙ derivedPushforwardSnd X Y ≅
      tenFamily (F ⋙ derivedPushforwardSnd X Y) G :=
  NatIso.ofComponents
    (fun a => ((derivedProjectionFormulaIso X Y).app (F.obj a)).app (G.obj a))
    fun {a b} f => by
      have h₁ := NatTrans.congr_app ((derivedProjectionFormulaIso X Y).hom.naturality (F.map f))
        (G.obj a)
      have h₂ := ((derivedProjectionFormulaIso X Y).hom.app (F.obj b)).naturality (G.map f)
      simp at h₁ h₂ ⊢
      rw [h₂, reassoc_of% h₁]

section Pushforward

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q Q₁ : Type} [Preorder Q]
  [Preorder Q₁] (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) {Y : GradedRingDiagram Q}
  {Y₁ : GradedRingDiagram Q₁}

/-- The projection formula with the pulled back factor on the left. -/
def pushTenFamilyLeft (F : A ⥤ DerivedCategory Y.Modules)
    (G : A ⥤ DerivedCategory (X.prod Y).Modules) :
    tenFamily (F ⋙ derivedPullback (Map.snd X Y)) G ⋙ derivedPushforwardSnd X Y ≅
      tenFamily F (G ⋙ derivedPushforwardSnd X Y) :=
  Functor.isoWhiskerRight (tenFamilyComm _ _) _ ≪≫ pushTenFamily X G F ≪≫ tenFamilyComm _ _

/-- Base change for families. -/
def pushPullFamily (φ : Map Y₁ Y) (F : A ⥤ DerivedCategory (X.prod Y).Modules) :
    (F ⋙ derivedPushforwardSnd X Y) ⋙ derivedPullback φ ≅
      (F ⋙ derivedPullback (Map.idProd X φ)) ⋙ derivedPushforwardSnd X Y₁ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F (derivedPushforwardSndBaseChangeIso X φ) ≪≫
    (Functor.associator _ _ _).symm

end Pushforward

/-- The convolution of two families of kernels. -/
abbrev convolutionFamily {κ : Type} [LinearOrder κ] [Fintype κ] [Nonempty κ] {P S : Type}
    [Preorder P] [Preorder S] (Y : GradedRingDiagram {t : Finset κ // t.Nonempty})
    (V : GradedRingDiagram P) (W : GradedRingDiagram S)
    (F : A ⥤ DerivedCategory (V.prod Y).Modules) (G : A ⥤ DerivedCategory (Y.prod W).Modules) :
    A ⥤ DerivedCategory (V.prod W).Modules :=
  tenFamily (F ⋙ derivedPullback (Map.proj₁₂ V Y W)) (G ⋙ derivedPullback (Map.proj₂₃ V Y W)) ⋙
    derivedPushforwardSnd Y (V.prod W)

/-- The transform of a family of objects by a family of kernels. -/
abbrev transformFamily {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
    (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) {W : GradedRingDiagram Q}
    (K : A ⥤ DerivedCategory (X.prod W).Modules) (F : A ⥤ DerivedCategory X.Modules) :
    A ⥤ DerivedCategory W.Modules :=
  tenFamily (F ⋙ derivedPullback (Map.fst X W)) K ⋙ derivedPushforwardSnd X W

/-- Convolution as a family. -/
def convolutionUncurryIso {κ : Type} [LinearOrder κ] [Fintype κ] [Nonempty κ] {P R : Type}
    [Preorder P] [Preorder R] (Y : GradedRingDiagram {t : Finset κ // t.Nonempty})
    (V : GradedRingDiagram P) (W : GradedRingDiagram R)
    (G : A ⥤ DerivedCategory (V.prod Y).Modules) (S : A ⥤ DerivedCategory (Y.prod W).Modules) :
    S.prod' G ⋙ Functor.uncurry.obj (convolution V Y W) ≅ convolutionFamily Y V W G S :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp [convolution, ← Functor.map_comp]

section Composition

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {κ : Type} [LinearOrder κ]
  [Fintype κ] [Nonempty κ] {R : Type} [Preorder R]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Y : GradedRingDiagram {t : Finset κ // t.Nonempty}) (Z : GradedRingDiagram R)
  (K : A ⥤ DerivedCategory (X.prod Y).Modules) (L : A ⥤ DerivedCategory (Y.prod Z).Modules)
  (F : A ⥤ DerivedCategory X.Modules)

/-- The product of an object and two kernels, on the triple product. -/
abbrev tripleFamily : A ⥤ DerivedCategory (X.prod (Y.prod Z)).Modules :=
  tenFamily
    (tenFamily (F ⋙ derivedPullback (Map.fst X (Y.prod Z)))
      (K ⋙ derivedPullback (Map.idProd X (Map.fst Y Z))))
    (L ⋙ derivedPullback (Map.snd X (Y.prod Z)))

/-- The composite of two transforms as an iterated pushforward. -/
def transformTransformIso :
    transformFamily Y L (transformFamily X K F) ≅
      (tripleFamily X Y Z K L F ⋙ derivedPushforwardSnd X (Y.prod Z)) ⋙
        derivedPushforwardSnd Y Z :=
  Functor.isoWhiskerRight
    (tenFamilyCongr
        (pushPullFamily X (Map.fst Y Z) _ ≪≫
          Functor.isoWhiskerRight
            (pullTenFamily (Map.idProd X (Map.fst Y Z)) (F ⋙ derivedPullback (Map.fst X Y)) K ≪≫
              tenFamilyCongr
                (pullPullFamily (Map.idProd_fst X (Y.prod Z) Y (Map.fst Y Z)) F) (Iso.refl _))
            (derivedPushforwardSnd X (Y.prod Z)))
        (Iso.refl L) ≪≫
      (pushTenFamily X _ L).symm)
    (derivedPushforwardSnd Y Z)

/-- The product of an object and two kernels, after the exchange of the first two factors. -/
def exchangeTripleIso :
    tenFamily ((F ⋙ derivedPullback (Map.fst X Z)) ⋙ derivedPullback (Map.snd Y (X.prod Z)))
        (tenFamily (K ⋙ derivedPullback (Map.proj₁₂ X Y Z))
          (L ⋙ derivedPullback (Map.proj₂₃ X Y Z))) ⋙ derivedPullback (Map.exchange X Y Z) ≅
      tripleFamily X Y Z K L F :=
  pullTenFamily _ _ _ ≪≫
    tenFamilyCongr
      (Functor.isoWhiskerRight (pullPullFamily (φ := Map.snd Y (X.prod Z)) rfl F) _ ≪≫
        pullPullFamily (Map.exchange_snd_fst X Y Z) F)
      (pullTenFamily (Map.exchange X Y Z) _ _ ≪≫
        tenFamilyCongr (pullPullFamily (Map.exchange_proj₁₂ X Y Z) K)
          (pullPullFamily (Map.exchange_proj₂₃ X Y Z) L)) ≪≫
    (tenFamilyAssoc _ _ _).symm

/-- The transform of a convolution as an iterated pushforward. -/
def transformConvolutionPushIso :
    transformFamily X (convolutionFamily Y X Z K L) F ≅
      (tripleFamily X Y Z K L F ⋙ derivedPushforwardSnd X (Y.prod Z)) ⋙
        derivedPushforwardSnd Y Z :=
  Functor.isoWhiskerRight
      (pushTenFamilyLeft Y (F ⋙ derivedPullback (Map.fst X Z)) _).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedPushforwardSndExchangeIso X Y Z) ≪≫
    (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (exchangeTripleIso X Y Z K L F) _) _

/-- **The transform of a convolution is the composite of the transforms**, for families. -/
def transformConvolutionIso :
    transformFamily X (convolutionFamily Y X Z K L) F ≅
      transformFamily Y L (transformFamily X K F) :=
  transformConvolutionPushIso X Y Z K L F ≪≫ (transformTransformIso X Y Z K L F).symm

/-- The composites of transforms, as a functor of the two kernels. -/
abbrev fourierMukaiCompFunctor :
    DerivedCategory (Y.prod Z).Modules × DerivedCategory (X.prod Y).Modules ⥤
      DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules :=
  Functor.uncurry.obj (fourierMukai Y Z ⋙
    (fourierMukai X Y ⋙
      (Functor.whiskeringLeft _ _ (DerivedCategory Z.Modules))).flip)

end Composition

section FunctorComposition

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {κ : Type} [LinearOrder κ]
  [Fintype κ] [Nonempty κ] {R : Type} [Preorder R]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Y : GradedRingDiagram {t : Finset κ // t.Nonempty}) (Z : GradedRingDiagram R)

/-- A transform of a functor of kernels, as a family. -/
def transformFamilyUncurryIso {C : Type*} [Category C]
    (K : C ⥤ DerivedCategory (X.prod Z).Modules) :
    Functor.uncurry.obj (K ⋙ fourierMukai X Z) ≅
      transformFamily X (CategoryTheory.Prod.fst C _ ⋙ K) (CategoryTheory.Prod.snd C _) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp [fourierMukai, ← Functor.map_comp]

/-- Composites of transforms as a family. -/
def transformCompUncurryIso :
    Functor.uncurry.obj (fourierMukaiCompFunctor X Y Z) ≅
      transformFamily Y (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _)
        (transformFamily X (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _)
          (CategoryTheory.Prod.snd _ (DerivedCategory X.Modules))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp [fourierMukai, ← Functor.map_comp]
    simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, NatTrans.naturality]

/-- **The transform of a convolution is the composite of the transforms**, naturally in both
kernels and in the object. -/
def fourierMukaiConvolutionIso :
    Functor.uncurry.obj (convolution X Y Z) ⋙ fourierMukai X Z ≅ fourierMukaiCompFunctor X Y Z :=
  Functor.fullyFaithfulUncurry.preimageIso
    (transformFamilyUncurryIso X Z (Functor.uncurry.obj (convolution X Y Z)) ≪≫
      Functor.isoWhiskerRight
        (tenFamilyCongr (Iso.refl _)
          (convolutionUncurryIso Y X Z
            (CategoryTheory.Prod.fst _ (DerivedCategory X.Modules) ⋙ CategoryTheory.Prod.snd _ _)
            (CategoryTheory.Prod.fst _ (DerivedCategory X.Modules) ⋙
              CategoryTheory.Prod.fst _ _))) _ ≪≫
      transformConvolutionIso X Y Z _ _ _ ≪≫ (transformCompUncurryIso X Y Z).symm)

/-- `Φ_{S * G} ≅ Φ_G ⋙ Φ_S`, as functors. -/
def fourierMukaiConvolutionObjIso (S : DerivedCategory (Y.prod Z).Modules)
    (G : DerivedCategory (X.prod Y).Modules) :
    (fourierMukai X Z).obj (((convolution X Y Z).obj S).obj G) ≅
      (fourierMukai X Y).obj G ⋙ (fourierMukai Y Z).obj S :=
  (fourierMukaiConvolutionIso X Y Z).app (S, G)

/-- The composition is natural in the first kernel. -/
theorem fourierMukaiConvolutionObjIso_naturality_left {S S' : DerivedCategory (Y.prod Z).Modules}
    (f : S ⟶ S') (G : DerivedCategory (X.prod Y).Modules) :
    (fourierMukai X Z).map (((convolution X Y Z).map f).app G) ≫
        (fourierMukaiConvolutionObjIso X Y Z S' G).hom =
      (fourierMukaiConvolutionObjIso X Y Z S G).hom ≫
        Functor.whiskerLeft ((fourierMukai X Y).obj G) ((fourierMukai Y Z).map f) := by
  have h := (fourierMukaiConvolutionIso X Y Z).hom.naturality
    (CategoryTheory.Prod.mkHom f (𝟙 G))
  simpa [fourierMukaiConvolutionObjIso] using h

/-- The composition is natural in the second kernel. -/
theorem fourierMukaiConvolutionObjIso_naturality_right (S : DerivedCategory (Y.prod Z).Modules)
    {G G' : DerivedCategory (X.prod Y).Modules} (g : G ⟶ G') :
    (fourierMukai X Z).map (((convolution X Y Z).obj S).map g) ≫
        (fourierMukaiConvolutionObjIso X Y Z S G').hom =
      (fourierMukaiConvolutionObjIso X Y Z S G).hom ≫
        Functor.whiskerRight ((fourierMukai X Y).map g) ((fourierMukai Y Z).obj S) := by
  have h := (fourierMukaiConvolutionIso X Y Z).hom.naturality
    (CategoryTheory.Prod.mkHom (𝟙 S) g)
  simpa [fourierMukaiConvolutionObjIso, Functor.whiskerRight, Functor.whiskeringLeft] using h

end FunctorComposition

section Associativity

variable {κ : Type} [LinearOrder κ] [Fintype κ] [Nonempty κ] {μ : Type} [LinearOrder μ]
  [Fintype μ] [Nonempty μ] {P R : Type} [Preorder P] [Preorder R] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram {t : Finset κ // t.Nonempty})
  (Z : GradedRingDiagram {u : Finset μ // u.Nonempty}) (U : GradedRingDiagram R)

omit [LinearOrder κ] [Fintype κ] [Nonempty κ] [LinearOrder μ] [Fintype μ] [Nonempty μ] in
/-- The first projection of the iterated products after the exchange. -/
theorem exchange_assoc₁ :
    (Map.exchange Z Y (X.prod U)).comp
        ((Map.idProd Y (Map.proj₁₂ X Z U)).comp (Map.proj₁₂ X Y Z)) =
      (Map.snd Z (Y.prod (X.prod U))).comp (Map.proj₁₂ X Y U) := by
  simp only [Map.proj₁₂, Map.exchange, Map.idProd, Map.prodMap, Map.comp_lift,
    ← Map.comp_assoc, Map.lift_fst, Map.lift_snd, Map.comp_id]

omit [LinearOrder κ] [Fintype κ] [Nonempty κ] [LinearOrder μ] [Fintype μ] [Nonempty μ] in
/-- The middle projection of the iterated products after the exchange. -/
theorem exchange_assoc₂ :
    (Map.exchange Z Y (X.prod U)).comp
        ((Map.idProd Y (Map.proj₁₂ X Z U)).comp (Map.proj₂₃ X Y Z)) =
      (Map.idProd Z (Map.proj₂₃ X Y U)).comp (Map.proj₁₂ Y Z U) := by
  simp only [Map.proj₁₂, Map.proj₂₃, Map.exchange, Map.idProd, Map.prodMap, Map.comp_lift,
    ← Map.comp_assoc, Map.lift_fst, Map.lift_snd, Map.comp_id]

omit [LinearOrder κ] [Fintype κ] [Nonempty κ] [LinearOrder μ] [Fintype μ] [Nonempty μ] in
/-- The last projection of the iterated products after the exchange. -/
theorem exchange_assoc₃ :
    (Map.exchange Z Y (X.prod U)).comp
        ((Map.snd Y (Z.prod (X.prod U))).comp (Map.proj₂₃ X Z U)) =
      (Map.idProd Z (Map.proj₂₃ X Y U)).comp (Map.proj₂₃ Y Z U) := by
  simp only [Map.proj₂₃, Map.exchange, Map.idProd, Map.prodMap, Map.comp_lift,
    ← Map.comp_assoc, Map.lift_fst, Map.lift_snd, Map.comp_id]

/-- **Convolution is associative**, for families. -/
def convolutionFamilyAssocIso (F : A ⥤ DerivedCategory (X.prod Y).Modules)
    (G : A ⥤ DerivedCategory (Y.prod Z).Modules) (H : A ⥤ DerivedCategory (Z.prod U).Modules) :
    convolutionFamily Z X U (convolutionFamily Y X Z F G) H ≅
      convolutionFamily Y X U F (convolutionFamily Z Y U G H) :=
  Functor.isoWhiskerRight
      (tenFamilyCongr
          (pushPullFamily Y (Map.proj₁₂ X Z U) _ ≪≫
            Functor.isoWhiskerRight (pullTenFamily _ _ _) _)
          (Iso.refl _) ≪≫
        (pushTenFamily Y _ _).symm ≪≫
        Functor.isoWhiskerRight
          (tenFamilyCongr (tenFamilyCongr (pullPullFamily rfl F) (pullPullFamily rfl G))
            (pullPullFamily rfl H)) _) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedPushforwardSndExchangeIso Z Y (X.prod U)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight
          (pullTenFamily _ _ _ ≪≫
            tenFamilyCongr
              (pullTenFamily _ _ _ ≪≫
                tenFamilyCongr (pullPullFamily (exchange_assoc₁ X Y Z U) F)
                  (pullPullFamily (exchange_assoc₂ X Y Z U) G))
              (pullPullFamily (exchange_assoc₃ X Y Z U) H) ≪≫
            tenFamilyAssoc _ _ _ ≪≫
            tenFamilyCongr (pullPullFamily rfl F).symm
              (tenFamilyCongr (pullPullFamily rfl G).symm (pullPullFamily rfl H).symm ≪≫
                (pullTenFamily _ _ _).symm)) _ ≪≫
        pushTenFamilyLeft Z _ _ ≪≫
        tenFamilyCongr (Iso.refl _) (pushPullFamily Z (Map.proj₂₃ X Y U) _).symm) _

/-- **Convolution is associative**, naturally in the three kernels. -/
def convolutionAssocNatIso :
    (CategoryTheory.Prod.fst (DerivedCategory (Z.prod U).Modules)
          (DerivedCategory (Y.prod Z).Modules × DerivedCategory (X.prod Y).Modules)).prod'
        (CategoryTheory.Prod.snd _ _ ⋙ Functor.uncurry.obj (convolution X Y Z)) ⋙
        Functor.uncurry.obj (convolution X Z U) ≅
      ((CategoryTheory.Prod.fst _ _).prod'
            (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _) ⋙
          Functor.uncurry.obj (convolution Y Z U)).prod'
        (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙
        Functor.uncurry.obj (convolution X Y U) :=
  convolutionUncurryIso Z X U _ _ ≪≫
    Functor.isoWhiskerRight
      (tenFamilyCongr
        (Functor.isoWhiskerRight (convolutionUncurryIso Y X Z
          (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _)
          (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _)) _)
        (Iso.refl _)) _ ≪≫
    convolutionFamilyAssocIso X Y Z U _ _ _ ≪≫
    Functor.isoWhiskerRight
      (tenFamilyCongr (Iso.refl _)
        (Functor.isoWhiskerRight (convolutionUncurryIso Z Y U
          (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _)
          (CategoryTheory.Prod.fst _ _)).symm _)) _ ≪≫
    (convolutionUncurryIso Y X U _ _).symm

/-- Convolution is associative, at three kernels: `R * (Q * P) ≅ (R * Q) * P`. -/
def convolutionObjAssocIso (R' : DerivedCategory (Z.prod U).Modules)
    (Q' : DerivedCategory (Y.prod Z).Modules) (P' : DerivedCategory (X.prod Y).Modules) :
    ((convolution X Z U).obj R').obj (((convolution X Y Z).obj Q').obj P') ≅
      ((convolution X Y U).obj (((convolution Y Z U).obj R').obj Q')).obj P' :=
  (convolutionAssocNatIso X Y Z U).app (R', (Q', P'))

end Associativity

end AlgebraicGeometry.GradedRingDiagram

end
