import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.SimplicialCategory.Spaces
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct


universe u
open CategoryTheory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

local instance homCategoryQCatLocalSystem (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

abbrev LocalSystem (X : SSet.{u}) [KanComplex X] (C : QCat.{u}) : Type u := X ⟶ C.obj

noncomputable def localSystems (X : SSet.{u}) (C : QCat.{u}) : QCat.{u} :=
  ⟨(ihom X).obj C.obj, by have := C.property; infer_instance⟩

noncomputable def localSystemEval (X : SSet.{u}) (C : QCat.{u}) (x : X _⦋0⦌) :
    localSystems X C ⟶ C :=
  ObjectProperty.homMk (lift (const x) (𝟙 _) ≫ (ihom.ev X).app C.obj)

abbrev LocalSystem.const {X : SSet.{u}} [KanComplex X] {C : QCat.{u}} (c : C.obj _⦋0⦌) :
    X ⟶ C.obj := SSet.const c

noncomputable def constLocalSystem (X : SSet.{u}) (C : QCat.{u}) : C ⟶ localSystems X C :=
  ObjectProperty.homMk (curry (snd X C.obj))

noncomputable def constLocalSystemEvalIso (X : SSet.{u}) (C : QCat.{u}) (x : X _⦋0⦌) :
    constLocalSystem X C ≫ localSystemEval X C x ≅ 𝟙 C :=
  eqToIso (ObjectProperty.hom_ext _ (by
    change curry (snd X C.obj) ≫ lift (const x) (𝟙 _) ≫ (ihom.ev X).app C.obj = 𝟙 _
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry _),
      ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app]
    simp only [Functor.id_obj, lift_snd]))

structure LocalSystemHomology (X : SSet.{u}) (C : QCat.{u}) where
  homology : localSystems X C ⟶ C
  cohomology : localSystems X C ⟶ C
  homologyAdj : Bicategory.Adjunction homology (constLocalSystem X C)
  cohomologyAdj : Bicategory.Adjunction (constLocalSystem X C) cohomology

namespace LocalSystemHomology

open Bicategory

variable {X : SSet.{u}} {C : QCat.{u}} (H : LocalSystemHomology X C)

noncomputable def leg (x : X _⦋0⦌) : localSystemEval X C x ⟶ H.homology :=
  (λ_ _).inv ≫ H.homologyAdj.unit ▷ _ ≫ (α_ _ _ _).hom ≫
    H.homology ◁ (constLocalSystemEvalIso X C x).hom ≫ (ρ_ _).hom

noncomputable def coleg (y : X _⦋0⦌) : H.cohomology ⟶ localSystemEval X C y :=
  (ρ_ _).inv ≫ H.cohomology ◁ (constLocalSystemEvalIso X C y).inv ≫ (α_ _ _ _).inv ≫
    H.cohomologyAdj.counit ▷ _ ≫ (λ_ _).hom

noncomputable def integral (μ : H.cohomology ⟶ H.homology) {A : QCat.{u}} {a b : A ⟶ C}
    (f : a ≫ constLocalSystem X C ⟶ b ≫ constLocalSystem X C) : a ⟶ b :=
  (ρ_ a).inv ≫ a ◁ H.cohomologyAdj.unit ≫ (α_ _ _ _).inv ≫ f ▷ H.cohomology ≫ (α_ _ _ _).hom ≫
    b ◁ (_ ◁ μ) ≫ b ◁ H.homologyAdj.counit ≫ (ρ_ b).hom

end LocalSystemHomology

noncomputable abbrev pathSpace (X : SSet.{u}) (x y : X _⦋0⦌) : SSet.{u} := homSpace X x y

noncomputable def localSystemPullback {X Y : SSet.{u}} (f : X ⟶ Y) (C : QCat.{u}) :
    localSystems Y C ⟶ localSystems X C :=
  ObjectProperty.homMk ((pre f).app C.obj)

open MonoidalCategory in
noncomputable def pathFibration (X : SSet.{u}) : (ihom Δ[1]).obj X ⟶ X ⊗ X :=
  lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)

noncomputable def pathSpaceι (X : SSet.{u}) (x y : X _⦋0⦌) : pathSpace X x y ⟶ (ihom Δ[1]).obj X :=
  pullback.fst (pathFibration X) (lift (const (X := Δ[0]) x) (const y))

open MonoidalCategory in
noncomputable def pathSpaceSquareIso (X : SSet.{u}) (C : QCat.{u}) (x y : X _⦋0⦌) :
    localSystemPullback (pathFibration X) C ≫ localSystemPullback (pathSpaceι X x y) C ≅
      localSystemEval (X ⊗ X) C (x, y) ≫ constLocalSystem (pathSpace X x y) C :=
  eqToIso (ObjectProperty.hom_ext _ (by
    change (pre (pathFibration X)).app C.obj ≫ (pre (pathSpaceι X x y)).app C.obj =
      (lift (const (x, y)) (𝟙 _) ≫ (ihom.ev (X ⊗ X)).app C.obj) ≫ curry (snd _ C.obj)
    rw [← NatTrans.comp_app, ← pre_map, pathSpaceι]
    erw [pullback.condition]
    simp only [comp_lift, comp_const]
    apply uncurry_injective
    erw [uncurry_pre]
    rw [uncurry_natural_left, uncurry_curry]
    erw [whiskerLeft_snd]
    rw [comp_lift_assoc]
    erw [comp_const]
    rw [Category.comp_id]
    congr 1))

open MonoidalCategory in
noncomputable def pathTransport (X : SSet.{u}) (C : QCat.{u}) :
    (localSystems X C).obj ⊗ Δ[1] ⟶ (localSystems ((ihom Δ[1]).obj X) C).obj :=
  curry (lift (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ (ihom.ev Δ[1]).app X)
    (snd _ _ ≫ fst _ _) ≫ (ihom.ev X).app C.obj)

open MonoidalCategory SimplicialObject.Truncated in
def IsHomotopyClassOf {A B : QCat.{u}} {f g : A ⟶ B} (ρ : f ⟶ g) (T : A.obj ⊗ Δ[1] ⟶ B.obj) :
    Prop :=
  ∃ (v w : ((truncation 2).obj ((ihom A.obj).obj B.obj)) _⦋0⦌₂) (e : Truncated.Edge v w),
    HEq e.edge (yonedaEquiv (curry T)) ∧
      HEq (CatEnrichedOrdinary.Hom.base (C := QCat.{u}) ρ) (Truncated.HomotopyCategory.homMk e)

def IsTruncatedAux : ℕ → SSet.{u} → Prop
  | 0, X => trivialFibrations (toUnit X)
  | k + 1, X => KanComplex X ∧ ∀ x y : X _⦋0⦌, IsTruncatedAux k (pathSpace X x y)

structure LocalSystemPushforward {Y Z : SSet.{u}} (f : Y ⟶ Z) (C : QCat.{u}) where
  pushLeft : localSystems Y C ⟶ localSystems Z C
  pushRight : localSystems Y C ⟶ localSystems Z C
  leftAdj : Bicategory.Adjunction pushLeft (localSystemPullback f C)
  rightAdj : Bicategory.Adjunction (localSystemPullback f C) pushRight

namespace LocalSystemPushforward

open Bicategory

variable {Y Z : SSet.{u}} {f : Y ⟶ Z} {C : QCat.{u}} (E : LocalSystemPushforward f C)

noncomputable def integral (μ : E.pushRight ⟶ E.pushLeft) {A : QCat.{u}}
    {a b : A ⟶ localSystems Z C}
    (g : a ≫ localSystemPullback f C ⟶ b ≫ localSystemPullback f C) : a ⟶ b :=
  (ρ_ a).inv ≫ a ◁ E.rightAdj.unit ≫ (α_ _ _ _).inv ≫ g ▷ E.pushRight ≫ (α_ _ _ _).hom ≫
    b ◁ (_ ◁ μ) ≫ b ◁ E.leftAdj.counit ≫ (ρ_ b).hom

end LocalSystemPushforward

namespace LocalSystemPushforward

open Bicategory

variable {X : SSet.{u}} {C : QCat.{u}} (E : LocalSystemPushforward (pathFibration X) C)

open MonoidalCategory in
noncomputable def fiberRight (x y : X _⦋0⦌) (HP : LocalSystemHomology (pathSpace X x y) C) :
    E.pushRight ≫ localSystemEval (X ⊗ X) C (x, y) ⟶
      localSystemPullback (pathSpaceι X x y) C ≫ HP.cohomology :=
  Bicategory.mateEquiv E.rightAdj HP.cohomologyAdj (pathSpaceSquareIso X C x y).inv

open MonoidalCategory in
noncomputable def fiberLeft (x y : X _⦋0⦌) (HP : LocalSystemHomology (pathSpace X x y) C) :
    localSystemPullback (pathSpaceι X x y) C ≫ HP.homology ⟶
      E.pushLeft ≫ localSystemEval (X ⊗ X) C (x, y) :=
  (Bicategory.mateEquiv E.leftAdj HP.homologyAdj).symm (pathSpaceSquareIso X C x y).hom

end LocalSystemPushforward

open Bicategory in
noncomputable def localSystemNormMate {Y W : SSet.{u}} {C A : QCat.{u}}
    {p : A ⟶ localSystems Y C} {L R : localSystems Y C ⟶ A} (adjL : L ⊣ p) (adjR : p ⊣ R)
    {π₁ π₂ : W ⟶ Y} (hsq : p ≫ localSystemPullback π₁ C = p ≫ localSystemPullback π₂ C)
    (N : L ⟶ R) : localSystemPullback π₁ C ⟶ localSystemPullback π₂ C :=
  (λ_ _).inv ≫ adjL.unit ▷ _ ≫ (α_ _ _ _).hom ≫ L ◁ eqToHom hsq ≫ N ▷ _ ≫ (α_ _ _ _).inv ≫
    adjR.counit ▷ _ ≫ (λ_ _).hom

def IsLocalSystemPullback {Y Z : SSet.{u}} (f : Y ⟶ Z) {C A : QCat.{u}}
    (p : A ⟶ localSystems Y C) : Prop :=
  ∃ (j : A ⟶ localSystems Z C) (j' : localSystems Z C ⟶ A),
    j ≫ j' = 𝟙 A ∧ j' ≫ j = 𝟙 _ ∧ j ≫ localSystemPullback f C = p

open Bicategory in
inductive IsAmbidexterityTransformationAlong (C : QCat.{u}) :
    {Y Z : SSet.{u}} → (f : Y ⟶ Z) → {A : QCat.{u}} → (p : A ⟶ localSystems Y C) →
      {L R : localSystems Y C ⟶ A} → (L ⊣ p) → (p ⊣ R) → (R ⟶ L) → Prop
  | contractible {Y Z : SSet.{u}} (f : Y ⟶ Z) {A : QCat.{u}} (p : A ⟶ localSystems Y C)
      {L R : localSystems Y C ⟶ A} (adjL : L ⊣ p) (adjR : p ⊣ R) (μ : R ⟶ L)
      (hp : IsLocalSystemPullback f p) (hf : trivialFibrations f)
      (hμ : (λ_ _).inv ≫ adjL.unit ▷ R ≫ (α_ _ _ _).hom = μ ≫ (ρ_ _).inv ≫ L ◁ adjR.unit) :
      IsAmbidexterityTransformationAlong C f p adjL adjR μ
  | step {Y Z : SSet.{u}} (f : Y ⟶ Z) {A : QCat.{u}} (p : A ⟶ localSystems Y C)
      {L R : localSystems Y C ⟶ A} (adjL : L ⊣ p) (adjR : p ⊣ R) (μ : R ⟶ L)
      (hp : IsLocalSystemPullback f p) (hf : ¬ trivialFibrations f)
      (W : SSet.{u}) (π₁ π₂ : W ⟶ Y) (hπ : π₁ ≫ f = π₂ ≫ f)
      (hW : IsLimit (PullbackCone.mk π₁ π₂ hπ))
      (P : SSet.{u}) (ι : P ⟶ (ihom Δ[1]).obj Y) (c : P ⟶ Z)
      (hι : ι ≫ (ihom Δ[1]).map f = c ≫ curry (snd Δ[1] Z))
      (hP : IsLimit (PullbackCone.mk ι c hι))
      (e : P ⟶ W) (he₁ : e ≫ π₁ = ι ≫ pathFibration Y ≫ fst Y Y)
      (he₂ : e ≫ π₂ = ι ≫ pathFibration Y ≫ snd Y Y)
      (E : LocalSystemPushforward e C) (μE : E.pushRight ⟶ E.pushLeft)
      (hE : IsAmbidexterityTransformationAlong C e (localSystemPullback e C) E.leftAdj E.rightAdj
        μE)
      (ρ : localSystemPullback π₁ C ≫ localSystemPullback e C ⟶
        localSystemPullback π₂ C ≫ localSystemPullback e C)
      (hρ : IsHomotopyClassOf ρ (pathTransport Y C ≫ (pre ι).app C.obj))
      (hsq : p ≫ localSystemPullback π₁ C = p ≫ localSystemPullback π₂ C)
      (Nm : L ⟶ R) (hNm : localSystemNormMate adjL adjR hsq Nm = E.integral μE ρ)
      (hinv : Nm ≫ μ = 𝟙 _ ∧ μ ≫ Nm = 𝟙 _) :
      IsAmbidexterityTransformationAlong C f p adjL adjR μ

def IsAmbidexterityTransformation (C : QCat.{u}) (X : SSet.{u}) (H : LocalSystemHomology X C)
    (μ : H.cohomology ⟶ H.homology) : Prop :=
  KanComplex X ∧ (∃ k : ℕ, IsTruncatedAux k X) ∧
    IsAmbidexterityTransformationAlong C (toUnit X) (constLocalSystem X C) H.homologyAdj
      H.cohomologyAdj μ

def IsAmbidextrousKanComplex (C : QCat.{u}) (X : SSet.{u}) : Prop :=
  ∃ (H : LocalSystemHomology X C) (μ : H.cohomology ⟶ H.homology),
    IsAmbidexterityTransformation C X H μ

/-- Short name for the infinity-category of spaces, the namespace of `kanComplexNerve.point`. -/
noncomputable abbrev kanComplexNerve : SSet.{u + 1} :=
  infinityCategoryOfSpaces.{u}

noncomputable def kanComplexNerve.edgeMap (s : kanComplexNerve.{u} _⦋1⦌) :
    (s.obj ⟨⟨0⟩⟩).obj ⟶ (s.obj ⟨⟨1⟩⟩).obj :=
  ((SimplicialCategory.homEquiv' _ _).symm ((s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _
    (SimplicialCategory.homEquiv' _ _
      { I := Set.univ
        left := trivial
        right := trivial
        left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
        le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ }))).hom

end SSet
