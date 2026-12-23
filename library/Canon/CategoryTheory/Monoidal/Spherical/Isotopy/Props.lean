import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Paths


noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

def wIso {X : Type*} (c : X → C) (p u q : List (X × ZMod 2)) :
    wordObj c (p ++ u ++ q) ≅ (wordObj c p ⊗ wordObj c u) ⊗ wordObj c q :=
  wordObjAppendIso c (p ++ u) q ≪≫ whiskerRightIso (wordObjAppendIso c p u) _

theorem evalPath_comp' {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    {x y z : B S} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    evalPath c β (p.comp q) = evalPath c β p ≫ evalPath c β q := by
  induction q with
  | nil => simp [AutonomousSignature.evalPath]
  | cons q e ih => simp [AutonomousSignature.evalPath, ih]


variable (C) in
def AppendAssocProp : Prop :=
  ∀ (X : Type w) (c : X → C) (l₁ l₂ l₃ : List (X × ZMod 2)),
    (wordObjAppendIso c (l₁ ++ l₂) l₃).hom ≫ (wordObjAppendIso c l₁ l₂).hom ▷ _ ≫
        (α_ _ _ _).hom =
      eqToHom (congrArg (wordObj c) (List.append_assoc l₁ l₂ l₃)) ≫
        (wordObjAppendIso c l₁ (l₂ ++ l₃)).hom ≫ _ ◁ (wordObjAppendIso c l₂ l₃).hom

variable (C) in
def AppendNilProp : Prop :=
  ∀ (X : Type w) (c : X → C) (l : List (X × ZMod 2)),
    (wordObjAppendIso c l []).hom =
      eqToHom (congrArg (wordObj c) (List.append_nil l)) ≫ (ρ_ _).inv

variable (C) in
def LayProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (x y : B S) (p : Word S) (g : S.Generator (ZMod 2)) (q : Word S)
    (hx : x.word = p ++ g.dom pivotalLabels ++ q) (hy : y.word = p ++ g.cod pivotalLabels ++ q),
    evalPath c β (lay x y p g q hx hy) =
      eqToHom (congrArg (wordObj c) hx) ≫ (wIso c p _ q).hom ≫
        (wordObj c p ◁ evalGenerator c β g) ▷ wordObj c q ≫ (wIso c p _ q).inv ≫
          eqToHom (congrArg (wordObj c) hy.symm)


variable (C) in
def EvalWhiskerProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (p q : Word S) {u z : B S} (M : Quiver.Path u z),
    evalPath c β ((whisker p q).mapPath M) =
      (wIso c p u.word q).hom ≫ (wordObj c p ◁ evalPath c β M) ▷ wordObj c q ≫
        (wIso c p z.word q).inv

variable (C) in
def InterchangeProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (g h : S.Generator (ZMod 2)) (m : Word S),
    evalPath c β (ichL g h m) = evalPath c β (ichR g h m)

variable (C) in
def ZigzagProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (x : S.Obj) (n : ZMod 2), evalPath c β (zig x n) = evalPath c β .nil

variable (C) in
def Zigzag'Prop : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (x : S.Obj) (n : ZMod 2), evalPath c β (zag x n) = evalPath c β .nil

variable (C) in
def RotationProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (f : S.Hom), evalPath c β (fullRot f) = evalPath c β (box f)


def unitDualDualIso : 𝟙_ C ≅ (LeftRigidCategory.leftDual
    (LeftRigidCategory.leftDual (𝟙_ C)).leftDual).leftDual :=
  letI e : (LeftRigidCategory.leftDual (𝟙_ C)).leftDual ≅ 𝟙_ C :=
    leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit
  leftDualIso (exactPairingCongrRight (X := 𝟙_ C) (Y' := 𝟙_ C) e)
    (LeftRigidCategory.leftDual (LeftRigidCategory.leftDual (𝟙_ C)).leftDual).exact

variable (C) in
def PivotUnitProp : Prop := (pivot (𝟙_ C)).hom = (unitDualDualIso (C := C)).hom

variable (C) in
def PivotLeftDualProp : Prop :=
  ∀ A : C, (pivot (ᘁA)).hom ≫ leftAdjointMate (pivot A).hom = 𝟙 _


@[instance_reducible]
def wordPairing {S : AutonomousSignature.{w}} (c : S.Obj → C) : (w : Word S) →
    ExactPairing (wordObj c (bar w)) (wordObj c w)
  | [] => exactPairingUnit
  | a :: w =>
    letI := wordPairing c w
    letI := wirePairing (c a.1) a.2
    letI : ExactPairing (wordObj c (bar w) ⊗ wireObj (c a.1) (a.2 + 1)) (wordObj c (a :: w)) :=
      ExactPairing.tensor
    exactPairingCongrLeft
      (eqToIso (congrArg (wordObj c) (by simp [bar])) ≪≫
        wordObjAppendIso c (bar w) [(a.1, a.2 + 1)] ≪≫ whiskerLeftIso _ (ρ_ _) :
        wordObj c (bar (a :: w)) ≅ wordObj c (bar w) ⊗ wireObj (c a.1) (a.2 + 1))

def mateW {S : AutonomousSignature.{w}} (c : S.Obj → C) {D E : Word S}
    (f : wordObj c D ⟶ wordObj c E) :
    wordObj c (bar E) ⟶ wordObj c (bar D) :=
  (λ_ _).inv ≫ (wordPairing c D).coevaluation' ▷ _ ≫ (_ ◁ f) ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (wordPairing c E).evaluation' ≫ (ρ_ _).hom

variable (C) in
def CapWProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (w p q : Word S) (x y : B S) (hx : x.word = p ++ q) (hy : y.word = p ++ bar w ++ w ++ q),
    evalPath c β (capW w p q x y hx hy) =
      eqToHom (congrArg (wordObj c) (by simp [hx] : x.word = p ++ [] ++ q)) ≫
        (wIso c p [] q).hom ≫
        (wordObj c p ◁ ((wordPairing c w).coevaluation' ≫
          (wordObjAppendIso c (bar w) w).inv)) ▷ wordObj c q ≫
        (wIso c p (bar w ++ w) q).inv ≫
        eqToHom (congrArg (wordObj c) (by simp [hy] : p ++ (bar w ++ w) ++ q = y.word))

variable (C) in
def CupWProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (w p q : Word S) (x y : B S) (hx : x.word = p ++ w ++ bar w ++ q) (hy : y.word = p ++ q),
    evalPath c β (cupW w p q x y hx hy) =
      eqToHom (congrArg (wordObj c) (by simp [hx] : x.word = p ++ (w ++ bar w) ++ q)) ≫
        (wIso c p (w ++ bar w) q).hom ≫
        (wordObj c p ◁ ((wordObjAppendIso c w (bar w)).hom ≫
          (wordPairing c w).evaluation')) ▷ wordObj c q ≫
        (wIso c p [] q).inv ≫
        eqToHom (congrArg (wordObj c) (by simp [hy] : p ++ [] ++ q = y.word))

variable (C) in
def RotMateProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    {x y : B S} (P : Quiver.Path x y) (x' y' : B S) (hx : x'.word = bar y.word)
    (hy : y'.word = bar x.word),
    evalPath c β (rot P x' y' hx hy) =
      eqToHom (congrArg (wordObj c) hx) ≫ mateW c (evalPath c β P) ≫
        eqToHom (congrArg (wordObj c) hy.symm)

def jW {S : AutonomousSignature.{w}} (c : S.Obj → C) (w : Word S) :
    wordObj c w ≅ (ᘁ(ᘁ(wordObj c w)) : C) :=
  letI ψ : wordObj c (bar w) ≅ (ᘁ(wordObj c w) : C) :=
    leftDualIso (wordPairing c w) inferInstance
  eqToIso (congrArg (wordObj c) (bar_bar w).symm) ≪≫
    leftDualIso (wordPairing c (bar w))
      (exactPairingCongrRight (X := (ᘁ(ᘁ(wordObj c w)) : C)) ψ)

variable (C) in
def WordPivotProp : Prop :=
  ∀ (S : AutonomousSignature.{w}) (c : S.Obj → C) (w : Word S),
    (jW c w).hom = (pivot (wordObj c w)).hom

end CategoryTheory.PivotalIsotopy
