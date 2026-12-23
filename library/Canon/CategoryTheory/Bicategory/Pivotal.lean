import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Strict.Basic


universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

structure PlanarPivotal where
  dual {a b : B} : (a ⟶ b) → (b ⟶ a)
  adj {a b : B} (f : a ⟶ b) : f ⊣ dual f
  dual_id (a : B) : dual (𝟙 a) = 𝟙 a
  dual_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : dual (f ≫ g) = dual g ≫ dual f
  unit_id (a : B) :
    (adj (𝟙 a)).unit ≫ eqToHom (congrArg (𝟙 a ≫ ·) (dual_id a)) = (Adjunction.id a).unit
  counit_id (a : B) :
    eqToHom (congrArg (· ≫ 𝟙 a) (dual_id a)).symm ≫ (adj (𝟙 a)).counit =
      (Adjunction.id a).counit
  unit_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (adj (f ≫ g)).unit ≫ eqToHom (congrArg ((f ≫ g) ≫ ·) (dual_comp f g)) =
      ((adj f).comp (adj g)).unit
  counit_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    eqToHom (congrArg (· ≫ (f ≫ g)) (dual_comp f g)).symm ≫ (adj (f ≫ g)).counit =
      ((adj f).comp (adj g)).counit
  dual_dual {a b : B} (f : a ⟶ b) : dual (dual f) = f
  mate_eq {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    conjugateEquiv (adj g) (adj f) α = (conjugateEquiv (adj (dual f)) (adj (dual g))).symm
      (eqToHom (dual_dual f) ≫ α ≫ eqToHom (dual_dual g).symm)

variable {B}

namespace PlanarPivotal

variable (P : PlanarPivotal B) {a b : B} {f : a ⟶ b}

def leftTrace (α : f ⟶ f) : 𝟙 a ⟶ 𝟙 a :=
  (P.adj f).unit ≫ α ▷ P.dual f ≫ eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f).symm) ≫
    (P.adj (P.dual f)).counit

def rightTrace (α : f ⟶ f) : 𝟙 b ⟶ 𝟙 b :=
  (P.adj (P.dual f)).unit ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f)) ≫
    P.dual f ◁ α ≫ (P.adj f).counit

end PlanarPivotal

variable (B) in
structure MonoidalPlanarPivotal (M : MonoidalBicategory B) extends PlanarPivotal B where
  dual_tensorLeft (A : B) {X Y : B} (f : X ⟶ Y) :
    dual (M.tensorHom (𝟙 A) f) = M.tensorHom (𝟙 A) (dual f)
  dual_tensorRight (A : B) {X Y : B} (f : X ⟶ Y) :
    dual (M.tensorHom f (𝟙 A)) = M.tensorHom (dual f) (𝟙 A)
  unit_tensorLeft (A : B) {X Y : B} (f : X ⟶ Y) :
    (adj (M.tensorHom (𝟙 A) f)).unit ≫ eqToHom (congrArg (_ ≫ ·) (dual_tensorLeft A f)) =
      (((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapAdjunction (adj f)).unit
  counit_tensorLeft (A : B) {X Y : B} (f : X ⟶ Y) :
    eqToHom (congrArg (· ≫ _) (dual_tensorLeft A f)).symm ≫
      (adj (M.tensorHom (𝟙 A) f)).counit =
      (((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapAdjunction (adj f)).counit
  unit_tensorRight (A : B) {X Y : B} (f : X ⟶ Y) :
    (adj (M.tensorHom f (𝟙 A))).unit ≫ eqToHom (congrArg (_ ≫ ·) (dual_tensorRight A f)) =
      (((Prod.sectL B A).toPseudofunctor.comp M.tensor).mapAdjunction (adj f)).unit
  counit_tensorRight (A : B) {X Y : B} (f : X ⟶ Y) :
    eqToHom (congrArg (· ≫ _) (dual_tensorRight A f)).symm ≫
      (adj (M.tensorHom f (𝟙 A))).counit =
      (((Prod.sectL B A).toPseudofunctor.comp M.tensor).mapAdjunction (adj f)).counit

namespace PivotalTwist

variable {M : MonoidalBicategory B} [Bicategory.Strict B]
  {hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors}

include hG

theorem tensorMap_split {X X' Y Y' : B} (g : X ⟶ X') (h : Y ⟶ Y') :
    M.tensor.map (g ×ₘ h) = M.tensorHom g (𝟙 Y) ≫ M.tensorHom (𝟙 X') h := by
  obtain ⟨e, -⟩ := hG.isCubical.2.1 g (𝟙 Y) h
  have h' : Prod.mkHom g (𝟙 Y) ≫ Prod.mkHom (𝟙 X') h = Prod.mkHom g h := by
    conv_rhs => rw [← Bicategory.Strict.comp_id g, ← Bicategory.Strict.id_comp h]
    rfl
  rw [h'] at e; exact e

end PivotalTwist

namespace MonoidalBicategory.DualPair

variable {M : MonoidalBicategory B} (P Q : M.DualPair)

def rightMate (f : P.left ⟶ Q.left) : Q.right ⟶ P.right :=
  @id (Q.right ⟶ M.tensorObj M.tensorUnit.unit Q.right)
      (M.tensorUnit.leftUnitor.inv.app Q.right) ≫
    M.tensorHom P.coev (𝟙 Q.right) ≫ M.assocApp P.right P.left Q.right ≫
    M.tensorHom (𝟙 P.right) (M.tensorHom f (𝟙 Q.right)) ≫ M.tensorHom (𝟙 P.right) Q.ev ≫
    M.tensorUnit.rApp P.right

def leftMate (f : P.right ⟶ Q.right) : Q.left ⟶ P.left :=
  @id (Q.left ⟶ M.tensorObj Q.left M.tensorUnit.unit)
      (M.tensorUnit.rightUnitor.inv.app Q.left) ≫
    M.tensorHom (𝟙 Q.left) P.coev ≫ M.tensorHom (𝟙 Q.left) (M.tensorHom f (𝟙 P.left)) ≫
    M.assocInvApp Q.left Q.right P.left ≫ M.tensorHom Q.ev (𝟙 P.left) ≫ M.tensorUnit.lApp P.left

def rightMate₂ {f g : P.left ⟶ Q.left} (α : f ⟶ g) : P.rightMate Q f ⟶ P.rightMate Q g :=
  _ ◁ (_ ◁ (_ ◁ (M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ M.tensor.map₂ (α ×ₘ 𝟙 (𝟙 Q.right))) ▷ _)))

def leftMate₂ {f g : P.right ⟶ Q.right} (α : f ⟶ g) : P.leftMate Q f ⟶ P.leftMate Q g :=
  _ ◁ (_ ◁ (M.tensor.map₂ (𝟙 (𝟙 Q.left) ×ₘ M.tensor.map₂ (α ×ₘ 𝟙 (𝟙 P.left))) ▷ _))

section Gray

variable [Bicategory.Strict B] (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)

local notation "𝕀" => M.tensorUnit.unit
local infixr:70 " ⊗ₒ " => M.tensorObj
local infixr:70 " ⊗ₕ " => M.tensorHom

def tensorCoev : 𝕀 ⟶ (Q.right ⊗ₒ P.right) ⊗ₒ (P.left ⊗ₒ Q.left) :=
  Q.coev ≫ eqToHom (congrArg (Q.right ⊗ₒ ·) (hG.tensorObj_unit_left Q.left).symm) ≫
    (𝟙 Q.right ⊗ₕ (P.coev ⊗ₕ 𝟙 Q.left)) ≫ eqToHom (by simp only [hG.tensorObj_assoc])

def tensorEv : (P.left ⊗ₒ Q.left) ⊗ₒ (Q.right ⊗ₒ P.right) ⟶ 𝕀 :=
  eqToHom (by simp only [hG.tensorObj_assoc] :
      _ = P.left ⊗ₒ ((Q.left ⊗ₒ Q.right) ⊗ₒ P.right)) ≫
    (𝟙 P.left ⊗ₕ (Q.ev ⊗ₕ 𝟙 P.right)) ≫
    eqToHom (congrArg (P.left ⊗ₒ ·) (hG.tensorObj_unit_left P.right)) ≫ P.ev

/-- The interchanger in the left cusp of `P.left ⊗ Q.left`: it moves the coevaluation of `P` from
before the evaluation of `Q` to after it. -/
def tensorCuspLeftSwap :=
  (eqToHom (hG.tensorObj_unit_right (P.left ⊗ₒ Q.left)).symm ≫
      (𝟙 (P.left ⊗ₒ Q.left) ⊗ₕ Q.coev) ≫
      eqToHom (by simp only [hG.tensorObj_assoc] :
        _ = (P.left ⊗ₒ (Q.left ⊗ₒ Q.right)) ⊗ₒ Q.left)) ◁
    (((tensorator M.tensor (𝟙 (P.left ⊗ₒ (Q.left ⊗ₒ Q.right)))
        ((𝟙 P.left ⊗ₕ Q.ev) ≫ eqToHom (hG.tensorObj_unit_right P.left))
        (eqToHom (hG.tensorObj_unit_left Q.left).symm ≫ (P.coev ⊗ₕ 𝟙 Q.left))
        (𝟙 ((P.right ⊗ₒ P.left) ⊗ₒ Q.left))).hom ≫
      eqToHom (by rw [Category.id_comp, Category.comp_id]
                  exact PivotalTwist.tensorMap_split (hG := hG) _ _ :
        _ = (((𝟙 P.left ⊗ₕ Q.ev) ≫ eqToHom (hG.tensorObj_unit_right P.left)) ⊗ₕ 𝟙 Q.left) ≫
          (𝟙 P.left ⊗ₕ (eqToHom (hG.tensorObj_unit_left Q.left).symm ≫
            (P.coev ⊗ₕ 𝟙 Q.left))))) ▷
      (eqToHom (by simp only [hG.tensorObj_assoc] :
          _ = (P.left ⊗ₒ P.right) ⊗ₒ (P.left ⊗ₒ Q.left)) ≫
        (P.ev ⊗ₕ 𝟙 (P.left ⊗ₒ Q.left)) ≫ eqToHom (hG.tensorObj_unit_left (P.left ⊗ₒ Q.left))))

def tensorCuspLeftCusps :=
  (M.tensorHomIso (Iso.refl (𝟙 P.left)) Q.cuspLeft).hom ▷
      (M.leftCuspPath P.ev P.coev ⊗ₕ 𝟙 Q.left) ≫
    (𝟙 P.left ⊗ₕ 𝟙 Q.left) ◁ (M.tensorHomIso P.cuspLeft (Iso.refl (𝟙 Q.left))).hom

/-- The interchanger in the right cusp of `P.left ⊗ Q.left`: it moves the coevaluation of `P` from
before the evaluation of `Q` to after it.

Convention: right cusps run from the zigzag to the identity, so this cell is inverse to that of `D`.
Here `D` is the cusp written from the identity to the zigzag. -/
def tensorCuspRightSwap :=
  (eqToHom (hG.tensorObj_unit_left (Q.right ⊗ₒ P.right)).symm ≫
      (Q.coev ⊗ₕ 𝟙 (Q.right ⊗ₒ P.right)) ≫
      eqToHom (hG.tensorObj_assoc Q.right Q.left (Q.right ⊗ₒ P.right))) ◁
    ((eqToHom (by rw [Category.id_comp, Category.comp_id]
                  exact (PivotalTwist.tensorMap_split (hG := hG) _ _).symm :
          ((eqToHom (hG.tensorObj_unit_right Q.right).symm ≫ (𝟙 Q.right ⊗ₕ P.coev)) ⊗ₕ 𝟙 _) ≫
            (𝟙 _ ⊗ₕ (eqToHom (hG.tensorObj_assoc Q.left Q.right P.right).symm ≫
              (Q.ev ⊗ₕ 𝟙 P.right) ≫ eqToHom (hG.tensorObj_unit_left P.right))) = _) ≫
      (tensorator M.tensor (𝟙 Q.right)
        (eqToHom (hG.tensorObj_unit_right Q.right).symm ≫ (𝟙 Q.right ⊗ₕ P.coev))
        (eqToHom (hG.tensorObj_assoc Q.left Q.right P.right).symm ≫ (Q.ev ⊗ₕ 𝟙 P.right) ≫
          eqToHom (hG.tensorObj_unit_left P.right))
        (𝟙 P.right)).inv) ▷
      (eqToHom (by simp only [hG.tensorObj_assoc] :
          _ = (Q.right ⊗ₒ P.right) ⊗ₒ (P.left ⊗ₒ P.right)) ≫
        (𝟙 (Q.right ⊗ₒ P.right) ⊗ₕ P.ev) ≫
        eqToHom (hG.tensorObj_unit_right (Q.right ⊗ₒ P.right))))

/-- The right cusps of `Q` and `P`, applied in this order to the two zigzags that make up the
right cusp of `P.left ⊗ Q.left`.

Convention: right cusps run from the zigzag to the identity, so this cell is inverse to that of `D`.
Here `D` is the cusp written from the identity to the zigzag. -/
def tensorCuspRightCusps :=
  (M.tensorHomIso Q.cuspRight (Iso.refl (𝟙 P.right))).hom ▷
      (𝟙 Q.right ⊗ₕ M.rightCuspPath P.ev P.coev) ≫
    (𝟙 Q.right ⊗ₕ 𝟙 P.right) ◁ (M.tensorHomIso (Iso.refl (𝟙 Q.right)) P.cuspRight).hom

end Gray

end MonoidalBicategory.DualPair

namespace PivotalTwist

variable {M : MonoidalBicategory B} [Bicategory.Strict B]
  {hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors}

section Gray

include hG

theorem tensorHom_comp_id {X Y Z : B} (W : B) (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) :
    M.tensorHom (g₁ ≫ g₂) (𝟙 W) = M.tensorHom g₁ (𝟙 W) ≫ M.tensorHom g₂ (𝟙 W) := by
  obtain ⟨e, -⟩ := hG.isCubical.2.2 g₁ g₂ (𝟙 W)
  have h : Prod.mkHom g₁ (𝟙 W) ≫ Prod.mkHom g₂ (𝟙 W) = Prod.mkHom (g₁ ≫ g₂) (𝟙 W) := by
    conv_rhs => rw [← Bicategory.Strict.id_comp (𝟙 W)]
    rfl
  rw [h] at e; exact e

theorem tensorHom_id_comp (W : B) {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) :
    M.tensorHom (𝟙 W) (g₁ ≫ g₂) = M.tensorHom (𝟙 W) g₁ ≫ M.tensorHom (𝟙 W) g₂ := by
  obtain ⟨e, -⟩ := hG.isCubical.2.1 (𝟙 W) g₁ g₂
  have h : Prod.mkHom (𝟙 W) g₁ ≫ Prod.mkHom (𝟙 W) g₂ = Prod.mkHom (𝟙 W) (g₁ ≫ g₂) := by
    conv_rhs => rw [← Bicategory.Strict.id_comp (𝟙 W)]
    rfl
  rw [h] at e; exact e

theorem tensorHom_id_id (X Y : B) : M.tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (M.tensorObj X Y) := by
  obtain ⟨e, -⟩ := hG.isCubical.1 (X, Y)
  exact e

theorem tensorHom_eqToHom_id {X X' : B} (h : X = X') (W : B) :
    M.tensorHom (eqToHom h) (𝟙 W) = eqToHom (by rw [h]) := by
  subst h; simpa only [eqToHom_refl] using tensorHom_id_id (hG := hG) X W

theorem tensorHom_id_eqToHom (W : B) {X X' : B} (h : X = X') :
    M.tensorHom (𝟙 W) (eqToHom h) = eqToHom (by rw [h]) := by
  subst h; simpa only [eqToHom_refl] using tensorHom_id_id (hG := hG) W X

theorem tensorHom_assoc {X Y Z X' Y' Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    M.tensorHom (M.tensorHom f g) h = eqToHom (hG.tensorObj_assoc X Y Z) ≫
      M.tensorHom f (M.tensorHom g h) ≫ eqToHom (hG.tensorObj_assoc X' Y' Z').symm := by
  obtain ⟨e, -⟩ := hG.assocNat f g h
  have e' := congrArg (· ≫ eqToHom (hG.tensorObj_assoc X' Y' Z').symm) e
  simpa only [hG.assocApp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using e'

theorem tensorHom_unit_left {X X' : B} (x : X ⟶ X') :
    M.tensorHom (𝟙 M.tensorUnit.unit) x = eqToHom (hG.tensorObj_unit_left X) ≫ x ≫
      eqToHom (hG.tensorObj_unit_left X').symm := by
  obtain ⟨e, -⟩ := hG.lNat x
  have e' := congrArg (· ≫ eqToHom (hG.tensorObj_unit_left X').symm) e
  simpa only [hG.lApp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using e'

theorem tensorHom_unit_right {X X' : B} (x : X ⟶ X') :
    M.tensorHom x (𝟙 M.tensorUnit.unit) = eqToHom (hG.tensorObj_unit_right X) ≫ x ≫
      eqToHom (hG.tensorObj_unit_right X').symm := by
  obtain ⟨e, -⟩ := hG.rNat x
  have e' := congrArg (· ≫ eqToHom (hG.tensorObj_unit_right X').symm) e
  simpa only [hG.rApp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using e'

theorem tensorHom_id_tensorObj (X Y : B) {Z Z' : B} (h : Z ⟶ Z') :
    M.tensorHom (𝟙 (M.tensorObj X Y)) h = eqToHom (hG.tensorObj_assoc X Y Z) ≫
      M.tensorHom (𝟙 X) (M.tensorHom (𝟙 Y) h) ≫ eqToHom (hG.tensorObj_assoc X Y Z').symm := by
  rw [← tensorHom_id_id (hG := hG) X Y, tensorHom_assoc (hG := hG)]

end Gray

theorem tensorHom_id_congr {X X' W W' : B} (g : X ⟶ X') (h : W = W') :
    M.tensorHom g (𝟙 W) = eqToHom (by rw [h]) ≫ M.tensorHom g (𝟙 W') ≫ eqToHom (by rw [h]) := by
  subst h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem id_tensorHom_congr {X X' W W' : B} (h : W = W') (g : X ⟶ X') :
    M.tensorHom (𝟙 W) g = eqToHom (by rw [h]) ≫ M.tensorHom (𝟙 W') g ≫ eqToHom (by rw [h]) := by
  subst h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

section Gray'

include hG

theorem tensorHom_id_tensorObj_right {X X' : B} (g : X ⟶ X') (Y Z W : B) :
    M.tensorHom g (𝟙 (M.tensorObj (M.tensorObj Y Z) W)) = eqToHom (by rw [hG.tensorObj_assoc]) ≫
      M.tensorHom g (𝟙 (M.tensorObj Y (M.tensorObj Z W))) ≫
      eqToHom (by rw [hG.tensorObj_assoc]) :=
  tensorHom_id_congr g (hG.tensorObj_assoc Y Z W)

end Gray'

omit [Bicategory.Strict B] in
theorem dual_eqToHom (V : PlanarPivotal B) {a b : B} (h : a = b) :
    V.dual (eqToHom h) = eqToHom h.symm := by
  subst h; simpa only [eqToHom_refl] using V.dual_id a

theorem dual_leftMate (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    (P : MonoidalPlanarPivotal B M) (pair : B → M.DualPair)
    (pair_left : ∀ A, (pair A).left = A) (pair_right_right : ∀ A, (pair (pair A).right).right = A)
    (dual_ev : ∀ A, P.dual (pair A).ev = (pair (pair A).right).coev ≫
      eqToHom (congrArg₂ M.tensorObj ((pair_right_right A).trans (pair_left A).symm) (pair_left _)))
    {A A' : B} (f : (pair A).left ⟶ (pair A').left) :
    P.dual (eqToHom (pair_left (pair A').right).symm ≫
      (pair (pair A).right).leftMate (pair (pair A').right)
        (eqToHom ((pair_right_right A).trans (pair_left A).symm) ≫ f ≫
          eqToHom ((pair_right_right A').trans (pair_left A').symm).symm) ≫
      eqToHom (pair_left (pair A).right)) =
      (pair A').rightMate (pair A) (P.dual f) := by
  have hc : ∀ X, ∃ e, P.dual (pair (pair X).right).coev = eqToHom e ≫ (pair X).ev := by
    intro X
    have h2 : (pair (pair X).right).coev = P.dual (pair X).ev ≫ eqToHom (by
        rw [pair_right_right, pair_left, pair_left]) := by
      rw [dual_ev X]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [h2, P.dual_comp, dual_eqToHom, P.dual_dual]
    exact ⟨_, rfl⟩
  have hcc : ∀ {X Y : B} (h : X = Y), (pair X).coev = (pair Y).coev ≫ eqToHom (by rw [h]) := by
    intro X Y h; subst h; simp only [eqToHom_refl, Category.comp_id]
  simp only [MonoidalBicategory.DualPair.leftMate, MonoidalBicategory.DualPair.rightMate,
    PlanarPivotal.dual_comp, hG.lApp, hG.rInvApp, hG.assocInvApp, hG.assocApp, hG.rApp,
    hG.lInvApp, id, dual_eqToHom, P.dual_tensorLeft, P.dual_tensorRight,
    Category.assoc, tensorHom_id_comp (hG := hG), tensorHom_comp_id (hG := hG),
    tensorHom_eqToHom_id (hG := hG), tensorHom_id_eqToHom (hG := hG), eqToHom_trans]
  obtain ⟨e, he⟩ := hc A
  rw [he, tensorHom_id_comp (hG := hG), tensorHom_id_eqToHom (hG := hG)]
  rw [dual_ev, hcc (pair_right_right A')]
  simp only [tensorHom_comp_id (hG := hG), tensorHom_eqToHom_id (hG := hG), Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]
  rw [tensorHom_id_congr (pair A').coev (pair_left (pair A).right),
    tensorHom_id_congr (P.dual f) (pair_left (pair A).right),
    id_tensorHom_congr (pair_left (pair A').right),
    id_tensorHom_congr (pair_left (pair A').right)]
  simp only [tensorHom_id_comp (hG := hG), tensorHom_id_eqToHom (hG := hG), Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end PivotalTwist

namespace MonoidalBicategory.DualPair

section Twist

variable {M : MonoidalBicategory B} [Bicategory.Strict B]

local notation "𝕀" => M.tensorUnit.unit
local infixr:70 " ⊗ₒ " => M.tensorObj
local infixr:70 " ⊗ₕ " => M.tensorHom

local macro "twist_simp " hG:term : tactic => `(tactic| simp only
  [MonoidalBicategory.DualPair.rightMate, MonoidalBicategory.leftCuspPath,
    MonoidalBicategory.rightCuspPath, id, IsGrayMonoid.lApp $hG, IsGrayMonoid.rApp $hG,
    IsGrayMonoid.lInvApp $hG, IsGrayMonoid.rInvApp $hG, IsGrayMonoid.assocApp $hG,
    IsGrayMonoid.assocInvApp $hG, PivotalTwist.tensorHom_comp_id (hG := $hG),
    PivotalTwist.tensorHom_id_comp (hG := $hG), PivotalTwist.tensorHom_id_id (hG := $hG),
    PivotalTwist.tensorHom_eqToHom_id (hG := $hG), PivotalTwist.tensorHom_id_eqToHom (hG := $hG),
    PivotalTwist.tensorHom_assoc (hG := $hG), PivotalTwist.tensorHom_unit_left (hG := $hG),
    PivotalTwist.tensorHom_unit_right (hG := $hG), PivotalTwist.tensorHom_id_tensorObj (hG := $hG),
    PivotalTwist.tensorHom_id_tensorObj_right (hG := $hG), Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, Category.id_comp, Category.comp_id, eqToHom_refl])

/-- The 2-morphism of the surface ribbon condition for a mate `P'.leftMate Q' f` whose dual is
`Q.rightMate P (dual f)`; `surfaceTwist` is the case of chosen duals. -/
def surfaceTwistOfMates (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    (P Q P' Q' : M.DualPair) (hA : P'.left = P.right) (hB : Q'.left = Q.right)
    (hA' : P'.right = P.left) (hB' : Q'.right = Q.left) (V : MonoidalPlanarPivotal B M)
    (f : P.left ⟶ Q.left)
    (hε : V.dual (eqToHom hB.symm ≫ P'.leftMate Q' (eqToHom hA' ≫ f ≫ eqToHom hB'.symm) ≫
      eqToHom hA) = Q.rightMate P (V.dual f)) :
    eqToHom hB.symm ≫ P'.leftMate Q' (eqToHom hA' ≫ f ≫ eqToHom hB'.symm) ≫ eqToHom hA ⟶
      P.rightMate Q f :=
  let sL : Q.right ⟶ P.right :=
    eqToHom hB.symm ≫ P'.leftMate Q' (eqToHom hA' ≫ f ≫ eqToHom hB'.symm) ≫ eqToHom hA
  let u : 𝕀 ⟶ Q.right ⊗ₒ P.left := Q.coev ≫ (𝟙 Q.right ⊗ₕ V.dual f)
  let h : P.left ⊗ₒ Q.right ⟶ 𝕀 := (f ⊗ₕ 𝟙 Q.right) ≫ Q.ev
  let X₃ : Q.right ⟶ (𝕀 ⊗ₒ 𝕀) ⊗ₒ Q.right :=
    eqToHom (by rw [hG.tensorObj_unit_left, hG.tensorObj_unit_left])
  let Y₃ : ((Q.right ⊗ₒ P.left) ⊗ₒ (P.right ⊗ₒ P.left)) ⊗ₒ Q.right ⟶ P.right :=
    eqToHom (by simp only [hG.tensorObj_assoc] :
        _ = Q.right ⊗ₒ ((P.left ⊗ₒ P.right) ⊗ₒ P.left) ⊗ₒ Q.right) ≫
      (𝟙 Q.right ⊗ₕ (P.ev ⊗ₕ 𝟙 P.left) ⊗ₕ 𝟙 Q.right) ≫
      eqToHom (by simp only [hG.tensorObj_unit_left]) ≫
      (𝟙 Q.right ⊗ₕ (f ⊗ₕ 𝟙 Q.right)) ≫ (𝟙 Q.right ⊗ₕ Q.ev) ≫ M.tensorUnit.rApp Q.right ≫ sL
  let X₁ : Q.right ⟶ P.right ⊗ₒ (P.left ⊗ₒ Q.right) :=
    @id (Q.right ⟶ 𝕀 ⊗ₒ Q.right) (M.tensorUnit.leftUnitor.inv.app Q.right) ≫
      (P.coev ⊗ₕ 𝟙 Q.right) ≫ M.assocApp P.right P.left Q.right
  let X₂ : Q.right ⟶ Q.right ⊗ₒ (P.left ⊗ₒ Q.right) :=
    X₁ ≫ (Q.rightMate P (V.dual f) ⊗ₕ 𝟙 (P.left ⊗ₒ Q.right))
  let Y₁ : P.right ⊗ₒ (P.left ⊗ₒ Q.right) ⟶ P.right :=
    (𝟙 P.right ⊗ₕ (f ⊗ₕ 𝟙 Q.right)) ≫ (𝟙 P.right ⊗ₕ Q.ev) ≫ M.tensorUnit.rApp P.right
  eqToHom (Bicategory.Strict.id_comp sL).symm ≫ Q.cuspRight.inv ▷ sL ≫
  eqToHom (by simp only [MonoidalBicategory.DualPair.rightMate,
    MonoidalBicategory.rightCuspPath, PivotalTwist.tensorHom_id_id (hG := hG), Category.id_comp,
    Category.assoc]) ≫
  Q.rightMate₂ Q (V.adj (V.dual f)).unit ▷ sL ≫
  eqToHom (by rw [V.dual_dual, Category.id_comp]) ≫
  Q.rightMate₂ Q (V.dual f ◁ (P.cuspLeft.inv ▷ f)) ▷ sL ≫
  eqToHom (by
    rw [PivotalTwist.tensorMap_split (hG := hG) (𝟙 𝕀 ≫ u)]
    simp only [X₃, Y₃, u]
    twist_simp hG) ≫
  X₃ ◁ (M.tensor.map₂ ((tensorator M.tensor (𝟙 𝕀) u P.coev (𝟙 (P.right ⊗ₒ P.left))).inv ×ₘ
      𝟙 (𝟙 Q.right)) ▷ Y₃) ≫
  eqToHom (by
    simp only [X₃, Y₃, X₂, X₁, h]
    twist_simp hG) ≫
  X₂ ◁ ((tensorator M.tensor (𝟙 Q.right) sL h (𝟙 𝕀)).hom ▷ M.tensorUnit.rApp P.right) ≫
  eqToHom (by
    rw [PivotalTwist.tensorMap_split (hG := hG) (𝟙 Q.right ≫ sL)]
    simp only [X₂, X₁, Y₁, h, sL]
    twist_simp hG) ≫
  X₁ ◁ (M.tensor.map₂ ((eqToHom (congrArg (· ≫ sL) hε.symm) ≫ (V.adj sL).counit) ×ₘ
      𝟙 (𝟙 (P.left ⊗ₒ Q.right))) ▷ Y₁) ≫
  eqToHom (by
    simp only [X₁, Y₁, MonoidalBicategory.DualPair.rightMate,
      PivotalTwist.tensorHom_id_id (hG := hG), Category.id_comp, Category.assoc])

/-- The surface twist `θ_f : #f ⟶ f#` of a 1-morphism for chosen duals `pair` that are involutive
and whose evaluations are carried by the planar adjoints to the coevaluations of the duals. -/
def surfaceTwist (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    (V : MonoidalPlanarPivotal B M) (pair : B → M.DualPair) (pair_left : ∀ A, (pair A).left = A)
    (pair_right_right : ∀ A, (pair (pair A).right).right = A)
    (dual_ev : ∀ A, V.dual (pair A).ev = (pair (pair A).right).coev ≫
      eqToHom (congrArg₂ M.tensorObj ((pair_right_right A).trans (pair_left A).symm) (pair_left _)))
    {A A' : B} (f : A ⟶ A') :
    eqToHom (pair_left (pair A').right).symm ≫
        (pair (pair A).right).leftMate (pair (pair A').right)
          (eqToHom ((pair_right_right A).trans (pair_left A).symm) ≫
            (eqToHom (pair_left A) ≫ f ≫ eqToHom (pair_left A').symm) ≫
            eqToHom ((pair_right_right A').trans (pair_left A').symm).symm) ≫
        eqToHom (pair_left (pair A).right) ⟶
      (pair A).rightMate (pair A') (eqToHom (pair_left A) ≫ f ≫ eqToHom (pair_left A').symm) :=
  (pair A).surfaceTwistOfMates hG (pair A') (pair (pair A).right) (pair (pair A').right)
    (pair_left _) (pair_left _) ((pair_right_right A).trans (pair_left A).symm)
    ((pair_right_right A').trans (pair_left A').symm) V
    (eqToHom (pair_left A) ≫ f ≫ eqToHom (pair_left A').symm)
    (PivotalTwist.dual_leftMate hG V pair pair_left pair_right_right dual_ev _)

end Twist

end MonoidalBicategory.DualPair

variable (B) in
structure MonoidalPivotal [Bicategory.Strict B] (M : MonoidalBicategory B)
    (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    extends MonoidalPlanarPivotal B M where
  pair (A : B) : M.DualPair
  pair_left (A : B) : (pair A).left = A
  isCoherent (A : B) : (pair A).IsCoherent
  pair_right_unit : (pair M.tensorUnit.unit).right = M.tensorUnit.unit
  pair_right_tensor (A A' : B) :
    (pair (M.tensorObj A A')).right = M.tensorObj (pair A').right (pair A).right
  pair_right_right (A : B) : (pair (pair A).right).right = A
  dual_ev (A : B) : dual (pair A).ev = (pair (pair A).right).coev ≫
    eqToHom (congrArg₂ M.tensorObj ((pair_right_right A).trans (pair_left A).symm) (pair_left _))
  coev_unit : ∃ e, (pair M.tensorUnit.unit).coev = eqToHom e
  ev_unit : ∃ e, (pair M.tensorUnit.unit).ev = eqToHom e
  cuspLeft_unit : ∃ h, (pair M.tensorUnit.unit).cuspLeft.hom = eqToHom h
  cuspRight_unit : ∃ h, (pair M.tensorUnit.unit).cuspRight.hom = eqToHom h
  coev_tensor (A A' : B) :
    ∃ e, (pair (M.tensorObj A A')).coev = (pair A).tensorCoev (pair A') hG ≫ eqToHom e
  ev_tensor (A A' : B) :
    ∃ e, (pair (M.tensorObj A A')).ev = eqToHom e ≫ (pair A).tensorEv (pair A') hG
  cuspLeft_tensor (A A' : B) :
    ∃ (hL : M.tensorObj (pair A).left (pair A').left = (pair (M.tensorObj A A')).left)
      (h₁ h₂ h₃ : _),
      eqToHom hL ◁ ((pair (M.tensorObj A A')).cuspLeft.hom ▷ eqToHom hL.symm) =
        eqToHom h₁ ≫ (pair A).tensorCuspLeftSwap (pair A') hG ≫ eqToHom h₂ ≫
          (pair A).tensorCuspLeftCusps (pair A') ≫ eqToHom h₃
  cuspRight_tensor (A A' : B) :
    ∃ (hR : M.tensorObj (pair A').right (pair A).right = (pair (M.tensorObj A A')).right)
      (h₁ h₂ h₃ : _),
      eqToHom hR ◁ ((pair (M.tensorObj A A')).cuspRight.hom ▷ eqToHom hR.symm) =
        eqToHom h₁ ≫ (pair A).tensorCuspRightSwap (pair A') hG ≫ eqToHom h₂ ≫
          (pair A).tensorCuspRightCusps (pair A') ≫ eqToHom h₃
  dual_cuspRight (A : B) :
    ∃ h₁ h₂, conjugateEquiv (adj (M.rightCuspPath (pair A).ev (pair A).coev))
        (adj (𝟙 (pair A).right)) (pair A).cuspRight.inv =
      eqToHom h₁ ≫ (eqToHom (pair_left (pair A).right).symm ◁
        ((pair (pair A).right).cuspLeft.hom ▷ eqToHom (pair_left (pair A).right))) ≫ eqToHom h₂
  surfaceRibbon {A A' : B} (f : A ⟶ A') :
    ∃ h₁ h₂, MonoidalBicategory.DualPair.surfaceTwist hG toMonoidalPlanarPivotal pair pair_left
        pair_right_right dual_ev f =
      eqToHom h₁ ≫ conjugateEquiv (adj _) (adj _)
        (MonoidalBicategory.DualPair.surfaceTwist hG toMonoidalPlanarPivotal pair pair_left
          pair_right_right dual_ev (dual f)) ≫ eqToHom h₂

end CategoryTheory.Bicategory
