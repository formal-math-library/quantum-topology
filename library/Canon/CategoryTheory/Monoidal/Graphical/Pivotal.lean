import Canon.CategoryTheory.Monoidal.Graphical.Signature
import Canon.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.Data.ZMod.Defs


namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v₁ v₂ u₁ u₂

namespace AutonomousObjTerm

variable {X : Type u}

def wires : AutonomousObjTerm X → List (X × Bool)
  | .of x => [(x, false)]
  | .unit => []
  | .tensor s t => s.wires ++ t.wires
  | .leftDual t => (t.wires.map fun w => (w.1, !w.2)).reverse
  | .rightDual t => (t.wires.map fun w => (w.1, !w.2)).reverse

def halfTurn (t : AutonomousObjTerm X) : Equiv.Perm (Fin (2 * t.wires.length)) :=
  Fin.revPerm

def windingLabels : AutonomousObjTerm X → List (X × ℤ)
  | .of x => [(x, 0)]
  | .unit => []
  | .tensor s t => s.windingLabels ++ t.windingLabels
  | .leftDual t => (t.windingLabels.map fun w => (w.1, w.2 - 1)).reverse
  | .rightDual t => (t.windingLabels.map fun w => (w.1, w.2 + 1)).reverse

def pivotalLabels (t : AutonomousObjTerm X) : List (X × ZMod 2) :=
  t.windingLabels.map fun w => (w.1, (w.2 : ZMod 2))

end AutonomousObjTerm

namespace AutonomousSignature

variable (S : AutonomousSignature.{u}) {L : Type}

structure LabelledBoundary (lab : AutonomousObjTerm S.Obj → List (S.Obj × L)) : Type u where
  word : List (S.Obj × L)

inductive Generator (L : Type) : Type u
  | box (f : S.Hom)
  | cap (x : S.Obj) (n : L)
  | cup (x : S.Obj) (n : L)

variable {S} [Add L] [One L] (lab : AutonomousObjTerm S.Obj → List (S.Obj × L))

def Generator.dom : S.Generator L → List (S.Obj × L)
  | .box f => lab (S.dom f)
  | .cap _ _ => []
  | .cup x n => [(x, n), (x, n + 1)]

def Generator.cod : S.Generator L → List (S.Obj × L)
  | .box f => lab (S.cod f)
  | .cap x n => [(x, n + 1), (x, n)]
  | .cup _ _ => []

structure LabelledLayer (x y : S.LabelledBoundary lab) : Type u where
  below : List (S.Obj × L)
  gen : S.Generator L
  above : List (S.Obj × L)
  src : x.word = below ++ gen.dom lab ++ above
  tgt : y.word = below ++ gen.cod lab ++ above

instance : Quiver (S.LabelledBoundary lab) where
  Hom := S.LabelledLayer lab

variable (S)

abbrev WindingDiagram (A B : AutonomousObjTerm S.Obj) : Type u :=
  Quiver.Path (⟨A.windingLabels⟩ : S.LabelledBoundary AutonomousObjTerm.windingLabels)
    ⟨B.windingLabels⟩

abbrev PivotalDiagram (A B : AutonomousObjTerm S.Obj) : Type u :=
  Quiver.Path (⟨A.pivotalLabels⟩ : S.LabelledBoundary AutonomousObjTerm.pivotalLabels)
    ⟨B.pivotalLabels⟩

end AutonomousSignature

class PivotalCategory (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [LeftRigidCategory C] where
  pivot (A : C) : A ≅ ᘁ(ᘁA)
  pivot_naturality {A B : C} (f : A ⟶ B) :
    f ≫ (pivot B).hom = (pivot A).hom ≫ leftAdjointMate (leftAdjointMate f)
  pivot_tensor (A B : C) : (pivot (A ⊗ B)).hom = ((pivot A).hom ⊗ₘ (pivot B).hom) ≫
    (leftDualTensorIso (ᘁB) (ᘁA)).inv ≫ leftAdjointMate (leftDualTensorIso A B).hom

open PivotalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

@[instance_reducible]
def Functor.mapExactPairing (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    have h := congrArg F.map (ExactPairing.coevaluation_evaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc] at h
    have h₁ := (cancel_epi _).1 h
    simp only [← Category.assoc] at h₁
    have h₂ := (cancel_mono _).1 h₁
    simp only [Category.assoc] at h₂
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
    rw [reassoc_of% h₂, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.comp_whiskerRight]
    simp only [Monoidal.ε_η, MonoidalCategory.whiskerLeft_id, LaxMonoidal.right_unitality,
      OplaxMonoidal.left_unitality, id_whiskerRight, Category.comp_id, Category.assoc,
      Category.id_comp]
  evaluation_coevaluation' := by
    have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc] at h
    have h₁ := (cancel_epi _).1 h
    simp only [← Category.assoc] at h₁
    have h₂ := (cancel_mono _).1 h₁
    simp only [Category.assoc] at h₂
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
    rw [reassoc_of% h₂, ← MonoidalCategory.comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    simp only [Monoidal.ε_η, id_whiskerRight, LaxMonoidal.left_unitality,
      OplaxMonoidal.right_unitality, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      Category.assoc, Category.id_comp]

noncomputable def Functor.mapLeftDualIso (F : C ⥤ D) [F.Monoidal] (A : C) [HasLeftDual A]
    [HasLeftDual (F.obj A)] : F.obj (ᘁA) ≅ ᘁ(F.obj A) :=
  CategoryTheory.leftDualIso (F.mapExactPairing (ᘁA) A) HasLeftDual.exact

def Functor.IsPivotal [LeftRigidCategory C] [PivotalCategory C] [LeftRigidCategory D]
    [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∀ A : C, F.map (pivot A).hom ≫ (F.mapLeftDualIso (ᘁA)).hom ≫
    leftAdjointMate (F.mapLeftDualIso A).inv = (pivot (F.obj A)).hom

noncomputable def PivotalCategory.rotateBox [LeftRigidCategory C] [PivotalCategory C] {A B : C}
    (f : A ⟶ B) : (ᘁB : C) ⟶ ᘁA :=
  @rightAdjointMate C _ _ A B { rightDual := ᘁA, exact := exactPairingCongrLeft (pivot A) }
    { rightDual := ᘁB, exact := exactPairingCongrLeft (pivot B) } f

class IsSpacialPivotal (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] : Prop extends IsSpacial C where
  spherical {A : C} (f : A ⟶ A) :
    η_ (ᘁA) A ≫ (ᘁA) ◁ (f ≫ (pivot A).hom) ≫ ε_ (ᘁ(ᘁA)) (ᘁA) =
      η_ (ᘁ(ᘁA)) (ᘁA) ≫ ((pivot A).inv ≫ f) ▷ (ᘁA) ≫ ε_ (ᘁA) A

structure StrictDuals (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] where
  tensor_assoc (X Y Z : C) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  associator_eq (X Y Z : C) : α_ X Y Z = eqToIso (tensor_assoc X Y Z)
  unit_tensor (X : C) : 𝟙_ C ⊗ X = X
  leftUnitor_eq (X : C) : λ_ X = eqToIso (unit_tensor X)
  tensor_unit (X : C) : X ⊗ 𝟙_ C = X
  rightUnitor_eq (X : C) : ρ_ X = eqToIso (tensor_unit X)
  dual : C ⥤ Cᵒᵖ
  dual_dual : dual ⋙ dual.leftOp = 𝟭 C
  dual_unit : dual.obj (𝟙_ C) = 𝟙_ Cᵒᵖ
  dual_tensor : MonoidalCategory.tensor C ⋙ dual =
    CategoryTheory.Prod.swap C C ⋙ dual.prod dual ⋙ MonoidalCategory.tensor Cᵒᵖ

end CategoryTheory
