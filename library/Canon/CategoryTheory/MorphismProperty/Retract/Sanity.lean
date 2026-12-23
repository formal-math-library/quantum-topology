import Canon.CategoryTheory.MorphismProperty.Retract
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

namespace CategoryTheory

open Limits MorphismProperty HomotopicalAlgebra

universe v u

section Retract

variable {C : Type u} [Category.{v} C]

theorem retractArrow_self_test {X Y : C} (f : X ⟶ Y) :
    ∃ (i : X ⟶ X) (j : Y ⟶ Y) (p : X ⟶ X) (q : Y ⟶ Y),
      i ≫ p = 𝟙 X ∧ j ≫ q = 𝟙 Y ∧ i ≫ f = f ≫ j ∧ f ≫ q = p ≫ f := by
  let h : RetractArrow f f := Retract.refl _
  exact ⟨h.i.left, h.i.right, h.r.left, h.r.right, h.retract_left, h.retract_right, h.i_w,
    h.r_w.symm⟩

theorem retractArrow_of_leftLiftingProperty {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Z}
    {i : X ⟶ Y} {p : Y ⟶ Z} (h : i ≫ p = f) [HasLiftingProperty f p] :
    Nonempty (RetractArrow f i) :=
  ⟨RetractArrow.ofLeftLiftingProperty h⟩

theorem retractArrow_of_rightLiftingProperty {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Z}
    {i : X ⟶ Y} {p : Y ⟶ Z} (h : i ≫ p = f) [HasLiftingProperty i f] :
    Nonempty (RetractArrow f p) :=
  ⟨RetractArrow.ofRightLiftingProperty h⟩

end Retract

section ModelCategory

variable (C : Type u) [Category.{v} C] [ModelCategory C]

theorem cofibrations_isStableUnderCobaseChange_test :
    (cofibrations C).IsStableUnderCobaseChange ∧
      (trivialCofibrations C).IsStableUnderCobaseChange :=
  ⟨inferInstance, inferInstance⟩

end ModelCategory

section CountableComposition

variable {C : Type u} [Category.{v} C]

theorem isStableUnderCountableComposition_iff (P : MorphismProperty C) [P.RespectsIso] :
    P.IsStableUnderCountableComposition ↔ P.IsStableUnderInfiniteComposition := by
  constructor
  · intro hP
    refine ⟨fun X Y f ⟨h⟩ => ?_⟩
    have h0 : P (h.incl.app ⊥) :=
      hP.of_isColimit (F := h.F) (fun n => h.map_mem n (not_isMax n)) h.isColimit
    rw [← h.fac]
    exact (P.cancel_left_of_respectsIso _ _).2 h0
  · intro hP
    refine ⟨fun {F} hF {c} hc => ?_⟩
    let t : P.TransfiniteCompositionOfShape ℕ (c.ι.app 0) :=
      { F := F
        isoBot := Iso.refl _
        incl := c.ι
        isColimit := hc
        fac := Category.id_comp _
        map_mem := fun n _ => hF n }
    exact P.transfiniteCompositionsOfShape_le ℕ _ t.mem

theorem cofibrations_isStableUnderCountableComposition_test (C : Type u) [Category.{v} C]
    [ModelCategory C] :
    (cofibrations C).IsStableUnderCountableComposition ∧
      (trivialCofibrations C).IsStableUnderCountableComposition := by
  constructor
  · rw [← trivialFibrations_llp C, isStableUnderCountableComposition_iff]
    exact isStableUnderTransfiniteCompositionOfShape_llp _ ℕ
  · rw [← fibrations_llp C, isStableUnderCountableComposition_iff]
    exact isStableUnderTransfiniteCompositionOfShape_llp _ ℕ

def targetFalse : MorphismProperty (Codiscrete Bool) := fun _ Y _ => Y.as = false

def sourceFalse : MorphismProperty (Codiscrete Bool) := fun X _ _ => X.as = false

abbrev constFalse : ℕ ⥤ Codiscrete Bool := (Functor.const ℕ).obj ⟨false⟩

def codiscreteIsColimit {J : Type} [Category J] {F : J ⥤ Codiscrete Bool} (c : Cocone F) :
    IsColimit c where
  desc _ := ()
  fac _ _ := rfl
  uniq _ _ _ := rfl

def constFalseCocone (b : Bool) : Cocone constFalse where
  pt := ⟨b⟩
  ι := { app := fun _ => (), naturality := fun _ _ _ => rfl }

theorem not_isStableUnderCountableComposition_targetFalse :
    ¬ targetFalse.IsStableUnderCountableComposition := by
  intro h
  have := h.of_isColimit (F := constFalse) (fun _ => rfl)
    (codiscreteIsColimit (constFalseCocone true))
  simp [targetFalse, constFalseCocone] at this

theorem sourceFalse_isStableUnderCountableComposition_not_infinite :
    sourceFalse.IsStableUnderCountableComposition ∧
      ¬ sourceFalse.IsStableUnderInfiniteComposition := by
  refine ⟨⟨fun {F} hF {c} _ => hF 0⟩, fun h => ?_⟩
  let t : sourceFalse.TransfiniteCompositionOfShape ℕ
      (Codiscrete.iso (Codiscrete.mk true) (Codiscrete.mk false)).hom :=
    { F := constFalse
      isoBot := Codiscrete.iso _ _
      incl := (constFalseCocone false).ι
      isColimit := codiscreteIsColimit _
      fac := rfl
      map_mem := fun _ _ => rfl }
  have := sourceFalse.transfiniteCompositionsOfShape_le ℕ _ t.mem
  simp [sourceFalse] at this

end CountableComposition

section Inhabitant

theorem sSetMono_prepWitness : (monomorphisms SSet.{0}).IsStableUnderCountableComposition :=
  (isStableUnderCountableComposition_iff _).2 inferInstance

end Inhabitant

section Agreement

variable {C : Type u} [Category.{v} C]

theorem isStableUnderCobaseChange_agreement (P : MorphismProperty C) :
    P.IsStableUnderCobaseChange ↔
      ∀ ⦃A B C' D : C⦄ (g : A ⟶ B) (a : A ⟶ C') (b : B ⟶ D) (g' : C' ⟶ D),
        IsPushout g a b g' → P g → P g' :=
  ⟨fun h _ _ _ _ _ _ _ _ sq hg => h.of_isPushout sq.flip hg,
    fun h => ⟨fun sq hf => h _ _ _ _ sq.flip hf⟩⟩

theorem retractArrow_agreement {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V) :
    Nonempty (RetractArrow f g) ↔
      ∃ (i : X ⟶ U) (j : Y ⟶ V) (p : U ⟶ X) (q : V ⟶ Y),
        i ≫ p = 𝟙 X ∧ j ≫ q = 𝟙 Y ∧ i ≫ g = f ≫ j ∧ g ≫ q = p ≫ f := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.i.left, h.i.right, h.r.left, h.r.right, h.retract_left, h.retract_right, h.i_w,
      h.r_w.symm⟩
  · rintro ⟨i, j, p, q, hip, hjq, hi, hq⟩
    exact ⟨{ i := Arrow.homMk' i j hi
             r := Arrow.homMk' p q hq.symm
             retract := by ext <;> simp [hip, hjq] }⟩

theorem quiverHom_agreement {D : Type*} [Category D] (X Y Z : C) :
    Nonempty (Quiver.Hom (Opposite.op X) (Opposite.op Y) ≃ Quiver.Hom Y X) ∧
      (∀ (f : Quiver.Hom (Opposite.op X) (Opposite.op Y))
          (g : Quiver.Hom (Opposite.op Y) (Opposite.op Z)), (f ≫ g).unop = g.unop ≫ f.unop) ∧
      (𝟙 (Opposite.op X)).unop = 𝟙 X ∧
      (∀ F G : C ⥤ D, Quiver.Hom F G = NatTrans F G) ∧
      (∀ (F G H : C ⥤ D) (α : F ⟶ G) (β : G ⟶ H), (α ≫ β).app X = α.app X ≫ β.app X) ∧
      ∀ F : C ⥤ D, (𝟙 F : F ⟶ F).app X = 𝟙 (F.obj X) :=
  ⟨⟨opEquiv _ _⟩, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl⟩

end Agreement

end CategoryTheory
