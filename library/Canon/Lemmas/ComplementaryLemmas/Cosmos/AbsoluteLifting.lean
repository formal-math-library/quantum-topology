import Mathlib.CategoryTheory.Bicategory.Kan.IsKan
import Mathlib.CategoryTheory.Category.Cat

/-!
# Absolute liftings of functors

In the 2-category of categories a right lifting is absolute exactly when each of its values
represents the maps that its counit ends, and dually for left liftings.

## Main results

* `ComplementaryLemmas.CategoryComma.rightLift_isAbsKan_iff`
* `ComplementaryLemmas.CategoryComma.leftLift_isAbsKan_iff`
-/

universe v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.CategoryComma

variable {a b c : Cat.{v, u}} {f : b ⟶ a} {g : c ⟶ a}

/-- The constant functor, as a 1-cell. -/
abbrev constHom (w : Cat.{v, u}) {x : Cat.{v, u}} (X : x) : w ⟶ x :=
  ((Functor.const w).obj X).toCatHom

/-- An identity can be left out. -/
theorem comp_id_comp {C : Type*} [Category* C] {X Y Z : C} (l : X ⟶ Y) (m : Y ⟶ Z) :
    l ≫ 𝟙 Y ≫ m = l ≫ m := by
  rw [Category.id_comp]

/-- An identity can be left out. -/
theorem comp_comp_id {C : Type*} [Category* C] {X Y Z : C} (l : X ⟶ Y) (m : Y ⟶ Z) :
    (l ≫ 𝟙 Y) ≫ m = l ≫ m := by
  rw [Category.comp_id]

/-- **Absolute right liftings of functors are pointwise.** -/
theorem rightLift_isAbsKan_iff (t : RightLift f g) :
    Nonempty t.IsAbsKan ↔ ∀ (B : b) (C : c), Function.Bijective
      fun s : B ⟶ t.lift.toFunctor.obj C => f.toFunctor.map s ≫ t.counit.toNatTrans.app C := by
  refine ⟨fun ⟨H⟩ B C => ⟨fun s s' h => ?_, fun m => ?_⟩, fun h => ⟨fun {w} k => ?_⟩⟩
  · let τ (s : B ⟶ t.lift.toFunctor.obj C) : constHom c B ⟶ constHom c C ≫ t.lift :=
      ⟨{ app _ := s, naturality _ _ _ := by simp }⟩
    have := (H (constHom c C)).hom_ext (τ := τ s) (τ' := τ s') (Cat.Hom₂.ext (NatTrans.ext
      (funext fun X => (comp_id_comp _ _).trans (h.trans (comp_id_comp _ _).symm))))
    exact congrArg (fun m => m.toNatTrans.app C) this
  · let S : RightLift f (constHom c C ≫ g) := .mk (constHom c B)
      ⟨{ app _ := m, naturality _ _ _ := by simp }⟩
    refine ⟨((H (constHom c C)).desc S).toNatTrans.app C, (comp_id_comp _ _).symm.trans ?_⟩
    exact congrArg (fun m => m.toNatTrans.app C) ((H (constHom c C)).fac S)
  · choose inj surj using h
    have hw (s : RightLift f (k ≫ g)) (τ : s.lift ⟶ k ≫ t.lift) (X : w) :
        (τ ▷ f ≫ (t.whisker k).counit).toNatTrans.app X =
          f.toFunctor.map (τ.toNatTrans.app X) ≫ t.counit.toNatTrans.app (k.toFunctor.obj X) :=
      comp_id_comp _ _
    choose D hD using fun (s : RightLift f (k ≫ g)) (X : w) =>
      surj _ (k.toFunctor.obj X) (s.counit.toNatTrans.app X)
    let D' (s : RightLift f (k ≫ g)) : s.lift ⟶ k ≫ t.lift := ⟨{
      app := D s
      naturality X Y m := inj _ _ (by
        have h₁ : f.toFunctor.map (s.lift.toFunctor.map m) ≫ s.counit.toNatTrans.app Y =
            s.counit.toNatTrans.app X ≫ g.toFunctor.map (k.toFunctor.map m) :=
          s.counit.toNatTrans.naturality m
        have h₂ : f.toFunctor.map (t.lift.toFunctor.map (k.toFunctor.map m)) ≫
            t.counit.toNatTrans.app (k.toFunctor.obj Y) =
              t.counit.toNatTrans.app (k.toFunctor.obj X) ≫ g.toFunctor.map (k.toFunctor.map m) :=
          t.counit.toNatTrans.naturality (k.toFunctor.map m)
        change f.toFunctor.map (s.lift.toFunctor.map m ≫ D s Y) ≫ _ =
          f.toFunctor.map (D s X ≫ t.lift.toFunctor.map (k.toFunctor.map m)) ≫ _
        rw [f.toFunctor.map_comp, f.toFunctor.map_comp, Category.assoc, Category.assoc, h₂,
          ← Category.assoc (f.toFunctor.map (D s X))]
        exact (congrArg (_ ≫ ·) (hD s Y)).trans (h₁.trans (congrArg (· ≫ _) (hD s X).symm))) }⟩
    refine RightLift.IsKan.mk (fun s => RightLift.homMk (D' s) ?_) fun s τ => ?_
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun X => (hw s (D' s) X).trans (hD s X)))
    · refine CostructuredArrow.hom_ext _ _ (Cat.Hom₂.ext (NatTrans.ext (funext fun X =>
        inj _ _ (Eq.trans ?_ (hD s X).symm))))
      exact (hw s τ.left X).symm.trans (congrArg (fun m => m.toNatTrans.app X) (RightLift.w τ))

/-- **Absolute left liftings of functors are pointwise.** -/
theorem leftLift_isAbsKan_iff (t : LeftLift f g) :
    Nonempty t.IsAbsKan ↔ ∀ (B : b) (C : c), Function.Bijective
      fun s : t.lift.toFunctor.obj C ⟶ B => t.unit.toNatTrans.app C ≫ f.toFunctor.map s := by
  refine ⟨fun ⟨H⟩ B C => ⟨fun s s' h => ?_, fun m => ?_⟩, fun h => ⟨fun {w} k => ?_⟩⟩
  · let τ (s : t.lift.toFunctor.obj C ⟶ B) : constHom c C ≫ t.lift ⟶ constHom c B :=
      ⟨{ app _ := s, naturality _ _ _ := by simp }⟩
    have := (H (constHom c C)).hom_ext (τ := τ s) (τ' := τ s') (Cat.Hom₂.ext (NatTrans.ext
      (funext fun X => (comp_comp_id _ _).trans (h.trans (comp_comp_id _ _).symm))))
    exact congrArg (fun m => m.toNatTrans.app C) this
  · let S : LeftLift f (constHom c C ≫ g) := .mk (constHom c B)
      ⟨{ app _ := m, naturality _ _ _ := by simp }⟩
    refine ⟨((H (constHom c C)).desc S).toNatTrans.app C, (comp_comp_id _ _).symm.trans ?_⟩
    exact congrArg (fun m => m.toNatTrans.app C) ((H (constHom c C)).fac S)
  · choose inj surj using h
    have hw (s : LeftLift f (k ≫ g)) (τ : k ≫ t.lift ⟶ s.lift) (X : w) :
        ((t.whisker k).unit ≫ τ ▷ f).toNatTrans.app X =
          t.unit.toNatTrans.app (k.toFunctor.obj X) ≫ f.toFunctor.map (τ.toNatTrans.app X) :=
      comp_comp_id _ _
    choose D hD using fun (s : LeftLift f (k ≫ g)) (X : w) =>
      surj _ (k.toFunctor.obj X) (s.unit.toNatTrans.app X)
    let D' (s : LeftLift f (k ≫ g)) : k ≫ t.lift ⟶ s.lift := ⟨{
      app := D s
      naturality X Y m := inj _ _ (by
        have h₁ : g.toFunctor.map (k.toFunctor.map m) ≫ s.unit.toNatTrans.app Y =
            s.unit.toNatTrans.app X ≫ f.toFunctor.map (s.lift.toFunctor.map m) :=
          s.unit.toNatTrans.naturality m
        have h₂ : g.toFunctor.map (k.toFunctor.map m) ≫ t.unit.toNatTrans.app (k.toFunctor.obj Y) =
            t.unit.toNatTrans.app (k.toFunctor.obj X) ≫
              f.toFunctor.map (t.lift.toFunctor.map (k.toFunctor.map m)) :=
          t.unit.toNatTrans.naturality (k.toFunctor.map m)
        change _ ≫ f.toFunctor.map (t.lift.toFunctor.map (k.toFunctor.map m) ≫ D s Y) =
          _ ≫ f.toFunctor.map (D s X ≫ s.lift.toFunctor.map m)
        rw [f.toFunctor.map_comp, f.toFunctor.map_comp, ← Category.assoc, ← Category.assoc, ← h₂,
          Category.assoc]
        exact (congrArg (_ ≫ ·) (hD s Y)).trans (h₁.trans (congrArg (· ≫ _) (hD s X).symm))) }⟩
    refine LeftLift.IsKan.mk (fun s => LeftLift.homMk (D' s) ?_) fun s τ => ?_
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun X => (hw s (D' s) X).trans (hD s X)))
    · refine StructuredArrow.hom_ext _ _ (Cat.Hom₂.ext (NatTrans.ext (funext fun X =>
        inj _ _ (Eq.trans ?_ (hD s X).symm))))
      exact (hw s τ.right X).symm.trans (congrArg (fun m => m.toNatTrans.app X) (LeftLift.w τ))

end ComplementaryLemmas.CategoryComma
