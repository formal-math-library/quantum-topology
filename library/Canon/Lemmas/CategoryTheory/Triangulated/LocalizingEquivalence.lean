import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Equivalences detected on compact objects that generate under coproducts

A triangulated functor that preserves coproducts and is bijective on morphisms between shifts of
compact objects with compact images, which lie in no proper triangulated subcategory closed under
coproducts, is fully faithful. It is an equivalence if moreover its essential image contains such
a generating family of the target. This compares the ind-completion of a small stable subcategory
with a category in which that subcategory consists of compact objects.

## Main results

* `CategoryTheory.Functor.isClosedUnderColimitsOfShape_homBijective`: bijectivity on maps out.
* `CategoryTheory.Functor.isClosedUnderColimitsOfShape_homBijectiveFrom`: bijectivity on maps out
  of one compact object.
* `CategoryTheory.Functor.full_and_faithful_of_compact_generates`: full faithfulness.
* `CategoryTheory.Functor.isEquivalence_of_compact_generates`: equivalence.
-/

universe w v u u'

namespace CategoryTheory

open Category Limits Opposite Pretriangulated

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]

namespace Functor

variable (F : C ⥤ D)

/-- The objects from which a functor is bijective on morphisms are closed under the colimits of
each shape that it preserves. -/
theorem isClosedUnderColimitsOfShape_homBijective (J : Type*) [Category* J]
    [PreservesColimitsOfShape J F] : F.homBijective.IsClosedUnderColimitsOfShape J := by
  refine ⟨fun X hX Y => ?_⟩
  obtain ⟨hX⟩ := hX
  have hc := isColimitOfPreserves F hX.isColimit
  refine ⟨fun f g h => hX.isColimit.hom_ext fun j => (hX.prop_diag_obj j Y).1 ?_, fun φ => ?_⟩
  · rw [F.map_comp, F.map_comp, h]
  · choose f hf using fun j => (hX.prop_diag_obj j Y).2 (F.map (hX.ι.app j) ≫ φ)
    refine ⟨hX.isColimit.desc ⟨Y, ⟨f, fun i j a => ?_⟩⟩, hc.hom_ext fun j => ?_⟩
    · refine (hX.prop_diag_obj i Y).1 ?_
      dsimp
      rw [comp_id, F.map_comp, hf j, hf i, ← assoc, ← F.map_comp]
      exact congrArg (fun a => F.map a ≫ φ) (hX.w a)
    · change F.map (hX.ι.app j) ≫ F.map _ = F.map (hX.ι.app j) ≫ φ
      rw [← F.map_comp]
      exact (congrArg F.map (hX.isColimit.fac _ j)).trans (hf j)

end Functor

variable [HasShift C ℤ] [Preadditive C] [Preadditive D]

namespace Functor

variable (F : C ⥤ D) [F.Additive]

/-- The objects into which a functor is bijective on shifted morphisms from a fixed compact
object with compact image are closed under the colimits of each shape that it preserves. -/
theorem isClosedUnderColimitsOfShape_homBijectiveFrom (X : C) (J : Type*) [Category* J]
    [PreservesColimitsOfShape J F]
    [PreservesColimitsOfShape J (preadditiveCoyoneda.obj (op X))]
    [PreservesColimitsOfShape J (preadditiveCoyoneda.obj (op (F.obj X)))] :
    (F.homBijectiveFrom X).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun Z hZ n => ?_⟩
  obtain ⟨hZ⟩ := hZ
  let G₁ := shiftFunctor C n ⋙ preadditiveCoyoneda.obj (op X)
  let G₂ := shiftFunctor C n ⋙ F ⋙ preadditiveCoyoneda.obj (op (F.obj X))
  let α : G₁ ⟶ G₂ :=
    { app := fun W => AddCommGrpCat.ofHom (F.mapAddHom (X := X) (Y := W⟦n⟧))
      naturality := fun W W' f => by
        ext g
        exact F.map_comp g (f⟦n⟧' ) }
  have hα : ∀ j, IsIso (α.app (hZ.diag.obj j)) := fun j =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hZ.prop_diag_obj j n)
  let β : hZ.diag ⋙ G₁ ⟶ hZ.diag ⋙ G₂ := whiskerLeft hZ.diag α
  have : ∀ j, IsIso (β.app j) := hα
  have : IsIso β := NatIso.isIso_of_isIso_app β
  let h₁ := isColimitOfPreserves G₁ hZ.isColimit
  let h₂ := isColimitOfPreserves G₂ hZ.isColimit
  have h : α.app Z = (h₁.coconePointsIsoOfNatIso h₂ (asIso β)).hom := by
    refine h₁.hom_ext fun j => ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact α.naturality _
  exact (ConcreteCategory.isIso_iff_bijective (α.app Z)).1 (h ▸ inferInstance)

end Functor

section Triangulated

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Functor

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
  {S : ObjectProperty C}
  (hgen : ∀ Q : ObjectProperty C, Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
    (∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)) → S ≤ Q → ∀ X, Q X)
  (hc : ∀ (J : Type w) (X : C), S X →
    PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op X)))
  (hc' : ∀ (J : Type w) (X : C), S X →
    PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op (F.obj X))))
  (h : ∀ X Y, S X → S Y → ∀ n : ℤ, Function.Bijective (F.map : (X ⟶ Y⟦n⟧) → _))
include hgen hc hc' h

/-- A coproduct preserving triangulated functor that is bijective on shifted morphisms between
compact generators with compact images is fully faithful. -/
theorem full_and_faithful_of_compact_generates : F.Full ∧ F.Faithful := by
  have hbij : ∀ X, F.homBijective X := by
    refine hgen F.homBijective inferInstance inferInstance
      (fun J => F.isClosedUnderColimitsOfShape_homBijective (Discrete J)) fun X hX Y => ?_
    refine F.map_bijective_of_iso (Iso.refl X) ((shiftFunctorZero C ℤ).app Y) ?_
    refine hgen (F.homBijectiveFrom X) inferInstance inferInstance (fun J => ?_)
      (fun Z hZ => h X Z hX hZ) Y 0
    have := hc J X hX
    have := hc' J X hX
    exact F.isClosedUnderColimitsOfShape_homBijectiveFrom X (Discrete J)
  exact ⟨⟨fun {X Y} => (hbij X Y).2⟩, ⟨fun {X Y} => @(hbij X Y).1⟩⟩

/-- A coproduct preserving triangulated functor that is bijective on shifted morphisms between
compact generators with compact images, and whose essential image contains generators of the
target, is an equivalence. -/
theorem isEquivalence_of_compact_generates [CategoryTheory.IsTriangulated C]
    [CategoryTheory.IsTriangulated D] [∀ J : Type w, HasColimitsOfShape (Discrete J) C]
    {T : ObjectProperty D}
    (hgen' : ∀ Q : ObjectProperty D, Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
      (∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)) → T ≤ Q → ∀ Y, Q Y)
    (hFT : T ≤ F.essImage) : F.IsEquivalence := by
  obtain ⟨_, _⟩ := F.full_and_faithful_of_compact_generates hgen hc hc' h
  refine { essSurj := ⟨fun Y => hgen' F.essImage inferInstance inferInstance (fun J => ?_) hFT Y⟩ }
  refine ⟨fun Z hZ => ?_⟩
  obtain ⟨hZ⟩ := hZ
  choose X e using fun j : J => hZ.prop_diag_obj ⟨j⟩
  let i : Discrete.functor X ⋙ F ≅ hZ.diag := Discrete.natIso fun j => (e j.as).some
  exact ⟨colimit (Discrete.functor X), ⟨IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves F (colimit.isColimit _)) hZ.isColimit i⟩⟩

end Functor

end Triangulated

end CategoryTheory
