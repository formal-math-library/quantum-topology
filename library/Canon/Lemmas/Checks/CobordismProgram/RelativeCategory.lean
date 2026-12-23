import Canon.CobordismProgram.InvertibleTheories
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Relative categories and the relative category of targets

Barwick's relative categories are categories with a subcategory that contains all identities.  A
subcategory is given by its inclusion, a functor that is injective on objects and on arrows; its
arrows are the weak equivalences of a `CobordismProgram.RelativeCategory`, and every relative
category arises in this way.

In the relative category of targets a map is a weak equivalence as soon as the map of the
underlying `(∞, n)`-categories, the values at `⟨1⟩`, is one: a symmetric monoidal functor is an
equivalence exactly when it is one of the underlying `(∞, n)`-categories.

## Main definitions

* `Checks.relativeCategoryOfSubcategory ι`: the relative category of a subcategory.

## Main results

* `Checks.exists_subcategory`: every relative category is one of these.
* `Checks.weakEquivalences_target_iff`: the equivalences of targets.
-/

universe u v w v' w'

open CategoryTheory Opposite HigherCat CobordismProgram

namespace Checks

section Subcategory

variable {C : Type w} [Category.{v} C] {W : Type w'} [Category.{v'} W]

/-- The arrows of a category that lie in a subcategory, given by its inclusion functor. -/
def subcategoryArrows (ι : W ⥤ C) : MorphismProperty C :=
  fun _ _ f => ∃ (a b : W) (g : a ⟶ b), Arrow.mk (ι.map g) = Arrow.mk f

/-- **A category with a subcategory that contains all identities**, as a relative category. -/
def relativeCategoryOfSubcategory (ι : W ⥤ C) (hobj : Function.Injective ι.obj)
    (hid : ∀ X : C, subcategoryArrows ι (𝟙 X)) : RelativeCategory.{w, v} where
  carrier := C
  weakEquivalences := subcategoryArrows ι
  isMultiplicative :=
    { id_mem := hid
      comp_mem := by
        rintro X Y Z f f' ⟨a, b, g, hg⟩ ⟨a', b', g', hg'⟩
        obtain rfl : ι.obj a = X := congrArg Comma.left hg
        obtain rfl : ι.obj b = Y := congrArg Comma.right hg
        obtain rfl : b = a' := hobj (congrArg Comma.left hg').symm
        obtain rfl : ι.obj b' = Z := congrArg Comma.right hg'
        obtain rfl : ι.map g = f := (Arrow.mk_inj _ _).1 hg
        obtain rfl : ι.map g' = f' := (Arrow.mk_inj _ _).1 hg'
        exact ⟨a, b', g ≫ g', congrArg Arrow.mk (ι.map_comp g g')⟩ }

end Subcategory

/-- **Every relative category is that of a subcategory**: its weak equivalences are the arrows of
a category whose inclusion is injective on objects and on arrows and hits all identities. -/
theorem exists_subcategory (R : RelativeCategory.{w, v}) :
    ∃ (W : Type w) (_ : Category.{v} W) (ι : W ⥤ R) (hobj : Function.Injective ι.obj)
      (hid : ∀ X : R, subcategoryArrows ι (𝟙 X)),
      ι.Faithful ∧ relativeCategoryOfSubcategory ι hobj hid = R := by
  obtain ⟨C, P, hP⟩ := R
  have h : subcategoryArrows (wideSubcategoryInclusion P) = P := by
    ext X Y f
    refine ⟨?_, fun h => ⟨⟨X⟩, ⟨Y⟩, ⟨f, h⟩, rfl⟩⟩
    rintro ⟨a, b, g, h⟩
    obtain rfl : a.obj = X := congrArg Comma.left h
    obtain rfl : b.obj = Y := congrArg Comma.right h
    obtain rfl : g.1 = f := (Arrow.mk_inj _ _).1 h
    exact g.2
  refine ⟨WideSubcategory P, inferInstance, wideSubcategoryInclusion P, fun a b h => ?_,
    fun X => ⟨⟨X⟩, ⟨X⟩, 𝟙 _, rfl⟩, inferInstance, ?_⟩
  · cases a; cases b; exact congrArg _ h
  · unfold relativeCategoryOfSubcategory
    congr

/-- **Equivalences of symmetric monoidal `(∞, n)`-categories are those of the underlying
`(∞, n)`-categories.**  A map of targets is a weak equivalence as soon as it is one at `⟨1⟩`, in
every multidegree. -/
theorem weakEquivalences_target_iff {n : ℕ} {C C' : Target.{u} n} (G : C ⟶ C') :
    (Target n).weakEquivalences G ↔
      ∀ m, IsWeakEquivalence ((G.hom.app ((1 : ℕ) : SegalGamma)).app m) := by
  refine ⟨fun h => h _, fun h (k : ℕ) m => ?_⟩
  have hC := C.property
  have hC' := C'.property
  have (j : SegalGamma) : SSet.KanComplex ((C.obj.obj j).obj m) := (hC.2 j).2.1 m.unop
  have (j : SegalGamma) : SSet.KanComplex ((C'.obj.obj j).obj m) := (hC'.2 j).2.1 m.unop
  refine (hC'.1.2 k m).of_comp_right ?_
  have e : (G.hom.app k).app m ≫
        Limits.Pi.lift (fun β : Fin k => (C'.obj.map (SegalGamma.segalMorphism k β)).app m) =
      Limits.Pi.lift (fun β : Fin k => (C.obj.map (SegalGamma.segalMorphism k β)).app m) ≫
        Limits.Pi.map fun _ => (G.hom.app ((1 : ℕ) : SegalGamma)).app m := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π, Limits.Pi.lift_π_assoc]
    exact congrArg (fun t => t.app m) (G.hom.naturality (SegalGamma.segalMorphism k β)).symm
  rw [e]
  exact (hC.1.2 k m).comp (isWeakEquivalence_pi_map fun _ => h m)

end Checks
