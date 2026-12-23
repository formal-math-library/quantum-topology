import Canon.Lemmas.CategoryTheory.PositivitySpan
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Spans over a functor form a comma category

The two legs of a span over `F : D ⥤ C` are one map of `C × C`, from the diagonal of the boundary to
the pair of the bulk and of the image of the positive object.

## Main results

* `PositivitySpan.bijective_toComma_obj`, `PositivitySpan.bijective_toComma_map`: the category of
  spans over `F` is the comma category of the diagonal of `C` and `𝟭 C × F`.
-/

universe v v' u u'

open CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : D ⥤ C)

namespace PositivitySpan

/-- The two legs of a span as one map of `C × C`. -/
def toComma : PositivitySpan F ⥤ Comma (Functor.diag C) ((𝟭 C).prod F) where
  obj X := ⟨X.boundary, (X.bulk, X.positive), (X.incl, X.proj)⟩
  map f := ⟨f.boundary, (f.bulk, f.positive), Prod.ext f.incl_comm.symm f.proj_comm.symm⟩

/-- **A span over `F` is an object of the comma category** of the diagonal of `C` and `𝟭 C × F`. -/
theorem bijective_toComma_obj : Function.Bijective (toComma F).obj := by
  refine ⟨?_, fun X => ⟨⟨X.right.1, X.left, X.right.2, X.hom.1, X.hom.2⟩, rfl⟩⟩
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

variable {F}

/-- **A map of spans over `F` is a map of the comma category**. -/
theorem bijective_toComma_map (X Y : PositivitySpan F) :
    Function.Bijective fun f : Hom X Y => (toComma F).map f := by
  refine ⟨fun f g h => ?_, fun f => ⟨⟨f.right.1, f.left, f.right.2, ?_, ?_⟩, rfl⟩⟩
  · have hr := congrArg CommaMorphism.right h
    exact Hom.ext (congrArg Prod.fst hr) (congrArg CommaMorphism.left h) (congrArg Prod.snd hr)
  · exact (congrArg Prod.fst f.w).symm
  · exact (congrArg Prod.snd f.w).symm

end PositivitySpan
