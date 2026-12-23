/-
Sums and scalar multiples of maps of bimodules over a pair.
-/
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Maps of bimodules as morphisms of the ambient category

* `DefectTQFT.homEquivBimodMaps`: maps of two bimodules as the additive group of morphisms that
  commute with both actions.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E]
  [MonoidalPreadditive E] {A B : Mon E}

/-- Differences of morphisms that commute with both actions do so, too. -/
theorem act_add_neg (X Y : Bimod A B) (f : X.X ⟶ Y.X)
    (hf : X.actLeft ≫ f = A.X ◁ f ≫ Y.actLeft ∧ X.actRight ≫ f = f ▷ B.X ≫ Y.actRight)
    (g : X.X ⟶ Y.X)
    (hg : X.actLeft ≫ g = A.X ◁ g ≫ Y.actLeft ∧ X.actRight ≫ g = g ▷ B.X ≫ Y.actRight) :
    X.actLeft ≫ (f + -g) = A.X ◁ (f + -g) ≫ Y.actLeft ∧
      X.actRight ≫ (f + -g) = (f + -g) ▷ B.X ≫ Y.actRight :=
  ⟨by simp [hf.1, hg.1, show A.X ◁ (-g) = -(A.X ◁ g) from (tensorLeft A.X).map_neg],
    by simp [hf.2, hg.2, show (-g) ▷ B.X = -(g ▷ B.X) from (tensorRight B.X).map_neg]⟩

/-- The morphisms that commute with both actions. -/
def bimodMaps (X Y : Bimod A B) : AddSubgroup (X.X ⟶ Y.X) :=
  .ofSub {h | X.actLeft ≫ h = A.X ◁ h ≫ Y.actLeft ∧ X.actRight ≫ h = h ▷ B.X ≫ Y.actRight}
    ⟨0, by simp⟩ (act_add_neg X Y)

/-- Maps of bimodules are these morphisms. -/
def homEquivBimodMaps (X Y : Bimod A B) : (X ⟶ Y) ≃ bimodMaps X Y :=
  ⟨fun f => ⟨f.hom, f.left_act_hom, f.right_act_hom⟩, fun h => ⟨h, h.2.1, h.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

end DefectTQFT
