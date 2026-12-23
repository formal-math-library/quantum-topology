import Canon.Lemmas.Bimod.Basic
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Idempotents of bimodules split

Let `A`, `B` be monoid objects of a monoidal category `C`, and let `e` be an endomorphism of an
`A`-`B`-bimodule `M` whose underlying morphism splits in `C` through an object `Y`:
`e.hom = p ≫ i` with `i ≫ p = 𝟙 Y`. Then `Y` is a bimodule for the actions
`a · y = p (a · i y)` and `y · b = p (i y · b)`, and `i`, `p` are maps of bimodules.

* `TensorCat.Bimod.ofSplit`: this bimodule on `Y`, with the maps `TensorCat.Bimod.ofSplitι`
  to `M` and `TensorCat.Bimod.ofSplitπ` from `M`.
* `TensorCat.Bimod.isIdempotentComplete`: the idempotents of `Bimod A B` split when those of
  `C` do.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

section Split

variable {M : Bimod A B} (e : M ⟶ M) {Y : C} (i : Y ⟶ M.X) (p : M.X ⟶ Y)

/-- The bimodule structure on an object `Y` through which an endomorphism `e` of a bimodule
`M` splits, `e.hom = p ≫ i` with `i ≫ p = 𝟙 Y`: an element of `A` or `B` acts on `Y` by
`i`, then the action on `M`, then `p`. -/
@[simps X actLeft actRight]
def Bimod.ofSplit (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.hom) : Bimod A B where
  X := Y
  actLeft := A.X ◁ i ≫ M.actLeft ≫ p
  actRight := i ▷ B.X ≫ M.actRight ≫ p
  one_actLeft := by
    rw [← whisker_exchange_assoc, Bimod.one_actLeft_assoc, leftUnitor_naturality_assoc, hip,
      Category.comp_id]
  actRight_one := by
    rw [whisker_exchange_assoc, Bimod.actRight_one_assoc, rightUnitor_naturality_assoc, hip,
      Category.comp_id]
  left_assoc := by
    have hep : e.hom ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
    rw [← whisker_exchange_assoc, Bimod.left_assoc_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc A.X p i, hpi, ← Bimod.Hom.left_act_hom_assoc,
      hep]
    simp
  right_assoc := by
    have hep : e.hom ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
    rw [whisker_exchange_assoc, Bimod.right_assoc_assoc]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc p i B.X, hpi,
      ← Bimod.Hom.right_act_hom_assoc, hep]
    simp
  middle_assoc := by
    have hep : e.hom ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc p i B.X, hpi,
      ← Bimod.Hom.right_act_hom_assoc, hep,
      ← MonoidalCategory.whiskerLeft_comp_assoc A.X p i, hpi, ← Bimod.Hom.left_act_hom_assoc,
      hep]
    simp

/-- The inclusion `i` of a splitting of a bimodule endomorphism is a map of bimodules. -/
@[simps]
def Bimod.ofSplitι (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.hom) :
    Bimod.ofSplit e i p hip hpi ⟶ M where
  hom := i
  left_act_hom := by
    have hie : i ≫ e.hom = i := by rw [← hpi, ← Category.assoc, hip, Category.id_comp]
    show (A.X ◁ i ≫ M.actLeft ≫ p) ≫ i = A.X ◁ i ≫ M.actLeft
    rw [Category.assoc, Category.assoc, hpi, Bimod.Hom.left_act_hom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hie]
  right_act_hom := by
    have hie : i ≫ e.hom = i := by rw [← hpi, ← Category.assoc, hip, Category.id_comp]
    show (i ▷ B.X ≫ M.actRight ≫ p) ≫ i = i ▷ B.X ≫ M.actRight
    rw [Category.assoc, Category.assoc, hpi, Bimod.Hom.right_act_hom,
      ← MonoidalCategory.comp_whiskerRight_assoc, hie]

/-- The projection `p` of a splitting of a bimodule endomorphism is a map of bimodules. -/
@[simps]
def Bimod.ofSplitπ (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.hom) :
    M ⟶ Bimod.ofSplit e i p hip hpi where
  hom := p
  left_act_hom := by
    have hep : e.hom ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
    show M.actLeft ≫ p = A.X ◁ p ≫ A.X ◁ i ≫ M.actLeft ≫ p
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hpi, ← Bimod.Hom.left_act_hom_assoc, hep]
  right_act_hom := by
    have hep : e.hom ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
    show M.actRight ≫ p = p ▷ B.X ≫ i ▷ B.X ≫ M.actRight ≫ p
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hpi, ← Bimod.Hom.right_act_hom_assoc, hep]

end Split

/-- M1b. Idempotents of bimodules split when those of the ambient category do. -/
theorem Bimod.isIdempotentComplete [IsIdempotentComplete C] :
    IsIdempotentComplete (Bimod A B) := by
  refine ⟨fun M e he => ?_⟩
  obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split M.X e.hom
    (by rw [← Bimod.comp_hom', he])
  exact ⟨Bimod.ofSplit e i p hip hpi, Bimod.ofSplitι e i p hip hpi, Bimod.ofSplitπ e i p hip hpi,
    Bimod.hom_ext _ _ hip, Bimod.hom_ext _ _ hpi⟩

end TensorCat
