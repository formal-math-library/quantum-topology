/-
A coupon without legs slides out of a closure.
-/
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.GraphCategory
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# A coupon without legs beside a closure

In the category of ribbon graphs an endomorphism of the empty row slides past every morphism.  So
the closure of a strand with a closed expression `c` on its left is the closure of the strand
followed by `c`.

## Main definitions and results

* `RibbonDiagramB.beside c X`: parallel strands with `c` on their left.
* `RibbonDiagramB.isotopicB_closure_beside`: the closure of `beside c X`.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace RibbonDiagramB

/-- An endomorphism of the unit before a morphism out of the unit is whiskered onto the first
factor of its target. -/
theorem unit_comp_eq_comp_left {M : Type*} [Category M] [MonoidalCategory M] {X Y : M}
    (c : 𝟙_ M ⟶ 𝟙_ M) (g : 𝟙_ M ⟶ X ⊗ Y) :
    g ≫ ((λ_ X).inv ≫ c ▷ X ≫ (λ_ X).hom) ▷ Y = c ≫ g := by
  have e : ((λ_ X).inv ≫ c ▷ X ≫ (λ_ X).hom) ▷ Y =
      (λ_ (X ⊗ Y)).inv ≫ c ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom := by monoidal
  have h : c = (λ_ (𝟙_ M)).inv ≫ c ▷ 𝟙_ M ≫ (λ_ (𝟙_ M)).hom := by monoidal
  rw [e, ← Category.assoc g, leftUnitor_inv_naturality]
  conv_rhs => rw [h]
  simp only [Category.assoc]
  rw [← leftUnitor_naturality g, whisker_exchange_assoc]

/-- Endomorphisms of the unit commute. -/
theorem unit_endo_comm {M : Type*} [Category M] [MonoidalCategory M] (c e : 𝟙_ M ⟶ 𝟙_ M) :
    c ≫ e = e ≫ c := by
  calc c ≫ e = (λ_ (𝟙_ M)).inv ≫ (c ▷ 𝟙_ M ≫ 𝟙_ M ◁ e) ≫ (λ_ (𝟙_ M)).hom := by monoidal
    _ = (λ_ (𝟙_ M)).inv ≫ (𝟙_ M ◁ e ≫ c ▷ 𝟙_ M) ≫ (λ_ (𝟙_ M)).hom := by rw [whisker_exchange]
    _ = e ≫ c := by monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The parallel strands over `X` with the closed expression `c` on their left. -/
def beside (c : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (X : FreeMonoidalCategory (C × Bool)) : RibbonDiagramB C X X :=
  (RibbonDiagramB.struct (λ_ X).inv).comp
    ((c.tensor (RibbonDiagramB.id X)).comp (RibbonDiagramB.struct (λ_ X).hom))

/-- **The closure of a row with a closed expression beside it** is the closure of the row
followed by that expression. -/
theorem isotopicB_closure_beside
    (c : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (X : FreeMonoidalCategory (C × Bool)) :
    IsotopicB (closure (beside c X)) ((closure (RibbonDiagramB.id X)).comp c) := by
  refine Row.isotopic ?_
  let c' : 𝟙_ (Row C) ⟶ 𝟙_ (Row C) := Row.mk c
  let X' : Row C := X
  let D : Row C := dualRow X
  let g : 𝟙_ (Row C) ⟶ X' ⊗ D := Row.mk (nestedCup X)
  let θ : X' ⟶ X' := Row.mk (RibbonDiagramB.twist X)
  let rest : X' ⊗ D ⟶ 𝟙_ (Row C) :=
    Row.mk ((RibbonDiagramB.crossing X (dualRow X)).comp (nestedCap X))
  show g ≫ (((λ_ X').inv ≫ c' ▷ X' ≫ (λ_ X').hom) ≫ θ) ▷ D ≫ rest =
    (g ≫ (𝟙 X' ≫ θ) ▷ D ≫ rest) ≫ c'
  rw [comp_whiskerRight, Category.id_comp, Category.assoc, ← Category.assoc g,
    unit_comp_eq_comp_left c' g, Category.assoc]
  exact unit_endo_comm c' _

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Strands beside a coupon without legs coloured by the identity have the value the
identity. -/
theorem eval_beside_coupon_id (X : FreeMonoidalCategory (C × Bool)) :
    eval θ (beside (RibbonDiagramB.coupon FreeMonoidalCategory.unit FreeMonoidalCategory.unit
      (𝟙 (𝟙_ C))) X) = 𝟙 (obj X) := by
  simp only [beside, eval_comp, eval_tensor, eval_id, eval_struct, project_map_leftUnitor_hom,
    project_map_leftUnitor_inv]
  change (λ_ (obj X)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (obj X)) ≫ (λ_ (obj X)).hom = 𝟙 (obj X)
  simp

end RibbonDiagramB
