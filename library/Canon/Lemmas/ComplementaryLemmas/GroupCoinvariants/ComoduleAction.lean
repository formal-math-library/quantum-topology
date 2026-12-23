import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Comodules act on vector spaces

The comodules over a bialgebra `H` act on the vector spaces, from both sides, through the
underlying vector space: a comodule `c` takes `V` to `V ⊗ c` and to `c ⊗ V`. For the group algebra
of a group `G` these are the `G`-graded vector spaces with the convolution, and for the functions
on a group the representations of the group with the fibre functor.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace ComplementaryLemmas.ComoduleAction

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- The linear map under a map of comodules. -/
abbrev underlying {c d : ComodCat.{u} k H} (f : c ⟶ d) : c.carrier ⟶ d.carrier :=
  ModuleCat.ofHom f.1

variable (k H)

/-- Comodules act on vector spaces from the left by `c ⊙ V = c ⊗ V`. -/
@[reducible]
def leftAction : MonoidalLeftAction (ComodCat.{u} k H) (ModuleCat.{u} k) where
  actionObj c V := c.carrier ⊗ V
  actionHomLeft f V := underlying f ▷ V
  actionHomRight c _ _ g := c.carrier ◁ g
  actionHom f g := underlying f ⊗ₘ g
  actionAssocIso c c' V := α_ c.carrier c'.carrier V
  actionUnitIso V := λ_ V
  actionHom_def f g := tensorHom_def _ _
  id_actionHomLeft c V := id_whiskerRight c.carrier V
  actionHom_comp f₁ f₂ g₁ g₂ := (tensorHom_comp_tensorHom (underlying f₁) g₁
    (underlying f₂) g₂).symm
  actionAssocIso_hom_naturality f g h :=
    associator_naturality (underlying f) (underlying g) h
  actionUnitIso_hom_naturality g := (leftUnitor_naturality g).symm
  whiskerLeft_actionHomLeft c _ _ f V := whisker_assoc c.carrier (underlying f) V
  whiskerRight_actionHomLeft {c c'} c'' f V := by
    change underlying f ▷ c''.carrier ▷ V = _
    exact whiskerRight_tensor_symm (underlying f) c''.carrier V
  associator_actionHom c₁ c₂ c₃ V := pentagon c₁.carrier c₂.carrier c₃.carrier V
  leftUnitor_actionHom c V := leftUnitor_whiskerRight c.carrier V
  rightUnitor_actionHom c V := (triangle c.carrier V).symm

/-- Comodules act on vector spaces from the right by `V ⊙ c = V ⊗ c`. -/
@[reducible]
def rightAction : MonoidalRightAction (ComodCat.{u} k H) (ModuleCat.{u} k) where
  actionObj V c := V ⊗ c.carrier
  actionHomLeft g c := g ▷ c.carrier
  actionHomRight V _ _ f := V ◁ underlying f
  actionHom g f := g ⊗ₘ underlying f
  actionAssocIso V c c' := (α_ V c.carrier c'.carrier).symm
  actionUnitIso V := ρ_ V
  actionHom_def f g := tensorHom_def _ _
  actionHomRight_id c V := whiskerLeft_id V c.carrier
  actionHom_comp g₁ g₂ f₁ f₂ := (tensorHom_comp_tensorHom g₁ (underlying f₁)
    g₂ (underlying f₂)).symm
  actionAssocIso_hom_naturality g f f' :=
    associator_inv_naturality g (underlying f) (underlying f')
  actionUnitIso_hom_naturality g := (rightUnitor_naturality g).symm
  actionHomRight_whiskerRight {c' c''} f c V := by
    change V ◁ underlying f ▷ c.carrier = _
    exact whisker_assoc_symm V (underlying f) c.carrier
  whiskerRight_actionHomLeft c c' c'' f V := by
    change V ◁ c.carrier ◁ underlying f = _
    exact tensor_whiskerLeft_symm V c.carrier (underlying f)
  actionHom_associator c₁ c₂ c₃ V := by
    change V ◁ (α_ c₁.carrier c₂.carrier c₃.carrier).hom ≫
      (α_ V c₁.carrier (c₂.carrier ⊗ c₃.carrier)).inv ≫
        (α_ (V ⊗ c₁.carrier) c₂.carrier c₃.carrier).inv =
      (α_ V (c₁.carrier ⊗ c₂.carrier) c₃.carrier).inv ≫
        (α_ V c₁.carrier c₂.carrier).inv ▷ c₃.carrier
    monoidal
  actionHom_leftUnitor c V := by
    change V ◁ (λ_ c.carrier).hom = (α_ V (𝟙_ _) c.carrier).inv ≫ (ρ_ V).hom ▷ c.carrier
    monoidal
  actionHom_rightUnitor c V := by
    change V ◁ (ρ_ c.carrier).hom = (α_ V c.carrier (𝟙_ _)).inv ≫ (ρ_ (V ⊗ c.carrier)).hom
    monoidal

end ComplementaryLemmas.ComoduleAction
