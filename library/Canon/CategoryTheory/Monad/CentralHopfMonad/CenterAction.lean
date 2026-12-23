/-
The action of a half-braiding on a coend of a centralizer.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Functor
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The action of a half-braiding

* `CategoryTheory.Centralizer.centerAction`: the action `Z(M) ⟶ M` of a half-braiding on `M`.
-/

universe v u

namespace CategoryTheory.Centralizer

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable (Z : Centralizer C)

/-- The **action** `r_σ : Z(M) ⟶ M` of a half-braiding `σ` on `M`: the morphism with
`r_σ i^M_Y = (ev_Y ⊗ M)(∨Y ⊗ σ_Y)` for every `Y` (`ι_centerAction`), which is unique by the
universal property of the coend (`hom_ext`).

See more: shimizu-non-degeneracy-conditions p.9
See more: bruguieres-virelizier-quantum-double-hopf p.32
Convention: the correspondence of the source sends an action `r` to `(∂_{M,Y})` followed by `Y ⊗ r`; this is its inverse, written on the transposes `i^M_Y`. -/
noncomputable def centerAction (M : Center C) : (Z.cowedge M.1).pt ⟶ M.1 :=
  Cowedge.IsColimit.desc (Z.isColimit M.1)
    (fun Y =>
      (α_ _ _ _).hom ≫ (Yᘁ : C) ◁ (M.2.β Y).hom ≫ (α_ _ _ _).inv ≫ ε_ Y Yᘁ ▷ M.1 ≫
        (λ_ M.1).hom)
    fun X Y f => by
      dsimp
      rw [associator_naturality_left_assoc, associator_naturality_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, M.2.naturality,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation]

/-- The action of a half-braiding on the legs. -/
@[reassoc]
theorem ι_centerAction (M : Center C) (Y : C) :
    Z.ι M.1 Y ≫ Z.centerAction M =
      (α_ _ _ _).hom ≫ (Yᘁ : C) ◁ (M.2.β Y).hom ≫ (α_ _ _ _).inv ≫ ε_ Y Yᘁ ▷ M.1 ≫
        (λ_ M.1).hom :=
  Cowedge.IsColimit.π_desc _ _ _ _

end CategoryTheory.Centralizer
