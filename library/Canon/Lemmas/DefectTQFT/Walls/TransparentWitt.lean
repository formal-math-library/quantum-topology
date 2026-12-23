/-
The twists of the transparent Witt trivialisation.
-/
import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.DrinfeldCenter.TwistKink
import Canon.Lemmas.TensorCat.DualKink
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.TwistKink
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.ProdTwist

/-!
# The twists of the transparent Witt trivialisation

* `DefectTQFT.Walls.forget_map_pivotalTwist_ofReverseBraided`: in the centre of a ribbon category
  the twist of `(X, c_{-,X}⁻¹)` is the inverse twist.
* `DefectTQFT.Walls.isProdTwist_transparent`: `(X, Y) ↦ (X, c) ⊗ (Y, c⁻¹)` carries `θ` and `θ⁻¹` to
  the twist of the centre.
-/

noncomputable section

namespace DefectTQFT.Walls

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TensorCat.DrinfeldCenter (ofBraided ofReverseBraided)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategoryB C]

/-- The twist of the centre at `(X, c_{-,X}⁻¹)` is the inverse of the twist at `X`. -/
theorem forget_map_pivotalTwist_ofReverseBraided
    (hθ : IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality)) (X : C) :
    (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C) pivotalIso
      pivotalIso_naturality).hom.app ((ofReverseBraided C).obj X)) =
      (pivotalTwist C pivotalIso pivotalIso_naturality).inv.app X := by
  rw [DrinfeldCenter.forget_map_pivotalTwist_hom_app]
  have h := hθ.rightPartialTrace_braiding_inv_self X
  dsimp only [Pivotal.rightPartialTrace] at h ⊢
  rw [leftDualPairing_evaluation_eq_twistedPairing]
  exact h

/-- The transparent pairing carries the twist and its inverse to the twist of the centre. -/
theorem isProdTwist_transparent
    (hθ : IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    IsProdTwist ((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C))
      (pivotalTwist C pivotalIso pivotalIso_naturality)
      (pivotalTwist C pivotalIso pivotalIso_naturality).symm
      (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) := by
  intro X Y
  have hr : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app
      ((ofReverseBraided C).obj Y) =
      (ofReverseBraided C).map ((pivotalTwist C pivotalIso pivotalIso_naturality).inv.app Y) :=
    DrinfeldCenter.hom_ext (forget_map_pivotalTwist_ofReverseBraided hθ Y)
  refine ((isTwist_pivotalTwist (DrinfeldCenter C)) ((ofBraided C).obj X)
    ((ofReverseBraided C).obj Y)).trans ?_
  rw [reassoc_of% (DrinfeldCenter.centralize_ofBraided_ofReverseBraided X Y),
    ← DrinfeldCenter.map_pivotalTwist_ofBraided, hr]
  rfl

end DefectTQFT.Walls

end
