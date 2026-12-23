import Canon.CategoryTheory.LiftingProperties.LiftingFunction
import Canon.CategoryTheory.LiftingProperties.LiftingFunction.Sanity

open CategoryTheory CategoryTheory.CoherentRlpCatExample

namespace HT.Witnesses.CategoryTheory.LiftingProperties.LiftingFunction

/-- The identity arrow `* ⟶ *`, with the chosen lift of a square its bottom edge. -/
def idUnit : J.CoherentRlpCat where
  arrow := Arrow.mk (𝟙 (Unit : Type))
  lifts :=
    { lift _ sq := sq.right
      fac_left _ sq := by simpa using sq.w.symm
      fac_right _ _ := Category.comp_id _
      naturality _ _ := Arrow.comp_right _ _ }

/-- The section `true` of `Bool ⟶ *`, as a morphism of arrows `(* ⟶ *) ⟶ (Bool ⟶ *)`. -/
def sectionArrow : idUnit.arrow ⟶ P.arrow :=
  Arrow.homMk (TypeCat.ofHom fun _ ↦ true) (𝟙 _) (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The section `(true, id) : (* ⟶ *) ⟶ (Bool ⟶ *)` is a morphism of `J⧄` for `J = {∅ ⟶ *}`:
both chosen lifts are the constant map `true`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.3.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.25; Riehl, Inductive
presentations of generalized Reedy categories, Definition 3.1; Riehl, Homotopical categories: from
model categories to (∞,1)-categories, arXiv:1904.00886. -/
def homQP : _root_.CategoryTheory.Functor.CoherentRlpCat.Hom idUnit P where
  hom := sectionArrow
  comm _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- `homQP` is not an isomorphism of arrows: its top edge `* ⟶ Bool` misses `false`. -/
theorem homQP_left_not_surjective :
    ¬ Function.Surjective (ConcreteCategory.hom homQP.hom.left) := by
  intro h
  obtain ⟨_, e⟩ := h false
  exact Bool.noConfusion e

end HT.Witnesses.CategoryTheory.LiftingProperties.LiftingFunction
