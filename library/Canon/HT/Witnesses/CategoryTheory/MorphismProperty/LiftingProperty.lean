import Canon.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

open CategoryTheory CategoryTheory.Limits

namespace HT.Witnesses.CategoryTheory.MorphismProperty.LiftingProperty

/-- The square `(∅ → *) ⟶ (∅ → Bool)` picking the point `b` of `Bool`. -/
def pickPoint (b : Bool) :
    Arrow.mk (TypeCat.ofHom PEmpty.elim : PEmpty.{1} ⟶ PUnit.{1}) ⟶
      Arrow.mk (TypeCat.ofHom PEmpty.elim : PEmpty.{1} ⟶ Bool) :=
  Arrow.homMk (𝟙 _) (TypeCat.ofHom fun _ ↦ b) (ConcreteCategory.hom_ext _ _ fun e ↦ e.elim)

/-- The category of arrows `(∅ → *) ⇉ (∅ → Bool)` in `Type`, its two morphisms picking the two
points of `Bool`. -/
abbrev emptyArrows : WalkingParallelPair ⥤ Arrow Type :=
  parallelPair (pickPoint true) (pickPoint false)

/-- The projection `ℕ × Bool → ℕ`. -/
abbrev fstNatBool : (ℕ × Bool : Type) ⟶ (ℕ : Type) := TypeCat.ofHom Prod.fst

/-- The section `n ↦ (n, false)` of `fstNatBool`. -/
abbrev sectionNatBool : (ℕ : Type) ⟶ (ℕ × Bool : Type) := TypeCat.ofHom fun n ↦ (n, false)

/-- A coherent system of lifts of the projection `Prod.fst : ℕ × Bool → ℕ` against the category
of arrows `(∅ → *) ⇉ (∅ → Bool)` picking the two points of `Bool` (Riehl, Categorical homotopy
theory, §12.5, p. 164): the lift of a square `sq` is `sq.right` followed by the section
`n ↦ (n, false)`; the upper triangle is vacuous (the domains are empty), the lower one is
`fst ∘ section = id`, and naturality along both morphisms is associativity of composition. -/
def coherentLiftsFst : emptyArrows.CoherentLifts fstNatBool where
  lift _ sq := sq.right ≫ sectionNatBool
  fac_left j _ := ConcreteCategory.hom_ext _ _ fun e ↦ by
    cases j <;> exact e.elim
  fac_right _ sq := by
    rw [Category.assoc]
    exact Category.comp_id sq.right
  naturality _ _ := by
    rw [Arrow.comp_right, Category.assoc]

end HT.Witnesses.CategoryTheory.MorphismProperty.LiftingProperty

