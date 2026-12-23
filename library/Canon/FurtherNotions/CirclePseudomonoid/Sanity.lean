/-
Tests for the circle pseudomonoid of the oriented bordism bicategory.
-/
import Canon.Bordism.CircleCells.Sanity
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Models
import Canon.FurtherNotions.CirclePseudomonoid

namespace FurtherNotions.CirclePseudomonoidSanity

open CategoryTheory Bicategory BordismB BordismB.CircleCellsSanity IsCirclePseudomonoid Set
open scoped Manifold ContDiff ComplexConjugate Topology

variable {P P' : BalancedPseudomonoid (BordismBicat 1)}

/-! ### The circle is an example and the empty manifold is none -/

/-- **The circle pseudomonoid exists**, with all equations of a balanced pseudomonoid: its product
is the region of the unit disc outside two small discs, and its unit is the unit disc. -/
theorem exists_isCirclePseudomonoid :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      IsCirclePseudomonoid P ∧ HEq P.mul planarPants ∧ HEq P.one planarDisc := by
  simpa only [isCirclePseudomonoid_iff] using exists_circlePseudomonoid

/-- **The pictures determine the associator**: every pair of pants with a standard model is the
product of a circle pseudomonoid, and only its associator fits the model. -/
theorem exists_associator_of_model {W : BordismB (circle.sum circle) circle}
    {e : circle.carrier → ℂ} {ι : W.carrier → ℂ} (he : IsUnitCircle e) (hW : IsPantsModel W ι) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1), IsCirclePseudomonoid P ∧ HEq P.mul W ∧
      ∀ α, IsAssociator e ι α ↔ HEq P.assoc.hom α :=
  let ⟨P, hP, hm, _, ha, _⟩ := exists_isCirclePseudomonoid_of_models he hW isDiscModel_planarDisc
  ⟨P, hP, hm, ha⟩

/-- **The pictures determine the unitors**: every pair of pants and disc with standard models are
the product and the unit of a circle pseudomonoid, and only its unitors fit the models. -/
theorem exists_unitors_of_models {W : BordismB (circle.sum circle) circle}
    {D : BordismB (ClosedOrientedManifold.empty 1) circle} {e : circle.carrier → ℂ}
    {ι : W.carrier → ℂ} {κ : D.carrier → ℂ} (he : IsUnitCircle e) (hW : IsPantsModel W ι)
    (hD : IsDiscModel D κ) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      IsCirclePseudomonoid P ∧ HEq P.mul W ∧ HEq P.one D ∧
        (∀ l, IsLeftUnitor e ι κ l ↔ HEq P.leftUnit.hom l) ∧
        ∀ r, IsRightUnitor e ι κ r ↔ HEq P.rightUnit.hom r :=
  let ⟨P, hP, hm, hu, _, hl, hr, _⟩ := exists_isCirclePseudomonoid_of_models he hW hD
  ⟨P, hP, hm, hu, hl, hr⟩

/-- **The pictures determine the braiding and the twist**: every pair of pants with a standard model
is the product of a circle pseudomonoid, and only its braiding and its twist fit the model. -/
theorem exists_braiding_of_model {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}
    (hW : IsPantsModel W ι) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1), IsCirclePseudomonoid P ∧ HEq P.mul W ∧
      (∀ β, IsBraiding ι β ↔ HEq P.braid.hom β) ∧
        ∀ θ : TwoBordism.Class (tube circle) (tube circle), θ.IsDehnTwist ↔ HEq P.twist.hom θ :=
  let ⟨P, hP, hm, _, _, _, _, hb, ht⟩ :=
    exists_isCirclePseudomonoid_of_models ⟨rfl, HEq.rfl⟩ hW isDiscModel_planarDisc
  ⟨P, hP, hm, hb, ht⟩

/-- **The mirror image of the circle is not the circle**: with the reverse braiding and the inverse
twist a circle pseudomonoid stays a balanced pseudomonoid, and is no circle pseudomonoid. -/
theorem not_isCirclePseudomonoid_reverse (h : IsCirclePseudomonoid P) :
    ¬ IsCirclePseudomonoid P.reverse := fun h' =>
  not_circle_reverse _ (isCirclePseudomonoid_iff.1 h) (isCirclePseudomonoid_iff.1 h')

/-- The empty manifold, the unit of the disjoint union, carries no circle pseudomonoid. -/
theorem not_isCirclePseudomonoid_of_unit
    (e : P.carrier = (BordismBicat 1).monoidal.tensorUnit.unit) : ¬ IsCirclePseudomonoid P :=
  fun h => not_circle_of_unit e (isCirclePseudomonoid_iff.1 h)

/-! ### Its surfaces and 3-manifolds -/

/-- The surface of the product is a pair of pants and that of the unit a disc. -/
theorem mul_equiv_pants (h : IsCirclePseudomonoid P) :
    (∃ W : BordismB (circle.sum circle) circle, HEq P.mul W ∧ W.Equiv pants) ∧
      ∃ D : BordismB (ClosedOrientedManifold.empty 1) circle, HEq P.one D ∧ D.Equiv disc :=
  hom_mul_equiv_pants (BordismBicat.monoidalCells 1) (isCirclePseudomonoid_iff.1 h)

/-- Outside the legs the braiding is a clockwise half twist, and no counterclockwise one. -/
theorem braid_clockwise (h : IsCirclePseudomonoid P) :
    ∃ ι, IsPantsModel P.mul ι ∧ IsClockwise ι P.braid.hom :=
  circle_braid_sense (isCirclePseudomonoid_iff.1 h)

/-- Two circle pseudomonoids have the same twist, and none has the inverse twist. -/
theorem twist_heq (h : IsCirclePseudomonoid P) (h' : IsCirclePseudomonoid P') :
    HEq P.twist.hom P'.twist.hom ∧ ¬ HEq P.twist.hom P'.twist.inv := by
  rw [isCirclePseudomonoid_iff] at h h'
  have e : P.carrier = P'.carrier := (obj_carrier_eq _ h).trans (obj_carrier_eq _ h').symm
  exact ⟨circle_twist_unique h h' e, fun e' => not_circle_twist_inv h' e.symm e' h⟩

/-! ### The choices are harmless -/

/-- **The circle is one pseudomonoid up to isomorphism**: the cells of two circle pseudomonoids,
with any pairs of pants, discs and models, are conjugate by invertible 2-cells of their products and
units. -/
theorem conjugate (h : IsCirclePseudomonoid P) (h' : IsCirclePseudomonoid P') :
    AreConjugateOnCircle (generators P) (generators P') :=
  circlePseudomonoid_conjugate (isCirclePseudomonoid_iff.1 h) (isCirclePseudomonoid_iff.1 h')

/-- The isotopies may be replaced by reflections: the circle pseudomonoids are those for which the
associator and the unitors commute with the mirror in the real axis
(`BordismB.MonoidalCells.IsCircleCells`). -/
theorem isCirclePseudomonoid_iff_reflections :
    IsCirclePseudomonoid P ↔ AreCircleGenerators (generators P) :=
  isCirclePseudomonoid_iff_isCircleCells

end FurtherNotions.CirclePseudomonoidSanity
