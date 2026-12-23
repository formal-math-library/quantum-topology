/-
Tests of the unit object of the sylleptic centre, in general and in three models: graded 2-vector
spaces, the discrete delooping of a monoid with an abelian group of 2-cells, and the double
delooping of `ℤ/4` with nonzero hexagonators.
-/
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Sanity
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Existence
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Syllepsis
import Canon.Lemmas.Supplements.FusionTwo.CentreUnitGraded

namespace Supplements.UnitObjectSanity

universe u w v

open CategoryTheory Bicategory Checks.MonoidalBicategory HigherFusion
open HigherFusion.SyllepticCentreSanity SyllepticCentre UnitCentre
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section General

variable {M : Type u} [Bicategory.{w, v} M] {MB : MonoidalBicategory M}
  (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    (monoidalUnit MB).toTensorUnit (monoidalUnit MB).twoUnitors)

/-- The sylleptic centre has exactly one unit object. -/
theorem existsUnique_isUnitObject : ∃! a : HigherFusion.SyllepticCentre Br, IsUnitObject a :=
  let ⟨a, ha⟩ := exists_isUnitObject Br
  ⟨a, ha, fun _ hb => hb.eq ha⟩

/-- In a sylleptic monoidal bicategory the unit object of the centre is the unit with the
trivialisation by the full twist of the syllepsis. -/
theorem isUnitObject_iff_fullTwist {Sy : SyllepticMonoidalBicategory MB.toTensorAssociator
      MB.pentagonator MB.associahedron MB.tensorUnit MB.twoUnitors}
    {a : HigherFusion.SyllepticCentre Sy.toBraidedMonoidalBicategory} :
    IsUnitObject a ↔
      a.obj = MB.tensorUnit.unit ∧ ∀ y, a.trivialisation y = Sy.syllepsis.fullTwistIso a.obj y := by
  have h {b : HigherFusion.SyllepticCentre Sy.toBraidedMonoidalBicategory}
      (hb : b.obj = MB.tensorUnit.unit)
      (h : ∀ y, b.trivialisation y = Sy.syllepsis.fullTwistIso b.obj y) : IsUnitObject b := by
    obtain ⟨x, τ, _, _⟩ := b
    obtain rfl := hb
    obtain rfl : τ = Sy.syllepsis.fullTwistIso MB.tensorUnit.unit := funext h
    exact ⟨rfl, _, HEq.rfl, isUnital_fullTwistIso _ Sy.syllepsis Sy.compatS⟩
  refine ⟨fun ha => ?_, fun ha => h ha.1 ha.2⟩
  obtain ⟨b, hb, hb'⟩ := SyllepticCentreSanity.exists_obj_eq (Sy := Sy) MB.tensorUnit.unit
  obtain rfl := ha.eq (h hb hb')
  exact ⟨hb, hb'⟩

end General

section Graded

open GradedTwoVect

/-- In graded 2-vector spaces the unit object is `Vect` in degree one, and the 2-morphisms of its
trivialisation relabel bases. -/
theorem isUnitObject_graded (k : Type u) [Field k] (G : Type v) [CommGroup G]
    (a : HigherFusion.SyllepticCentre (braided k G)) :
    IsUnitObject a ↔ a = centreOf (unitObj k G) :=
  ⟨fun h => h.eq (isUnitObject_gradedTwoVect k G), fun h => h ▸ isUnitObject_gradedTwoVect k G⟩

end Graded

section Disc

open DiscDeloop

variable {G : Type u} [AddCommMonoid G] {A : Type w} [AddCommGroup A]

/-- In a discrete delooping a trivialisation is unital exactly when it is zero. -/
theorem isUnital_iff (y : DiscDeloop G A) (t : A) :
    IsUnital (hexagonators G A) (twoUnitors A (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0)
      (U := tensorUnit G A) (y := y) (isoOf t) ↔ t = 0 := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    have h₁ := congrArg (val A) hu
    have h₂ := congrArg (val A) hv
    have h₃ := congrArg (val A) h
    simp [triComp, triPost, invTri, tensorTri] at h₁ h₂ h₃
    simp [h₁, h₂, h₃]
  · rintro rfl
    refine ⟨isoOf 0, isoOf 0, ?_, ?_, ?_⟩ <;> refine val_injective ?_ <;>
      simp [triComp, triPost, invTri, tensorTri]

/-- In the centre of a discrete delooping the unit object is zero with the trivialisation zero. -/
theorem isUnitObject_ofCharacter_iff (a : DiscDeloop G A) (t : G →+ A) :
    IsUnitObject (MB := strictMonoidal G A) (ofCharacter a t) ↔ a = ⟨0⟩ ∧ t = 0 := by
  constructor
  · rintro ⟨rfl, τ, e, h⟩
    obtain rfl := eq_of_heq e
    exact ⟨rfl, AddMonoidHom.ext fun y => (isUnital_iff ⟨y⟩ (t y)).1 (h ⟨y⟩)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, _, HEq.rfl, fun y => (isUnital_iff y 0).2 rfl⟩

/-- An object of the centre over the unit of `B` can have another trivialisation than the unit
object. -/
theorem exists_not_isUnitObject :
    ∃ a : HigherFusion.SyllepticCentre (MB := strictMonoidal ℤ ℤ) (braided ℤ ℤ),
      a.obj = ⟨0⟩ ∧ ¬ IsUnitObject a :=
  ⟨ofCharacter ⟨0⟩ (AddMonoidHom.id ℤ), rfl, fun h => one_ne_zero
    (DFunLike.congr_fun ((isUnitObject_ofCharacter_iff _ _).1 h).2 1)⟩

end Disc

section Four

open DeloopFour

/-- With nonzero hexagonators the unit object is trivialised by the full twist of the syllepsis. -/
theorem isUnitObject_four (p m y : ZMod 4) : ∃ a : HigherFusion.SyllepticCentre (MB := monoidal p m)
    (symmetric p p m p y).toBraidedMonoidalBicategory, IsUnitObject a ∧
      DeloopFour.val (a.trivialisation pt).hom = -((2 * p + y) + y) := by
  have e : ∀ c : ZMod 4, DeloopFour.val ((syllepsis c).fullTwistIso pt pt).hom = c := by
    decide +kernel
  obtain ⟨a, ha⟩ := exists_isUnitObject (MB := monoidal p m)
    (symmetric p p m p y).toBraidedMonoidalBicategory
  obtain ⟨X, -, hX, h⟩ := central_four p m y
  exact ⟨a, ha, (h a).trans ((hX pt).trans (e _))⟩

end Four

end Supplements.UnitObjectSanity
