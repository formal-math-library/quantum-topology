/-
The obstruction and the torsor for lifts of a homomorphism into a categorical group.
-/
import Canon.Lemmas.CategoricalGroup.Lifts
import Canon.Lemmas.CategoricalGroup.ObstructionClass
import Mathlib.Algebra.Torsor.Defs

/-!
# Lifting a homomorphism into a categorical group

* `CategoryTheory.IsCategoricalGroup.nonempty_lift_iff_obstructionClass_eq_zero`: a homomorphism
  into the group of isomorphism classes lifts to a monoidal functor exactly when its obstruction
  class vanishes.
* `CategoryTheory.IsCategoricalGroup.exists_addTorsor_isTwist`: then the lifts up to isomorphism
  form a torsor under `H²`, translation being `Lift.IsTwist`.
-/

universe u

noncomputable section

namespace CategoryTheory.IsCategoricalGroup

open MonoidalCategory groupCohomology

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]
  {G : Type u} [Group G] (c : G →* Skeleton C)

attribute [local instance] commGroupAutUnit groupSkeleton

/-- A homomorphism lifts exactly when its obstruction class vanishes. -/
theorem nonempty_lift_iff_obstructionClass_eq_zero :
    Nonempty (Lift c) ↔ obstructionClass c = 0 := by
  let x : G → C := fun g => Quotient.out (c g)
  have hx : ∀ g, toSkeleton (x g) = c g := fun g => Quotient.out_eq _
  have hφ : ∀ g h, Nonempty (x g ⊗ x h ≅ x (g * h)) := fun g h =>
    _root_.Quotient.exact (s := isIsomorphicSetoid C) (by
      change toSkeleton (x g ⊗ x h) = toSkeleton (x (g * h))
      rw [Skeleton.toSkeleton_tensorObj, hx, hx, hx, map_mul])
  let φ : ∀ g h, x g ⊗ x h ≅ x (g * h) := fun g h => (hφ g h).some
  rw [obstructionClass_eq_zero_iff c φ hx, ← exists_monoidalFunctor_iff φ]
  constructor
  · rintro ⟨F⟩
    exact ⟨F.1, fun g => _root_.Quotient.exact (s := isIsomorphicSetoid C)
      ((F.2 g).trans (hx g).symm)⟩
  · rintro ⟨F, hF⟩
    exact ⟨⟨F, fun g => (_root_.Quotient.sound (s := isIsomorphicSetoid C) (hF g)).trans (hx g)⟩⟩

/-- When the obstruction class vanishes, the classes of lifts form a torsor under `H²`. -/
theorem exists_addTorsor_isTwist (hc : obstructionClass c = 0) :
    ∃ T : AddTorsor (groupCohomology (Rep.res c (unitAutModule C)) 2) (LiftClass c),
      ∀ (x : groupCohomology (Rep.res c (unitAutModule C)) 2) (F F' : Lift c),
        T.vadd x (LiftClass.mk F) = LiftClass.mk F' ↔ Lift.IsTwist x F F' := by
  obtain ⟨act, hact, hbij⟩ := exists_torsor_isTwist (c := c)
  let _ := act
  have : Nonempty (LiftClass c) :=
    ((nonempty_lift_iff_obstructionClass_eq_zero c).2 hc).map LiftClass.mk
  refine ⟨{ act with
      vsub := fun p q => Function.surjInv (hbij q).2 p
      nonempty := this
      vsub_vadd' := fun p q => Function.surjInv_eq (hbij q).2 p
      vadd_vsub' := fun g p => Function.leftInverse_surjInv (hbij p) g }, hact⟩

end CategoryTheory.IsCategoricalGroup
