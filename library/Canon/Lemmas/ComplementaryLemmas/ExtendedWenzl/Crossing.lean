/-
The crossing relation of the upward point in Blanchet's category.
-/
import Canon.Lemmas.ComplementaryLemmas.ExtendedWenzl.Coupon
import Canon.Lemmas.Homfly.SkeinCategory.HeckeEnd
import Canon.Lemmas.Homfly.SUNSkein.YoungImage

/-!
# The Hecke algebra on upward points

* `ComplementaryLemmas.crossing_upwardPoint`: the crossing relation of the upward point.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB Homfly SUNSkeinCategory

noncomputable section

universe w

namespace ComplementaryLemmas

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The crossing relation of the upward point. -/
theorem crossing_upwardPoint :
    (↑x⁻¹ : k) • (β_ (upwardPoint (N := N) x s) (upwardPoint x s)).hom -
        (x : k) • (β_ (upwardPoint (N := N) x s) (upwardPoint x s)).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (upwardPoint (N := N) x s ⊗ upwardPoint x s) := by
  let X : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  let Q : completedCouponSkein k N x s := (Idempotents.toKaroubi _).obj X
  have h : (↑x⁻¹ : k) • (β_ Q Q).hom - (x : k) • (β_ Q Q).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Q ⊗ Q) := by
    refine Idempotents.Karoubi.Hom.ext ?_
    have hh : Idempotents.Karoubi.Hom.f (β_ Q Q).hom = (𝟙 X ⊗ₘ 𝟙 X) ≫ (β_ X X).hom := rfl
    have hi : Idempotents.Karoubi.Hom.f (β_ Q Q).inv = (𝟙 X ⊗ₘ 𝟙 X) ≫ (β_ X X).inv := rfl
    have h1 : Idempotents.Karoubi.Hom.f (𝟙 (Q ⊗ Q)) = 𝟙 X ⊗ₘ 𝟙 X := rfl
    refine Eq.trans (congrArg₂ (fun u v => (↑x⁻¹ : k) • u + -((x : k) • v)) hh hi)
      (Eq.trans ?_ (congrArg (((s : k) - (↑s⁻¹ : k)) • ·) h1.symm))
    simp only [id_tensorHom_id, Category.id_comp]
    exact (sub_eq_add_neg _ _).symm.trans (CouponSkeinCategory.crossing_point x s)
  have h1 := congrArg (sunNegligibleIdeal k N x s).quotientFunctor.map h
  simp only [Functor.map_sub, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id] at h1
  exact ObjectProperty.hom_ext _ h1

end ComplementaryLemmas

end
