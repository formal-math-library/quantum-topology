/-
Closing coupons of a pair of projective points and the forms on fillings that they give.
-/
import Canon.DGGPR.Proofs.StateSpace.Quotient
import Canon.Lemmas.TensorCat.Shimizu.ImageClosed

/-!
# Closing coupons of a pair of points

A morphism `x₀ : 𝟙 ⟶ Y` beside a projective colour `A` lifts along an epimorphism `π : L ⟶ Y`.
The bent lift `v : 𝟙 ⟶ L ⊗ (A ⊗ B)`, for a dual `B` of `A`, is the coupon of a closing of a pair
of points of colour `A`.  Paired by `W : X ⊗ Y ⟶ 𝟙` with a morphism `f : P ⟶ X` it gives
`t_P (f ≫ x ≫ η)`, where `P = A ⊗ B`, `η` is the coevaluation and `x` is `x₀` read through `W`,
whatever the lift.  On two pairs of points the two such forms agree after a pair is forgotten.

## Main results

* `DGGPR.exists_closingCoupon`: the lift.
* `DGGPR.pairedCoupon_eq`: what pairing with a closing coupon gives.
* `DGGPR.trace_double_eq`: the compatibility on two pairs of points.
* `DGGPR.eq_zero_of_trace_comp_unit_eq_zero`: the forms of different `x` differ.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w v u

namespace DGGPR

section Coupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensor products of epimorphisms are epimorphisms in a braided rigid category. -/
theorem epi_tensorHom_of_rigid [BraidedCategory C] [RigidCategory C] {L Y L' Y' : C} (π : L ⟶ Y)
    (π' : L' ⟶ Y') [Epi π] [Epi π'] : Epi (π ⊗ₘ π') := by
  rw [MonoidalCategory.tensorHom_def]
  have := epi_whiskerRight_of_rightRigid π L'
  have := epi_whiskerLeft_of_rightRigid Y π'
  infer_instance

/-- **A closing coupon.** Beside a projective colour `A` a morphism from the unit lifts along an
epimorphism; bent, it is a coupon of `A` and its dual. -/
theorem exists_closingCoupon [RightRigidCategory C] {L Y : C} (π : L ⟶ Y) [Epi π] (x₀ : 𝟙_ C ⟶ Y)
    (A B : C) [Projective A] [ExactPairing A B] :
    ∃ v : 𝟙_ C ⟶ L ⊗ (A ⊗ B), v ≫ π ▷ (A ⊗ B) = η_ A B ≫ (λ_ _).inv ≫ x₀ ▷ (A ⊗ B) := by
  have := epi_whiskerRight_of_rightRigid π A
  obtain ⟨h, hh⟩ := Projective.factors ((λ_ A).inv ≫ x₀ ▷ A) (π ▷ A)
  refine ⟨η_ A B ≫ h ▷ B ≫ (α_ L A B).hom, ?_⟩
  calc (η_ A B ≫ h ▷ B ≫ (α_ L A B).hom) ≫ π ▷ (A ⊗ B)
      = η_ A B ≫ (h ≫ π ▷ A) ▷ B ≫ (α_ Y A B).hom := by monoidal
    _ = _ := by
        rw [hh]
        monoidal

/-- **Pairing with a closing coupon.** The pairing sees only the projection of the coupon. -/
theorem pairedCoupon_eq {X L Y P : C} (π : L ⟶ Y) (W : X ⊗ Y ⟶ 𝟙_ C) (x₀ : 𝟙_ C ⟶ Y)
    (η : 𝟙_ C ⟶ P) (v : 𝟙_ C ⟶ L ⊗ P) (hv : v ≫ π ▷ P = η ≫ (λ_ P).inv ≫ x₀ ▷ P) :
    (ρ_ X).inv ≫ X ◁ v ≫ (α_ X L P).inv ≫ (X ◁ π ≫ W) ▷ P ≫ (λ_ P).hom =
      ((ρ_ X).inv ≫ X ◁ x₀ ≫ W) ≫ η := by
  calc (ρ_ X).inv ≫ X ◁ v ≫ (α_ X L P).inv ≫ (X ◁ π ≫ W) ▷ P ≫ (λ_ P).hom
      = (ρ_ X).inv ≫ X ◁ (v ≫ π ▷ P) ≫ (α_ X Y P).inv ≫ W ▷ P ≫ (λ_ P).hom := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ 𝟙_ C) ◁ η ≫ (X ◁ x₀ ≫ W) ▷ P) ⊗≫ 𝟙 P := by
        rw [hv]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

end Coupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [CommRing k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- **Two pairs of points.** Forgetting the second pair and evaluating at the first gives the
same as forgetting the first and evaluating at the second. -/
theorem trace_double_eq (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (P Q : (isProjective C).FullSubcategory) (ηP : 𝟙_ C ⟶ P.obj) (ηQ : 𝟙_ C ⟶ Q.obj) {X : C}
    (f : P.obj ⊗ Q.obj ⟶ X) (x : X ⟶ 𝟙_ C) :
    t P (((ρ_ P.obj).inv ≫ P.obj ◁ ηQ ≫ f) ≫ x ≫ ηP) =
      t Q (((λ_ Q.obj).inv ≫ ηP ▷ Q.obj ≫ f) ≫ x ≫ ηQ) := by
  have hPQ : isProjective C (P.obj ⊗ Q.obj) := (ht.2.1.2 P.obj Q.obj P.property).1
  have e : ηP ≫ (ρ_ P.obj).inv ≫ P.obj ◁ ηQ = ηQ ≫ (λ_ Q.obj).inv ≫ ηP ▷ Q.obj := by
    rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange,
      unitors_inv_equal]
  calc t P (((ρ_ P.obj).inv ≫ P.obj ◁ ηQ ≫ f) ≫ x ≫ ηP)
      = t P (((ρ_ P.obj).inv ≫ P.obj ◁ ηQ) ≫ f ≫ x ≫ ηP) := by simp only [Category.assoc]
    _ = t ⟨_, hPQ⟩ ((f ≫ x ≫ ηP) ≫ (ρ_ P.obj).inv ≫ P.obj ◁ ηQ) :=
        ht.2.2.1 P ⟨_, hPQ⟩ ((ρ_ P.obj).inv ≫ P.obj ◁ ηQ) (f ≫ x ≫ ηP)
    _ = t ⟨_, hPQ⟩ ((f ≫ x ≫ ηQ) ≫ (λ_ Q.obj).inv ≫ ηP ▷ Q.obj) := by
        simp only [Category.assoc, e]
    _ = t Q (((λ_ Q.obj).inv ≫ ηP ▷ Q.obj) ≫ f ≫ x ≫ ηQ) :=
        (ht.2.2.1 Q ⟨_, hPQ⟩ ((λ_ Q.obj).inv ≫ ηP ▷ Q.obj) (f ≫ x ≫ ηQ)).symm
    _ = _ := by simp only [Category.assoc]

section Injective

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hu : IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)

include hC h1 hu ht ht0 in
/-- A morphism to the unit whose form on the morphisms from a pointed projective object vanishes
is zero. -/
theorem eq_zero_of_trace_comp_unit_eq_zero (P : (isProjective C).FullSubcategory)
    {η : 𝟙_ C ⟶ P.obj} (hη : η ≠ 0) {X : C} {x : X ⟶ 𝟙_ C}
    (hx : ∀ f : P.obj ⟶ X, t P (f ≫ x ≫ η) = 0) : x = 0 := by
  have h := (trace_comp_nondegenerate hC h1 hu ht ht0 P X).1 (x ≫ η) hx
  have : Mono η := by
    obtain ⟨a, ha⟩ := hC.2.abelian
    subst ha
    exact mono_of_nonzero_from_simple hη
  rwa [← Limits.zero_comp (f := η), cancel_mono η] at h

end Injective

end DGGPR

end
