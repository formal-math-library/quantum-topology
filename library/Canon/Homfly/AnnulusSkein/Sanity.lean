/-
Tests for the product of the skein of the annulus.
-/
import Canon.Homfly.AnnulusSkein
import Canon.Lemmas.Homfly.AugmentationForm
import Canon.Lemmas.Homfly.Annulus.CoreCircle
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.Homfly.AxisStrands

/-!
# Tests for the product of the skein of the annulus

In a stack the first factor lies outside and the second inside, and no component is lost. The
product is that of a commutative algebra with the empty link as unit, and it is not zero.
-/

namespace Homfly.AnnulusSkeinSanity

noncomputable section

open Set Annulus

lemma empty_points : (ClosedLink.empty region).1.points = ∅ :=
  (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩

lemma points_stack_eq (D₁ D₂ : ClosedLink region) : (stack D₁ D₂).1.points =
    pushPoints outerHalf '' D₁.1.points ∪ pushPoints innerHalf '' D₂.1.points := by
  refine (isEmbeddingFamily_halves.points_pushUnion fun i => (![D₁, D₂] i).2).trans ?_
  ext q
  simp [Fin.exists_fin_two]

/-- The core circle stacked on the empty link is a circle of radius `7 / 4`: the first factor
goes outside. -/
theorem first_outside :
    (stack coreCircle (ClosedLink.empty region)).1.points.Nonempty ∧
      ∀ q ∈ (stack coreCircle (ClosedLink.empty region)).1.points, ‖shadow q.1‖ = 7 / 4 := by
  rw [points_stack_eq, empty_points, image_empty, union_empty]
  refine ⟨coreCircle_points_nonempty.image _, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h := norm_shadow_of_mem_coreCircle hq
  show ‖shadow (radialHalf 2 q.1)‖ = 7 / 4
  rw [norm_shadow_radialHalf two_pos.le (norm_pos_iff.1 (by rw [h]; norm_num)), h]
  norm_num

/-- The empty link stacked on the core circle is a circle of radius `5 / 4`. -/
theorem second_inside :
    (stack (ClosedLink.empty region) coreCircle).1.points.Nonempty ∧
      ∀ q ∈ (stack (ClosedLink.empty region) coreCircle).1.points, ‖shadow q.1‖ = 5 / 4 := by
  rw [points_stack_eq, empty_points, image_empty, empty_union]
  refine ⟨coreCircle_points_nonempty.image _, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h := norm_shadow_of_mem_coreCircle hq
  show ‖shadow (radialHalf 1 q.1)‖ = 5 / 4
  rw [norm_shadow_radialHalf one_pos.le (norm_pos_iff.1 (by rw [h]; norm_num)), h]
  norm_num

/-- The stack has the components of both factors. -/
theorem components (D₁ D₂ : ClosedLink region) :
    (stack D₁ D₂).1.2.1 = D₁.1.2.1 + D₂.1.2.1 := by
  show ∑ i, (![D₁, D₂] i).1.2.1 = _
  simp [Fin.sum_univ_two]

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- The class of a stack is the product of the classes. -/
theorem product_mk (D₁ D₂ : ClosedLink region) :
    mul x v z (ClosedSkein.mk x v z D₁) (ClosedSkein.mk x v z D₂) =
      ClosedSkein.mk x v z (stack D₁ D₂) :=
  mul_mk x v z D₁ D₂

/-- The skein with this product is a commutative algebra with the empty link as unit. -/
theorem algebra_laws (a b c : ClosedSkein region x v z) :
    mul x v z a b = mul x v z b a ∧
      mul x v z (mul x v z a b) c = mul x v z a (mul x v z b c) ∧
        mul x v z (ClosedSkein.mk x v z (ClosedLink.empty region)) a = a :=
  ⟨mul_comm' a b, mul_assoc' a b c, empty_mul a⟩

/-- The skein `Homfly.SurfaceSkein` of the annulus without marked points is the same module, class
to class, and there the class of a stack goes to the product of the images. -/
theorem surface_product :
    ∃ f : SurfaceSkein region ∅ ∅ planar_or_univ_region (by simp) (by simp) x v z ≃ₗ[R]
        ClosedSkein region x v z, ∀ D₁ D₂ : ClosedLink region,
      f (SurfaceSkein.mk planar_or_univ_region (by simp) (by simp) x v z (stack D₁ D₂)) =
        mul x v z (f (SurfaceSkein.mk planar_or_univ_region (by simp) (by simp) x v z D₁))
          (f (SurfaceSkein.mk planar_or_univ_region (by simp) (by simp) x v z D₂)) :=
  ⟨LinearEquiv.refl R (ClosedSkein region x v z), fun D₁ D₂ => (mul_mk x v z D₁ D₂).symm⟩

/-- For `v = x` and `z = x⁻¹ - x` a product of two links is never zero: a linear form that is `1`
on all links is `1` on it. -/
theorem product_ne_zero [Nontrivial R] (hv : v = x) (hz : z = (↑x⁻¹ : R) - x)
    (D₁ D₂ : ClosedLink region) :
    mul x v z (ClosedSkein.mk x v z D₁) (ClosedSkein.mk x v z D₂) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_augmentationForm x v z region hv hz
  intro h
  have := congrArg φ h
  rw [mul_mk, hφ, map_zero] at this
  exact one_ne_zero this

end

end Homfly.AnnulusSkeinSanity
