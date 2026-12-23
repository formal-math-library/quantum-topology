/-
A homomorphism of group objects is equivariant, as a cartesian square.
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The cartesian squares of a homomorphism of groups

Let `π : A ⟶ B` be a homomorphism of group objects.  Then `A` acts on `B` by `π`, and the square
formed by the multiplication of `A` and this action is cartesian.

## Main results

* `ComplementaryLemmas.FunctorSheaves.isPullback_mul`
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace ComplementaryLemmas.FunctorSheaves

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {A B : C} [GrpObj A] [GrpObj B]

/-- For a homomorphism `π : A ⟶ B` of groups the multiplication of `A` lies over the action
`(a, b) ↦ π a * b` of `A` on `B`, and the square is cartesian. -/
theorem isPullback_mul (π : A ⟶ B) [IsMonHom π] :
    IsPullback μ[A] (A ◁ π) π (π ▷ B ≫ μ[B]) := by
  have hw {T : C} (t : T ⟶ A ⊗ B) :
      t ≫ π ▷ B ≫ μ[B] = ((t ≫ fst A B) ≫ π) * (t ≫ snd A B) := by
    rw [Hom.mul_def, ← Category.assoc]
    congr 1
    ext <;> simp
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift (s.snd ≫ fst A B) ((s.snd ≫ fst A B)⁻¹ * s.fst)) (fun s => ?_) (fun s => ?_)
    fun s m h1 h2 => ?_⟩⟩
  · rw [hw, IsMonHom.mul_hom, Hom.mul_def]
    congr 1
    ext <;> simp
  · rw [← Hom.mul_def, mul_inv_cancel_left]
  · have h := s.condition
    rw [hw] at h
    ext
    · simp
    · simp [MonObj.mul_comp, GrpObj.inv_comp, h]
  · have h3 : m ≫ fst A A = s.snd ≫ fst A B := by rw [← h2]; simp
    have h4 : (m ≫ fst A A) * (m ≫ snd A A) = s.fst := by
      rw [← h1, Hom.mul_def]
      congr 1
      ext <;> simp
    ext
    · simp [h3]
    · simp [← h3, ← h4]

/-- The projections of a product with a map form a cartesian square. -/
theorem isPullback_snd (K : C) {X Y : C} (f : X ⟶ Y) :
    IsPullback (snd K X) (K ◁ f) f (snd K Y) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.snd ≫ fst K Y) s.fst)
    (fun s => by simp) (fun s => ?_) fun s m h1 h2 => ?_⟩⟩
  · have h := s.condition
    ext
    · simp
    · simp [h]
  · ext
    · simp [← h2]
    · simp [h1]

end ComplementaryLemmas.FunctorSheaves
