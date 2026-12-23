/-
The plane as an infinite cyclic covering of the Möbius band.
-/
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.FurtherNotions.IntersectionNumber.Witnesses.CoverOrientation
import Canon.FurtherNotions.IntersectionNumber.Witnesses.DeckGroup
import Canon.FurtherNotions.IntersectionNumber.Witnesses.OrbitSpace
import Canon.Topology.InfiniteCyclicCovering.Sanity

/-!
# Glide reflections

The orbit space of the plane by a glide reflection is an open Möbius band.  A glide reflection
preserves no orientation of the plane.

## Main results

* `FurtherNotions.Wall.exists_moebius`: the covering of the Möbius band by the plane.
-/

open DoubleModels Set TopManifold Topology

noncomputable section

namespace FurtherNotions.Wall

/-- The square of a homeomorphism preserves every orientation. -/
theorem preservesOn_mul_self {n : ℕ} {E : Type} [TopologicalSpace E] [T2Space E]
    [ConnectedSpace ↥(manifoldInterior n E)] (o : Orientation n E) (f : E ≃ₜ E) :
    o.PreservesOn o (f * f) univ := by
  obtain ⟨o', h⟩ := exists_orientation_preservesOn_homeomorph f o
  show o.PreservesOn o (f ∘ f) univ
  rcases orientation_eq_or_eq_neg o o' with rfl | ho
  · exact PreservesOn.comp h h isOpen_univ (mapsTo_univ _ _)
  · exact PreservesOn.comp h (PreservesOn.neg h ho fun x => by rw [ho, neg_neg]) isOpen_univ
      (mapsTo_univ _ _)

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin (1 + 1))

/-- The translation by a multiple of the second unit vector. -/
def shift (r : ℝ) : Plane ≃ₜ Plane := Homeomorph.addRight (r • EuclideanSpace.single 1 1)

/-- Consecutive translations. -/
theorem shift_shift (r s : ℝ) (x : Plane) : shift r (shift s x) = shift (s + r) x := by
  simp [shift, add_smul, add_assoc]

/-- Translations preserve every orientation. -/
theorem preservesOn_shift (o : Orientation (1 + 1) Plane) (r : ℝ) :
    o.PreservesOn o (shift r) univ := by
  have : ConnectedSpace ↥(manifoldInterior (1 + 1) Plane) :=
    isConnected_iff_connectedSpace.1 (manifoldInterior_euclideanSpace _ ▸ isConnected_univ)
  refine PreservesOn.congr (preservesOn_mul_self o (shift (r / 2))) fun x _ => ?_
  rw [Homeomorph.mul_apply, shift_shift, add_halves]

/-- The glide reflection. -/
def glide : Plane ≃ₜ Plane := shift 1 * reflectHomeomorph (1 + 1)

/-- The glide reflection preserves no orientation. -/
theorem not_preservesOn_glide (o : Orientation (1 + 1) Plane) : ¬ o.PreservesOn o glide univ := by
  intro h
  have h1 := PreservesOn.comp h (preservesOn_shift o (-1)) isOpen_univ (mapsTo_univ _ _)
  refine not_preservesOn_reflect o (PreservesOn.congr h1 fun x _ => ?_)
  rw [Function.comp_apply, glide, Homeomorph.mul_apply, shift_shift]
  simp [shift, reflectHomeomorph]

/-- **The Möbius band.**  The plane is an infinite cyclic covering of a Möbius band. -/
theorem exists_moebius : ∃ (X : Type) (_ : TopologicalSpace X) (p : C(Plane, X))
    (t : Plane ≃ₜ Plane), IsTopologicalManifold (1 + 1) X ∧ IsInfiniteCyclicCovering p t ∧
      ∀ o : Orientation (1 + 1) Plane, ¬ o.PreservesOn o t univ := by
  obtain ⟨X, _, p, hX, hp⟩ := exists_cyclicCover (n := 1 + 1) isTopologicalManifold_euclideanSpace
    (t := glide) (h := fun x : Plane => x 1) (by fun_prop) fun x => by
      simp [glide, shift, reflectHomeomorph, reflect_apply_of_ne]
  exact ⟨X, _, p, glide, hX, hp, not_preservesOn_glide⟩

end FurtherNotions.Wall
