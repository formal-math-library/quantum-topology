/-
The set covered by a tangle with a skeleton and the carrier of a parametrised tangle.
-/
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.SkeletonLink

/-!
# The set covered by a tangle

A tangle in a box is written in two ways, as `Tangle X` with a list of its end points and as
`TangleB a c` without it.  The passage from one to the other keeps the set of points covered.

## Main results

* `ComplementaryLemmas.SkeletonTangle.carrier_toTangleB`
* `ComplementaryLemmas.SkeletonTangle.image_toSkeletonTangle`
-/

open Set

namespace ComplementaryLemmas.SkeletonTangle

/-- **The carrier is the image**: forgetting the list of end points keeps the set covered. -/
theorem carrier_toTangleB {X : TangleSkeleton} (T : Tangle X) :
    T.toTangleB.carrier = (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1, p 2)) '' T.image := by
  ext p
  simp only [TangleB.carrier, Tangle.image, mem_union, mem_iUnion, mem_image, mem_range,
    exists_exists_eq_and]
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨Sum.inr (i, ⟨t, ht⟩), rfl⟩
    · exact ⟨Sum.inl (j, Circle.exp (2 * Real.pi * t)), rfl⟩
  · rintro ⟨⟨j, z⟩ | ⟨i, t⟩, rfl⟩
    · refine Or.inr ⟨j, Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
      have h : 2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi)) = Complex.arg (z : ℂ) :=
        mul_div_cancel₀ _ Real.two_pi_pos.ne'
      show TangleB.tripleOfEuclid (T.circ j (Circle.exp _)) = _
      rw [h, Circle.exp_arg]
      rfl
    · exact Or.inl ⟨i, t, t.2, rfl⟩

/-- Listing the end points keeps the set covered. -/
theorem image_toSkeletonTangle {a c : ℕ} (T : TangleB a c) :
    (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1, p 2)) '' T.toSkeletonTangle.image =
      T.carrier := by
  rw [← carrier_toTangleB]
  exact congrArg TangleB.carrier (TangleB.ext_of rfl rfl T.toTangleB_toSkeletonTangle_arc
    T.toTangleB_toSkeletonTangle_circle)

end ComplementaryLemmas.SkeletonTangle
