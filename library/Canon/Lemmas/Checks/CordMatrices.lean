/-
The matrices of a braid on the cords are the coefficients of its action at an extra strand.
-/
import Canon.Lemmas.KnotContact.HomologyAction

/-!
# The matrices `Φ^L` and `Φ^R` as coefficients

Ekholm, Etnyre, Ng and Sullivan define the matrices of a braid by its action on the cords to and
from a strand `0` that does not interact with the others. The cords at that strand are free, so this
condition has exactly one solution, the matrix of the library.

* `Checks.CordMatrices.eq_homologyLeftMatrix_iff`, `Checks.CordMatrices.eq_homologyRightMatrix_iff`.
-/

namespace Checks.CordMatrices

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The cords to a new first strand are independent from the left over the algebra of the others. -/
theorem eq_of_sum_mul_cord {f g : Fin n → HomologyCordAlgebra R n}
    (h : ∑ j, homologyShift R n (f j) * homologyCord R j.succ 0 =
      ∑ j, homologyShift R n (g j) * homologyCord R j.succ 0) : f = g := by
  have hl (i : Fin n) :
      strandProbe R n (homologyCord R i.succ 0) = Matrix.single none (some i) 1 := by
    simp [strandProbe, homologyLift_cord _ _ _ (Fin.succ_ne_zero i)]
  ext j
  simpa [strandProbe_shift, hl, probeScalar, Matrix.sum_apply, Matrix.single] using
    congrFun (congrFun (congrArg (strandProbe R n) h) none) (some j)

/-- The cords from a new first strand are independent from the right over the algebra of the
others. -/
theorem eq_of_sum_cord_mul {f g : Fin n → HomologyCordAlgebra R n}
    (h : ∑ i, homologyCord R 0 i.succ * homologyShift R n (f i) =
      ∑ i, homologyCord R 0 i.succ * homologyShift R n (g i)) : f = g := by
  have hr (i : Fin n) :
      strandProbe R n (homologyCord R 0 i.succ) = Matrix.single none (some i) 1 := by
    simp [strandProbe, homologyLift_cord _ _ _ (Fin.succ_ne_zero i).symm]
  ext i
  simpa [strandProbe_shift, hr, probeScalar, Matrix.sum_apply, Matrix.single] using
    congrFun (congrFun (congrArg (strandProbe R n) h) none) (some i)

/-- The source's definition of `Φ^L`: it is the only matrix `M` with
`φ (a i 0) = ∑ j, M i j * a j 0`. -/
theorem eq_homologyLeftMatrix_iff (w : List (Fin (n - 1) × Bool))
    (M : Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n)) :
    M = homologyLeftMatrix R n w ↔
      ∀ i : Fin n, homologyBraidAction R (n + 1) (w.map shiftLetter) (homologyCord R i.succ 0) =
        ∑ j, homologyShift R n (M i j) * homologyCord R j.succ 0 := by
  refine ⟨?_, fun h => funext fun i => eq_of_sum_mul_cord ?_⟩
  · rintro rfl i
    exact (homologyBraidAction_extraStrand w i).1
  · rw [← h i, (homologyBraidAction_extraStrand w i).1]

/-- The source's definition of `Φ^R`: it is the only matrix `M` with
`φ (a 0 j) = ∑ i, a 0 i * M i j`. -/
theorem eq_homologyRightMatrix_iff (w : List (Fin (n - 1) × Bool))
    (M : Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n)) :
    M = homologyRightMatrix R n w ↔
      ∀ j : Fin n, homologyBraidAction R (n + 1) (w.map shiftLetter) (homologyCord R 0 j.succ) =
        ∑ i, homologyCord R 0 i.succ * homologyShift R n (M i j) := by
  refine ⟨?_, fun h => Matrix.ext fun i j =>
    congrFun (eq_of_sum_cord_mul (f := (M · j)) (g := (homologyRightMatrix R n w · j)) ?_) i⟩
  · rintro rfl j
    exact (homologyBraidAction_extraStrand w j).2
  · rw [← h j, (homologyBraidAction_extraStrand w j).2]

end Checks.CordMatrices
