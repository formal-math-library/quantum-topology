/-
The matrices of a braid over the cords alone are the coefficients of its action at an extra strand.
-/
import Canon.Lemmas.Checks.CordMatrices
import Canon.Lemmas.Checks.KnotContact.GeneratorFormulas

/-!
# The matrices `Φ^L` and `Φ^R` over the cords alone

Ng defines the matrices of a braid, over the free algebra on the cords, by the action on the cords
to and from an extra strand. This condition has exactly one solution, the matrix of the library.

* `Checks.CordMatrices.eq_leftMatrix_iff`, `Checks.CordMatrices.eq_rightMatrix_iff`.
-/

noncomputable section

namespace Checks.CordMatrices

open KnotContact FurtherTheory.BraidMatrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The cords alone among the cords and meridians. -/
def ofCords (R : Type*) [CommRing R] (n : ℕ) :
    CordAlgebra R (Fin n) →ₐ[R] HomologyCordAlgebra R n :=
  FreeAlgebra.lift R fun p => homologyCord R p.1.1 p.1.2

/-- The cords on the old strands after a new first strand. -/
def cordShift (R : Type*) [CommRing R] (n : ℕ) :
    CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin (n + 1)) :=
  FreeAlgebra.lift R fun p => cord R p.1.1.succ p.1.2.succ

/-- The inclusion of the cords on a cord. -/
theorem ofCords_cord (i j : Fin n) : ofCords R n (cord R i j) = homologyCord R i j := by
  by_cases h : i = j <;> simp [ofCords, cord, h]

/-- Forgetting the meridians undoes the inclusion of the cords. -/
theorem toCords_ofCords (x : CordAlgebra R (Fin n)) : toCords n 1 (ofCords R n x) = x :=
  DFunLike.congr_fun (f := (toCords n 1).comp (ofCords R n)) (g := AlgHom.id R _)
    (FreeAlgebra.hom_ext (funext fun p => by simp [ofCords, toCords_cord, cord, p.2])) x

/-- The inclusion of the cords commutes with a new first strand. -/
theorem ofCords_cordShift (x : CordAlgebra R (Fin n)) :
    ofCords R (n + 1) (cordShift R n x) = homologyShift R n (ofCords R n x) :=
  DFunLike.congr_fun (f := (ofCords R (n + 1)).comp (cordShift R n))
    (g := (homologyShift R n).comp (ofCords R n))
    (FreeAlgebra.hom_ext (funext fun p => by
      have h : ofCords R n (FreeAlgebra.ι R p) = homologyCord R p.1.1 p.1.2 :=
        FreeAlgebra.lift_ι_apply ..
      simp [cordShift, ofCords_cord, h])) x

/-- Forgetting the meridians commutes with a new first strand. -/
theorem toCords_homologyShift (x : HomologyCordAlgebra R n) :
    toCords (n + 1) 1 (homologyShift R n x) = cordShift R n (toCords n 1 x) := by
  refine DFunLike.congr_fun (f := (toCords (n + 1) 1).comp (homologyShift R n))
    (g := (cordShift R n).comp (toCords n 1))
    (homologyHom_ext (fun i j hij => ?_) (fun i => ?_)) x
  · simp [toCords_cord, cordShift, cord, hij]
  · simp [toCords]

/-- The cords to a new first strand are independent from the left over the algebra of the others. -/
theorem eq_of_sum_mul_cord_cords {f g : Fin n → CordAlgebra R (Fin n)}
    (h : ∑ j, cordShift R n (f j) * cord R j.succ 0 =
      ∑ j, cordShift R n (g j) * cord R j.succ 0) : f = g := by
  have e := eq_of_sum_mul_cord (f := ofCords R n ∘ f) (g := ofCords R n ∘ g) (by
    simpa [ofCords_cordShift, ofCords_cord] using congrArg (ofCords R (n + 1)) h)
  exact funext fun j => by simpa [toCords_ofCords] using congrArg (toCords n 1) (congrFun e j)

/-- The cords from a new first strand are independent from the right over the algebra of the
others. -/
theorem eq_of_sum_cord_mul_cords {f g : Fin n → CordAlgebra R (Fin n)}
    (h : ∑ i, cord R 0 i.succ * cordShift R n (f i) =
      ∑ i, cord R 0 i.succ * cordShift R n (g i)) : f = g := by
  have e := eq_of_sum_cord_mul (f := ofCords R n ∘ f) (g := ofCords R n ∘ g) (by
    simpa [ofCords_cordShift, ofCords_cord] using congrArg (ofCords R (n + 1)) h)
  exact funext fun j => by simpa [toCords_ofCords] using congrArg (toCords n 1) (congrFun e j)

/-- The matrices are the coefficients of the action at a new first strand. -/
theorem braidAction_extraStrand (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    braidAction R (n + 1) (w.map shiftLetter) (cord R i.succ 0) =
        ∑ j, cordShift R n (leftMatrix R n w i j) * cord R j.succ 0 ∧
      braidAction R (n + 1) (w.map shiftLetter) (cord R 0 i.succ) =
        ∑ j, cord R 0 j.succ * cordShift R n (rightMatrix R n w j i) := by
  have h := homologyBraidAction_extraStrand (R := R) w i
  have l (j : Fin n) : toCords n 1 (homologyLeftMatrix R n w i j) = leftMatrix R n w i j :=
    (congrFun (congrFun ((inducedLeftMatrix R n w).2 1) i) j).symm
  have r (j : Fin n) : toCords n 1 (homologyRightMatrix R n w j i) = rightMatrix R n w j i :=
    (congrFun (congrFun ((inducedRightMatrix R n w).2 1) j) i).symm
  have h₁ := congrArg (toCords (n + 1) 1) h.1
  have h₂ := congrArg (toCords (n + 1) 1) h.2
  simp only [CordAction.toCords_homologyBraidAction, toCords_cord, map_sum, map_mul,
    toCords_homologyShift, l, r] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The source's definition of `Φ^L`: it is the only matrix `M` with
`φ (a i *) = ∑ j, M i j * a j *` for an extra strand `*`. -/
theorem eq_leftMatrix_iff (w : List (Fin (n - 1) × Bool))
    (M : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))) :
    M = leftMatrix R n w ↔
      ∀ i : Fin n, braidAction R (n + 1) (w.map shiftLetter) (cord R i.succ 0) =
        ∑ j, cordShift R n (M i j) * cord R j.succ 0 := by
  refine ⟨?_, fun h => funext fun i => eq_of_sum_mul_cord_cords ?_⟩
  · rintro rfl i
    exact (braidAction_extraStrand w i).1
  · rw [← h i, (braidAction_extraStrand w i).1]

/-- The source's definition of `Φ^R`: it is the only matrix `M` with
`φ (a * j) = ∑ i, a * i * M i j` for an extra strand `*`. -/
theorem eq_rightMatrix_iff (w : List (Fin (n - 1) × Bool))
    (M : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))) :
    M = rightMatrix R n w ↔
      ∀ j : Fin n, braidAction R (n + 1) (w.map shiftLetter) (cord R 0 j.succ) =
        ∑ i, cord R 0 i.succ * cordShift R n (M i j) := by
  refine ⟨?_, fun h => Matrix.ext fun i j => congrFun
    (eq_of_sum_cord_mul_cords (f := (M · j)) (g := (rightMatrix R n w · j)) ?_) i⟩
  · rintro rfl j
    exact (braidAction_extraStrand w j).2
  · rw [← h j, (braidAction_extraStrand w j).2]

end Checks.CordMatrices
