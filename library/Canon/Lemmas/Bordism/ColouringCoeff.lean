/-
The coefficients of the loop functions of the colouring theory.
-/
import Canon.Bordism.CircleHilbertSpace
import Canon.Lemmas.Bordism.ColouringLoopFunction
import Canon.Lemmas.Bordism.LoopFunction

/-!
# The coefficients of the loop functions of the colouring theory

In the colouring theory with `n` colours the basis `x` of the space of the circle indexed by the
colours consists of vectors fixed by the involution, and the loop functions of genus zero are
`Z_{0,1} = ∑ i, x_i`, `Z_{0,2} = ∑ i, x_i ⊗ x_i` and `Z_{0,3} = ∑ i, x_i ⊗ x_i ⊗ x_i`.  So the
coefficients in this basis are `d_i = 1`, `q_{ij} = δ_{ij}` and `C_{ijk} = δ_{ij} δ_{jk}`.
-/

open scoped ComplexConjugate

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

/-- The basis of the colours of the colouring theory with `n` colours, a basis of vectors fixed
by the involution of the Hilbert space of the circle. -/
def colouringRealBasis (n : ℕ) :
    {b : OrthonormalBasis (Fin n) ℂ ((colouring n).H circle) //
      ∀ i, (colouring n).circleSpace.1.2.2 (b i) = b i} :=
  ⟨colouringBasis n, colouring_circleStar_basis n⟩

/-- The form of the Hilbert space of the circle of the colouring theory on two vectors of the
basis of the colours is `1` if the colours agree and `0` otherwise. -/
theorem colouring_circleForm_basis (n : ℕ) (i j : Fin n) :
    (colouring n).circleForm (colouringBasis n i) (colouringBasis n j) =
      if i = j then 1 else 0 := by
  rw [← colouring_circleStar_basis n j, circleForm_circleStar,
    orthonormal_iff_ite.1 (colouringBasis n).orthonormal j i]
  exact if_congr eq_comm rfl rfl

/-- The coefficients `d_i` of the colouring theory are `1`. -/
theorem colouring_discCoeff (n : ℕ) (i : Fin n) :
    (colouring n).discCoeff (colouringBasis n) i = 1 := by
  refine (colouring n).discCoeff_eq_of_sum_smul (colouringBasis n) (fun _ => 1) ?_ i
  rw [colouring_loopFunction n 0 1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_smul]
  congr 1
  funext a
  fin_cases a
  rfl

/-- The coefficients `q_{ij}` of the colouring theory are `1` if `i = j` and `0` otherwise. -/
theorem colouring_cylinderCoeff (n : ℕ) (i j : Fin n) :
    (colouring n).cylinderCoeff (colouringBasis n) i j = if i = j then 1 else 0 := by
  refine (colouring n).cylinderCoeff_eq_of_sum_smul (colouringBasis n)
    (fun i j => if i = j then 1 else 0) ?_ i j
  rw [colouring_loopFunction n 0 2]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  funext a
  fin_cases a <;> rfl

/-- The coefficients `C_{ijk}` of the colouring theory are `1` if `i = j = k` and `0`
otherwise. -/
theorem colouring_pantsCoeff (n : ℕ) (i j k : Fin n) :
    (colouring n).pantsCoeff (colouringBasis n) i j k = if i = j ∧ j = k then 1 else 0 := by
  refine (colouring n).pantsCoeff_eq_of_sum_smul (colouringBasis n)
    (fun i j k => if i = j ∧ j = k then 1 else 0) ?_ i j k
  rw [colouring_loopFunction n 0 3]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h₁ : ∀ x ∈ Finset.univ, x ≠ l →
      (∑ y, (if l = x ∧ x = y then (1 : ℂ) else 0) •
        (colouring n).pureTensor ![colouringBasis n l, colouringBasis n x, colouringBasis n y]) =
        0 := fun x _ hx =>
    Finset.sum_eq_zero fun y _ => by rw [if_neg fun h => hx h.1.symm, zero_smul]
  have h₂ : ∀ y ∈ Finset.univ, y ≠ l →
      (if l = l ∧ l = y then (1 : ℂ) else 0) •
        (colouring n).pureTensor ![colouringBasis n l, colouringBasis n l, colouringBasis n y] =
        0 := fun y _ hy => by rw [if_neg fun h => hy h.2.symm, zero_smul]
  rw [Finset.sum_eq_single l h₁ fun h => absurd (Finset.mem_univ l) h,
    Finset.sum_eq_single l h₂ fun h => absurd (Finset.mem_univ l) h, if_pos ⟨rfl, rfl⟩, one_smul]
  congr 1
  funext a
  fin_cases a <;> rfl

end UnitarySurfaceTheory

end BordismB
