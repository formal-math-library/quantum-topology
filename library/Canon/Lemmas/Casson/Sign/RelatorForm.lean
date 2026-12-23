import Canon.Lemmas.Casson.Sign.AdjointMatrix
import Canon.Lemmas.SU2Rep.SliceFrame
import Canon.Lemmas.SU2Rep.SymplecticVolume

/-!
# The Fox pairing of a tuple, its symmetrisation and the relator

On tangent vectors at a tuple of `2 g` elements of `SU(2)` the formula of the Goldman pairing
makes sense whether or not the tuple satisfies the surface relation. Its symmetrisation is the
square of the differential of the relator, so the square minus the formula is skew, and on the
tangent vectors of representations it is the opposite of the pairing.

## Main definitions

* `Casson.HeegaardSign.relatorLin`, `Casson.HeegaardSign.relatorMatrix`
* `Casson.HeegaardSign.foxForm`, `Casson.HeegaardSign.foxMatrix`
* `Casson.HeegaardSign.skewMatrix`

## Main results

* `Casson.HeegaardSign.foxForm_add_swap`
* `Casson.HeegaardSign.foxForm_orbit_left`, `Casson.HeegaardSign.foxForm_orbit_right`
-/

noncomputable section

open Matrix SU2Rep

namespace Casson.HeegaardSign

variable {g : ℕ}

/-- The slots of tangent coordinates at a tuple. -/
abbrev Slot (g : ℕ) : Type := (Fin g × Fin 2) × Fin 3

/-- The first members of the pairs of letters. -/
def letterA (i : Fin g) : FreeGroup (Fin g × Fin 2) := FreeGroup.of (i, 0)

/-- The second members of the pairs of letters. -/
def letterB (i : Fin g) : FreeGroup (Fin g × Fin 2) := FreeGroup.of (i, 1)

/-- The relator of the surface. -/
def relator (g : ℕ) : FreeGroup (Fin g × Fin 2) := commutatorProd letterA letterB g

/-- The relator is the product of all the commutators. -/
theorem relator_eq_prod :
    relator g = (List.ofFn fun j : Fin g =>
      letterA j * letterB j * (letterA j)⁻¹ * (letterB j)⁻¹).prod :=
  prod_take_ofFn_self _

variable (x : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ))

/-- The crossed homomorphism of tangent coordinates at a tuple. -/
def tangent (ξ : Slot g → ℝ) : FreeGroup (Fin g × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ :=
  freeCocycle (FreeGroup.lift x) (su2Family _ ξ)

/-- The crossed homomorphism identity of a tangent. -/
theorem tangent_mul (ξ : Slot g → ℝ) (v w : FreeGroup (Fin g × Fin 2)) :
    tangent x ξ (v * w) = tangent x ξ v +
      (FreeGroup.lift x v).1 * tangent x ξ w * (FreeGroup.lift x v)⁻¹.1 :=
  freeCocycle_mul _ _ _ _

/-- Tangents have values in `su(2)`. -/
theorem tangent_mem (ξ : Slot g → ℝ) (w : FreeGroup (Fin g × Fin 2)) : tangent x ξ w ∈ su2 :=
  freeCocycle_mem_su2 _ (su2Family_mem ξ) w

/-- A tangent vanishes at the identity. -/
theorem tangent_one (ξ : Slot g → ℝ) : tangent x ξ 1 = 0 :=
  freeCocycle_one _ _

/-- The differential of the relator in coordinates. -/
def relatorLin : (Slot g → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi su2CoordLin ∘ₗ freeCocycleLin (FreeGroup.lift x) (relator g) ∘ₗ su2Family _

/-- The coordinates of the value of a tangent on the relator. -/
theorem relatorLin_apply (ξ : Slot g → ℝ) (t : Fin 3) :
    relatorLin x ξ t = su2CoordLin t (tangent x ξ (relator g)) :=
  rfl

/-- The value of a tangent on the relator. -/
theorem tangent_relator (ξ : Slot g → ℝ) :
    tangent x ξ (relator g) =
      su2Mat (relatorLin x ξ 0) (relatorLin x ξ 1) (relatorLin x ξ 2) :=
  (su2Mat_su2CoordLin (tangent_mem x ξ _)).symm

/-- The matrix of the differential of the relator. -/
def relatorMatrix : Matrix (Fin 3) (Slot g) ℝ :=
  LinearMap.toMatrix' (relatorLin x)

/-- The formula of the Goldman pairing at a tuple, as a bilinear map. -/
def foxForm : (Slot g → ℝ) →ₗ[ℝ] (Slot g → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun ξ η => goldmanForm letterA letterB (FreeGroup.lift x) (tangent x ξ) (tangent x η))
    (fun ξ ξ' η => by
      simp only [goldmanForm, cupForm, tangent, map_add, freeCocycle_add, Pi.add_apply, add_mul,
        trace_add, Complex.add_re, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c ξ η => by
      simp only [goldmanForm, cupForm, tangent, map_smul, freeCocycle_smul, Pi.smul_apply,
        smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun ξ η η' => by
      simp only [goldmanForm, cupForm, tangent, map_add, freeCocycle_add, Pi.add_apply, mul_add,
        add_mul, trace_add, Complex.add_re, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c ξ η => by
      simp only [goldmanForm, cupForm, tangent, map_smul, freeCocycle_smul, Pi.smul_apply,
        smul_mul_assoc, mul_smul_comm, trace_smul, Complex.smul_re, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

/-- The value of the pairing. -/
theorem foxForm_apply (ξ η : Slot g → ℝ) :
    foxForm x ξ η = goldmanForm letterA letterB (FreeGroup.lift x) (tangent x ξ) (tangent x η) :=
  rfl

/-- The matrix of the pairing. -/
def foxMatrix : Matrix (Slot g) (Slot g) ℝ :=
  LinearMap.toMatrix₂' ℝ (foxForm x)

/-- The trace form in coordinates. -/
theorem neg_re_trace_su2Mat (a b : Fin 3 → ℝ) :
    -((su2Mat (a 0) (a 1) (a 2) * su2Mat (b 0) (b 1) (b 2)).trace).re = 2 * a ⬝ᵥ b := by
  simp [su2Mat, trace_fin_two, dotProduct, Fin.sum_univ_three]
  ring

/-- The symmetrised pairing is the square of the differential of the relator. -/
theorem foxForm_add_swap (ξ η : Slot g → ℝ) :
    foxForm x ξ η + foxForm x η ξ = 2 * relatorLin x ξ ⬝ᵥ relatorLin x η := by
  have h := foxSum_coboundary (letterA (g := g)) letterB
    (fun z => -((tangent x ξ z * tangent x η z).trace).re)
  rw [← foxSum_congr letterA letterB (cup_add_cup_swap (FreeGroup.lift x) (tangent_mul x ξ)
    (tangent_mul x η)), foxSum_add, ← relator_eq_prod, tangent_one, tangent_relator,
    tangent_relator, neg_re_trace_su2Mat, zero_mul, trace_zero, Complex.zero_re, neg_zero,
    sub_zero] at h
  exact h

/-- The orbit direction of a vector, at a tuple. -/
def orbit : (Fin 3 → ℝ) →ₗ[ℝ] (Slot g → ℝ) :=
  orbitDiff (FreeGroup.lift x)

/-- The tangent of an orbit direction is principal. -/
theorem tangent_orbit (k : Fin 3 → ℝ) :
    tangent x (orbit x k) = fun w => (FreeGroup.lift x w).1 * su2Mat (k 0) (k 1) (k 2) *
      (FreeGroup.lift x w)⁻¹.1 - su2Mat (k 0) (k 1) (k 2) :=
  freeCocycle_su2Family_orbitDiff _ k

/-- The pairing of an orbit direction with a tangent. -/
theorem foxForm_orbit_left (k : Fin 3 → ℝ) (η : Slot g → ℝ) :
    foxForm x (orbit x k) η = -(2 * k ⬝ᵥ relatorLin x η) := by
  have h := foxSum_coboundary (letterA (g := g)) letterB
    (fun z => ((su2Mat (k 0) (k 1) (k 2) * tangent x η z).trace).re)
  rw [← foxSum_congr letterA letterB (cup_coboundary_left (FreeGroup.lift x) _
    (tangent_mul x η)), ← relator_eq_prod, tangent_one, tangent_relator, mul_zero, trace_zero,
    Complex.zero_re, sub_zero] at h
  have h2 := neg_re_trace_su2Mat k (relatorLin x η)
  rw [foxForm_apply, tangent_orbit]
  refine h.trans ?_
  linarith

/-- The differential of the relator on an orbit direction. -/
theorem relatorLin_orbit (k : Fin 3 → ℝ) :
    relatorLin x (orbit x k) = adMatrix (FreeGroup.lift x (relator g)) *ᵥ k - k := by
  funext t
  rw [relatorLin_apply, tangent_orbit]
  simp only [map_sub, Pi.sub_apply, su2CoordLin_su2Mat, adMatrix_mulVec]

/-- The pairing of a tangent with an orbit direction. -/
theorem foxForm_orbit_right (ξ : Slot g → ℝ) (k : Fin 3 → ℝ) :
    foxForm x ξ (orbit x k) =
      2 * relatorLin x ξ ⬝ᵥ (adMatrix (FreeGroup.lift x (relator g)) *ᵥ k) := by
  have h := foxForm_add_swap x ξ (orbit x k)
  rw [foxForm_orbit_left, relatorLin_orbit, dotProduct_sub, dotProduct_comm k] at h
  linarith

/-- The square of the differential of the relator minus the pairing. -/
def skewMatrix : Matrix (Slot g) (Slot g) ℝ :=
  (relatorMatrix x)ᵀ * relatorMatrix x - foxMatrix x

/-- The value of the skew matrix on two tangents. -/
theorem dotProduct_skewMatrix (ξ η : Slot g → ℝ) :
    ξ ⬝ᵥ skewMatrix x *ᵥ η = relatorLin x ξ ⬝ᵥ relatorLin x η - foxForm x ξ η := by
  rw [skewMatrix, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, relatorMatrix, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
    foxMatrix]
  congr 1
  rw [← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']

/-- The skew matrix is skew. -/
theorem transpose_skewMatrix : (skewMatrix x)ᵀ = -skewMatrix x := by
  ext p q
  have h := foxForm_add_swap x (Pi.single p 1) (Pi.single q 1)
  have h1 := dotProduct_skewMatrix x (Pi.single p 1) (Pi.single q 1)
  have h2 := dotProduct_skewMatrix x (Pi.single q 1) (Pi.single p 1)
  simp only [single_one_dotProduct, mulVec_single_one, col_apply] at h1 h2
  rw [dotProduct_comm (relatorLin x (Pi.single q 1))] at h2
  rw [transpose_apply, Matrix.neg_apply, h1, h2]
  linarith

end Casson.HeegaardSign

end
