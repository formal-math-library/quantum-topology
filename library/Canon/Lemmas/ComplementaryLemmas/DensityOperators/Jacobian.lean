/-
The derivative of a determinant and the change of coordinates of a divergence.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Divergence and change of coordinates

Let `∂ᵢ` and `∂'ᵢ` be the derivations of two coordinate systems of a commutative algebra, and let
`J` be the density of the one with respect to the other: `J` times the determinant of the matrix
`∂'ᵢ xⱼ` is constant.  Then the field `J ∂'ᵢ` has no divergence in the coordinates `x`
(`ComplementaryLemmas.CoordinateOperators.sum_derivation_mul_density`).  So the formal adjoint of a
differential operator on densities does not depend on coordinates.
-/

open Matrix

namespace ComplementaryLemmas.CoordinateOperators

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- A derivation of a finite product. -/
theorem derivation_prod [DecidableEq ι] (D : Derivation k A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih, Finset.sum_insert hi, Finset.erase_insert hi,
      smul_eq_mul, smul_eq_mul, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hij, Finset.prod_insert fun h => hi (Finset.mem_of_mem_erase h),
      mul_assoc]

variable [Fintype ι] [DecidableEq ι]

/-- **Jacobi's formula** for a derivation of a determinant. -/
theorem derivation_det (D : Derivation k A A) (C : Matrix ι ι A) :
    D C.det = (C.adjugate * C.map D).trace := by
  have h (i : ι) : (C.adjugate * C.map D) i i = (C.updateCol i fun j => D (C j i)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, h, Matrix.det_apply', map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [D.leibniz, ← Finset.mul_sum]
  have hs : D ((Equiv.Perm.sign σ : ℤ) : A) = 0 := D.map_intCast _
  rw [hs, smul_zero, add_zero, derivation_prod, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun j hj => by
      simp [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]

/-- **The divergence does not depend on coordinates**: if `J` is the density of one coordinate
system with respect to another one, the coordinate fields `J ∂'ᵢ` have no divergence. -/
theorem sum_derivation_mul_density {d d' : ι → Derivation k A A} {x : ι → A} {J K : A}
    (hd' : ∀ i j a, d' i (d' j a) = d' j (d' i a))
    (h : ∀ i a, d' i a = ∑ j, d' i (x j) * d j a)
    (hK : (Matrix.of fun i j => d' i (x j)).det * K = 1)
    (hJ : ∀ i, d i (J * (Matrix.of fun i j => d' i (x j)).det) = 0) (i : ι) :
    ∑ j, d j (d' i (x j) * J) = 0 := by
  set C : Matrix ι ι A := Matrix.of fun i j => d' i (x j) with hC
  have hCa (i j : ι) : C i j = d' i (x j) := rfl
  -- the logarithmic derivative of the density
  have hlog (j : ι) : d j J = -(J * K * (C.adjugate * C.map (d j)).trace) := by
    have h1 := hJ j
    rw [(d j).leibniz, derivation_det, smul_eq_mul, smul_eq_mul] at h1
    have h2 : d j J = d j J * (C.det * K) := by rw [hK, mul_one]
    rw [h2]
    linear_combination K * h1
  -- the trace that belongs to `∂'ᵢ`
  have htr : ∑ j, d' i (x j) * (K * (C.adjugate * C.map (d j)).trace) = ∑ j, d j (d' i (x j)) := by
    have h3 : ∑ j, d' i (x j) * (C.adjugate * C.map (d j)).trace =
        (C.adjugate * C.map (d' i)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
      simp only [h i (C _ _), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
    have h4 : (C.adjugate * C.map (d' i)).trace = ∑ a, ∑ b, C.adjugate a b * d' b (d' i (x a)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, hCa]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hd']
    have h5 (a : ι) (f : A) : ∑ b, C.adjugate a b * d' b f = C.det * d a f := by
      have h6 : ∀ j, ∑ b, C.adjugate a b * C b j = if a = j then C.det else 0 := fun j => by
        have := congrFun (congrFun C.adjugate_mul a) j
        rw [Matrix.mul_apply] at this
        rw [this]
        simp [Matrix.one_apply]
      calc ∑ b, C.adjugate a b * d' b f = ∑ b, ∑ j, C.adjugate a b * C b j * d j f := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [h b f, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [hCa, mul_assoc]
        _ = ∑ j, (∑ b, C.adjugate a b * C b j) * d j f := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = C.det * d a f := by simp [h6]
    simp only [mul_left_comm _ K, ← Finset.mul_sum, h3, h4, h5]
    rw [← mul_assoc, mul_comm K, hK, one_mul]
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← htr, hlog]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by ring

end ComplementaryLemmas.CoordinateOperators
