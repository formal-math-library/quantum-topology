/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Coordinates

/-!
# Contractions at a cut edge, with indices below the rank

The identities of `DefectTQFT.SurfaceContraction` for the edges around a new vertex, as sums over
indices in ranges and with central insertions.

## Main results

* `DefectTQFT.SurfaceAlgebra.sum_coord_counit_edge`: two faces glued along an edge;
* `DefectTQFT.SurfaceAlgebra.sum_cut_interior_edge`: two edges between two faces;
* `DefectTQFT.SurfaceAlgebra.sum_cut_line_edge`: two edges between a face and an action.
-/

universe u

open scoped TensorProduct
open Finset

noncomputable section

namespace DefectTQFT.SurfaceAlgebra

variable {k : Type u} [Field k] (A : SurfaceAlgebra k)

/-- The counit against the first side of an edge recovers an element on the second. -/
theorem sum_counit_smul_copairingVec (M N : A.carrier) :
    ∑ i ∈ range A.rank, A.frobenius.counit (M * A.vec i * N) • A.copairingVec i = N * M := by
  let F : A.carrier →ₗ[k] A.carrier →ₗ[k] A.carrier :=
    (LinearMap.lsmul k A.carrier).comp
      (A.frobenius.counit ∘ₗ LinearMap.mulRight k N ∘ₗ LinearMap.mulLeft k M)
  have h := A.sum_range_copairing F
  rw [← SurfaceContraction.sum_repr_smul A.frobenius (Module.finBasis k A.carrier)] at h
  refine h.trans ?_
  simpa [F, smul_smul] using
    SurfaceContraction.sum_counit_mul_smul A.frobenius (Module.finBasis k A.carrier) M N

/-- The two sides of an edge multiply to one. -/
theorem sum_vec_mul_copairingVec :
    ∑ i ∈ range A.rank, A.vec i * A.copairingVec i = 1 := by
  refine (A.sum_range_copairing (LinearMap.mul k A.carrier)).trans ?_
  rw [show TensorProduct.lift (LinearMap.mul k A.carrier) = LinearMap.mul' k A.carrier from rfl,
    A.mul_copairing]

/-- The two sides of an edge multiply to one in the other order. -/
theorem sum_copairingVec_mul_vec :
    ∑ i ∈ range A.rank, A.copairingVec i * A.vec i = 1 := by
  have hcomm : ∀ i j, A.coord j (A.copairingVec i) = A.coord i (A.copairingVec j) := fun i j => by
    simpa using A.coord_mul_copairingVec_comm (c := 1) (by simp) i j
  conv_rhs => rw [← A.sum_vec_mul_copairingVec]
  calc ∑ i ∈ range A.rank, A.copairingVec i * A.vec i
      = ∑ i ∈ range A.rank, ∑ j ∈ range A.rank,
          A.coord j (A.copairingVec i) • (A.vec j * A.vec i) := by
        refine sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← A.sum_coord_smul_vec (A.copairingVec i), sum_mul]
        exact sum_congr rfl fun j _ => smul_mul_assoc _ _ _
    _ = ∑ j ∈ range A.rank, ∑ i ∈ range A.rank,
          A.coord i (A.copairingVec j) • (A.vec j * A.vec i) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hcomm]
    _ = _ := sum_congr rfl fun j _ => by
        conv_rhs => rw [← A.sum_coord_smul_vec (A.copairingVec j), mul_sum]
        exact sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm

/-- An element at an edge of an end stands for the edge in its face. -/
theorem sum_coord_counit (x P Q : A.carrier) :
    ∑ j ∈ range A.rank, A.coord j x * A.frobenius.counit (P * A.vec j * Q) =
      A.frobenius.counit (P * x * Q) := by
  conv_rhs => rw [← A.sum_coord_smul_vec x]
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

/-- **Two faces glued along an edge** with an insertion. -/
theorem sum_coord_counit_edge (c P Q R T : A.carrier) :
    ∑ i ∈ range A.rank, ∑ j ∈ range A.rank, A.coord j (c * A.copairingVec i) *
        (A.frobenius.counit (P * A.vec i * Q) * A.frobenius.counit (R * A.vec j * T)) =
      A.frobenius.counit (R * c * (Q * P) * T) := by
  calc _ = ∑ i ∈ range A.rank, A.frobenius.counit (P * A.vec i * Q) *
        A.frobenius.counit (R * c * A.copairingVec i * T) := by
        refine sum_congr rfl fun i _ => ?_
        rw [show R * c * A.copairingVec i * T = R * (c * A.copairingVec i) * T by
          rw [mul_assoc R c], ← A.sum_coord_counit (c * A.copairingVec i) R T, mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = _ := by
        conv_rhs => rw [← A.sum_counit_smul_copairingVec P Q]
        simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

/-- **Two edges between two faces**, met in opposite orders, with insertions. -/
theorem sum_cut_interior_edge {z z' : A.carrier} (hz' : ∀ a, z' * a = a * z') (M M' : A.carrier) :
    ∑ i ∈ range A.rank, ∑ i' ∈ range A.rank, ∑ j ∈ range A.rank, ∑ j' ∈ range A.rank,
      A.coord i' (z * A.copairingVec i) * A.coord j' (z' * A.copairingVec j) *
        (A.frobenius.counit (M * (A.vec j * A.vec i)) *
          A.frobenius.counit (M' * (A.vec i' * A.vec j'))) =
      A.frobenius.counit (M' * (z * z' * M)) := by
  calc _ = ∑ j ∈ range A.rank, ∑ j' ∈ range A.rank, A.coord j' (z' * A.copairingVec j) *
        ∑ i ∈ range A.rank, ∑ i' ∈ range A.rank, A.coord i' (z * A.copairingVec i) *
          (A.frobenius.counit (M * A.vec j * A.vec i * 1) *
            A.frobenius.counit (M' * A.vec i' * A.vec j')) := by
        simp only [mul_sum, mul_one, mul_assoc]
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
        exact sum_congr rfl fun j' _ => sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
    _ = ∑ j ∈ range A.rank, ∑ j' ∈ range A.rank, A.coord j' (z' * A.copairingVec j) *
          A.frobenius.counit (M' * z * M * A.vec j * A.vec j' * 1) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => congrArg _ ?_
        rw [A.sum_coord_counit_edge]
        simp only [one_mul, mul_one, mul_assoc]
    _ = ∑ j ∈ range A.rank, A.frobenius.counit (M' * z * M * A.vec j *
          (z' * A.copairingVec j) * 1) := sum_congr rfl fun j _ => A.sum_coord_counit _ _ _
    _ = A.frobenius.counit (M' * z * M * z') := by
        simp only [mul_one, ← map_sum]
        congr 1
        conv_rhs => rw [← mul_one (M' * z * M * z'), ← A.sum_vec_mul_copairingVec, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_assoc (M' * z * M) (A.vec j) (z' * _), ← mul_assoc (A.vec j) z', ← hz']
        simp only [mul_assoc]
    _ = _ := by
        rw [mul_assoc (M' * z) M z', ← hz' M]
        simp only [mul_assoc]

/-- **Two edges between a face and an action**, met in opposite orders. -/
theorem sum_cut_line_edge (M : A.carrier) :
    ∑ i ∈ range A.rank, ∑ j ∈ range A.rank,
      A.frobenius.counit (M * (A.vec i * A.vec j)) •
        (A.copairingVec j * A.copairingVec i) = M := by
  rw [sum_comm]
  calc _ = ∑ j ∈ range A.rank, A.copairingVec j * (A.vec j * M) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← A.sum_counit_smul_copairingVec M (A.vec j), mul_sum]
        exact sum_congr rfl fun i _ => by rw [mul_assoc, mul_smul_comm]
    _ = M := by simp only [← mul_assoc, ← sum_mul, A.sum_copairingVec_mul_vec, one_mul]

end DefectTQFT.SurfaceAlgebra
