/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.DefectTQFT.TrivialRT.Contraction
import Mathlib.GroupTheory.Perm.Sign

/-!
# Coordinates of the tensors of a surface label

The tensors of the state sum on a surface do not depend on the order of the vertices: the two
sides of an edge play the same part, also after multiplication with a central element, and the
counit of the product around a triangle is invariant under a change of the listing with its sign.

## Main results

* `DefectTQFT.SurfaceAlgebra.sum_coord_smul_vec`: coordinates recover an element;
* `DefectTQFT.SurfaceAlgebra.sum_range_copairing`: a contraction with the copairing as a sum over
  indices in a range;
* `DefectTQFT.SurfaceAlgebra.coord_mul_copairingVec_comm`: the two sides of an edge;
* `DefectTQFT.SurfaceAlgebra.counit_word_perm`: the counit around a triangle.
-/

universe u

open scoped TensorProduct
open Finset

noncomputable section

namespace DefectTQFT.SurfaceAlgebra

variable {k : Type u} [Field k] (A : SurfaceAlgebra k)

/-- A basis vector with an index in range. -/
theorem vec_of_lt {i : ℕ} (h : i < A.rank) : A.vec i = Module.finBasis k A.carrier ⟨i, h⟩ :=
  dif_pos h

/-- A coordinate with an index in range. -/
theorem coord_of_lt {i : ℕ} (h : i < A.rank) :
    A.coord i = (Module.finBasis k A.carrier).coord ⟨i, h⟩ :=
  dif_pos h

/-- The coordinates recover an element. -/
theorem sum_coord_smul_vec (a : A.carrier) : ∑ i ∈ range A.rank, A.coord i a • A.vec i = a := by
  rw [← Fin.sum_univ_eq_sum_range fun i => A.coord i a • A.vec i]
  refine (sum_congr rfl fun i _ => ?_).trans ((Module.finBasis k A.carrier).sum_repr a)
  rw [A.vec_of_lt i.2, A.coord_of_lt i.2]
  rfl

/-- The element of a coordinate and the copairing has as coordinates the edge tensor. -/
theorem coord_copairingVec {i j : ℕ} (hi : i < A.rank) (hj : j < A.rank) :
    A.coord j (A.copairingVec i) =
      ((Module.finBasis k A.carrier).tensorProduct (Module.finBasis k A.carrier)).repr
        A.frobenius.copairing (⟨i, hi⟩, ⟨j, hj⟩) := by
  have key : ∀ e : A.carrier ⊗[k] A.carrier,
      A.coord j (TensorProduct.lid k A.carrier ((A.coord i).rTensor A.carrier e)) =
        ((Module.finBasis k A.carrier).tensorProduct (Module.finBasis k A.carrier)).repr e
          (⟨i, hi⟩, ⟨j, hj⟩) := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [A.coord_of_lt hi, A.coord_of_lt hj, mul_comm]
    | add p q hp hq => simp [hp, hq]
  exact key _

/-- A contraction with the copairing as one over indices in a range. -/
theorem sum_range_copairing {M : Type*} [AddCommGroup M] [Module k M]
    (F : A.carrier →ₗ[k] A.carrier →ₗ[k] M) :
    ∑ i ∈ range A.rank, F (A.vec i) (A.copairingVec i) =
      TensorProduct.lift F A.frobenius.copairing := by
  rw [← SurfaceContraction.sum_repr_smul A.frobenius (Module.finBasis k A.carrier),
    ← Fin.sum_univ_eq_sum_range fun i => F (A.vec i) (A.copairingVec i)]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← A.sum_coord_smul_vec (A.copairingVec i), map_sum,
    ← Fin.sum_univ_eq_sum_range fun j => F (A.vec i) (A.coord j (A.copairingVec i) • A.vec j)]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, A.coord_copairingVec i.2 j.2, A.vec_of_lt i.2, A.vec_of_lt j.2]

/-- With a central element the two sides of an edge play the same part. -/
theorem coord_mul_copairingVec_comm {c : A.carrier} (hc : ∀ a, c * a = a * c) (i j : ℕ) :
    A.coord j (c * A.copairingVec i) = A.coord i (c * A.copairingVec j) := by
  by_cases hi : i < A.rank
  swap
  · simp [coord, copairingVec, dif_neg hi]
  by_cases hj : j < A.rank
  swap
  · simp [coord, copairingVec, dif_neg hj]
  set b := Module.finBasis k A.carrier with hb
  have expand : ∀ x y (hx : x < A.rank) (hy : y < A.rank), A.coord y (c * A.copairingVec x) =
      (b.tensorProduct b).repr ((1 ⊗ₜ[k] c) * A.frobenius.copairing) (⟨x, hx⟩, ⟨y, hy⟩) := by
    intro x y hx hy
    have key : ∀ e : A.carrier ⊗[k] A.carrier,
        A.coord y (c * TensorProduct.lid k A.carrier ((A.coord x).rTensor A.carrier e)) =
          (b.tensorProduct b).repr ((1 ⊗ₜ[k] c) * e) (⟨x, hx⟩, ⟨y, hy⟩) := by
      intro e
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [b, A.coord_of_lt hx, A.coord_of_lt hy, mul_comm]
      | add p q hp hq => simp [hp, hq, mul_add]
    exact key _
  have comm_repr : ∀ (e : A.carrier ⊗[k] A.carrier) x y,
      (b.tensorProduct b).repr (TensorProduct.comm k A.carrier A.carrier e) (x, y) =
        (b.tensorProduct b).repr e (y, x) := by
    intro e x y
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [mul_comm]
    | add p q hp hq => simp [hp, hq]
  have hsymm : TensorProduct.comm k A.carrier A.carrier A.frobenius.copairing =
      A.frobenius.copairing := (b.tensorProduct b).repr.injective (Finsupp.ext fun ⟨x, y⟩ => by
    rw [comm_repr, SurfaceContraction.repr_copairing_comm])
  have hswap : ∀ e : A.carrier ⊗[k] A.carrier,
      TensorProduct.comm k A.carrier A.carrier ((1 ⊗ₜ[k] c) * e) =
        (c ⊗ₜ[k] 1) * TensorProduct.comm k A.carrier A.carrier e := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp [mul_add, hp, hq]
  have hright : ∀ e : A.carrier ⊗[k] A.carrier,
      e * (1 ⊗ₜ[k] c) = (1 ⊗ₜ[k] c) * e := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hc]
    | add p q hp hq => simp [mul_add, add_mul, hp, hq]
  have hfix : TensorProduct.comm k A.carrier A.carrier ((1 ⊗ₜ[k] c) * A.frobenius.copairing) =
      (1 ⊗ₜ[k] c) * A.frobenius.copairing := by
    rw [hswap, hsymm, A.frobenius.isBimoduleCentral c, hright]
  rw [expand i j hi hj, expand j i hj hi]
  conv_lhs => rw [← hfix, comm_repr]

/-- The counit of the product around a triangle, weighted with a central element, is the same for
every listing of its edges, the direction changing with the sign. -/
theorem counit_word_perm {c : A.carrier} (hc : ∀ a, c * a = a * c) (v : Fin 3 → A.carrier)
    (σ : Equiv.Perm (Fin 3)) (e : ℤˣ) :
    A.frobenius.counit (c * if e * Equiv.Perm.sign σ = 1 then v (σ 0) * v (σ 1) * v (σ 2)
      else v (σ 0) * v (σ 2) * v (σ 1)) =
    A.frobenius.counit (c * if e = 1 then v 0 * v 1 * v 2 else v 0 * v 2 * v 1) := by
  have hcyc : ∀ x y z, A.frobenius.counit (c * (x * y * z)) =
      A.frobenius.counit (c * (y * z * x)) := fun x y z => by
    rw [mul_assoc x y z, ← mul_assoc c x, hc x, mul_assoc x c, A.frobenius.counit_mul_comm,
      mul_assoc c (y * z) x]
  rcases Int.units_eq_one_or e with rfl | rfl <;> fin_cases σ <;>
    simp +decide [Equiv.swap_apply_def] <;>
    first
      | rfl
      | exact hcyc _ _ _
      | exact ((hcyc _ _ _).trans (hcyc _ _ _))

end DefectTQFT.SurfaceAlgebra
