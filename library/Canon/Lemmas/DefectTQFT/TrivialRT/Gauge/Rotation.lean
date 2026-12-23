/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT.Coordinates
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Rotations of the sheets of a line

The automorphism of a rotation that keeps the list of sheets depends only on the permutation of
the sheets, composite rotations give composite matrices, and a rotation carries the product of
the actions of the sheets to that of the rotated sheets.

## Main results

* `DefectTQFT.finRotate_pow_size`: `finRotate n ^ n = 1`;
* `DefectTQFT.LineMultimodule.rotationEntry_eq_of_pow_eq`: equal permutations, equal entries;
* `DefectTQFT.LineMultimodule.sum_rotationEntry_mul`: composite rotations;
* `DefectTQFT.LineMultimodule.rotation_comp_prod_act`: a rotation and the actions of all sheets.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

/-- A full turn is the identity. -/
theorem finRotate_pow_size (n : ℕ) : finRotate n ^ n = 1 := by
  obtain h | h := Nat.lt_or_ge n 2
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals exact Subsingleton.elim _ _
  · have hc := (isCycle_finRotate_of_le h).orderOf
    rw [support_finRotate_of_le h, card_univ, Fintype.card_fin] at hc
    exact (congrArg _ hc.symm).trans (pow_orderOf_eq_one _)

/-- The rotation by `(n - 1) * r` undoes the one by `r`. -/
theorem finRotate_pow_add_pred_mul (n r : ℕ) :
    finRotate n ^ (r + (n - 1) * r) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · rw [show r + (n - 1) * r = n * r by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring, pow_mul, finRotate_pow_size, one_pow]

/-- The rotation by `(n - 1) * r` is the inverse of the one by `r`. -/
theorem finRotate_pow_pred_mul (n r : ℕ) :
    finRotate n ^ ((n - 1) * r) = (finRotate n ^ r)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← pow_add, finRotate_pow_add_pred_mul])

namespace LineMultimodule

variable {k : Type u} [Field k] {x : LineMultimodule k}

/-- A composite of rotations that keep the list keeps it. -/
theorem IsSymmetry.add {r s : ℕ} (hr : x.IsSymmetry r) (hs : x.IsSymmetry s) :
    x.IsSymmetry (r + s) := fun i => by
  rw [pow_add, Equiv.Perm.mul_apply, hr, hs]

/-- A multiple of a rotation that keeps the list keeps it. -/
theorem IsSymmetry.mul_left {r : ℕ} (hr : x.IsSymmetry r) : ∀ m, x.IsSymmetry (m * r)
  | 0 => fun i => by rw [zero_mul, pow_zero, Equiv.Perm.one_apply]
  | m + 1 => by
    rw [Nat.succ_mul]
    exact (hr.mul_left m).add hr

/-- Rotations with one permutation have one automorphism. -/
theorem rotation_eq_of_pow_eq {r s : ℕ} (hr : x.IsSymmetry r) (hs : x.IsSymmetry s)
    (h : finRotate x.size ^ r = finRotate x.size ^ s) : x.rotation r hr = x.rotation s hs := by
  set q := (x.size - 1) * s
  have hq : x.IsSymmetry q := hs.mul_left _
  have key : ∀ t (ht : x.IsSymmetry t), finRotate x.size ^ t = finRotate x.size ^ s →
      x.rotation t ht = (x.rotation q hq).symm := fun t ht hts => by
    have h1 : finRotate x.size ^ (t + q) = 1 := by
      rw [pow_add, hts, ← pow_add, finRotate_pow_add_pred_mul]
    have h2 := (x.rotation_add t q ht hq (ht.add hq)).symm.trans
      (x.rotation_eq_refl _ (ht.add hq) h1)
    ext v
    have h3 := LinearEquiv.congr_fun h2 ((x.rotation q hq).symm v)
    simpa using h3
  exact (key r hr h).trans (key s hs rfl).symm

/-- A matrix entry of a rotation that keeps the list. -/
theorem rotationEntry_of_isSymmetry {r : ℕ} (hr : x.IsSymmetry r) (i j : ℕ) :
    x.rotationEntry r i j = x.coord i (x.rotation r hr (x.vec j)) :=
  dif_pos hr

/-- The entries of a rotation depend only on the permutation of the sheets. -/
theorem rotationEntry_eq_of_pow_eq {r s : ℕ} (hr : x.IsSymmetry r) (hs : x.IsSymmetry s)
    (h : finRotate x.size ^ r = finRotate x.size ^ s) (i j : ℕ) :
    x.rotationEntry r i j = x.rotationEntry s i j := by
  rw [rotationEntry_of_isSymmetry hr, rotationEntry_of_isSymmetry hs,
    rotation_eq_of_pow_eq hr hs h]

/-- Inserting the identity in coordinates. -/
theorem sum_coord_mul_coord (f : x.carrier →ₗ[k] k) (v : x.carrier) :
    ∑ j : Fin x.rank, f (x.vec j) * x.coord j v = f v := by
  conv_rhs => rw [← (Module.finBasis k x.carrier).sum_repr v, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, vec, coord, dif_pos j.2, dif_pos j.2,
    Module.Basis.coord_apply]

/-- Composite rotations give products of matrices. -/
theorem sum_rotationEntry_mul {r s : ℕ} (hr : x.IsSymmetry r) (hs : x.IsSymmetry s) (i l : ℕ) :
    ∑ j : Fin x.rank, x.rotationEntry r i j * x.rotationEntry s j l =
      x.rotationEntry (r + s) i l := by
  simp only [rotationEntry_of_isSymmetry hr, rotationEntry_of_isSymmetry hs,
    rotationEntry_of_isSymmetry (hr.add hs), x.rotation_add r s hr hs (hr.add hs)]
  exact sum_coord_mul_coord ((x.coord i).comp (x.rotation r hr).toLinearMap) _

/-- A rotation carries the product of actions of all sheets to that of the rotated sheets. -/
theorem rotation_comp_prod_act {r : ℕ} (hr : x.IsSymmetry r)
    (a b : ∀ i, (x.sheet i).surface.carrier)
    (hab : ∀ i, HEq (a i) (b ((finRotate x.size ^ r) i))) (v : x.carrier) :
    x.rotation r hr ((List.ofFn fun i => x.act i (a i)).prod v) =
      (List.ofFn fun i => x.act i (b i)).prod (x.rotation r hr v) := by
  set R : Module.End k x.carrier := (x.rotation r hr).toLinearMap with hR
  have key : ∀ l : List (Fin x.size),
      R * (l.map fun i => x.act i (a i)).prod =
        (l.map fun i => x.act ((finRotate x.size ^ r) i) (b ((finRotate x.size ^ r) i))).prod *
          R := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      have h1 : R * x.act i (a i) =
          x.act ((finRotate x.size ^ r) i) (b ((finRotate x.size ^ r) i)) * R :=
        LinearMap.ext fun w => x.rotation_act r hr i _ _ (hab i) w
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, h1,
        mul_assoc, ih, mul_assoc]
  have hperm : (List.ofFn fun i => x.act ((finRotate x.size ^ r) i)
      (b ((finRotate x.size ^ r) i))).prod = (List.ofFn fun i => x.act i (b i)).prod := by
    refine List.Perm.prod_eq' (Equiv.Perm.ofFn_comp_perm _ fun i => x.act i (b i)) ?_
    refine List.pairwise_ofFn.2 fun i j hij => x.act_comm _ _ (fun h => hij.ne ?_) _ _
    exact (finRotate x.size ^ r).injective h
  have h := LinearMap.congr_fun (key (List.finRange x.size)) v
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, hperm] at h
  exact h

end LineMultimodule

end DefectTQFT
