import Canon.Lemmas.Quantum.PauliString
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Star.Unitary

/-!
# Commutation of the terms of codes with two offset lists

In the cubic code the `x`-pattern at a site `v` puts the offsets of a list `A` on the first qubit
and those of a list `B` on the second, while the `z`-pattern at a site `u` puts the negatives of
the offsets of `B` on the first qubit and those of `A` on the second. The coincidences on the two
qubits then correspond to each other, so that the patterns always overlap evenly. Unitaries with a
common fixed vector other than zero generate a group without `-1`.

## Main results

* `CubicCode.sum_single_dotProduct_offsets_eq_zero`: the two patterns overlap evenly.
* `CubicCode.neg_one_notMem_closure_of_fixed`: unitaries with such a fixed vector do not generate
  `-1`.
* `CubicCode.commute_of_mem_closure`: pairwise commuting elements generate a commutative subgroup.
-/

namespace CubicCode

open Quantum

section Overlap

/-- The dot product of two sums of bit patterns with a single `1` counts, modulo 2, the pairs of
positions that coincide. -/
theorem sum_single_dotProduct_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : List ι) :
    (P.map fun p => (Pi.single p 1 : ι → ZMod 2)).sum ⬝ᵥ
        (Q.map fun q => (Pi.single q 1 : ι → ZMod 2)).sum =
      (P.map fun p => (Q.map fun q => if p = q then (1 : ZMod 2) else 0).sum).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [List.map_cons, List.sum_cons, add_dotProduct, ih, List.map_cons, List.sum_cons]
    congr 1
    clear ih
    induction Q with
    | nil => simp
    | cons q Q ih =>
      rw [List.map_cons, List.sum_cons, dotProduct_add, ih, List.map_cons, List.sum_cons,
        single_dotProduct, one_mul, Pi.single_apply]

/-- In a commutative group the number of pairs `(a, b)` from two lists with `v + a = u - b` does not
change when the lists change places. -/
theorem sum_sum_ite_offsets_comm {G : Type*} [AddCommGroup G] [DecidableEq G] {M : Type*}
    [AddCommMonoid M] [One M] (A B : List G) (u v : G) :
    (A.map fun a => (B.map fun b => if v + a = u - b then (1 : M) else 0).sum).sum =
      (B.map fun b => (A.map fun a => if v + b = u - a then (1 : M) else 0).sum).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]
    congr 2
    exact List.map_congr_left fun b _ => if_congr
      (by rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm]) rfl rfl

/-- The pattern with offsets `A` on the first qubit and `B` on the second at `v` overlaps evenly
with the pattern with offsets `-B` on the first qubit and `-A` on the second at `u`. -/
theorem sum_single_dotProduct_offsets_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : List G) (u v : G) :
    ((A.map fun a => (Pi.single (v + a, 0) 1 : G × Fin 2 → ZMod 2)).sum +
        (B.map fun b => (Pi.single (v + b, 1) 1 : G × Fin 2 → ZMod 2)).sum) ⬝ᵥ
      ((B.map fun b => (Pi.single (u - b, 0) 1 : G × Fin 2 → ZMod 2)).sum +
        (A.map fun a => (Pi.single (u - a, 1) 1 : G × Fin 2 → ZMod 2)).sum) = 0 := by
  have key : ∀ (C D : List G) (i j : Fin 2),
      (C.map fun c => (Pi.single (v + c, i) 1 : G × Fin 2 → ZMod 2)).sum ⬝ᵥ
          (D.map fun d => (Pi.single (u - d, j) 1 : G × Fin 2 → ZMod 2)).sum =
        (C.map fun c => (D.map fun d =>
          if v + c = u - d ∧ i = j then (1 : ZMod 2) else 0).sum).sum := by
    intro C D i j
    have h := sum_single_dotProduct_sum_single (C.map fun c => (v + c, i))
      (D.map fun d => (u - d, j))
    simpa only [List.map_map, Function.comp_def, Prod.ext_iff] using h
  rw [add_dotProduct, dotProduct_add, dotProduct_add, key, key, key, key]
  simp only [zero_ne_one, one_ne_zero, and_false, and_true, if_false, List.map_const',
    List.sum_replicate, smul_zero, add_zero, zero_add]
  rw [sum_sum_ite_offsets_comm A B u v, ZModModule.add_self]

end Overlap

section Group

/-- Pairwise commuting elements generate a commutative subgroup. -/
theorem commute_of_mem_closure {G : Type*} [Group G] {T : Set G}
    (h : ∀ a ∈ T, ∀ b ∈ T, Commute a b) {s t : G} (hs : s ∈ Subgroup.closure T)
    (ht : t ∈ Subgroup.closure T) : Commute s t := by
  refine Subgroup.closure_induction₂ (p := fun x y _ _ => Commute x y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs ht
  · exact fun x y hx hy => h x hx y hy
  · exact fun x _ => Commute.one_left x
  · exact fun x _ => Commute.one_right x
  · exact fun x y z _ _ _ hxz hyz => hxz.mul_left hyz
  · exact fun x y z _ _ _ hzx hzy => hzx.mul_right hzy
  · exact fun x y _ _ hxy => hxy.inv_left
  · exact fun x y _ _ hxy => hxy.inv_right

variable {ι : Type*} [Fintype ι]

/-- A vector fixed by some unitary operators is fixed by every element of the subgroup that they
generate. -/
theorem apply_eq_self_of_mem_closure
    {T : Set (unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))} {ψ : EuclideanSpace ℂ ι}
    (h : ∀ s ∈ T, (s : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ψ = ψ)
    {s : unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)} (hs : s ∈ Subgroup.closure T) :
    (s : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ψ = ψ := by
  induction hs using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ hx hy => rw [Submonoid.coe_mul, mul_apply_eq_comp, hy, hx]
  | inv x _ hx =>
    have h1 : ((x⁻¹ * x : unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) :
        EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ψ = ψ := by
      rw [inv_mul_cancel]; simp
    rwa [Submonoid.coe_mul, mul_apply_eq_comp, hx] at h1

/-- Unitary operators with a common fixed vector other than zero generate a subgroup without the
element `-1`. -/
theorem neg_one_notMem_closure_of_fixed
    {T : Set (unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))} {ψ : EuclideanSpace ℂ ι}
    (hψ : ψ ≠ 0) (h : ∀ s ∈ T, (s : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ψ = ψ) :
    (-1 : unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) ∉ Subgroup.closure T := by
  intro hmem
  have h1 : -ψ = ψ := apply_eq_self_of_mem_closure h hmem
  refine hψ ?_
  ext x
  have h2 : -ψ.ofLp x = ψ.ofLp x := by rw [← PiLp.neg_apply, h1]
  simpa [neg_eq_iff_add_eq_zero, ← two_mul] using h2

end Group

section Strings

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator of an `x`-string is unitary. -/
theorem pauliXString_mem_unitary (a : ι → ZMod 2) :
    pauliXString a ∈ unitary (EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ι → ZMod 2)) := by
  rw [Unitary.mem_iff, star_pauliXString, pauliXString_mul_self]
  exact ⟨rfl, rfl⟩

/-- The operator of a `z`-string is unitary. -/
theorem pauliZString_mem_unitary (b : ι → ZMod 2) :
    pauliZString b ∈ unitary (EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ι → ZMod 2)) := by
  rw [Unitary.mem_iff, star_pauliZString, pauliZString_mul_self]
  exact ⟨rfl, rfl⟩

end Strings

end CubicCode
