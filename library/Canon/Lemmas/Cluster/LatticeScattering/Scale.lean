/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.LatticeScattering.Basic
import Canon.Lemmas.Cluster.Scattering.Mutation.Monomial

/-!
# From the coordinates of the exponents to those of the walls

`Cluster.dualBasisPoint` multiplies the coordinates of an exponent by positive integers. The same
linear map on real points takes the hyperplane `∑ j, a j * d j * g j = 0` to the hyperplane
`∑ j, a j * g j = 0` of the vector `a`, when the products `d j * e j` of the integers `d j` with the
multipliers `e j` agree. It also takes the pairing with the normal of a wall to the one of the
library.

## Main definitions

* `Cluster.wallPoint`: the linear map.
* `Cluster.latticeMultiplier`: the multipliers `e` for given `d`.

## Main statements

* `Cluster.LatticeWall.sign_intPairing_normal`;
* `Cluster.LatticeWall.dualNormalPairing_dualBasisPoint`.
-/

open Matrix

noncomputable section

namespace Cluster

variable {ι : Type*} [Fintype ι]

/-- The map `Cluster.dualBasisPoint` on real points, a diagonal linear automorphism. -/
def wallPoint (e : ι → ℕ+) : (ι → ℝ) ≃L[ℝ] ι → ℝ :=
  ContinuousLinearEquiv.piCongrRight fun i => ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 ((multiplierLcm e / e i : ℕ) : ℝ) (mod_cast multiplierLcm_div_ne_zero e i))

/-- The coordinates of a scaled point. -/
theorem wallPoint_apply (e : ι → ℕ+) (x : ι → ℝ) (i : ι) :
    wallPoint e x i = (multiplierLcm e / e i : ℕ) * x i :=
  mul_comm _ _

/-- An integral point is scaled by `Cluster.dualBasisPoint`. -/
theorem wallPoint_intCast (e : ι → ℕ+) (g : ι → ℤ) :
    wallPoint e (fun i => (g i : ℝ)) = fun i => (dualBasisPoint e g i : ℝ) := by
  funext i
  rw [wallPoint_apply, dualBasisPoint, Int.cast_mul, Int.cast_natCast]

/-- An integral covector on a scaled point. -/
theorem intPairing_wallPoint (e : ι → ℕ+) (c : ι → ℤ) (x : ι → ℝ) :
    intPairing c (wallPoint e x) = intPairing (dualBasisPoint e c) x := by
  simp only [intPairing, dotProduct, wallPoint_apply, Function.comp_apply, dualBasisPoint,
    Int.cast_mul, Int.cast_natCast]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The product of a multiplier with its factor in the scaling. -/
theorem coe_mul_multiplierLcm_div (e : ι → ℕ+) (i : ι) :
    (e i : ℕ) * (multiplierLcm e / e i) = multiplierLcm e :=
  Nat.mul_div_cancel' (coe_dvd_multiplierLcm e i)

/-- An integral covector on a point is a positive multiple of one on the scaled point. -/
theorem intPairing_mul_wallPoint (e : ι → ℕ+) (c : ι → ℤ) (x : ι → ℝ) :
    intPairing (fun i => ((e i : ℕ) : ℤ) * c i) (wallPoint e x) =
      multiplierLcm e * intPairing c x := by
  simp only [intPairing, dotProduct, wallPoint_apply, Function.comp_apply, Finset.mul_sum,
    Int.cast_mul, Int.cast_natCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (Nat.cast : ℕ → ℝ) (coe_mul_multiplierLcm_div e i)
  push_cast at h
  linear_combination (c i * x i : ℝ) * h

variable {ex : Finset ι} {d : ex → ℕ+} {e : ι → ℕ+} {L : ℕ}

/-- The value of a covector that vanishes off `ex`. -/
theorem intPairing_eq_sum_coe {c : ι → ℤ} (hc : ∀ i ∉ ex, c i = 0) (x : ι → ℝ) :
    intPairing c x = ∑ j : ex, (c j : ℝ) * x j := by
  rw [intPairing, dotProduct, ← Finset.sum_subset (Finset.subset_univ ex) fun i _ hi => by
    rw [Function.comp_apply, hc i hi, Int.cast_zero, zero_mul]]
  exact (Finset.sum_coe_sort ex fun i => (c i : ℝ) * x i).symm

/-- The hyperplane of `n` for the walls is that of the `n j * d j` for the exponents. -/
theorem mul_intPairing_wallNormal_wallPoint (hL : ∀ j : ex, (d j : ℕ) * e j = L) (n : ex →₀ ℕ)
    (x : ι → ℝ) : L * intPairing (wallNormal n) (wallPoint e x) =
      multiplierLcm e * ∑ j : ex, (n j * (d j : ℕ) : ℝ) * x j := by
  rw [intPairing_eq_sum_coe (ex := ex) fun i hi => wallNormal_of_notMem n hi, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (Nat.cast : ℕ → ℝ) (coe_mul_multiplierLcm_div e j)
  have hj := congrArg (Nat.cast : ℕ → ℝ) (hL j)
  push_cast at h hj
  rw [wallNormal_coe, wallPoint_apply, Int.cast_natCast]
  linear_combination (n j * (d j : ℕ) * x j : ℝ) * h -
    (n j * (multiplierLcm e / e j : ℕ) * x j : ℝ) * hj

omit [Fintype ι] in
/-- For a primitive `n` the multiplier of `n` is the quotient of `L` by the greatest common divisor
of the `n j * d j`. -/
theorem normalMultiplier_mul_gcd (hL : ∀ j : ex, (d j : ℕ) * e j = L) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) :
    normalMultiplier e n * Finset.univ.gcd (fun j : ex => n j * (d j : ℕ)) = L := by
  set G := Finset.univ.gcd fun j : ex => n j * (d j : ℕ)
  have hG (j : ex) : G ∣ n j * d j := Finset.gcd_dvd (Finset.mem_univ j)
  have hGL : G ∣ L := by
    have h : G ∣ Finset.univ.gcd fun j : ex => L * n j := Finset.dvd_gcd fun j _ => by
      rw [← hL j, mul_right_comm, mul_comm (d j : ℕ)]
      exact (hG j).mul_right _
    rwa [Finset.gcd_mul_left, hn, normalize_eq, mul_one] at h
  refine Nat.dvd_antisymm ?_ ?_
  · obtain ⟨q, hq⟩ := hGL
    rw [hq, mul_comm]
    refine Nat.mul_dvd_mul_left _ (Finset.lcm_dvd fun j _ => ?_)
    obtain ⟨s, hs⟩ := hG j
    have h : (e j : ℕ) ∣ q * n j := by
      refine ⟨s, Nat.eq_of_mul_eq_mul_left (d j).pos ?_⟩
      calc (d j : ℕ) * (q * n j) = q * (n j * d j) := by ring
        _ = d j * (e j * s) := by rw [hs, ← mul_assoc (d j : ℕ), hL j, hq]; ring
    have hpos : 0 < (n j).gcd (e j) := Nat.gcd_pos_of_pos_right _ (e j).pos
    refine (Nat.coprime_div_gcd_div_gcd hpos).symm.dvd_of_dvd_mul_right ?_
    refine Nat.dvd_of_mul_dvd_mul_right hpos ?_
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  · have h : L ∣ Finset.univ.gcd fun j : ex => normalMultiplier e n * (n j * (d j : ℕ)) :=
      Finset.dvd_gcd fun j _ => by
        rw [← hL j, mul_comm, ← mul_assoc]
        exact Nat.mul_dvd_mul_right (dvd_normalMultiplier_mul e n j) _
    rwa [Finset.gcd_mul_left, normalize_eq] at h

namespace LatticeWall

variable {k : Type*} [CommRing k] (W : LatticeWall d k)

/-- The entries of a normal are those of the vector `a j * d j` up to a positive factor. -/
theorem gcd_mul_normal_coe (j : ex) :
    ((Finset.univ.gcd fun i : ex => W.exponent i * (d i : ℕ) : ℕ) : ℤ) * W.normal j =
      (W.exponent j * (d j : ℕ) : ℤ) := by
  rw [normal, Subtype.val_injective.extend_apply]
  exact_mod_cast Nat.mul_div_cancel' (Finset.gcd_dvd (f := fun i : ex => W.exponent i * (d i : ℕ))
    (Finset.mem_univ j))

/-- The normal vanishes off `ex`. -/
theorem normal_of_notMem {i : ι} (hi : i ∉ ex) : W.normal i = 0 :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ j.2)

/-- The greatest common divisor of the `a j * d j` is not zero. -/
theorem gcd_pos : 0 < Finset.univ.gcd fun i : ex => W.exponent i * (d i : ℕ) := by
  refine Nat.pos_of_ne_zero fun h => ?_
  refine ne_zero_of_gcd_eq_one W.exponent_primitive (Finsupp.ext fun j => ?_)
  exact (mul_eq_zero.1 (Finset.gcd_eq_zero_iff.1 h j (Finset.mem_univ j))).resolve_right
    (d j).ne_zero

/-- The value of a normal is that of the vector `a j * d j` up to a positive factor. -/
theorem gcd_mul_intPairing_normal (x : ι → ℝ) :
    (Finset.univ.gcd fun i : ex => W.exponent i * (d i : ℕ) : ℕ) * intPairing W.normal x =
      ∑ j : ex, (W.exponent j * (d j : ℕ) : ℝ) * x j := by
  rw [intPairing_eq_sum_coe (ex := ex) fun i hi => W.normal_of_notMem hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (Int.cast : ℤ → ℝ) (W.gcd_mul_normal_coe j)
  push_cast at h
  rw [← h, mul_assoc]

include W in
/-- The product `L` of the multipliers is positive as soon as there is a wall. -/
theorem pos_of_mul_eq (hL : ∀ j : ex, (d j : ℕ) * e j = L) : 0 < L := by
  obtain ⟨j, -⟩ := Finsupp.ne_iff.1 (ne_zero_of_gcd_eq_one W.exponent_primitive)
  rw [← hL j]
  exact Nat.mul_pos (d j).pos (e j).pos

/-- A velocity has one sign on the normal and on that of the wall of the library. -/
theorem sign_intPairing_normal (hL : ∀ j : ex, (d j : ℕ) * e j = L) (v : ι → ℝ) :
    SignType.sign (intPairing W.normal v) =
      SignType.sign (intPairing (wallNormal W.exponent) (wallPoint e v)) := by
  have hD : (0 : ℝ) < multiplierLcm e :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (multiplierLcm_ne_zero e))
  have h := mul_intPairing_wallNormal_wallPoint hL W.exponent v
  rw [← W.gcd_mul_intPairing_normal] at h
  have h' := congrArg SignType.sign h
  simpa only [sign_mul, sign_pos (Nat.cast_pos.2 (W.pos_of_mul_eq hL) : (0 : ℝ) < L), sign_pos hD,
    sign_pos (Nat.cast_pos.2 W.gcd_pos : (0 : ℝ) < _), one_mul] using h'.symm

/-- The height of an exponent on the wall is the product with the normal. -/
theorem dualNormalPairing_dualBasisPoint (hL : ∀ j : ex, (d j : ℕ) * e j = L) (g : ι → ℤ) :
    dualNormalPairing e W.exponent (dualBasisPoint e g) = W.normal ⬝ᵥ g := by
  have h1 := lcm_mul_dualNormalPairing e W.exponent (isMultiplierExponent_dualBasisPoint e g)
  have h2 := mul_intPairing_wallNormal_wallPoint hL W.exponent fun i => (g i : ℝ)
  rw [← W.gcd_mul_intPairing_normal fun i => (g i : ℝ), wallPoint_intCast, intPairing_intCast,
    intPairing_intCast] at h2
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (normalMultiplier_mul_gcd hL W.exponent_primitive)
  have hD : (multiplierLcm e : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (multiplierLcm_ne_zero e)
  have hL0 : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (W.pos_of_mul_eq hL).ne'
  refine mul_left_cancel₀ (mul_ne_zero hL0 hD) ?_
  rw [wallHeight, dotProduct_comm] at h1
  have h2' : (L : ℤ) * (wallNormal W.exponent ⬝ᵥ dualBasisPoint e g) = multiplierLcm e *
      ((Finset.univ.gcd fun i : ex => W.exponent i * (d i : ℕ) : ℕ) * (W.normal ⬝ᵥ g)) := by
    exact_mod_cast h2
  push_cast at h3
  linear_combination (L : ℤ) * h1 + (normalMultiplier e W.exponent : ℤ) * h2' +
    (multiplierLcm e * (W.normal ⬝ᵥ g) : ℤ) * h3

end LatticeWall

/-! ### The multipliers of an exchange matrix -/

/-- The multipliers of the fixed data of an exchange matrix that is skew-symmetrised by `d`: the
quotients of the least common multiple of the `d j` by the `d j`, and `1` off `ex`. -/
def latticeMultiplier [DecidableEq ι] (d : ex → ℕ+) (i : ι) : ℕ+ :=
  if h : i ∈ ex then ((Finset.univ.lcm fun j => (d j : ℕ)) / d ⟨i, h⟩).toPNat' else 1

omit [Fintype ι] in
/-- The products of the `d j` with the multipliers agree. -/
theorem mul_latticeMultiplier [DecidableEq ι] (d : ex → ℕ+) (j : ex) :
    (d j : ℕ) * latticeMultiplier d (j : ι) = Finset.univ.lcm fun j : ex => (d j : ℕ) := by
  have hdvd : (d j : ℕ) ∣ Finset.univ.lcm fun i : ex => (d i : ℕ) :=
    Finset.dvd_lcm (f := fun i : ex => (d i : ℕ)) (Finset.mem_univ j)
  have h0 : (Finset.univ.lcm fun i : ex => (d i : ℕ)) ≠ 0 := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.1 h
    exact (d i).ne_zero hi
  rw [latticeMultiplier, dif_pos j.2, Subtype.coe_eta, Nat.toPNat'_coe,
    if_pos (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd) (d j).pos),
    Nat.mul_div_cancel' hdvd]

end Cluster
