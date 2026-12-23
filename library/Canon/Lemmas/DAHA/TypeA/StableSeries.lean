/-
Generating series for the inverse Demazure–Lusztig operators on powers of a variable.
-/
import Canon.Lemmas.DAHA.TypeA.Evaluation
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Generating series and degrees

For `t = v²` the operator `v T_i⁻¹` carries the geometric series `∑ X_i^l z^l` to the series
`(1 - t z X_i) / (1 - z X_i)` times that of `X_(i+1)`.

## Main definitions

* `DAHA.TypeA.geomSeries y`: the series `∑ y^l z^l`.
* `DAHA.TypeA.ratioSeries s y`: the series `(1 - s y z) / (1 - y z)`.
* `DAHA.TypeA.ratioInvSeries s y`: the series `(1 - y z) / (1 - s y z)`.
* `DAHA.TypeA.degreePart K n d`: the span of the monomials of total degree `d`.

## Main results

* `DAHA.TypeA.smul_upInv_apply_pow`: the operators `v^k (T_1 ⋯ T_k)⁻¹` on powers of `X_1`.
* `DAHA.TypeA.shift_eq_smul`: on a degree part the shifts differ by a scalar.
-/

noncomputable section

open PowerSeries

namespace DAHA.TypeA

section Series

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The geometric series `∑ y^l z^l`. -/
def geomSeries (y : A) : A⟦X⟧ := PowerSeries.mk fun l => y ^ l

/-- The series `(1 - s y z) / (1 - y z)`. -/
def ratioSeries (s y : A) : A⟦X⟧ := (1 - PowerSeries.C (s * y) * PowerSeries.X) * geomSeries y

/-- The series `(1 - y z) / (1 - s y z)`. -/
def ratioInvSeries (s y : A) : A⟦X⟧ :=
  (1 - PowerSeries.C y * PowerSeries.X) * geomSeries (s * y)

/-- The coefficients of the geometric series. -/
theorem coeff_geomSeries (y : A) (l : ℕ) : coeff l (geomSeries y) = y ^ l :=
  coeff_mk _ _

/-- The coefficients of a product with `1 - y z`. -/
theorem coeff_succ_one_sub_mul (y : A) (F : A⟦X⟧) (l : ℕ) :
    coeff (l + 1) ((1 - PowerSeries.C y * PowerSeries.X) * F) =
      coeff (l + 1) F - y * coeff l F := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

/-- The geometric series is the inverse of `1 - y z`. -/
theorem one_sub_mul_geomSeries (y : A) :
    (1 - PowerSeries.C y * PowerSeries.X) * geomSeries y = 1 := by
  ext l
  cases l with
  | zero => simp [geomSeries]
  | succ l => simp [coeff_succ_one_sub_mul, coeff_geomSeries, pow_succ']

/-- The product of the ratio and its inverse. -/
theorem ratioSeries_mul_inv (s y : A) : ratioSeries s y * ratioInvSeries s y = 1 := by
  rw [ratioSeries, ratioInvSeries, mul_mul_mul_comm, mul_comm (geomSeries y),
    ← mul_mul_mul_comm, one_sub_mul_geomSeries, one_sub_mul_geomSeries, one_mul]

/-- The ratio completes a geometric series. -/
theorem ratioSeries_mul_geomSeries (s y : A) :
    ratioSeries s y * geomSeries (s * y) = geomSeries y := by
  rw [ratioSeries, mul_right_comm, one_sub_mul_geomSeries, one_mul]

/-- A ring map on a geometric series. -/
theorem map_geomSeries (f : A →+* B) (y : A) :
    PowerSeries.map f (geomSeries y) = geomSeries (f y) := by
  ext l; simp [geomSeries]

/-- A ring map on a ratio. -/
theorem map_ratioSeries (f : A →+* B) (s y : A) :
    PowerSeries.map f (ratioSeries s y) = ratioSeries (f s) (f y) := by
  simp [ratioSeries, map_geomSeries, PowerSeries.map_C]

/-- A ring map on an inverse ratio. -/
theorem map_ratioInvSeries (f : A →+* B) (s y : A) :
    PowerSeries.map f (ratioInvSeries s y) = ratioInvSeries (f s) (f y) := by
  simp [ratioInvSeries, map_geomSeries, PowerSeries.map_C]

/-- Rescaling a ratio. -/
theorem rescale_ratioSeries (a s y : A) :
    rescale a (ratioSeries s y) = ratioSeries s (a * y) := by
  have hg : rescale a (geomSeries y) = geomSeries (a * y) := by
    ext l; simp [geomSeries, coeff_rescale, mul_pow]
  have hc : ∀ r : A, rescale a (PowerSeries.C r) = PowerSeries.C r := fun r => by
    ext l; cases l <;> simp [coeff_rescale, coeff_succ_C]
  rw [ratioSeries, map_mul, map_sub, map_one, map_mul, hc, rescale_X, hg, ratioSeries,
    ← mul_assoc (PowerSeries.C (s * y)), ← map_mul, mul_assoc s, mul_comm y a]

end Series

variable {K : Type*} [Field K] {n : ℕ}

variable (K n) in
/-- The span of the monomials of total degree `d`. -/
def degreePart (d : ℤ) : Submodule K (Laurent K n) :=
  Submodule.span K (mon '' {a | ∑ j, a j = d})

/-- A monomial lies in the part of its total degree. -/
theorem mon_mem_degreePart {a : Exponent n} {d : ℤ} (h : ∑ j, a j = d) :
    (mon a : Laurent K n) ∈ degreePart K n d :=
  Submodule.subset_span ⟨a, h, rfl⟩

/-- A product with a monomial shifts the degree. -/
theorem mon_mul_mem_degreePart (b : Exponent n) {f : Laurent K n} {d : ℤ}
    (hf : f ∈ degreePart K n d) : mon b * f ∈ degreePart K n (∑ j, b j + d) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [mon_mul]
    exact mon_mem_degreePart (by rw [Set.mem_ofPred_eq] at ha; simp [Finset.sum_add_distrib, ha])
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- The Demazure–Lusztig operators keep the degree. -/
theorem demazureLusztig_mem_degreePart (v : Kˣ) (i : Fin n) {f : Laurent K n} {d : ℤ}
    (hf : f ∈ degreePart K n d) : demazureLusztig v i f ∈ degreePart K n d := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Set.mem_ofPred_eq] at ha
    have hD : dividedDifference i (mon a : Laurent K n) =
        mon a * geomQuotient (root i) (a i.succ - a i.castSucc) := by
      rw [dividedDifference, show (mon a : Laurent K n) =
        AddMonoidAlgebra.basis (Exponent n) K a by simp [mon],
        Module.Basis.constr_basis, AddMonoidAlgebra.basis_apply]
      rfl
    have hz : ∀ k : ℤ, (mon a * mon (k • root i) : Laurent K n) ∈ degreePart K n d := fun k => by
      rw [mon_mul]
      refine mon_mem_degreePart ?_
      simp [root, eps, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha]
    have hg : ∀ k : ℤ, (mon a * geomQuotient (root i) k : Laurent K n) ∈ degreePart K n d := by
      intro k
      cases k with
      | ofNat m =>
        rw [geomQuotient, Finset.mul_sum]
        exact Submodule.sum_mem _ fun l _ => hz _
      | negSucc m =>
        rw [geomQuotient, mul_neg, Finset.mul_sum]
        exact neg_mem (Submodule.sum_mem _ fun l _ => hz _)
    simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply, simpleSwap_mon, hD]
    refine add_mem (Submodule.smul_mem _ _ (mon_mem_degreePart ?_))
      (Submodule.smul_mem _ _ (hg _))
    exact (Equiv.sum_comp (Equiv.swap i.castSucc i.succ) a).trans ha
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The inverse of `T_(i+1)` on an element. -/
theorem heckeUnit_inv_apply (v : Kˣ) {i : ℕ} (h : i < n) (f : Laurent K n) :
    ((heckeUnit (n := n) v i)⁻¹).val f =
      demazureLusztig v ⟨i, h⟩ f - ((v : K) - ↑v⁻¹) • f := by
  rw [heckeUnit, dif_pos h]
  rfl

/-- The inverse of `T_1 ⋯ T_k` keeps the degree. -/
theorem upInv_mem_degreePart (v : Kˣ) {k : ℕ} (hk : k ≤ n) {f : Laurent K n} {d : ℤ}
    (hf : f ∈ degreePart K n d) :
    ((Words.up (heckeUnit (n := n) v) k)⁻¹).val f ∈ degreePart K n d := by
  induction k with
  | zero => simpa [Words.up] using hf
  | succ k ih =>
    rw [Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply, heckeUnit_inv_apply v hk]
    exact sub_mem (demazureLusztig_mem_degreePart v _ (ih (by omega)))
      (Submodule.smul_mem _ _ (ih (by omega)))

/-- The inverse of `T_1 ⋯ T_k` commutes with a symmetric factor. -/
theorem upInv_mul (v : Kˣ) {k : ℕ} (hk : k ≤ n) {g : Laurent K n}
    (hg : ∀ i : Fin n, simpleSwap i g = g) (f : Laurent K n) :
    ((Words.up (heckeUnit (n := n) v) k)⁻¹).val (g * f) =
      g * ((Words.up (heckeUnit (n := n) v) k)⁻¹).val f := by
  induction k with
  | zero => simp [Words.up]
  | succ k ih =>
    simp only [Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply, ih (by omega),
      heckeUnit_inv_apply v hk, demazureLusztig_mul v _ (hg _), mul_sub, mul_smul_comm]

/-- On a degree part the shift with parameters `q`, `e` is a multiple of that with `q`, `q`. -/
theorem shift_eq_smul (q e : Kˣ) {f : Laurent K n} {d : ℤ} (hf : f ∈ degreePart K n d) :
    scaledShift q e f = (((e * q⁻¹) ^ d : Kˣ) : K) • scaledShift q q f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Set.mem_ofPred_eq] at ha
    rw [shift_mon, shift_mon, smul_smul, ← Units.val_mul]
    congr 2
    rw [shiftScalar, shiftScalar, ha, mul_zpow, inv_zpow, ← mul_assoc,
      inv_mul_cancel_right]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_comm]

/-- The shift keeps the degree. -/
theorem shift_mem_degreePart (q e : Kˣ) {f : Laurent K n} {d : ℤ} (hf : f ∈ degreePart K n d) :
    scaledShift q e f ∈ degreePart K n d := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Set.mem_ofPred_eq] at ha
    rw [shift_mon]
    exact Submodule.smul_mem _ _ (mon_mem_degreePart
      ((Equiv.sum_comp (finRotate (n + 1)).symm a).trans ha))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable (K n) in
/-- The variable `X_(k+1)` for `k ≤ n`. -/
def laurentVar (k : ℕ) : Laurent K n := mon (eps (Fin.ofNat (n + 1) k))

/-- The variable of a natural number is that of the element of `Fin (n + 1)`. -/
theorem laurentVar_val (j : Fin (n + 1)) : laurentVar K n j = mon (eps j) := by
  rw [laurentVar, show Fin.ofNat (n + 1) (j : ℕ) = j from Fin.ext (Nat.mod_eq_of_lt j.2)]

/-- An exchange on a variable. -/
theorem simpleSwap_laurentVar (i : Fin n) {k : ℕ} (hk : k ≤ n) :
    simpleSwap i (laurentVar K n k) =
      laurentVar K n (Equiv.swap (i : ℕ) (i + 1) k) := by
  have h : k = ((⟨k, by omega⟩ : Fin (n + 1)) : ℕ) := rfl
  rw [h, laurentVar_val, simpleSwap_mon, swapExponent_eps, ← laurentVar_val]
  congr 1
  simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp

/-- `v T⁻¹` on the powers of the variable of its index. -/
theorem smul_heckeInv_apply_pow (v : Kˣ) {k : ℕ} (hk : k < n) (l : ℕ) :
    (v : K) • ((heckeUnit (n := n) v k)⁻¹).val (laurentVar K n k ^ l) =
      coeff l (ratioSeries (algebraMap K _ ((v : K) ^ 2)) (laurentVar K n k) *
        geomSeries (laurentVar K n (k + 1))) := by
  set i : Fin n := ⟨k, hk⟩
  set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
  set y := laurentVar K n k
  set z := laurentVar K n (k + 1)
  set S : ℕ → Laurent K n := fun m => coeff m (geomSeries y * geomSeries z)
  have hs : simpleSwap i (y ^ l) = z ^ l := by
    rw [map_pow, simpleSwap_laurentVar i hk.le, Equiv.swap_apply_left]
  have hroot : (mon (root i) : Laurent K n) * z = y := by
    rw [show z = mon (eps i.succ) from laurentVar_val i.succ, mon_mul, root, sub_add_cancel]
    exact (laurentVar_val i.castSucc).symm
  have hS : ∀ m, S (m + 1) = y ^ (m + 1) + z * S m := fun m => by
    have h := coeff_succ_one_sub_mul z (geomSeries y * geomSeries z) m
    rw [mul_left_comm, one_sub_mul_geomSeries, mul_one, coeff_geomSeries] at h
    linear_combination -h
  have hS' : ∀ m, S (m + 1) = z ^ (m + 1) + y * S m := fun m => by
    have h := coeff_succ_one_sub_mul y (geomSeries y * geomSeries z) m
    rw [← mul_assoc, one_sub_mul_geomSeries, one_mul, coeff_geomSeries] at h
    linear_combination -h
  have hD : ∀ m, dividedDifference i (y ^ (m + 1)) = -(z * S m) := fun m => by
    refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero i)) ?_
    rw [dividedDifference_spec, map_pow, simpleSwap_laurentVar i hk.le, Equiv.swap_apply_left,
      sub_mul, mul_neg, ← mul_assoc, hroot]
    linear_combination (hS m) - (hS' m)
  rw [heckeUnit_inv_apply v hk, ratioSeries, mul_assoc]
  cases l with
  | zero =>
    rw [pow_zero, demazureLusztig_apply_one]
    simp [coeff_zero_eq_constantCoeff, geomSeries, smul_smul, ← sub_smul]
  | succ m =>
    rw [coeff_succ_one_sub_mul]
    show _ = S (m + 1) - t * y * S m
    rw [show demazureLusztig v i (y ^ (m + 1)) = (v : K) • simpleSwap i (y ^ (m + 1)) +
      ((v : K) - ↑v⁻¹) • dividedDifference i (y ^ (m + 1)) from rfl, hD, hs]
    simp only [Algebra.smul_def, t]
    have hv : algebraMap K (Laurent K n) (v : K) * algebraMap K _ (↑v⁻¹ : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [map_sub, map_pow]
    linear_combination -(algebraMap K (Laurent K n) (v : K)) ^ 2 * (hS' m) +
      ((algebraMap K (Laurent K n) (v : K)) ^ 2 - 1) * (hS m) + (z * S m + y ^ (m + 1)) * hv

/-- The operator `v^k (T_1 ⋯ T_k)⁻¹` on the powers of `X_1`. -/
theorem smul_upInv_apply_pow (v : Kˣ) {k : ℕ} (hk : k ≤ n) (l : ℕ) :
    ((v ^ k : Kˣ) : K) • ((Words.up (heckeUnit (n := n) v) k)⁻¹).val (laurentVar K n 0 ^ l) =
      coeff l ((∏ j ∈ Finset.range k,
          ratioSeries (algebraMap K _ ((v : K) ^ 2)) (laurentVar K n j)) *
        geomSeries (laurentVar K n k)) := by
  induction k generalizing l with
  | zero => simp [Words.up, coeff_geomSeries]
  | succ k ih =>
    set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
    set P : (Laurent K n)⟦X⟧ := ∏ j ∈ Finset.range k, ratioSeries t (laurentVar K n j)
    have hP : ∀ m, simpleSwap (⟨k, hk⟩ : Fin n) (coeff m P) = coeff m P := fun m => by
      refine (PowerSeries.coeff_map (simpleSwap (⟨k, hk⟩ : Fin n)).toRingEquiv.toRingHom m P
        ).symm.trans ?_
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [map_ratioSeries]
      congr 1
      · exact (simpleSwap _).commutes _
      · exact (simpleSwap_laurentVar _ (by omega)).trans (congrArg _
          (Equiv.swap_apply_of_ne_of_ne (by simp; omega) (by simp; omega)))
    rw [Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply, pow_succ', Units.val_mul,
      mul_smul, ← map_smul ((heckeUnit (n := n) v k)⁻¹).val, ih (by omega), coeff_mul, map_sum,
      Finset.smul_sum, Finset.prod_range_succ, mul_assoc, coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_geomSeries, heckeUnit_inv_apply v hk, demazureLusztig_mul v _ (hP _),
      ← mul_smul_comm, ← mul_sub, ← heckeUnit_inv_apply v hk, ← mul_smul_comm,
      smul_heckeInv_apply_pow v hk]

end DAHA.TypeA
