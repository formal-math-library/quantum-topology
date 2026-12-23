/-
The polynomial of the integral probes of a row of petals.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.VLinks
import Canon.Lemmas.WRT.IntegralConstants
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily

/-!
# The probe polynomial

At a primitive `2 p`-th root of unity `A`, `p = 2 m + 1`, the loop values `λ k` and
`λ (2 m - 1 - k)` agree, so the product of the `z - λ k`, `1 ≤ k < m`, divided by
`h ^ (m - 1)`, `h = 1 - A²`, is divisible by all root polynomials up to `2 m - 2`.  For a prime
`p` and a subring `O` with `A` it is a combination over `O` of the powers of `v = h⁻¹ (z + 2)`,
and its value at `δ = -A² - A⁻²` is a unit times `h ^ (m - 1)`.

## Main definitions

* `Canon.BHMVPlanar.probePoly A m`: the polynomial.

## Main results

* `Canon.BHMVPlanar.rootPoly_dvd_probePoly`, `Canon.BHMVPlanar.probePoly_mem_span`,
  `Canon.BHMVPlanar.exists_unit_eq_eval_probePoly`.
-/

noncomputable section

open Polynomial Finset
open Canon.Skein.Encircling (loopEigen rootPoly)

namespace Canon.BHMVPlanar

/-- The product of the `z - λ k`, `1 ≤ k < m`, divided by `h ^ (m - 1)`. -/
def probePoly (A : ℂˣ) (m : ℕ) : ℂ[X] :=
  C ((1 - (A : ℂ) ^ 2)⁻¹ ^ (m - 1)) * ∏ k ∈ Icc 1 (m - 1), (X - C (loopEigen A k))

variable {m : ℕ} {A : ℂˣ}

/-- Two loop values whose numbers add up to `p - 2` are equal. -/
theorem loopEigen_eq_of_add_eq (hA : (A : ℂ) ^ (2 * (2 * m + 1)) = 1) {k l : ℕ}
    (h : k + l + 1 = 2 * m) : loopEigen A k = loopEigen A l := by
  have hmul : (A : ℂ) ^ (2 * k + 2) * (A : ℂ) ^ (2 * l + 2) = 1 := by
    rw [← pow_add, show 2 * k + 2 + (2 * l + 2) = 2 * (2 * m + 1) by omega, hA]
  have hk : ∀ {a b : ℕ}, (A : ℂ) ^ a * (A : ℂ) ^ b = 1 → ((A⁻¹ : ℂˣ) : ℂ) ^ a = (A : ℂ) ^ b :=
    fun e => by rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_of_mul_eq_one_right e]
  rw [loopEigen, loopEigen, hk hmul, hk ((mul_comm _ _).trans hmul)]
  ring

/-- The root polynomials up to `2 m - 2` divide the probe polynomial. -/
theorem rootPoly_dvd_probePoly (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {n : ℕ}
    (hn : n ≤ 2 * m - 2) : rootPoly A n ∣ probePoly A m := by
  refine dvd_mul_of_dvd_right ?_ _
  set f : ℕ → ℕ := fun k => if k ≤ m - 1 then k else 2 * m - 1 - k with hf
  set S : ℕ → Finset ℕ := fun n => ((Icc 1 n).filter fun k => k % 2 = n % 2).image f
  refine dvd_trans (b := ∏ k ∈ S n, (X - C (loopEigen A k))) ?_
    (prod_dvd_prod_of_subset _ _ _ fun k hk => ?_)
  · induction n using Nat.twoStepInduction with
    | zero => exact one_dvd _
    | one =>
      refine dvd_prod_of_mem (fun k => X - C (loopEigen A k)) ?_
      refine mem_image.2 ⟨1, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, le_rfl⟩, rfl⟩, ?_⟩
      simp only [hf]
      rw [if_pos (by omega)]
    | more n ih _ =>
      have hS : S (n + 2) = insert (f (n + 2)) (S n) := by
        ext k
        simp only [S, mem_image, mem_filter, mem_Icc, mem_insert]
        constructor
        · rintro ⟨j, ⟨⟨hj, hj'⟩, hj2⟩, rfl⟩
          rcases eq_or_ne j (n + 2) with rfl | hne
          · exact .inl rfl
          · exact .inr ⟨j, ⟨⟨hj, by omega⟩, by omega⟩, rfl⟩
        · rintro (rfl | ⟨j, ⟨⟨hj, hj'⟩, hj2⟩, rfl⟩)
          · exact ⟨n + 2, ⟨⟨by omega, le_rfl⟩, rfl⟩, rfl⟩
          · exact ⟨j, ⟨⟨hj, by omega⟩, by omega⟩, rfl⟩
      have hnot : f (n + 2) ∉ S n := fun hmem => by
        simp only [S, mem_image, mem_filter, mem_Icc, hf] at hmem
        obtain ⟨j, ⟨⟨hj, hj'⟩, hj2⟩, e⟩ := hmem
        split_ifs at e <;> omega
      rw [hS, prod_insert hnot, rootPoly]
      refine mul_dvd_mul (dvd_of_eq ?_) (ih (by omega))
      simp only [hf]
      split_ifs with h
      · rfl
      · rw [loopEigen_eq_of_add_eq hA.pow_eq_one
          (show n + 2 + (2 * m - 1 - (n + 2)) + 1 = 2 * m by omega)]
  · simp only [S, mem_image, mem_filter, mem_Icc, hf] at hk ⊢
    obtain ⟨j, ⟨⟨hj, hj'⟩, -⟩, rfl⟩ := hk
    split_ifs <;> omega

variable [hp : Fact (2 * m + 1).Prime] {O : Subring ℂ}

omit hp in
/-- The inverse of `A` lies in a subring with `A`. -/
theorem inv_mem_of_isPrimitiveRoot (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hAO : (A : ℂ) ∈ O) : ((A⁻¹ : ℂˣ) : ℂ) ∈ O := by
  rw [Units.val_inv_eq_inv_val, inv_eq_of_mul_eq_one_right (b := (A : ℂ) ^ (4 * m + 1))
    (by rw [← pow_succ', show 4 * m + 1 + 1 = 2 * (2 * m + 1) by omega, hA.pow_eq_one])]
  exact pow_mem hAO _

/-- A difference `A ^ e - A ^ (-e)` is a multiple of `h`, by a unit when `p ∤ e`. -/
theorem exists_eq_one_sub_mul_sub_inv (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hAO : (A : ℂ) ∈ O) (e : ℕ) : ∃ x : O,
    (A : ℂ) ^ e - ((A⁻¹ : ℂˣ) : ℂ) ^ e = (1 - (A : ℂ) ^ 2) * x ∧
      (¬ 2 * m + 1 ∣ e → IsUnit x) := by
  set q : O := (⟨A, hAO⟩ : O) ^ 2 with hqd
  have hq : IsPrimitiveRoot q (2 * m + 1) := KirbyColour.isPrimitiveRoot_sq_subring hA hAO
  set a : O := ⟨((A⁻¹ : ℂˣ) : ℂ), inv_mem_of_isPrimitiveRoot hA hAO⟩ with had
  have ha : IsUnit a :=
    IsUnit.of_mul_eq_one ⟨A, hAO⟩ (Subtype.ext (by simp [had]))
  refine ⟨-(a ^ e * ∑ i ∈ range e, q ^ i), ?_, fun he => ?_⟩
  · have hs := congrArg O.subtype (geom_sum_mul q e)
    simp only [map_mul, map_sub, map_sum, map_pow, map_one, hqd] at hs
    simp only [Subring.coe_subtype] at hs
    push_cast [had, hqd, -Units.val_inv_eq_inv_val]
    have h1 : ((A⁻¹ : ℂˣ) : ℂ) * (A : ℂ) = 1 := A.inv_mul
    have h2 : ((A⁻¹ : ℂˣ) : ℂ) ^ e * ((A : ℂ) ^ 2) ^ e = (A : ℂ) ^ e := by
      rw [← pow_mul, mul_comm 2 e, pow_mul, sq, ← mul_assoc, ← mul_pow, h1, one_pow, one_mul]
    linear_combination -h2 - ((A⁻¹ : ℂˣ) : ℂ) ^ e * hs
  · exact ((ha.pow e).mul (hq.geom_sum_isUnit hp.out.two_le
      ((Nat.Prime.coprime_iff_not_dvd hp.out).2 he).symm)).neg

/-- The probe polynomial is a combination over `O` of powers of `v`. -/
theorem probePoly_mem_span (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hAO : (A : ℂ) ∈ O) :
    probePoly A m ∈ Submodule.span O (Set.range fun j : ℕ => vColour A ^ j) := by
  have hne : 1 - (A : ℂ) ^ 2 ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by omega) rfl).ne_one hp.out.one_lt).symm
  have hfac : ∀ k, ∃ c : O,
      C (1 - (A : ℂ) ^ 2)⁻¹ * (X - C (loopEigen A k)) = vColour A - C (c : ℂ) := fun k => by
    obtain ⟨x, hx, -⟩ := exists_eq_one_sub_mul_sub_inv hA hAO (k + 1)
    refine ⟨-(⟨1 - (A : ℂ) ^ 2, O.sub_mem O.one_mem (O.pow_mem hAO 2)⟩ * x * x), ?_⟩
    have hP : (A : ℂ) ^ (k + 1) * ((A⁻¹ : ℂˣ) : ℂ) ^ (k + 1) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have h : loopEigen A k + 2 =
        -((1 - (A : ℂ) ^ 2) * ((1 - (A : ℂ) ^ 2) * ((x : ℂ) * x))) := by
      rw [loopEigen]
      linear_combination
        (-((A : ℂ) ^ (k + 1) - ((A⁻¹ : ℂˣ) : ℂ) ^ (k + 1) + (1 - (A : ℂ) ^ 2) * (x : ℂ))) * hx +
          (-2 : ℂ) * hP
    rw [vColour, show (X : ℂ[X]) - C (loopEigen A k) = X + C 2 - C (loopEigen A k + 2) by
      rw [map_add]; ring, mul_sub, ← map_mul, h]
    congr 2
    push_cast
    field_simp
  rw [probePoly, map_pow]
  suffices h : ∀ s : Finset ℕ, C (1 - (A : ℂ) ^ 2)⁻¹ ^ s.card *
      ∏ k ∈ s, (X - C (loopEigen A k)) ∈
        Submodule.span O (Set.range fun j : ℕ => vColour A ^ j) by
    simpa using h (Icc 1 (m - 1))
  intro s
  induction s using Finset.induction_on with
  | empty => exact Submodule.subset_span ⟨0, by simp⟩
  | insert k s hk ih =>
    obtain ⟨c, hc⟩ := hfac k
    rw [card_insert_of_notMem hk, prod_insert hk, pow_succ', mul_mul_mul_comm, hc]
    generalize C (1 - (A : ℂ) ^ 2)⁻¹ ^ s.card * ∏ k ∈ s, (X - C (loopEigen A k)) = z at ih ⊢
    induction ih using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have : (vColour A - C (c : ℂ)) * vColour A ^ j =
          vColour A ^ (j + 1) - c • vColour A ^ j := by
        rw [Subring.smul_def, smul_eq_C_mul, pow_succ']; ring
      rw [this]
      exact sub_mem (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul r _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ r a

/-- The value of the probe polynomial at `δ` is a unit times `h ^ (m - 1)`. -/
theorem exists_unit_eq_eval_probePoly (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hAO : (A : ℂ) ∈ O) :
    ∃ u : Oˣ, (probePoly A m).eval (-((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) =
      (1 - (A : ℂ) ^ 2) ^ (m - 1) * ((u : O) : ℂ) := by
  have hne : 1 - (A : ℂ) ^ 2 ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by omega) rfl).ne_one hp.out.one_lt).symm
  choose x hx hxu using exists_eq_one_sub_mul_sub_inv hA hAO
  have hu : IsUnit (∏ k ∈ Icc 1 (m - 1), x k * x (k + 2)) := by
    refine IsUnit.prod_iff.2 fun k hk => ?_
    rw [mem_Icc] at hk
    exact (hxu k (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).mul
      (hxu (k + 2) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  refine ⟨hu.unit, ?_⟩
  have hk : ∀ k, (X - C (loopEigen A k)).eval (-((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) =
      (1 - (A : ℂ) ^ 2) ^ 2 * ((x k * x (k + 2) : O) : ℂ) := fun k => by
    rw [eval_sub, eval_X, eval_C, loopEigen, Subring.coe_mul,
      show (1 - (A : ℂ) ^ 2) ^ 2 * ((x k : ℂ) * x (k + 2)) =
        ((1 - (A : ℂ) ^ 2) * x k) * ((1 - (A : ℂ) ^ 2) * x (k + 2)) by ring, ← hx, ← hx]
    have hP : (A : ℂ) ^ k * ((A⁻¹ : ℂˣ) : ℂ) ^ k = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * hP
  rw [probePoly, eval_mul, eval_C, eval_prod, prod_congr rfl fun k _ => hk k,
    prod_mul_distrib, prod_const, Nat.card_Icc, IsUnit.unit_spec, SubmonoidClass.coe_finsetProd,
    ← mul_assoc, Nat.add_sub_cancel, ← mul_pow,
    show (1 - (A : ℂ) ^ 2)⁻¹ * (1 - (A : ℂ) ^ 2) ^ 2 = 1 - (A : ℂ) ^ 2 by field_simp]

end Canon.BHMVPlanar

end
