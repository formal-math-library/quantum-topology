import Canon.AlgebraicTopology.SteenrodAlgebra.Subalgebra.Profile
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

open SteenrodAlgebra TensorProduct

namespace SteenrodAlgebra.ProfileSanity

theorem two_eq_zero_of_module {T : Type*} [Ring T] [Module (ZMod 2) T] : (2 : T) = 0 := by
  rw [← one_add_one_eq_two, ← two_smul (ZMod 2) (1 : T)]
  exact (congrArg (· • (1 : T)) (show (2 : ZMod 2) = 0 from rfl)).trans (zero_smul _ _)

theorem xiBar_zero : DualTwo.xiBar 0 = 1 := by rw [DualTwo.xiBar]

theorem xiBar_one' : DualTwo.xiBar 1 = -DualTwo.xi 1 := by
  rw [DualTwo.xiBar]; simp [xiBar_zero]

theorem xiBar_two' : DualTwo.xiBar 2 = DualTwo.xi 1 ^ 3 - DualTwo.xi 2 := by
  rw [DualTwo.xiBar]; simp [Fin.sum_univ_two, xiBar_zero, xiBar_one']; ring

/-- At `p = 2`, `ξ̄₁ = -ξ₁ = ξ₁`.
Catalogue: ht-def-conjugation-on-the-dual-steenrod-algebra-milnor. -/
theorem xiBar_one : DualTwo.xiBar 1 = DualTwo.xi 1 := by rw [xiBar_one', CharTwo.neg_eq]

/-- `ξ̄₂ = χ(ξ₂) = ξ₂ + ξ₁³`.
Catalogue: ht-def-conjugation-on-the-dual-steenrod-algebra-milnor. -/
theorem xiBar_two : DualTwo.xiBar 2 = DualTwo.xi 2 + DualTwo.xi 1 ^ 3 := by
  rw [xiBar_two', sub_eq_add_neg, CharTwo.neg_eq, add_comm]

/-- Characterisation at `k = 2`: `ψ(ξ̄₂) = 1 ⊗ ξ̄₂ + ξ̄₁ ⊗ ξ̄₁² + ξ̄₂ ⊗ 1`.
Catalogue: ht-def-conjugation-on-the-dual-steenrod-algebra-milnor. -/
theorem comul_xiBar_two : DualTwo.comul (DualTwo.xiBar 2) =
    1 ⊗ₜ DualTwo.xiBar 2 + DualTwo.xi 1 ⊗ₜ (DualTwo.xi 1 ^ 2) + DualTwo.xiBar 2 ⊗ₜ 1 := by
  have h2 : (2 : DualTwo ⊗[ZMod 2] DualTwo) = 0 := by
    exact two_eq_zero_of_module
  have key : ∀ a b : DualTwo, a ⊗ₜ[ZMod 2] b =
      Algebra.TensorProduct.includeLeft (R := ZMod 2) (S := ZMod 2) (B := DualTwo) a *
        Algebra.TensorProduct.includeRight (R := ZMod 2) (A := DualTwo) b := by
    intro a b; simp
  rw [xiBar_two]
  simp [DualTwo.comul, DualTwo.xi, milnorXi, Finset.sum_range_succ]
  simp only [key, map_add, map_pow, map_one, one_mul, mul_one]
  linear_combination
    (2 * Algebra.TensorProduct.includeLeft (R := ZMod 2) (S := ZMod 2) (B := DualTwo)
      (MvPolynomial.X 0 : DualTwo) ^ 2 *
      Algebra.TensorProduct.includeRight (R := ZMod 2) (A := DualTwo) (MvPolynomial.X 0 : DualTwo) +
      Algebra.TensorProduct.includeLeft (R := ZMod 2) (S := ZMod 2) (B := DualTwo)
        (MvPolynomial.X 0 : DualTwo) *
      Algebra.TensorProduct.includeRight (R := ZMod 2) (A := DualTwo)
        (MvPolynomial.X 0 : DualTwo) ^ 2) * h2

/-- Characterisation: `χ` is an involution on `ξ₂`: `χ(χ(ξ₂)) = ξ₂`.
Catalogue: ht-def-conjugation-on-the-dual-steenrod-algebra-milnor. -/
theorem conj_conj_xi_two : DualTwo.conj (DualTwo.conj (DualTwo.xi 2)) = DualTwo.xi 2 := by
  have h1 : DualTwo.conj (DualTwo.xi 1) = DualTwo.xiBar 1 := by
    simp [DualTwo.conj, DualTwo.xi, milnorXi]
  have h2 : DualTwo.conj (DualTwo.xi 2) = DualTwo.xiBar 2 := by
    simp [DualTwo.conj, DualTwo.xi, milnorXi]
  rw [h2, xiBar_two, map_add, map_pow, h2, h1, xiBar_two, xiBar_one, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- Example 1.38's profile `h(i) = n + 2 - i` (`0` for `i ≥ n + 2`) of `A(n)`. -/
def finiteProfile (n : ℕ) : ProfileFunction := fun i => ((n + 2 - (i : ℕ) : ℕ) : ℕ∞)

/-- Degenerate: `h ≡ ∞` imposes no relation, so `B(h)_* = A_*`.
Catalogue: ht-con-profile-function-margolis. -/
theorem profileIdeal_top : DualTwo.profileIdeal (fun _ => ⊤) = ⊥ :=
  Ideal.span_eq_bot.2 fun _ ⟨_, e, he, _⟩ => (ENat.top_ne_natCast e he).elim

/-- Degenerate: for `h ≡ 0`, `B(h)_* = 𝔽₂` is not the zero ring (`[1] ≠ 0`).
Catalogue: ht-con-profile-function-margolis. -/
theorem profileQuotient_zero_one_ne_zero :
    Ideal.Quotient.mk (DualTwo.profileIdeal 0) (1 : DualTwo) ≠ 0 := by
  have hker : ∀ a ∈ DualTwo.profileIdeal 0, DualTwo.counit.toRingHom a = 0 := by
    intro a ha
    refine (Ideal.span_le (I := RingHom.ker DualTwo.counit.toRingHom)).2 ?_ ha
    rintro _ ⟨⟨_ | k, hk⟩, e, he, rfl⟩
    · exact absurd hk (lt_irrefl 0)
    · obtain rfl : e = 0 := by
        have he' : ((e : ℕ) : ℕ∞) = 0 := he.symm
        exact_mod_cast he'
      simp [DualTwo.counit, DualTwo.xi, milnorXi]
  intro h
  have := congrArg (Ideal.Quotient.lift _ _ hker) h
  rw [Ideal.Quotient.lift_mk, map_one, map_zero] at this
  exact one_ne_zero this

/-- Test (Example 1.38, `n = 1`): for `h = (2, 1, 0, …)` the relation `ξ̄₂² = 0` of `A(1)_*`
holds in `B(h)_*`.
Catalogue: ht-con-profile-function-margolis. -/
theorem xiBar_two_sq_profileQuotient :
    Ideal.Quotient.mk (DualTwo.profileIdeal (finiteProfile 1)) (DualTwo.xiBar 2 ^ 2) = 0 := by
  set q := Ideal.Quotient.mk (DualTwo.profileIdeal (finiteProfile 1))
  have h2 : (2 : DualTwo.ProfileQuotient (finiteProfile 1)) = 0 := by
    exact two_eq_zero_of_module
  have ha : q (DualTwo.xi 1) ^ 4 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨1, 2, rfl, by norm_num⟩)
  have hd : q (DualTwo.xi 2) ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨2, 1, rfl, by norm_num⟩)
  have hc : q (DualTwo.xiBar 2) = q (DualTwo.xi 1) ^ 3 - q (DualTwo.xi 2) := by
    rw [xiBar_two', map_sub, map_pow]
  rw [map_pow]
  linear_combination (q (DualTwo.xiBar 2) + q (DualTwo.xi 1) ^ 3 - q (DualTwo.xi 2)) * hc +
    q (DualTwo.xi 1) ^ 2 * ha + hd - q (DualTwo.xi 1) ^ 3 * q (DualTwo.xi 2) * h2

/-- The functional on `(A_*)₁` dual to `ξ₁`, i.e. `Sq¹` in Milnor's model of `A`. -/
noncomputable def xiOneDual : DualTwo.GradedDual :=
  DirectSum.of (fun n => Module.Dual (ZMod 2) (DualTwo.homogeneous n)) 1
    ((MvPolynomial.lcoeff (ZMod 2) (Finsupp.single 0 1)).domRestrict _)

/-- Non-instance: for `h ≡ 0` (`B(h) = 𝔽₂`), the dual of `ξ₁` is not in `B(h)`.
Catalogue: ht-con-profile-function-margolis. -/
theorem xiOneDual_not_mem_profileDual_zero : xiOneDual ∉ DualTwo.profileDual 0 := by
  intro h
  have h' : ∀ n (x : DualTwo.homogeneous n), (x : DualTwo) ∈ DualTwo.profileIdeal 0 →
      xiOneDual n x = 0 := h
  have hx : DualTwo.xi 1 ∈ DualTwo.homogeneous 1 :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule (ZMod 2) _ _ _).2
      (MvPolynomial.isWeightedHomogeneous_X (ZMod 2) DualTwo.degree 0)
  have hI : DualTwo.xi 1 ∈ DualTwo.profileIdeal 0 := Ideal.subset_span ⟨1, 0, by simp, by simp⟩
  have := h' 1 ⟨_, hx⟩ hI
  simp [xiOneDual, DualTwo.xi, milnorXi] at this

/-- Degenerate: for `h ≡ ∞`, `B(h)` is all of `A` (Milnor's model).
Catalogue: ht-con-profile-function-margolis. -/
theorem profileDual_top : DualTwo.profileDual (fun _ => ⊤) = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  show ∀ n (x : DualTwo.homogeneous n), (x : DualTwo) ∈ DualTwo.profileIdeal _ → φ n x = 0
  intro n x hx
  rw [profileIdeal_top, Ideal.mem_bot] at hx
  rw [show x = 0 from Subtype.ext hx, map_zero]

/-- `𝔽₂[t]/(t^N)`. -/
abbrev Trunc (N : ℕ) : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ N}

/-- The class of `t`. -/
noncomputable def tr (N : ℕ) : Trunc N := Ideal.Quotient.mk _ Polynomial.X

/-- `ξ₁ ↦ t`, `ξᵢ ↦ 0` for `i ≥ 2`. -/
noncomputable def detect (N : ℕ) : DualTwo →+* Trunc N :=
  MvPolynomial.eval₂Hom ((Ideal.Quotient.mk _).comp Polynomial.C) fun n => if n = 0 then tr N else 0

theorem detect_xi_one (N : ℕ) : detect N (DualTwo.xi 1) = tr N := by
  simp [detect, DualTwo.xi, milnorXi]

theorem detect_xi_large (N m : ℕ) : detect N (DualTwo.xi (m + 2)) = 0 := by
  simp [detect, DualTwo.xi, milnorXi]

theorem tr_pow_eq_zero {N m : ℕ} (h : N ≤ m) : tr N ^ m = 0 := by
  rw [tr, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ h

theorem tr_pow_ne_zero {N m : ℕ} (h : m < N) : tr N ^ m ≠ 0 := by
  rw [tr, ← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]
  exact fun h' => by simpa using h' m h

theorem detect_xiBar (N : ℕ) : ∀ k, detect N (DualTwo.xiBar k) = (-1) ^ k * tr N ^ (2 ^ k - 1)
  | 0 => by simp [xiBar_zero]
  | k + 1 => by
    rw [DualTwo.xiBar, map_neg, map_sum, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
    · simp only [Fin.val_last, map_mul, map_pow, Nat.add_sub_cancel_left, detect_xiBar N k,
        detect_xi_one]
      have e : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
        have := Nat.two_pow_pos k; rw [pow_succ]; omega
      rw [e, pow_add]; ring
    · intro j _
      have := j.isLt
      obtain ⟨m, hm⟩ : ∃ m, k + 1 - (j : ℕ) = m + 2 := ⟨k - 1 - j, by omega⟩
      rw [map_mul, map_pow, Fin.val_castSucc, hm, detect_xi_large,
        zero_pow (pow_ne_zero _ two_ne_zero), zero_mul]

theorem exp_le (n k : ℕ) : 2 ^ (n + 1) ≤ (2 ^ (k + 1) - 1) * 2 ^ (n + 2 - (k + 1)) := by
  have hk : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
    have := Nat.two_pow_pos k; rw [pow_succ]; omega
  rcases le_or_gt k n with h | h
  · calc 2 ^ (n + 1) = 2 ^ k * 2 ^ (n + 2 - (k + 1)) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  · rw [show n + 2 - (k + 1) = 0 by omega, pow_zero, mul_one]
    exact (Nat.pow_le_pow_right two_pos (by omega : n + 1 ≤ k)).trans hk

theorem finiteDualIdeal_le_ker (n : ℕ) :
    DualTwo.finiteDualIdeal n ≤ RingHom.ker (detect (2 ^ (n + 1))) := by
  rw [DualTwo.finiteDualIdeal, Ideal.span_le]
  rintro _ ⟨⟨_ | k, hk⟩, rfl⟩
  · exact absurd hk (lt_irrefl 0)
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, PNat.mk_coe, detect_xiBar, mul_pow, ← pow_mul,
      ← pow_mul, tr_pow_eq_zero (exp_le n k), mul_zero]

/-- Non-instance (Example 1.38, `n = 1`): for `h = (2, 1, 0, …)`, `ξ₁³ ∉ (ξ₁⁴, ξ₂², ξ₃, …)`, so
`B(h)_*` keeps `ξ₁` up to height `2`.
Catalogue: ht-con-profile-function-margolis. -/
theorem xi_one_cube_not_mem : DualTwo.xi 1 ^ 3 ∉ DualTwo.profileIdeal (finiteProfile 1) := by
  intro hmem
  have hle : DualTwo.profileIdeal (finiteProfile 1) ≤ RingHom.ker (detect 4) := by
    rw [DualTwo.profileIdeal, Ideal.span_le]
    rintro _ ⟨⟨_ | _ | m, hi⟩, e, he, rfl⟩
    · exact absurd hi (lt_irrefl 0)
    · obtain rfl : e = 2 := by
        have he' : ((e : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞) := he.symm
        exact_mod_cast he'
      show detect 4 (DualTwo.xi 1 ^ 2 ^ 2) = 0
      rw [map_pow, detect_xi_one]
      exact tr_pow_eq_zero le_rfl
    · show detect 4 (DualTwo.xi (m + 2) ^ 2 ^ e) = 0
      rw [map_pow, detect_xi_large, zero_pow (pow_ne_zero _ two_ne_zero)]
  have h3 := hle hmem
  rw [RingHom.mem_ker, map_pow, detect_xi_one] at h3
  exact tr_pow_ne_zero (by norm_num) h3

/-- Test (Example 1.38, `n = 0`), dual side: the profile `(1, 0, 0, …)` of `A(0)` gives
`B(h)_* = A(0)_*`, i.e. `(ξ₁², ξ₂, ξ₃, …) = (ξ̄₁², ξ̄₂, ξ̄₃, …)` in `A_*`.
Catalogue: ht-con-profile-function-margolis. -/
theorem profileIdeal_finiteProfile_zero :
    DualTwo.profileIdeal (finiteProfile 0) = DualTwo.finiteDualIdeal 0 := by
  set I := DualTwo.profileIdeal (finiteProfile 0)
  set J := DualTwo.finiteDualIdeal 0
  have hI1 : DualTwo.xi 1 ^ 2 ∈ I := Ideal.subset_span ⟨1, 1, rfl, by norm_num⟩
  have hI (m : ℕ) : DualTwo.xi (m + 2) ∈ I := by
    refine Ideal.subset_span ⟨⟨m + 2, by omega⟩, 0, ?_, by simp⟩
    simp only [finiteProfile, PNat.mk_coe]
    rw [show 0 + 2 - (m + 2) = 0 by omega]
  have hJ1 : DualTwo.xi 1 ^ 2 ∈ J := Ideal.subset_span ⟨1, by simp [xiBar_one]⟩
  have hJ (m : ℕ) : DualTwo.xiBar (m + 2) ∈ J := by
    refine Ideal.subset_span ⟨⟨m + 2, by omega⟩, ?_⟩
    simp only [PNat.mk_coe]
    rw [show 0 + 2 - (m + 2) = 0 by omega, pow_zero, pow_one]
  have hxJ (m : ℕ) : DualTwo.xi (m + 2) ∈ J := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have hsum := neg_mem_iff.1 (show -(∑ j : Fin (m + 1 + 1),
          DualTwo.xi (m + 1 + 1 - j) ^ 2 ^ (j : ℕ) * DualTwo.xiBar j) ∈ J by
        rw [← DualTwo.xiBar]; exact hJ m)
      rw [Fin.sum_univ_succ] at hsum
      have hS : (∑ i : Fin (m + 1), DualTwo.xi (m + 1 + 1 - (i.succ : ℕ)) ^ 2 ^ (i.succ : ℕ) *
          DualTwo.xiBar i.succ) ∈ J := by
        refine Ideal.sum_mem _ fun i _ => ?_
        rcases i with ⟨_ | i, hi⟩
        · show DualTwo.xi (m + 1) ^ 2 * DualTwo.xiBar 1 ∈ J
          rcases m with _ | m
          · exact Ideal.mul_mem_right _ _ hJ1
          · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (ih m (by omega)) _ two_pos)
        · show _ * DualTwo.xiBar (i + 2) ∈ J
          exact Ideal.mul_mem_left _ _ (hJ i)
      have h := sub_mem hsum hS
      simp only [Fin.val_zero, Nat.sub_zero, pow_zero, pow_one, xiBar_zero, mul_one,
        add_sub_cancel_right] at h
      exact h
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨_ | _ | m, hi⟩, e, he, rfl⟩
    · exact absurd hi (lt_irrefl 0)
    · obtain rfl : e = 1 := by
        have he' : ((e : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞) := he.symm
        exact_mod_cast he'
      show DualTwo.xi 1 ^ 2 ^ 1 ∈ J
      rw [pow_one]; exact hJ1
    · show DualTwo.xi (m + 2) ^ 2 ^ e ∈ J
      exact Ideal.pow_mem_of_mem _ (hxJ m) _ (Nat.two_pow_pos e)
  · rintro _ ⟨⟨_ | _ | m, hi⟩, rfl⟩
    · exact absurd hi (lt_irrefl 0)
    · show DualTwo.xiBar 1 ^ 2 ^ 1 ∈ I
      rw [xiBar_one, pow_one]; exact hI1
    · show DualTwo.xiBar (m + 2) ^ 2 ^ (0 + 2 - (m + 2)) ∈ I
      rw [show 0 + 2 - (m + 2) = 0 by omega, pow_zero, pow_one, DualTwo.xiBar]
      refine neg_mem (Ideal.sum_mem _ fun j _ => ?_)
      rcases Nat.lt_or_ge (j : ℕ) (m + 1) with hj | hj
      · obtain ⟨t, ht⟩ : ∃ t, m + 1 + 1 - (j : ℕ) = t + 2 := ⟨m - j, by omega⟩
        rw [ht]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hI t) _ (Nat.two_pow_pos _))
      · have hj' : (j : ℕ) = m + 1 := by have := j.isLt; omega
        rw [hj', show m + 1 + 1 - (m + 1) = 1 by omega, show 2 ^ (m + 1) = 2 * 2 ^ m from
          pow_succ' 2 m, pow_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hI1 _ (Nat.two_pow_pos _))

/-- Characterisation (top class): `ξ₁^{2^{n+1}-1} ≠ 0` in `A(n)_*`, so `A(n)_*` is not truncated
below the profile `h(1) = n + 1`.
Catalogue: ht-def-dual-steenrod-algebra-presentation-of-a-1-and-a-0,
ht-def-dual-hopf-algebras-of-a-2-and-a-1. -/
theorem xi_one_pow_ne_zero (n : ℕ) :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal n) (DualTwo.xi 1 ^ (2 ^ (n + 1) - 1)) ≠ 0 := by
  intro h
  have h' := congrArg (Ideal.Quotient.lift _ (detect (2 ^ (n + 1)))
    fun a ha => (RingHom.mem_ker).1 (finiteDualIdeal_le_ker n ha)) h
  rw [Ideal.Quotient.lift_mk, map_zero, map_pow, detect_xi_one] at h'
  exact tr_pow_ne_zero (by have := Nat.two_pow_pos (n + 1); omega) h'

/-- `A(0)_* = E(ξ₁)`: `ξ₁ ≠ 0` and `ξ₁² = 0`.
Catalogue: ht-def-dual-steenrod-algebra-presentation-of-a-1-and-a-0. -/
theorem finiteDual_zero_xi_one :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 0) (DualTwo.xi 1) ≠ 0 ∧
      Ideal.Quotient.mk (DualTwo.finiteDualIdeal 0) (DualTwo.xi 1 ^ 2) = 0 :=
  ⟨by simpa using xi_one_pow_ne_zero 0,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨1, by simp [xiBar_one]⟩)⟩

/-- In `A(0)_* = 𝔽₂[ξ₁]/(ξ₁²)` the generator `ξ₂` dies.
Catalogue: ht-def-dual-steenrod-algebra-presentation-of-a-1-and-a-0. -/
theorem finiteDual_zero_xi_two :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 0) (DualTwo.xi 2) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem,
    show DualTwo.xi 2 = DualTwo.xi 1 * DualTwo.xi 1 ^ 2 - DualTwo.xiBar 2 by rw [xiBar_two']; ring]
  exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, by simp [xiBar_one]⟩))
    (Ideal.subset_span ⟨2, by simp⟩)

/-- Agreement with the profile `(2, 1)`: `ξ₂² = 0` in `A(1)_*`, i.e. `ξ̄₂² = ξ₂² + ξ₁⁶`.
Catalogue: ht-def-dual-steenrod-algebra-presentation-of-a-1-and-a-0. -/
theorem finiteDual_one_xi_two_sq :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1) (DualTwo.xi 2 ^ 2) = 0 := by
  set q := Ideal.Quotient.mk (DualTwo.finiteDualIdeal 1)
  have h2 : (2 : DualTwo.FiniteDual 1) = 0 := by
    exact two_eq_zero_of_module
  have ha : q (DualTwo.xi 1) ^ 4 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨1, by simp [xiBar_one]⟩)
  have hb : q (DualTwo.xiBar 2) ^ 2 = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨2, by simp⟩)
  have hc : q (DualTwo.xi 2) = q (DualTwo.xi 1) ^ 3 - q (DualTwo.xiBar 2) := by
    rw [← map_pow, ← map_sub, xiBar_two']; ring_nf
  rw [map_pow]
  linear_combination (q (DualTwo.xi 2) + q (DualTwo.xi 1) ^ 3 - q (DualTwo.xiBar 2)) * hc +
    q (DualTwo.xi 1) ^ 2 * ha + hb - q (DualTwo.xi 1) ^ 3 * q (DualTwo.xiBar 2) * h2

/-- `ξ₁⁸ = 0` and `ξ₁⁷ ≠ 0` in `A(2)_*`.
Catalogue: ht-def-dual-hopf-algebras-of-a-2-and-a-1. -/
theorem finiteDual_two_xi_one :
    Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xi 1 ^ 8) = 0 ∧
      Ideal.Quotient.mk (DualTwo.finiteDualIdeal 2) (DualTwo.xi 1 ^ 7) ≠ 0 :=
  ⟨Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨1, by simp [xiBar_one]⟩),
    by simpa using xi_one_pow_ne_zero 2⟩

theorem bockstein_two_eq : bockstein 2 = power 2 1 :=
  RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.bockstein_two rfl)

theorem power_two_zero : power 2 0 = 1 := by
  rw [power, RingQuot.mkAlgHom_rel (ZMod 2) AdemRel.power_zero, map_one]

theorem sub_two (x y : SteenrodAlgebra 2) : x - y = x + y := by
  have hy : -y = y := neg_eq_of_add_eq_zero_left
    (by rw [← two_smul (ZMod 2) y, show (2 : ZMod 2) = 0 from rfl, zero_smul])
  rw [sub_eq_add_neg, hy]

theorem adem (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) : power 2 a * power 2 b =
    ∑ j ∈ Finset.range (a / 2 + 1),
      ((b - 1 - j).choose (a - 2 * j) : ZMod 2) • (power 2 (a + b - j) * power 2 j) := by
  simp only [power, ← map_mul]
  rw [RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.adem_two a b rfl ha hab), map_sum]
  simp only [map_smul]

theorem sq1_sq1 : power 2 1 * power 2 1 = 0 := by
  rw [adem 1 1 (by omega) (by omega)]; simp

theorem sq1_sq2 : power 2 1 * power 2 2 = power 2 3 := by
  rw [adem 1 2 (by omega) (by omega)]; simp [power_two_zero]

theorem sq1_sq4 : power 2 1 * power 2 4 = power 2 5 := by
  rw [adem 1 4 (by omega) (by omega)]; simp [power_two_zero, show (3 : ZMod 2) = 1 from rfl]

theorem sq1_sq5 : power 2 1 * power 2 5 = 0 := by
  rw [adem 1 5 (by omega) (by omega)]; simp [show (4 : ZMod 2) = 0 from rfl]

theorem sq1_sq6 : power 2 1 * power 2 6 = power 2 7 := by
  rw [adem 1 6 (by omega) (by omega)]; simp [power_two_zero, show (5 : ZMod 2) = 1 from rfl]

theorem sq2_sq4 : power 2 2 * power 2 4 = power 2 6 + power 2 5 * power 2 1 := by
  rw [adem 2 4 (by omega) (by omega)]
  simp [Finset.sum_range_succ, power_two_zero, show (3 : ZMod 2) = 1 from rfl]

theorem sq3_sq4 : power 2 3 * power 2 4 = power 2 7 := by
  rw [adem 3 4 (by omega) (by omega)]
  simp [Finset.sum_range_succ, power_two_zero, show (2 : ZMod 2) = 0 from rfl]

theorem sq2_sq5 : power 2 2 * power 2 5 = power 2 6 * power 2 1 := by
  rw [adem 2 5 (by omega) (by omega)]
  simp [Finset.sum_range_succ, power_two_zero, Nat.choose_two_right, show (6 : ZMod 2) = 0 from rfl]

theorem sq4_sq3 : power 2 4 * power 2 3 = power 2 5 * power 2 2 := by
  rw [adem 4 3 (by omega) (by omega)]
  simp [Finset.sum_range_succ, power_two_zero, Nat.choose_eq_zero_of_lt]

theorem milnorPrimitive_two_two : milnorPrimitive 2 2 =
    power 2 7 + power 2 6 * power 2 1 + power 2 5 * power 2 2 +
      power 2 4 * power 2 2 * power 2 1 := by
  have q1 : milnorPrimitive 2 1 = power 2 3 + power 2 2 * power 2 1 := by
    show power 2 2 * bockstein 2 - bockstein 2 * power 2 2 = _
    rw [bockstein_two_eq, sq1_sq2, sub_two, add_comm]
  show power 2 4 * milnorPrimitive 2 1 - milnorPrimitive 2 1 * power 2 4 = _
  rw [q1, sub_two]
  simp only [mul_add, add_mul, mul_assoc, sq4_sq3, sq3_sq4, sq1_sq4, sq2_sq5]
  abel

/-- Characterisation: `A(0) = E(Sq¹)` is the subalgebra generated by `Sq¹` alone.
Catalogue: ht-def-a-0-subalgebra-of-the-steenrod-algebra. -/
theorem sqOneSubalgebra_eq_adjoin : sqOneSubalgebra = Algebra.adjoin (ZMod 2) {power 2 1} := by
  rw [sqOneSubalgebra, finiteSubalgebra, bockstein_two_eq]
  congr 1
  ext x
  simp

/-- Characterisation: `A(0) = E(Sq¹)` is spanned by `1` and `Sq¹` (an exterior algebra).
Catalogue: ht-def-a-0-subalgebra-of-the-steenrod-algebra. -/
theorem sqOneSubalgebra_toSubmodule :
    Subalgebra.toSubmodule sqOneSubalgebra = Submodule.span (ZMod 2) {1, power 2 1} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · rw [Subalgebra.mem_toSubmodule, sqOneSubalgebra_eq_adjoin] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact Submodule.subset_span (by simp)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span (by simp))
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz =>
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
      obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hz
      refine Submodule.mem_span_pair.2 ⟨a * c, a * d + b * c, ?_⟩
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, sq1_sq1, smul_zero,
        add_zero, add_smul]
      abel
  · rintro _ (rfl | rfl)
    · exact Subalgebra.one_mem _
    · show power 2 1 ∈ sqOneSubalgebra
      rw [sqOneSubalgebra_eq_adjoin]
      exact Algebra.subset_adjoin rfl

theorem sq_mem_finiteSubalgebra_two {i : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 4) :
    power 2 i ∈ finiteSubalgebra 2 2 := by
  apply Algebra.subset_adjoin
  rcases hi with rfl | rfl | rfl
  · exact Or.inl bockstein_two_eq.symm
  · exact Or.inr ⟨0, by simp [powerGenerator]⟩
  · exact Or.inr ⟨1, by simp [powerGenerator]⟩

/-- Characterisation: `B(2,2,1) ⊂ A(2)` (`Sq(0,2) = Sq²Sq⁴ + Sq⁴Sq²`).
Catalogue: ht-def-the-sub-hopf-algebra-b-2-2-1-of-a-2. -/
theorem bTwoTwoOne_le_finiteSubalgebra_two : bTwoTwoOne ≤ finiteSubalgebra 2 2 := by
  rw [bTwoTwoOne, Algebra.adjoin_le_iff]
  rintro _ (rfl | rfl | rfl)
  · exact sq_mem_finiteSubalgebra_two (Or.inl rfl)
  · exact sq_mem_finiteSubalgebra_two (Or.inr (Or.inl rfl))
  · rw [SetLike.mem_coe, milnorSqZeroTwo, ← sq2_sq4]
    exact add_mem (mul_mem (sq_mem_finiteSubalgebra_two (by omega))
      (sq_mem_finiteSubalgebra_two (by omega))) (mul_mem (sq_mem_finiteSubalgebra_two (by omega))
      (sq_mem_finiteSubalgebra_two (by omega)))

/-- Characterisation: `A(1) ⊂ B(2,2,1)` (profile `(2,1) ≤ (2,2,1)`).
Catalogue: ht-def-the-sub-hopf-algebra-b-2-2-1-of-a-2. -/
theorem finiteSubalgebra_one_le_bTwoTwoOne : finiteSubalgebra 2 1 ≤ bTwoTwoOne := by
  rw [finiteSubalgebra, Algebra.adjoin_le_iff]
  rintro _ (rfl | ⟨i, rfl⟩)
  · rw [bockstein_two_eq]; exact Algebra.subset_adjoin (Or.inl rfl)
  · rw [Subsingleton.elim i 0]
    exact Algebra.subset_adjoin (Or.inr (Or.inl (by simp [powerGenerator])))

/-- Characterisation (`h(3) = 1`): the Milnor primitive `Q₂ = Sq(0,0,1) = [Sq(0,2), Sq¹]` lies in
`B(2,2,1)`.
Catalogue: ht-def-the-sub-hopf-algebra-b-2-2-1-of-a-2. -/
theorem milnorPrimitive_two_two_mem_bTwoTwoOne : milnorPrimitive 2 2 ∈ bTwoTwoOne := by
  have e1 : milnorSqZeroTwo * power 2 1 =
      power 2 6 * power 2 1 + power 2 4 * power 2 2 * power 2 1 := by
    rw [milnorSqZeroTwo, add_mul, add_mul, mul_assoc (power 2 5), sq1_sq1, mul_zero, add_zero]
  have e2 : power 2 1 * milnorSqZeroTwo = power 2 7 + power 2 5 * power 2 2 := by
    rw [milnorSqZeroTwo, mul_add, mul_add, ← mul_assoc, ← mul_assoc, sq1_sq6, sq1_sq5, zero_mul,
      add_zero, sq1_sq4]
  have hQ : milnorPrimitive 2 2 = milnorSqZeroTwo * power 2 1 + power 2 1 * milnorSqZeroTwo := by
    rw [milnorPrimitive_two_two, e1, e2]; abel
  have h1 : power 2 1 ∈ bTwoTwoOne := Algebra.subset_adjoin (Or.inl rfl)
  have h3 : milnorSqZeroTwo ∈ bTwoTwoOne := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  rw [hQ]
  exact add_mem (mul_mem h3 h1) (mul_mem h1 h3)

/-- Non-instance: the unit class `[1]` of `A//A(2)` is not in `IA//A(2)` (`ε̄[1] = 1`).
Catalogue: ht-def-augmentation-ideal-ia-a-2. -/
theorem one_not_mem_augmentationIdealATwo :
    Submodule.Quotient.mk 1 ∉ augmentationIdealATwo := by
  intro h
  change augmentation 2 1 = 0 at h
  rw [map_one] at h
  exact one_ne_zero h

/-- Characterisation: `[Sq⁸] ∈ IA//A(2)` (positive degree).
Catalogue: ht-def-augmentation-ideal-ia-a-2. -/
theorem sq_eight_mem_augmentationIdealATwo :
    Submodule.Quotient.mk (power 2 8) ∈ augmentationIdealATwo := by
  show augmentation 2 (power 2 8) = 0
  unfold augmentation power
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  simp

/-- Degenerate: `I(A//A) = 0`, because `A//A = R`.
Catalogue: ht-def-augmentation-ideal-ia-a-2. -/
theorem hopfQuotientAugmentationIdeal_top {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ε : A →ₐ[R] R) : (⊤ : Subalgebra R A).hopfQuotientAugmentationIdeal ε = ⊥ := by
  ext x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  change ε a = 0 ↔ _
  refine ⟨fun h => Submodule.subset_span ⟨Algebra.mem_top, h⟩, fun h => ?_⟩
  exact (congrArg ((⊤ : Subalgebra R A).hopfQuotientAugmentation ε)
    ((Submodule.Quotient.mk_eq_zero _).2 h)).trans (map_zero _)

end SteenrodAlgebra.ProfileSanity
