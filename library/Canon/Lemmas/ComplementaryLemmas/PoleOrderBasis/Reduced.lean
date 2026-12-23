/-
The reduced basis of a space of Laurent series.
-/
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.LaurentSeries

/-!
# The reduced basis of a space of Laurent series

A space `W` of Laurent series over a field in which only `0` vanishes at the origin has a unique
basis `F_n`, indexed by the orders `n` of the poles of its members, such that `F_n` is `t^(-n)` plus
terms of higher degree and has no term `t^(-m)` for any other order `m`.

## Main definitions

* `ComplementaryLemmas.PoleOrderBasis.poleOrders`: the orders of the poles of the series in `W`.
* `ComplementaryLemmas.PoleOrderBasis.reducedBasis`: the basis.
-/

noncomputable section

namespace ComplementaryLemmas.PoleOrderBasis

variable {k : Type*} [Field k] (W : Submodule k (LaurentSeries k))

/-- The orders of the poles of the series in `W`, with `0` for those that are regular and do not
vanish at the origin. -/
def poleOrders : Set ℕ :=
  {n | ∃ F ∈ W, F.coeff (-n) = 1 ∧ ∀ m : ℤ, m < -n → F.coeff m = 0}

variable {W} {F : LaurentSeries k} {n : ℕ}

/-- The order of the pole of a series is in the list. -/
theorem mem_poleOrders (hF : F ∈ W) (h : F.coeff (-n) ≠ 0)
    (h0 : ∀ m : ℤ, m < -n → F.coeff m = 0) : n ∈ poleOrders W :=
  ⟨(F.coeff (-n))⁻¹ • F, W.smul_mem _ hF, by simp [h], fun m hm => by simp [h0 m hm]⟩

/-- A series of `W` with no term `t^(-n)` for any order `n` in the list is zero. -/
theorem eq_zero_of_forall_coeff (hW : ∀ F ∈ W, (∀ m : ℤ, m ≤ 0 → F.coeff m = 0) → F = 0)
    (hF : F ∈ W) (h : ∀ n ∈ poleOrders W, F.coeff (-n) = 0) : F = 0 := by
  by_contra h1
  have h2 : F.order ≤ 0 := by
    by_contra h2
    exact h1 (hW F hF fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h2
  have h3 : F.coeff (-n) ≠ 0 := hn ▸ HahnSeries.coeff_order_eq_zero.not.2 h1
  exact h3 (h n (mem_poleOrders hF h3 fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (hn ▸ hm)))

open scoped Classical in
/-- The series of `W` with a pole of the given order and no other term of an order in the list. -/
theorem exists_reduced (hn : n ∈ poleOrders W) : ∃ F ∈ W, (∀ m : ℤ, m < -n → F.coeff m = 0) ∧
    ∀ m ∈ poleOrders W, F.coeff (-m) = if m = n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    choose! G hG h0 h1 using ih
    obtain ⟨F, hF, h2, h3⟩ := hn
    refine ⟨F - ∑ m ∈ (Finset.range n).filter (· ∈ poleOrders W), F.coeff (-m) • G m,
      W.sub_mem hF (W.sum_mem fun m hm => W.smul_mem _ (hG m ?_ ?_)), fun m hm => ?_,
      fun m hm => ?_⟩
    · simpa using (Finset.mem_filter.1 hm).1
    · exact (Finset.mem_filter.1 hm).2
    · rw [HahnSeries.coeff_sub, h3 m hm, HahnSeries.coeff_sum, Finset.sum_eq_zero, sub_zero]
      intro l hl
      rw [Finset.mem_filter, Finset.mem_range] at hl
      rw [HahnSeries.coeff_smul, h0 l hl.1 hl.2 m (by omega), smul_zero]
    · have h4 : ∀ l ∈ (Finset.range n).filter (· ∈ poleOrders W),
          (F.coeff (-l) • G l).coeff (-m) = if l = m then F.coeff (-l) else 0 := fun l hl => by
        rw [Finset.mem_filter, Finset.mem_range] at hl
        rw [HahnSeries.coeff_smul, h1 l hl.1 hl.2 m hm]
        simp [eq_comm]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_congr rfl h4, Finset.sum_ite_eq']
      obtain h | rfl | h := lt_trichotomy m n
      · rw [if_pos (by simp [h, hm]), if_neg h.ne, sub_self]
      · simp [h2]
      · rw [if_neg (by simp [h.le]), if_neg h.ne', h3 _ (by omega), sub_zero]

variable (W) in
/-- The coefficients of the series of `W` at the orders in the list. -/
def coeffs : W →ₗ[k] poleOrders W →₀ k where
  toFun F := Finsupp.ofSupportFinite (fun m => F.1.coeff (-(m : ℕ))) <|
    ((Set.finite_Iic (-F.1.order).toNat).preimage Subtype.val_injective.injOn).subset fun m hm => by
      by_contra h
      rw [Set.mem_preimage, Set.mem_Iic, not_le] at h
      exact hm (HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  map_add' F G := by
    ext m
    exact HahnSeries.coeff_add
  map_smul' a F := by
    ext m
    exact HahnSeries.coeff_smul ..

/-- The value of the coefficients. -/
@[simp] theorem coeffs_apply (F : W) (m : poleOrders W) : coeffs W F m = F.1.coeff (-(m : ℕ)) :=
  rfl

/-- The coefficients at the orders in the list determine the series, and are arbitrary. -/
theorem bijective_coeffs (hW : ∀ F ∈ W, (∀ m : ℤ, m ≤ 0 → F.coeff m = 0) → F = 0) :
    Function.Bijective (coeffs W) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun F hF => Subtype.ext <|
    eq_zero_of_forall_coeff hW F.2 fun n hn => DFunLike.congr_fun hF ⟨n, hn⟩, ?_⟩
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add v w hv hw =>
    obtain ⟨F, rfl⟩ := hv
    obtain ⟨G, rfl⟩ := hw
    exact ⟨F + G, map_add _ F G⟩
  | single n a =>
    obtain ⟨F, hF, -, h⟩ := exists_reduced n.2
    refine ⟨a • ⟨F, hF⟩, Finsupp.ext fun m => ?_⟩
    rw [map_smul, Finsupp.smul_apply, coeffs_apply, h m m.2, Finsupp.single_apply]
    simp [Subtype.ext_iff, eq_comm]

/-- The basis of `W` that is dual to the coefficients at the orders in the list. -/
def reducedBasis (hW : ∀ F ∈ W, (∀ m : ℤ, m ≤ 0 → F.coeff m = 0) → F = 0) :
    Module.Basis (poleOrders W) k W :=
  .ofRepr (.ofBijective _ (bijective_coeffs hW))

/-- The members of the reduced basis. -/
theorem coeff_reducedBasis (hW : ∀ F ∈ W, (∀ m : ℤ, m ≤ 0 → F.coeff m = 0) → F = 0)
    (n m : poleOrders W) :
    (reducedBasis hW n : LaurentSeries k).coeff (-(m : ℕ)) = if m = n then 1 else 0 := by
  classical
  rw [← coeffs_apply, show coeffs W (reducedBasis hW n) = Finsupp.single n 1 from
    (reducedBasis hW).repr_self n, Finsupp.single_apply]
  simp [eq_comm]

/-- The members of the reduced basis have no terms below their order. -/
theorem coeff_reducedBasis_of_lt (hW : ∀ F ∈ W, (∀ m : ℤ, m ≤ 0 → F.coeff m = 0) → F = 0)
    (n : poleOrders W) {m : ℤ} (hm : m < -(n : ℕ)) :
    (reducedBasis hW n : LaurentSeries k).coeff m = 0 := by
  classical
  obtain ⟨F, hF, h0, h1⟩ := exists_reduced n.2
  rw [show reducedBasis hW n = ⟨F, hF⟩ from (bijective_coeffs hW).1 <| Finsupp.ext fun m => by
    rw [coeffs_apply, coeffs_apply, coeff_reducedBasis, h1 m m.2]
    simp [Subtype.ext_iff]]
  exact h0 m hm

end ComplementaryLemmas.PoleOrderBasis
