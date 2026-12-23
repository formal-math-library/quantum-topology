/-
The completion of the skein of skein-valued curve counts.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Coefficients
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The completed skein

The curves of one class with boundary on a Lagrangian can bound infinitely many links, finitely many
up to each power of `z`.  Their count is an element of the `z`-adic completion of the skein.

## Main definitions

* `SkeinCount.orderSubgroup F N`: the elements of the skein of order at least `N` in `z`.
* `SkeinCount.CompletedSkein F`: the completed skein, a module over the coefficients.
* `SkeinCount.CompletedSkein.of`: the linear map from the skein to its completion.
-/

noncomputable section

namespace SkeinCount

open Homfly
open scoped LaurentPolynomial LaurentSeries

/-- The elements of **order at least `N`** in `z`, a step of the filtration of the skein by the
powers of `z`: the sums of framed links with coefficients in `z ^ N ℚ[a^±][[z]]`.

See more: standard textbooks -/
def orderSubgroup (F : Set ℂ) (N : ℤ) : AddSubgroup (CountSkein F) :=
  .closure {y | ∃ (L : ClosedLink F) (r : ℚ[T;T⁻¹]⸨X⸩),
    (∀ n < N, r.coeff n = 0) ∧ y = r • linkClass L}

theorem orderSubgroup_antitone (F : Set ℂ) : Antitone (orderSubgroup F) := fun _ _ h =>
  AddSubgroup.closure_mono fun _ ⟨L, r, hr, hy⟩ => ⟨L, r, fun n hn => hr n (hn.trans_le h), hy⟩

variable {F : Set ℂ} {M N K : ℤ} {r s : ℚ[T;T⁻¹]⸨X⸩} {y : CountSkein F}

/-- The orders of two coefficients add up in their product. -/
theorem coeff_mul_eq_zero (hr : ∀ n < M, r.coeff n = 0) (hs : ∀ n < N, s.coeff n = 0) :
    ∀ n < M + N, (r * s).coeff n = 0 := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp := (Finset.mem_antidiagonal.1 hp).2.2
  rcases lt_or_ge p.1 M with h | h
  · rw [hr _ h, zero_mul]
  · rw [hs _ (by omega), mul_zero]

/-- The coefficient `r` has the order `r.order`. -/
theorem coeff_eq_zero_of_lt (r : ℚ[T;T⁻¹]⸨X⸩) : ∀ n < r.order, r.coeff n = 0 :=
  fun _ => HahnSeries.coeff_eq_zero_of_lt_order

/-- The orders of a coefficient and an element of the skein add up in their product. -/
theorem smul_mem_orderSubgroup (hr : ∀ n < M, r.coeff n = 0) (hy : y ∈ orderSubgroup F N) :
    r • y ∈ orderSubgroup F (M + N) := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨L, s, hs, rfl⟩ := hy
    rw [smul_smul]
    exact AddSubgroup.subset_closure ⟨L, r * s, coeff_mul_eq_zero hr hs, rfl⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | neg a _ ha => rw [smul_neg]; exact neg_mem ha

/-- The inverse limit of the quotients of the skein by the subgroups of order at least `N`. -/
def orderLimit (F : Set ℂ) : AddSubgroup (∀ N : ℤ, CountSkein F ⧸ orderSubgroup F N) where
  carrier := {x | ∀ M N, M ≤ N → ∀ y : CountSkein F, x N = y → x M = y}
  zero_mem' _ _ h y hy := ((QuotientAddGroup.eq_zero_iff y).2
    (orderSubgroup_antitone F h ((QuotientAddGroup.eq_zero_iff y).1 hy.symm))).symm
  add_mem' {x x'} hx hx' M N h y hy := by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (x N)
    rw [Pi.add_apply, hx M N h a ha.symm, hx' M N h (y - a) (by
      rw [QuotientAddGroup.mk_sub, ← hy, ha, Pi.add_apply, add_sub_cancel_left]),
      QuotientAddGroup.mk_sub, add_sub_cancel]
  neg_mem' {x} hx M N h y hy := by
    rw [Pi.neg_apply, hx M N h (-y) (by rw [QuotientAddGroup.mk_neg, ← hy, Pi.neg_apply, neg_neg]),
      QuotientAddGroup.mk_neg, neg_neg]

variable {x : orderLimit F}

/-- The classes of one element of the skein are compatible. -/
theorem const_mem (y : CountSkein F) :
    (fun _ => y : ∀ N, CountSkein F ⧸ orderSubgroup F N) ∈ orderLimit F := fun _ _ h _ hy =>
  QuotientAddGroup.eq.2 (orderSubgroup_antitone F h (QuotientAddGroup.eq.1 hy))

/-- The product with a representative does not depend on the latter. -/
theorem mk_smul_out_eq (hr : ∀ n < M, r.coeff n = 0) (h : x.1 K = (y : CountSkein F))
    (hN : N ≤ M + K) : ((r • (x.1 (N - r.order)).out : CountSkein F) :
      CountSkein F ⧸ orderSubgroup F N) = (r • y : CountSkein F) := by
  obtain rfl | hr0 := eq_or_ne r 0
  · rw [zero_smul, zero_smul]
  have hM : M ≤ r.order := not_lt.1 fun h => hr0 (HahnSeries.coeff_order_eq_zero.1 (hr _ h))
  have h1 := (QuotientAddGroup.out_eq' _).trans (x.2 (N - r.order) K (by omega) y h)
  have h2 := smul_mem_orderSubgroup (coeff_eq_zero_of_lt r) (QuotientAddGroup.eq.1 h1)
  rw [add_sub_cancel, smul_add, smul_neg] at h2
  exact QuotientAddGroup.eq.2 h2

/-- The products with representatives are compatible. -/
theorem smul_out_mem (r : ℚ[T;T⁻¹]⸨X⸩) (x : orderLimit F) :
    (fun N => ((r • (x.1 (N - r.order)).out : CountSkein F) : CountSkein F ⧸ orderSubgroup F N)) ∈
      orderLimit F := fun M N h y hy => by
  beta_reduce at hy ⊢
  rw [mk_smul_out_eq (coeff_eq_zero_of_lt r)
    (QuotientAddGroup.out_eq' (x.1 (N - r.order))).symm (by omega)]
  exact QuotientAddGroup.eq.2 (orderSubgroup_antitone F h (QuotientAddGroup.eq.1 hy))

/-- Multiplication by a coefficient `r` of order `k`: the class of `x` modulo `z ^ (N - k)` gives
that of `r • x` modulo `z ^ N`. -/
instance : SMul ℚ[T;T⁻¹]⸨X⸩ (orderLimit F) where
  smul r x := ⟨fun N => (r • (x.1 (N - r.order)).out : CountSkein F), smul_out_mem r x⟩

/-- The class of a product modulo a power of `z`. -/
theorem smul_apply_eq (hr : ∀ n < M, r.coeff n = 0) (h : x.1 K = (y : CountSkein F))
    (hN : N ≤ M + K) : (r • x).1 N = (r • y : CountSkein F) :=
  mk_smul_out_eq hr h hN

instance : Module ℚ[T;T⁻¹]⸨X⸩ (orderLimit F) where
  one_smul x := Subtype.ext <| funext fun N => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 N)
    refine (smul_apply_eq (M := 0) (fun n hn => ?_) hy.symm (by omega)).trans ?_
    · rw [HahnSeries.coeff_one, if_neg hn.ne]
    · rw [one_smul, hy]
  mul_smul r s x := Subtype.ext <| funext fun N => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 (N - r.order - s.order))
    refine (smul_apply_eq (coeff_mul_eq_zero (coeff_eq_zero_of_lt r) (coeff_eq_zero_of_lt s))
      hy.symm (by omega)).trans ?_
    rw [mul_smul]
    exact (smul_apply_eq (coeff_eq_zero_of_lt r) (smul_apply_eq (N := N - r.order)
      (coeff_eq_zero_of_lt s) hy.symm (by omega)) (by omega)).symm
  smul_zero r := Subtype.ext <| funext fun N => by
    refine (smul_apply_eq (coeff_eq_zero_of_lt r) (K := N - r.order) (y := 0) rfl
      (by omega)).trans ?_
    rw [smul_zero]
    rfl
  smul_add r x x' := Subtype.ext <| funext fun N => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 (N - r.order))
    obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (x'.1 (N - r.order))
    have hN : N ≤ r.order + (N - r.order) := by rw [add_sub_cancel]
    refine (smul_apply_eq (coeff_eq_zero_of_lt r) (y := y + y')
      (congrArg₂ (· + ·) hy hy').symm hN).trans ?_
    rw [smul_add]
    exact (congrArg₂ (· + ·) (smul_apply_eq (coeff_eq_zero_of_lt r) hy.symm hN)
      (smul_apply_eq (coeff_eq_zero_of_lt r) hy'.symm hN)).symm
  add_smul r s x := Subtype.ext <| funext fun N => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 (N - min r.order s.order))
    have hr : ∀ n < min r.order s.order, r.coeff n = 0 := fun n hn =>
      coeff_eq_zero_of_lt r n (hn.trans_le (min_le_left _ _))
    have hs : ∀ n < min r.order s.order, s.coeff n = 0 := fun n hn =>
      coeff_eq_zero_of_lt s n (hn.trans_le (min_le_right _ _))
    have hN : N ≤ min r.order s.order + (N - min r.order s.order) := by rw [add_sub_cancel]
    refine (smul_apply_eq (fun n hn => ?_) hy.symm hN).trans ?_
    · rw [HahnSeries.coeff_add, hr n hn, hs n hn, add_zero]
    · rw [add_smul]
      exact (congrArg₂ (· + ·) (smul_apply_eq hr hy.symm hN)
        (smul_apply_eq hs hy.symm hN)).symm
  zero_smul x := Subtype.ext <| funext fun N => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 N)
    refine (smul_apply_eq (M := 0) (fun _ _ => rfl) hy.symm (by omega)).trans ?_
    rw [zero_smul]
    rfl

/-- The **completed skein** of `F × ℝ`: the completion of the skein for the filtration by the order
in `z`, the inverse limit of its quotients by the subgroups of order at least `N`. Its elements are
the series `∑ z ^ n x_n`, bounded below, in which each `x_n` is a combination of framed links over
`ℚ[a^±]`.

See more: standard textbooks -/
abbrev CompletedSkein (F : Set ℂ) : ModuleCat ℚ[T;T⁻¹]⸨X⸩ :=
  .of _ (orderLimit F)

/-- The map of the skein to its completion, linear over the coefficients.

See more: standard textbooks -/
def CompletedSkein.of : CountSkein F →ₗ[ℚ[T;T⁻¹]⸨X⸩] CompletedSkein F where
  toFun y := ⟨fun _ => y, const_mem y⟩
  map_add' _ _ := rfl
  map_smul' r _ := Subtype.ext <| funext fun N =>
    (smul_apply_eq (coeff_eq_zero_of_lt r) (K := N - r.order) rfl (by omega)).symm

end SkeinCount
