/-
The change of variable of formal Laurent series as the exponential of a vector field.
-/
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.LaurentSeries.ScaleVariable
import Mathlib.RingTheory.LaurentSeries

/-!
# Changes of variable of Laurent series

For a series `h` without terms of degree `≤ 0` the vector field `h · t d/dt` has an exponential,
an algebra endomorphism of the Laurent series which does not lower the order.  Together with the
scalings `t ↦ q t` these give every change of variable `t ↦ φ(t)` with `φ(0) = 0` and
`φ'(0) ≠ 0`, and such a change of variable is determined by the image of `t`.

## Main definitions

* `LaurentSeries.orderFrom`: the subspace of the series without terms below a degree.
* `LaurentSeries.vectorFieldExp`: the exponential of a vector field.

## Main results

* `LaurentSeries.algHom_ext_single`: a change of variable is determined by the image of `t`.
* `LaurentSeries.exists_vectorFieldExp_eq`: every `t + O(t²)` is the image of `t`.
* `LaurentSeries.exists_algHom_single_eq`: every `q t + O(t²)` with `q ≠ 0` is the image of `t`.
-/

open Finset HahnSeries

noncomputable section

namespace LaurentSeries

universe u

variable (k : Type u) [Field k]

/-- The subspace of the series with no term of degree below `M`. -/
def orderFrom (M : ℤ) : Submodule k (LaurentSeries k) where
  carrier := {f | ∀ n < M, f.coeff n = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg n hn := by simp [hf n hn, hg n hn]
  smul_mem' a f hf n hn := by simp [hf n hn]

variable {k}

/-- Membership in the series of order at least `M`. -/
theorem mem_orderFrom {M : ℤ} {f : LaurentSeries k} :
    f ∈ orderFrom k M ↔ ∀ n < M, f.coeff n = 0 := Iff.rfl

/-- The order bounds are antitone. -/
theorem orderFrom_anti {M N : ℤ} (h : M ≤ N) : orderFrom k N ≤ orderFrom k M :=
  fun _ hf n hn => hf n (hn.trans_le h)

/-- Every series has an order bound. -/
theorem exists_mem_orderFrom (f : LaurentSeries k) : ∃ M, f ∈ orderFrom k M :=
  ⟨f.order, fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

/-- A monomial has the order of its degree. -/
theorem single_mem_orderFrom {m : ℤ} (a : k) : single m a ∈ orderFrom k m :=
  fun _ hn => coeff_single_of_ne hn.ne

/-- The order of a product is at least the sum of the orders. -/
theorem mul_mem_orderFrom {M N : ℤ} {f g : LaurentSeries k} (hf : f ∈ orderFrom k M)
    (hg : g ∈ orderFrom k N) : f * g ∈ orderFrom k (M + N) := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.mp hij
  rcases lt_or_ge ij.1 M with h | h
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- A series is its part below `N` plus a series of order `N`. -/
theorem exists_sum_single_add {M N : ℤ} {f : LaurentSeries k} (hf : f ∈ orderFrom k M) :
    f - ∑ m ∈ Finset.Ico M N, f.coeff m • single m (1 : k) ∈ orderFrom k N := fun n hn => by
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    HahnSeries.coeff_single, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_Ico]
  rcases lt_or_ge n M with h | h
  · rw [hf n h, if_neg (by omega), sub_zero]
  · rw [if_pos ⟨h, hn⟩, sub_self]

/-- The power of the variable is a monomial. -/
theorem single_one_zpow (m : ℤ) : (single (1 : ℤ) (1 : k)) ^ m = single m 1 :=
  (RatFunc.single_zpow m).symm

/-- An algebra endomorphism which does not lower the order is determined by the image of the
variable. -/
theorem algHom_ext_single {σ τ : LaurentSeries k →ₐ[k] LaurentSeries k}
    (hσ : ∀ M, ∀ f ∈ orderFrom k M, σ f ∈ orderFrom k M)
    (hτ : ∀ M, ∀ f ∈ orderFrom k M, τ f ∈ orderFrom k M)
    (h : σ (single 1 1) = τ (single 1 1)) : σ = τ := by
  have hpow : ∀ m : ℤ, σ (single m 1) = τ (single m 1) := fun m => by
    rw [← single_one_zpow, map_zpow₀, map_zpow₀, h]
  refine AlgHom.ext fun f => HahnSeries.ext (funext fun n => ?_)
  obtain ⟨M, hM⟩ := exists_mem_orderFrom f
  have hr := exists_sum_single_add (N := n + 1) hM
  set p := ∑ m ∈ Finset.Ico M (n + 1), f.coeff m • single m (1 : k)
  have hp : σ p = τ p := by simp only [p, map_sum, map_smul, hpow]
  conv_lhs => rw [← sub_add_cancel f p, map_add, HahnSeries.coeff_add,
    hσ _ _ hr n (lt_add_one n), hp]
  conv_rhs => rw [← sub_add_cancel f p, map_add, HahnSeries.coeff_add,
    hτ _ _ hr n (lt_add_one n)]

/-! ### Scaling of the variable -/

/-- Scaling does not lower the order. -/
theorem scaleVariable_mem_orderFrom {q : k} (hq : q ≠ 0) {M : ℤ} {f : LaurentSeries k}
    (hf : f ∈ orderFrom k M) : scaleVariable hq f ∈ orderFrom k M := fun n hn => by
  rw [scaleVariable_coeff, hf n hn, mul_zero]

/-! ### Exponentials of vector fields -/

/-- The vector field `h · t d/dt`. -/
def vectorField (h : LaurentSeries k) : Module.End k (LaurentSeries k) :=
  (LinearMap.mul k (LaurentSeries k) h).comp (eulerDerivation k).toLinearMap

/-- The value of a vector field. -/
theorem vectorField_apply (h f : LaurentSeries k) :
    vectorField h f = h * eulerDerivation k f := rfl

/-- The Euler operator does not lower the order. -/
theorem eulerDerivation_mem_orderFrom {M : ℤ} {f : LaurentSeries k} (hf : f ∈ orderFrom k M) :
    eulerDerivation k f ∈ orderFrom k M := fun n hn => by
  show (n : k) * f.coeff n = 0
  rw [hf n hn, mul_zero]

/-- The Leibniz rule of a vector field. -/
theorem vectorField_mul (h f g : LaurentSeries k) :
    vectorField h (f * g) = vectorField h f * g + f * vectorField h g := by
  simp only [vectorField_apply, Derivation.leibniz, smul_eq_mul]
  ring

/-- A power of a vector field of order `1` raises the order by its exponent. -/
theorem vectorField_pow_mem_orderFrom {h : LaurentSeries k} (hh : h ∈ orderFrom k 1) {M : ℤ}
    {f : LaurentSeries k} (hf : f ∈ orderFrom k M) :
    ∀ i : ℕ, (vectorField h ^ i) f ∈ orderFrom k (M + i) := by
  intro i
  induction i with
  | zero => simpa using hf
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, vectorField_apply]
    have := mul_mem_orderFrom hh (eulerDerivation_mem_orderFrom ih)
    rwa [show M + ((i + 1 : ℕ) : ℤ) = 1 + (M + i) by push_cast; ring]

variable [CharZero k]

/-- The coefficient of the exponential of a vector field. -/
def vectorFieldExpCoeff (h f : LaurentSeries k) (n : ℤ) : k :=
  ∑ᶠ i : ℕ, (i.factorial : k)⁻¹ * ((vectorField h ^ i) f).coeff n

omit [CharZero k] in
/-- The coefficient of the exponential is that of a long enough truncation. -/
theorem vectorFieldExpCoeff_eq {h f : LaurentSeries k} (hh : h ∈ orderFrom k 1) {M n : ℤ}
    (hf : f ∈ orderFrom k M) {I : ℕ} (hI : n < M + I) :
    vectorFieldExpCoeff h f n = (Module.End.truncExp (vectorField h) I f).coeff n := by
  rw [Module.End.truncExp_apply, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ fun i hi => Finset.mem_range.2 ?_
  refine lt_of_not_ge fun hIi => hi ?_
  simp [vectorField_pow_mem_orderFrom hh hf i n (by omega)]

/-- The exponential of a vector field of order `1`, on series. -/
def vectorFieldExpSeries {h : LaurentSeries k} (hh : h ∈ orderFrom k 1) (f : LaurentSeries k) :
    LaurentSeries k :=
  HahnSeries.ofSuppBddBelow (vectorFieldExpCoeff h f) ⟨f.order, fun n hn => by
    by_contra hlt
    push Not at hlt
    refine hn ?_
    rw [vectorFieldExpCoeff_eq hh (M := f.order) (I := 0)
      (fun _ hm => HahnSeries.coeff_eq_zero_of_lt_order hm) (by simpa using hlt)]
    simp [Module.End.truncExp]⟩

omit [CharZero k] in
/-- The exponential is a truncation up to high order. -/
theorem vectorFieldExpSeries_sub_mem {h f : LaurentSeries k} (hh : h ∈ orderFrom k 1) {M : ℤ}
    (hf : f ∈ orderFrom k M) (I : ℕ) :
    vectorFieldExpSeries hh f - Module.End.truncExp (vectorField h) I f ∈
      orderFrom k (M + I) := fun n hn => by
  rw [HahnSeries.coeff_sub]
  exact sub_eq_zero.2 (vectorFieldExpCoeff_eq hh hf hn)

omit [CharZero k] in
/-- A truncated exponential does not lower the order. -/
theorem truncExp_vectorField_mem {h f : LaurentSeries k} (hh : h ∈ orderFrom k 1) {M : ℤ}
    (hf : f ∈ orderFrom k M) (I : ℕ) :
    Module.End.truncExp (vectorField h) I f ∈ orderFrom k M := by
  rw [Module.End.truncExp_apply]
  exact sum_mem fun i _ => Submodule.smul_mem _ _
    (orderFrom_anti (by omega) (vectorField_pow_mem_orderFrom hh hf i))

/-- The exponential of a vector field of order `1`, an algebra endomorphism. -/
def vectorFieldExp {h : LaurentSeries k} (hh : h ∈ orderFrom k 1) :
    LaurentSeries k →ₐ[k] LaurentSeries k := by
  have hone : ∀ i : ℕ, i ≠ 0 → (vectorField h ^ i) (1 : LaurentSeries k) = 0 := fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [pow_succ, Module.End.mul_apply, vectorField_apply, Derivation.map_one_eq_zero, mul_zero,
      map_zero]
  refine AlgHom.ofLinearMap
    { toFun := vectorFieldExpSeries hh
      map_add' := fun f g => HahnSeries.ext (funext fun n => ?_)
      map_smul' := fun a f => HahnSeries.ext (funext fun n => ?_) } ?_ ?_
  · obtain ⟨M₁, h₁⟩ := exists_mem_orderFrom f
    obtain ⟨M₂, h₂⟩ := exists_mem_orderFrom g
    set M := min M₁ M₂
    have hI : n < M + ((n - M).toNat + 1 : ℕ) := by omega
    show vectorFieldExpCoeff h (f + g) n = vectorFieldExpCoeff h f n + vectorFieldExpCoeff h g n
    rw [vectorFieldExpCoeff_eq hh (add_mem (orderFrom_anti (min_le_left _ _) h₁)
        (orderFrom_anti (min_le_right _ _) h₂)) hI,
      vectorFieldExpCoeff_eq hh (orderFrom_anti (min_le_left _ _) h₁) hI,
      vectorFieldExpCoeff_eq hh (orderFrom_anti (min_le_right _ _) h₂) hI, map_add,
      HahnSeries.coeff_add]
  · obtain ⟨M, hM⟩ := exists_mem_orderFrom f
    have hI : n < M + ((n - M).toNat + 1 : ℕ) := by omega
    show vectorFieldExpCoeff h (a • f) n = a • vectorFieldExpCoeff h f n
    rw [vectorFieldExpCoeff_eq hh (Submodule.smul_mem _ a hM) hI,
      vectorFieldExpCoeff_eq hh hM hI, map_smul, HahnSeries.coeff_smul]
  · refine HahnSeries.ext (funext fun n => ?_)
    show vectorFieldExpCoeff h 1 n = _
    rw [vectorFieldExpCoeff, finsum_eq_single _ 0 fun i hi => by simp [hone i hi]]
    simp
  · intro f g
    refine HahnSeries.ext (funext fun n => ?_)
    obtain ⟨M, hM⟩ := exists_mem_orderFrom f
    obtain ⟨N, hN⟩ := exists_mem_orderFrom g
    set I := (n - (M + N)).toNat + 1
    set D := vectorField h
    have hI : n < M + N + I := by omega
    have h1 := Module.End.truncExp_bilin_sub_mem (LinearMap.mul k (LaurentSeries k))
      (DA := D) (DV := D) (DW := D) (fun a v => vectorField_mul h a v) f g
      (orderFrom k (M + N + I)) I fun i j hij =>
        orderFrom_anti (by omega) (mul_mem_orderFrom (vectorField_pow_mem_orderFrom hh hM i)
          (vectorField_pow_mem_orderFrom hh hN j))
    have h2 : vectorFieldExpSeries hh f * vectorFieldExpSeries hh g -
        Module.End.truncExp D I f * Module.End.truncExp D I g ∈ orderFrom k (M + N + I) := by
      rw [show ∀ a b c d : LaurentSeries k, a * b - c * d = (a - c) * b + c * (b - d) by
        intros; ring]
      have hEg : vectorFieldExpSeries hh g ∈ orderFrom k N := by
        simpa [Module.End.truncExp] using vectorFieldExpSeries_sub_mem hh hN 0
      exact add_mem
        (orderFrom_anti (by omega) (mul_mem_orderFrom (vectorFieldExpSeries_sub_mem hh hM I) hEg))
        (orderFrom_anti (by omega) (mul_mem_orderFrom (truncExp_vectorField_mem hh hM I)
          (vectorFieldExpSeries_sub_mem hh hN I)))
    have h3 := vectorFieldExpSeries_sub_mem hh (mul_mem_orderFrom hM hN) I
    have := sub_mem (sub_mem h3 h2) h1
    have := this n hI
    simp only [LinearMap.mul_apply', HahnSeries.coeff_sub] at this
    show (vectorFieldExpSeries hh (f * g)).coeff n =
      (vectorFieldExpSeries hh f * vectorFieldExpSeries hh g).coeff n
    linear_combination this

/-- The exponential is a truncation up to high order. -/
theorem vectorFieldExp_sub_mem {h f : LaurentSeries k} (hh : h ∈ orderFrom k 1) {M : ℤ}
    (hf : f ∈ orderFrom k M) (I : ℕ) :
    vectorFieldExp hh f - Module.End.truncExp (vectorField h) I f ∈ orderFrom k (M + I) :=
  vectorFieldExpSeries_sub_mem hh hf I

/-- The exponential does not lower the order. -/
theorem vectorFieldExp_mem_orderFrom {h f : LaurentSeries k} (hh : h ∈ orderFrom k 1) {M : ℤ}
    (hf : f ∈ orderFrom k M) : vectorFieldExp hh f ∈ orderFrom k M := by
  simpa [Module.End.truncExp] using vectorFieldExp_sub_mem hh hf 0

/-- Changing the vector field in degree `N` and above changes the image of the variable in degree
`N + 1` by the change of the vector field, and not below. -/
theorem coeff_vectorFieldExp_single_sub {h h' : LaurentSeries k} (hh : h ∈ orderFrom k 1)
    (hh' : h' ∈ orderFrom k 1) {N : ℕ} (hN : h' - h ∈ orderFrom k N) {n : ℤ} (hn : n ≤ N + 1) :
    (vectorFieldExp hh' (single 1 1)).coeff n - (vectorFieldExp hh (single 1 1)).coeff n =
      if n = (N : ℤ) + 1 then (h' - h).coeff N else 0 := by
  set t : LaurentSeries k := single 1 1
  have ht : t ∈ orderFrom k 1 := single_mem_orderFrom 1
  have hEt : eulerDerivation k t = t := HahnSeries.ext (funext fun m => by
    show (m : k) * _ = _
    rcases eq_or_ne m 1 with rfl | h
    · simp
    · simp [t, coeff_single_of_ne h])
  have hpow : ∀ i : ℕ, (vectorField h' ^ i) t - (vectorField h ^ i) t ∈
      orderFrom k ((N : ℤ) + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, vectorField_apply,
        vectorField_apply, show ∀ a b : LaurentSeries k,
          h' * eulerDerivation k a - h * eulerDerivation k b =
            (h' - h) * eulerDerivation k a + h * eulerDerivation k (a - b) by
          intros; rw [map_sub]; ring]
      refine add_mem (orderFrom_anti ?_ (mul_mem_orderFrom hN
        (eulerDerivation_mem_orderFrom (vectorField_pow_mem_orderFrom hh' ht i))))
        (orderFrom_anti ?_ (mul_mem_orderFrom hh (eulerDerivation_mem_orderFrom ih))) <;> omega
  have e : ∀ {g : LaurentSeries k} (hg : g ∈ orderFrom k 1),
      (vectorFieldExp hg t).coeff n =
        ∑ i ∈ range (N + 1), (i.factorial : k)⁻¹ * ((vectorField g ^ i) t).coeff n := by
    intro g hg
    show vectorFieldExpCoeff g t n = _
    rw [vectorFieldExpCoeff_eq hg ht (I := N + 1) (by omega), Module.End.truncExp_apply,
      HahnSeries.coeff_sum]
    simp
  rw [e hh', e hh, ← Finset.sum_sub_distrib]
  rcases N with _ | N
  · rw [Finset.sum_range_one]
    have h0 : (h' - h).coeff 0 = 0 := by simp [hh' 0 one_pos, hh 0 one_pos]
    simp [h0]
  · rw [Finset.sum_eq_single 1 (fun i _ hi => ?_) (by simp)]
    · simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one, vectorField_apply,
        hEt, t, ← HahnSeries.coeff_sub, ← sub_mul]
      rw [show n = (n - 1) + 1 by ring, HahnSeries.coeff_mul_single_add, mul_one]
      split_ifs with h
      · rw [show n - 1 = ((N + 1 : ℕ) : ℤ) by omega]
      · exact hN _ (by omega)
    · rcases Nat.lt_or_ge i 1 with h | h
      · obtain rfl : i = 0 := by omega
        simp
      · have := hpow i n (by omega)
        rw [HahnSeries.coeff_sub] at this
        rw [← mul_sub, this, mul_zero]

/-- Every series `t + O(t²)` is the image of the variable under the exponential of a vector
field. -/
theorem exists_vectorFieldExp_eq {φ : LaurentSeries k} (hφ : φ ∈ orderFrom k 1)
    (h1 : φ.coeff 1 = 1) :
    ∃ (h : LaurentSeries k) (hh : h ∈ orderFrom k 1), vectorFieldExp hh (single 1 1) = φ := by
  let next : (n : ℕ) → orderFrom k 1 → orderFrom k 1 := fun n h =>
    ⟨h + single ((n : ℤ) + 1) (φ.coeff (n + 2) - (vectorFieldExp h.2 (single 1 1)).coeff (n + 2)),
      add_mem h.2 (orderFrom_anti (by omega) (single_mem_orderFrom _))⟩
  let a : ℕ → orderFrom k 1 := Nat.rec 0 next
  have hstep : ∀ n : ℕ, (a (n + 1)).1 - (a n).1 ∈ orderFrom k ((n : ℤ) + 1) := fun n => by
    simp only [a, next, add_sub_cancel_left]
    exact single_mem_orderFrom _
  have hgood : ∀ N : ℕ, ∀ n : ℤ, n ≤ N + 1 →
      (vectorFieldExp (a N).2 (single 1 1)).coeff n = φ.coeff n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have h0 : vectorFieldExp (a 0).2 (single (1 : ℤ) (1 : k)) = single 1 1 := by
        refine HahnSeries.ext (funext fun m => ?_)
        show vectorFieldExpCoeff (0 : LaurentSeries k) _ m = _
        rw [vectorFieldExpCoeff, finsum_eq_single _ 0 fun i hi => by
          have : vectorField (0 : LaurentSeries k) = 0 := LinearMap.ext fun f => zero_mul _
          simp [this, zero_pow hi]]
        simp
      rw [h0]
      rcases lt_or_eq_of_le (show n ≤ 1 by simpa using hn) with h | rfl
      · rw [coeff_single_of_ne h.ne, hφ n h]
      · simp [h1]
    | succ N ih =>
      intro n hn
      have h := coeff_vectorFieldExp_single_sub (a N).2 (a (N + 1)).2 (N := N + 1)
        (by push_cast; exact hstep N) (n := n) hn
      rw [sub_eq_iff_eq_add] at h
      rw [h]
      split_ifs with hn'
      · rw [hn', show (((N + 1 : ℕ) : ℤ) + 1) = (N : ℤ) + 2 by push_cast; ring]
        simp [a, next]
      · rw [zero_add, ih n (by push_cast at hn hn' ⊢; omega)]
  have hmono : ∀ {N N' : ℕ}, N ≤ N' →
      (a N').1 - (a N).1 ∈ orderFrom k ((N : ℤ) + 1) := fun {N N'} h => by
    induction h with
    | refl => simp
    | @step m h ih =>
      rw [← sub_add_sub_cancel (a (m + 1)).1 (a m).1 (a N).1]
      refine add_mem (orderFrom_anti ?_ (hstep m)) ih
      have : N ≤ m := h
      omega
  let h : LaurentSeries k := HahnSeries.ofSuppBddBelow
    (fun n => (a n.toNat).1.coeff n)
    ⟨1, fun n hn => le_of_not_gt fun hlt => hn ((a n.toNat).2 n hlt)⟩
  have hh : h ∈ orderFrom k 1 := fun n hn => (a n.toNat).2 n hn
  refine ⟨h, hh, HahnSeries.ext (funext fun n => ?_)⟩
  set N := n.toNat
  have hN : h - (a N).1 ∈ orderFrom k ((N : ℤ) + 1) := fun m hm => by
    rw [HahnSeries.coeff_sub]
    have h' := hmono (show m.toNat ≤ N by omega) m
    rw [HahnSeries.coeff_sub] at h'
    show (a m.toNat).1.coeff m - _ = 0
    rcases lt_or_ge m 0 with hneg | hpos
    · rw [(a m.toNat).2 m (by omega), (a N).2 m (by omega), sub_zero]
    · rw [← neg_sub, h' (by omega), neg_zero]
  have hc := coeff_vectorFieldExp_single_sub (a N).2 hh (N := N + 1)
    (by push_cast; exact hN) (n := n) (by omega)
  rw [if_neg (by omega), sub_eq_zero] at hc
  rw [hc, hgood N n (by omega)]

/-- Every series `q t + O(t²)` with `q ≠ 0` is the image of the variable under an algebra
endomorphism which does not lower the order. -/
theorem exists_algHom_single_eq {φ : LaurentSeries k} (hφ : φ ∈ orderFrom k 1)
    (h1 : φ.coeff 1 ≠ 0) :
    ∃ σ : LaurentSeries k →ₐ[k] LaurentSeries k,
      (∀ M, ∀ f ∈ orderFrom k M, σ f ∈ orderFrom k M) ∧ σ (single 1 1) = φ := by
  set q := φ.coeff 1
  obtain ⟨h, hh, he⟩ := exists_vectorFieldExp_eq (φ := q⁻¹ • φ) (Submodule.smul_mem _ _ hφ)
    (by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ h1])
  refine ⟨(vectorFieldExp hh).comp (scaleVariable h1),
    fun M f hf => vectorFieldExp_mem_orderFrom hh (scaleVariable_mem_orderFrom h1 hf), ?_⟩
  rw [AlgHom.comp_apply, scaleVariable_single, zpow_one, mul_one,
    show single (1 : ℤ) q = q • single (1 : ℤ) (1 : k) from HahnSeries.ext (funext fun n => by
      rw [HahnSeries.coeff_smul, coeff_single, coeff_single, smul_eq_mul, mul_ite, mul_one,
        mul_zero]), map_smul, he, smul_smul, mul_inv_cancel₀ h1, one_smul]

end LaurentSeries
