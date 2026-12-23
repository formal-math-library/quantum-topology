/-
The weight of the orders of a tuple of residues.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Basis
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Lagrange

/-!
# The weight of a set of residues

The sum over the orders of distinct coordinates of `∏ (x_a - t x_b) / (x_a - x_b)`, `a < b`, does
not depend on the coordinates.  So the weight of a set of residues is a constant times a product
of symmetric factors of the pairs.

## Main definitions

* `DAHA.TypeA.upperFactors`, `DAHA.TypeA.lowerFactors`: `∏ (1 - q^(d+m))` and `∏ (1 - q^(d-m))`
  over `0 ≤ m < β`.
* `DAHA.TypeA.symmetricFactor`: the symmetric factor `q^(-β d)` times both.

## Main results

* `DAHA.TypeA.exists_sum_perm_prod_div`: the sum over the orders.
* `DAHA.TypeA.setWeight_eq_sum_perm`: the weight of a set as a sum over the orders of one point.
* `DAHA.TypeA.exists_setWeight_eq`: the weight of a set as a product.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n M β : ℕ} {q v : Kˣ}

/-! ### Factors -/

/-- The product `∏ (1 - q^(d+m))` over `0 ≤ m < β`. -/
def upperFactors (q : Kˣ) (β : ℕ) (d : ℤ) : K :=
  ∏ m ∈ range β, (1 - ((q ^ (d + m) : Kˣ) : K))

/-- The product `∏ (1 - q^(d-m))` over `0 ≤ m < β`. -/
def lowerFactors (q : Kˣ) (β : ℕ) (d : ℤ) : K :=
  ∏ m ∈ range β, (1 - ((q ^ (d - m) : Kˣ) : K))

/-- The factor `q^(-β d) ∏ (1 - q^(d+m)) (1 - q^(d-m))`, invariant under `d ↦ -d`. -/
def symmetricFactor (q : Kˣ) (β : ℕ) (d : ℤ) : K :=
  ((q ^ (-(β : ℤ) * d) : Kˣ) : K) * (upperFactors q β d * lowerFactors q β d)

/-- The step of the upper product. -/
theorem upperFactors_add_one (q : Kˣ) (β : ℕ) (d : ℤ) :
    upperFactors q β (d + 1) * (1 - ((q ^ d : Kˣ) : K)) =
      upperFactors q β d * (1 - ((q ^ (d + β) : Kˣ) : K)) := by
  induction β with
  | zero => simp [upperFactors]
  | succ β ih =>
    rw [upperFactors, prod_range_succ, ← upperFactors, mul_right_comm, ih, upperFactors,
      upperFactors, prod_range_succ, Nat.cast_succ, ← add_assoc, add_right_comm d 1]

/-- The symmetric factor is symmetric. -/
theorem symmetricFactor_neg (q : Kˣ) (β : ℕ) (d : ℤ) :
    symmetricFactor q β (-d) = symmetricFactor q β d := by
  induction β with
  | zero => simp [symmetricFactor, upperFactors, lowerFactors]
  | succ β ih =>
    have hstep : ∀ e : ℤ, symmetricFactor q (β + 1) e = symmetricFactor q β e *
        (((q ^ (-e) : Kˣ) : K) * ((1 - ((q ^ (e + β) : Kˣ) : K)) *
          (1 - ((q ^ (e - β) : Kˣ) : K)))) := fun e => by
      simp only [symmetricFactor, upperFactors, lowerFactors, prod_range_succ, Nat.cast_succ,
        neg_add, add_mul, neg_one_mul, zpow_add, Units.val_mul]
      ring
    rw [hstep, hstep, ih]
    congr 1
    simp only [sub_eq_add_neg, neg_neg, zpow_add, Units.val_mul, zpow_neg]
    have h1 : ((q ^ d)⁻¹ : Kˣ).val * ((q ^ d : Kˣ) : K) = 1 := Units.inv_mul _
    have h2 : ((q ^ (β : ℤ))⁻¹ : Kˣ).val * ((q ^ (β : ℤ) : Kˣ) : K) = 1 := Units.inv_mul _
    linear_combination (((q ^ (β : ℤ) : Kˣ) : K) * ((q ^ (β : ℤ))⁻¹ : Kˣ).val *
        (((q ^ d)⁻¹ : Kˣ).val - ((q ^ d : Kˣ) : K))) * h1 +
      (((q ^ d)⁻¹ : Kˣ).val - ((q ^ d : Kˣ) : K)) * h2

/-- The factor of two coordinates is the symmetric one times a ratio. -/
theorem pairWeight_mul_eq (q : Kˣ) (β : ℕ) (d : ℤ) :
    pairWeight q β d * (1 - ((q ^ d : Kˣ) : K)) =
      symmetricFactor q β d * (1 - ((q ^ (d + β) : Kˣ) : K)) := by
  have h : ∏ j ∈ range (2 * β), (1 - ((q ^ (d - β + 1 + j) : Kˣ) : K)) =
      lowerFactors q β d * upperFactors q β (d + 1) := by
    rw [two_mul, prod_range_add, lowerFactors, upperFactors,
      ← prod_range_reflect (fun m => 1 - ((q ^ (d - m) : Kˣ) : K)) β]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [Nat.cast_sub (show j ≤ β - 1 by omega), Nat.cast_sub (show 1 ≤ β by omega)]
      congr 3
      push_cast
      ring
    · refine prod_congr rfl fun j _ => ?_
      congr 3
      push_cast
      ring
  rw [pairWeight, h, symmetricFactor]
  linear_combination ((q ^ (-(β : ℤ) * d) : Kˣ) : K) * lowerFactors q β d *
    upperFactors_add_one q β d

/-- A primitive root has no smaller exponent. -/
theorem one_sub_zpow_ne_zero (hq : IsPrimitiveRoot q M) {d : ℤ} (h0 : 0 < d) (hM : d < M) :
    (1 : K) - ((q ^ d : Kˣ) : K) ≠ 0 := fun h => by
  rw [sub_eq_zero, eq_comm, Units.val_eq_one, hq.zpow_eq_one_iff_dvd] at h
  have := Int.le_of_dvd h0 h
  omega

/-- The upper product is not zero inside the period. -/
theorem upperFactors_ne_zero (hq : IsPrimitiveRoot q M) {d : ℤ} (h0 : (β : ℤ) ≤ d)
    (hM : d + β ≤ M) : upperFactors q β d ≠ 0 :=
  prod_ne_zero_iff.2 fun m hm => by
    rw [mem_range] at hm
    exact one_sub_zpow_ne_zero hq (by omega) (by omega)

/-- The lower product is not zero inside the period. -/
theorem lowerFactors_ne_zero (hq : IsPrimitiveRoot q M) {d : ℤ} (h0 : (β : ℤ) ≤ d)
    (hM : d + β ≤ M) : lowerFactors q β d ≠ 0 :=
  prod_ne_zero_iff.2 fun m hm => by
    rw [mem_range] at hm
    exact one_sub_zpow_ne_zero hq (by omega) (by omega)

/-! ### The sum over the orders -/

/-- The Lagrange identity. -/
theorem sum_prod_sub_mul_div {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (t : K) :
    (1 - t) * ∑ i, ∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j) =
      1 - t ^ Fintype.card ι := by
  set P : Polynomial K := ∏ j, (Polynomial.X - Polynomial.C (t * x j)) with hP
  set w : Option ι → K := fun o => o.elim 0 x
  have hw : Function.Injective w := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (hx0 b)
    · exact absurd h (hx0 a)
    · exact congrArg some (hx h)
  have hdeg : P.degree = (Fintype.card ι : ℕ) := by
    simp [hP, Polynomial.degree_prod, -map_mul]
  have h := Lagrange.leadingCoeff_eq_sum (s := (univ : Finset (Option ι))) (v := w) hw.injOn
    (P := P) (by rw [hdeg, card_univ, Fintype.card_option]; push_cast; rfl)
  rw [Polynomial.Monic.leadingCoeff
    (Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _),
    Fintype.sum_option] at h
  have hnone : (univ : Finset (Option ι)).erase none = univ.map Function.Embedding.some := by
    ext (_ | a) <;> simp
  have hsome : ∀ i, (univ : Finset (Option ι)).erase (some i) =
      insert none ((univ.erase i).map Function.Embedding.some) := fun i => by
    ext (_ | a) <;> simp
  have h0 : Polynomial.eval (w none) P / ∏ o ∈ univ.erase none, (w none - w o) =
      t ^ Fintype.card ι := by
    rw [hnone, prod_map, hP, Polynomial.eval_prod, ← prod_div_distrib, ← card_univ,
      ← prod_const]
    refine prod_congr rfl fun j _ => ?_
    simp only [w, Option.elim_none, Function.Embedding.some_apply, Option.elim_some,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_div_neg_eq,
      mul_div_assoc, div_self (hx0 j), mul_one]
  have h1 : ∀ i, Polynomial.eval (w (some i)) P / ∏ o ∈ univ.erase (some i), (w (some i) - w o) =
      (1 - t) * ∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j) := fun i => by
    rw [hsome, prod_insert (by simp), prod_map, hP, Polynomial.eval_prod,
      ← mul_prod_erase univ _ (mem_univ i), mul_div_mul_comm, ← prod_div_distrib]
    congr 1
    · simp only [w, Option.elim_none, Option.elim_some, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_zero]
      rw [show x i - t * x i = (1 - t) * x i by ring, mul_div_assoc, div_self (hx0 i), mul_one]
    · refine prod_congr rfl fun j _ => ?_
      simp [w]
  rw [h0, sum_congr rfl fun i _ => h1 i, ← mul_sum] at h
  linear_combination -h

/-- A product over the pairs `a < b` of `0, …, n + 1` splits off the pairs of `0`. -/
theorem prod_indexPairs_succ (f : Fin (n + 2) → Fin (n + 2) → K) :
    ∏ x ∈ indexPairs (n + 1), f x.1 x.2 =
      (∏ b : Fin (n + 1), f 0 b.succ) * ∏ x ∈ indexPairs n, f x.1.succ x.2.succ := by
  have key : ∀ (m : ℕ) (g : Fin (m + 1) → Fin (m + 1) → K),
      ∏ x ∈ indexPairs m, g x.1 x.2 = ∏ a, ∏ b, if a < b then g a b else 1 := fun m g => by
    rw [indexPairs, prod_filter, ← univ_product_univ, prod_product]
  rw [key (n + 1) f, key n fun a b => f a.succ b.succ, Fin.prod_univ_succ]
  congr 1
  · simp [Fin.prod_univ_succ]
  · refine prod_congr rfl fun a _ => ?_
    simp [Fin.prod_univ_succ, Fin.succ_lt_succ_iff]

/-- **The sum over the orders does not depend on the coordinates.** -/
theorem exists_sum_perm_prod_div {t : K} (ht : t ≠ 1) (n : ℕ) :
    ∃ C : K, ∀ x : Fin (n + 1) → K, Function.Injective x → (∀ i, x i ≠ 0) →
      ∑ σ : Equiv.Perm (Fin (n + 1)), ∏ ab ∈ indexPairs n,
        (x (σ ab.1) - t * x (σ ab.2)) / (x (σ ab.1) - x (σ ab.2)) = C := by
  induction n with
  | zero =>
    refine ⟨1, fun x _ _ => ?_⟩
    have : indexPairs 0 = ∅ := filter_false_of_mem fun ab _ => by
      have := ab.1.2; have := ab.2.2; rw [Fin.lt_def]; omega
    simp [this]
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(1 - t ^ (n + 2)) / (1 - t) * C, fun x hx hx0 => ?_⟩
    set s : Equiv.Perm (Fin (n + 2)) → K := fun σ => ∏ ab ∈ indexPairs (n + 1),
      (x (σ ab.1) - t * x (σ ab.2)) / (x (σ ab.1) - x (σ ab.2))
    set R : Fin (n + 2) → K := fun i => ∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j)
    have hsplit : ∀ (i : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 1))),
        s (Equiv.Perm.decomposeFin.symm (i, σ)) = R i * ∏ ab ∈ indexPairs n,
          (x (Equiv.swap 0 i (σ ab.1).succ) - t * x (Equiv.swap 0 i (σ ab.2).succ)) /
            (x (Equiv.swap 0 i (σ ab.1).succ) - x (Equiv.swap 0 i (σ ab.2).succ)) := fun i σ => by
      simp only [s]
      rw [prod_indexPairs_succ fun a b =>
        (x (Equiv.Perm.decomposeFin.symm (i, σ) a) - t * x (Equiv.Perm.decomposeFin.symm (i, σ) b)) /
          (x (Equiv.Perm.decomposeFin.symm (i, σ) a) - x (Equiv.Perm.decomposeFin.symm (i, σ) b))]
      simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
      congr 1
      rw [Equiv.prod_comp σ fun b =>
        (x i - t * x (Equiv.swap 0 i b.succ)) / (x i - x (Equiv.swap 0 i b.succ))]
      refine prod_bij' (fun b _ => Equiv.swap 0 i b.succ)
        (fun j hj => (Equiv.swap 0 i j).pred fun h => (mem_erase.1 hj).1 (by
          rw [← Equiv.swap_apply_self 0 i j, h, Equiv.swap_apply_left]))
        (fun b _ => mem_erase.2 ⟨fun h => Fin.succ_ne_zero b (by
          rw [← Equiv.swap_apply_self 0 i b.succ, h, Equiv.swap_apply_right]), mem_univ _⟩)
        (fun j hj => mem_univ _) (fun b _ => by simp) (fun j hj => by simp) (fun b _ => rfl)
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm s, Fintype.sum_prod_type]
    simp only [hsplit, ← mul_sum]
    rw [sum_congr rfl fun i _ => congrArg (R i * ·) (hC (fun b => x (Equiv.swap 0 i b.succ))
      (hx.comp ((Equiv.injective _).comp (Fin.succ_injective _))) fun b => hx0 _), ← sum_mul,
      eq_div_iff (sub_ne_zero.2 (Ne.symm ht)) |>.2
        (by rw [mul_comm, sum_prod_sub_mul_div hx hx0 t, Fintype.card_fin] :
          (∑ i, R i) * (1 - t) = 1 - t ^ (n + 2))]

/-! ### The weight of a set -/

/-- Residues of an admissible point differ by at least `β` in both directions. -/
theorem IsAdmissiblePoint.le_val_sub {p : Fin (n + 1) → ZMod M} [NeZero M]
    (hp : IsAdmissiblePoint β p) {a b : Fin (n + 1)} (hab : a ≠ b) : β ≤ (p b - p a).val := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact (hp a b h).1
  · obtain ⟨h1, h2⟩ := hp b a h
    rcases eq_or_ne (p a - p b) 0 with h0 | h0
    · rw [h0, ZMod.val_zero] at h1
      omega
    · rw [show p b - p a = -(p a - p b) by ring, ZMod.neg_val, if_neg h0]
      omega

/-- The factor of two residues at distance `β` in the wrong direction is zero. -/
theorem pairWeight_eq_zero (hq : q ^ M = 1) (hβ : 0 < β) (hM : β ≤ M) :
    pairWeight q β ((M - β : ℕ) : ℤ) = (0 : K) := by
  refine mul_eq_zero_of_right _ (prod_eq_zero (i := 2 * β - 1) (mem_range.2 (by omega)) ?_)
  rw [show ((M - β : ℕ) : ℤ) - β + 1 + ((2 * β - 1 : ℕ) : ℤ) = (M : ℤ) by omega, zpow_natCast, hq,
    Units.val_one, sub_self]

open Classical in
/-- **The weight of a set is the sum over the orders of one of its points.** -/
theorem setWeight_eq_sum_perm [NeZero M] (hq : q ^ M = 1) (hβ : 0 < β) (hM : β < M)
    {p : Fin (n + 1) → ZMod M} (hp : ∀ a b, a ≠ b → β ≤ (p b - p a).val) :
    setWeight q β n (univ.image p) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), pointWeight q β (p ∘ σ) := by
  have hinj : Function.Injective p := fun a b h => by
    by_contra hne
    have := hp a b hne
    rw [h, sub_self, ZMod.val_zero] at this
    omega
  rw [← sum_image (f := pointWeight q β) (g := fun σ : Equiv.Perm (Fin (n + 1)) => p ∘ ⇑σ)
    fun σ _ τ _ h => Equiv.ext fun a => hinj (congrFun h a)]
  refine sum_subset (fun p' hp' => ?_) fun p' hp' hnot => ?_
  · obtain ⟨-, hadm, himage⟩ := mem_filter.1 hp'
    obtain ⟨σ, rfl⟩ := exists_perm_of_image_eq (hadm.injective hβ) himage
    exact mem_image_of_mem _ (mem_univ σ)
  · obtain ⟨σ, -, rfl⟩ := mem_image.1 hp'
    have himage : univ.image (p ∘ σ) = univ.image p := by
      rw [← image_image, image_univ_of_surjective σ.surjective]
    obtain ⟨a, b, hab, hbad⟩ : ∃ a b, a < b ∧ M ≤ (p (σ b) - p (σ a)).val + β := by
      by_contra hall
      push Not at hall
      exact hnot (mem_filter.2 ⟨mem_univ _, fun a b hab =>
        ⟨hp _ _ fun h => hab.ne (σ.injective h), hall a b hab⟩, himage⟩)
    refine prod_eq_zero (i := (a, b)) (by simp [indexPairs, hab]) ?_
    simp only [Function.comp_apply]
    have hne : p (σ b) - p (σ a) ≠ 0 := sub_ne_zero.2 fun h => hab.ne' (σ.injective (hinj h))
    have hrev := hp (σ b) (σ a) fun h => hab.ne' (σ.injective h)
    rw [show p (σ a) - p (σ b) = -(p (σ b) - p (σ a)) by ring, ZMod.neg_val, if_neg hne] at hrev
    have hlt := ZMod.val_lt (p (σ b) - p (σ a))
    rw [show (p (σ b) - p (σ a)).val = M - β by omega]
    exact pairWeight_eq_zero hq hβ hM.le

/-- A symmetric product over the pairs does not depend on the order. -/
theorem prod_indexPairs_comp_perm (f : Fin (n + 1) → Fin (n + 1) → K)
    (hf : ∀ a b, f a b = f b a) (σ : Equiv.Perm (Fin (n + 1))) :
    ∏ x ∈ indexPairs n, f (σ x.1) (σ x.2) = ∏ x ∈ indexPairs n, f x.1 x.2 := by
  refine prod_nbij' (fun x => (min (σ x.1) (σ x.2), max (σ x.1) (σ x.2)))
    (fun x => (min (σ.symm x.1) (σ.symm x.2), max (σ.symm x.1) (σ.symm x.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hx
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hx ⊢
    exact min_lt_max.2 fun h => hx.ne (σ.injective h)
  · rintro ⟨a, b⟩ hx
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hx ⊢
    exact min_lt_max.2 fun h => hx.ne (σ.symm.injective h)
  · rintro ⟨a, b⟩ hx
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hx
    rcases le_total (σ a) (σ b) with h | h <;> simp [h, hx.le]
  · rintro ⟨a, b⟩ hx
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hx
    rcases le_total (σ.symm a) (σ.symm b) with h | h <;> simp [h, hx.le]
  · rintro ⟨a, b⟩ -
    rcases le_total (σ a) (σ b) with h | h <;> simp [h, hf (σ a) (σ b)]

/-- **The weight of a set as a product over the pairs of one of its points**, up to a constant
that does not depend on the set. -/
theorem exists_setWeight_eq [NeZero M] (hq : IsPrimitiveRoot q M) (hβ : 0 < β) (hM : β < M)
    (n : ℕ) :
    ∃ C : K, ∀ z : Fin (n + 1) → ℤ,
      (∀ a b, a ≠ b → β ≤ ((z b : ZMod M) - (z a : ZMod M)).val) →
      setWeight q β n (univ.image fun j => (z j : ZMod M)) =
        C * ∏ x ∈ indexPairs n, symmetricFactor q β (z x.2 - z x.1) := by
  have ht : ((q ^ (β : ℤ) : Kˣ) : K) ≠ 1 := fun h =>
    one_sub_zpow_ne_zero hq (d := β) (by omega) (by omega) (by rw [h, sub_self])
  obtain ⟨C, hC⟩ := exists_sum_perm_prod_div ht n
  refine ⟨C, fun z hz => ?_⟩
  set X : Fin (n + 1) → K := fun j => ((q ^ z j : Kˣ) : K) with hX
  have hXinj : Function.Injective X := fun a b h => by
    by_contra hne
    have hab := hz a b hne
    have h1 := Units.ext h
    rw [← pow_val_eq_zpow hq.pow_eq_one, ← pow_val_eq_zpow hq.pow_eq_one] at h1
    rw [ZMod.val_injective M (hq.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h1), sub_self,
      ZMod.val_zero] at hab
    omega
  rw [setWeight_eq_sum_perm hq.pow_eq_one hβ hM hz,
    ← hC X hXinj fun j => Units.ne_zero _, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [← prod_indexPairs_comp_perm (fun a b => symmetricFactor q β (z b - z a))
    (fun a b => by rw [← symmetricFactor_neg, neg_sub]) σ, pointWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun x hx => ?_
  have hne : X (σ x.1) ≠ X (σ x.2) := fun h =>
    ((mem_filter.1 hx).2).ne (σ.injective (hXinj h))
  have hsplit : X (σ x.2) = X (σ x.1) * ((q ^ (z (σ x.2) - z (σ x.1)) : Kˣ) : K) := by
    simp only [hX]
    rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
  simp only [Function.comp_apply]
  rw [← Int.cast_sub, pairWeight_val hq.pow_eq_one, div_mul_eq_mul_div,
    eq_div_iff (sub_ne_zero.2 hne), hsplit]
  have h := pairWeight_mul_eq q β (z (σ x.2) - z (σ x.1))
  rw [zpow_add (q) (z (σ x.2) - z (σ x.1)) (β : ℤ), Units.val_mul] at h
  linear_combination X (σ x.1) * h

end DAHA.TypeA

end
