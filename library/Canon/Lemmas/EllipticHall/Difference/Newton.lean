/-
Newton's recursion for the vectors one step off the horizontal axis.
-/
import Canon.Lemmas.EllipticHall.Difference.Vacuum

/-!
# Newton's recursion on the vacuum

For `u, e = ± 1` and `d = u e` the series `1 - κ ∑ op (u m, e) vac X^m`, `κ = (s^d - s^(-d)) s^(d
N)`,
is the vacuum times `∏ (1 - s^d z^u X) / (1 - s^(-d) z^u X)`.  Its logarithmic derivative gives a
recursion in the power sums.

## Main results

* `EllipticHall.Difference.newton_vacuum`: the recursion.
-/

noncomputable section

namespace EllipticHall.Difference

open AddMonoidAlgebra Finset PowerSeries

variable {L : Type*} [Field L] (s : Lˣ) {N : ℕ}

/-- A natural power of an integral power of a unit. -/
theorem coe_zpow_pow (a : ℤ) (k : ℕ) :
    ((s ^ a : Lˣ) : L) ^ k = ((s ^ (a * k) : Lˣ) : L) := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

/-- The series `a X + a² X² + ⋯`. -/
def geo {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun m => if m = 0 then 0 else a ^ m

/-- The geometric series times its denominator. -/
theorem one_sub_mul_geo {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * geo a = PowerSeries.C a * PowerSeries.X := by
  ext m
  cases m with
  | zero => simp [geo, sub_mul]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    cases m with
    | zero => simp [geo]
    | succ k => simp [geo, pow_succ']

/-- The monomial `z_i^u`. -/
def mono (i : Fin N) (u : ℤ) : AddMonoidAlgebra L (Fin N → ℤ) :=
  single (Pi.single i u) 1

/-- The product `∏ (1 - γ z_i^u X)`. -/
def genProd (γ : L) (u : ℤ) : PowerSeries (AddMonoidAlgebra L (Fin N → ℤ)) :=
  ∏ i, (1 - PowerSeries.C (γ • mono i u) * PowerSeries.X)

/-- The sum of the geometric series of `γ z_i^u`. -/
def genSum (γ : L) (u : ℤ) : PowerSeries (AddMonoidAlgebra L (Fin N → ℤ)) :=
  ∑ i, geo (γ • mono i u)

/-- The powers of a monomial `z_i^u`. -/
theorem mono_pow (i : Fin N) (u : ℤ) (k : ℕ) : (mono i u : AddMonoidAlgebra L _) ^ k =
    mono i (u * k) := by
  rw [mono, mono, single_pow, one_pow]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [mul_comm]
  · simp [Pi.single_eq_of_ne h]

/-- A product of monomials of different variables. -/
theorem prod_mono (u : ℤ) (t : Finset (Fin N)) :
    ∏ i ∈ t, (mono i u : AddMonoidAlgebra L _) = monomialOn u t := by
  induction t using Finset.induction_on with
  | empty => simp [monomialOn, AddMonoidAlgebra.one_def]; rfl
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, ih, mono, monomialOn, monomialOn, single_mul_single, one_mul]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp [hi]
    · simp [h]

/-- A product of some of the factors, expanded over the subsets. -/
theorem prod_one_sub_eq (γ : L) (u : ℤ) (S : Finset (Fin N)) :
    ∏ i ∈ S, (1 - PowerSeries.C (γ • mono i u) * PowerSeries.X) =
      ∑ t ∈ S.powerset, PowerSeries.C ((-γ) ^ t.card • monomialOn u t) *
        (PowerSeries.X : PowerSeries (AddMonoidAlgebra L (Fin N → ℤ))) ^ t.card := by
  have h : ∀ i : Fin N, (1 - PowerSeries.C (γ • (mono i u : AddMonoidAlgebra L _)) *
      PowerSeries.X) =
      1 + PowerSeries.C ((-γ) • (mono i u : AddMonoidAlgebra L _)) * PowerSeries.X := fun i => by
    rw [neg_smul, map_neg]; ring
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, prod_mono, map_pow]

/-- The logarithmic derivative of the product. -/
theorem X_mul_derivative_genProd (γ : L) (u : ℤ) :
    PowerSeries.X * PowerSeries.derivative _ (genProd (N := N) γ u) =
      -(genProd γ u * genSum γ u) := by
  rw [genProd, genSum]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, PowerSeries.derivative_X,
      PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul]
    linear_combination (1 - PowerSeries.C (γ • mono i u) * PowerSeries.X) * ih +
      (∏ j ∈ t, (1 - PowerSeries.C (γ • mono j u) * PowerSeries.X)) *
        one_sub_mul_geo (γ • (mono i u : AddMonoidAlgebra L (Fin N → ℤ)))

/-- The constant coefficient of the product. -/
theorem constantCoeff_genProd (γ : L) (u : ℤ) :
    PowerSeries.constantCoeff (genProd (N := N) γ u) = 1 := by
  simp [genProd]

/-- The coefficients of the sum of geometric series are the power sums. -/
theorem coeff_genSum (γ : L) (u : ℤ) (k : ℕ) :
    PowerSeries.coeff k (genSum γ u) =
      if k = 0 then 0 else γ ^ k • (psum (u * k) : AddMonoidAlgebra L (Fin N → ℤ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [genSum, geo]
  · simp only [genSum, map_sum, geo, PowerSeries.coeff_mk, if_neg hk, smul_pow, mono_pow, psum,
      Finset.smul_sum]
    rfl

/-- The vector `(u m, e)` at one variable, split into a monomial and a vertical operator. -/
theorem shift_single_split (i : Fin N) (u e : ℤ) (m : ℕ) (F : AddMonoidAlgebra L (Fin N → ℤ)) :
    shift s (Pi.single i (u * m, e)) F =
      (((s ^ (-(u * e)) : Lˣ) : L) • mono i u) ^ m * shift s (Pi.single i ((0 : ℤ), e)) F := by
  have h := LinearMap.congr_fun (shift_mul s (Pi.single i ((u * (m : ℤ), (0 : ℤ))))
    (Pi.single i ((0 : ℤ), e))) F
  rw [Module.End.mul_apply, shift_single_axis, pairing_single, if_pos rfl, ← Pi.single_add,
    LinearMap.smul_apply, show (u * (m : ℤ), (0 : ℤ)) + (0, e) = (u * (m : ℤ), e) by simp] at h
  rw [smul_pow, mono_pow, smul_mul_assoc, mono, h, smul_smul,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add,
    show -(u * e) * (m : ℤ) + det (u * (m : ℤ), 0) (0, e) = 0 by simp [det]; ring,
    zpow_zero, Units.val_one, one_smul]

/-- The series `κ ∑ op (u m, e) vac X^m`. -/
def offAxisSeries (u e : ℤ) : PowerSeries (AddMonoidAlgebra L (Fin N → ℤ)) :=
  PowerSeries.mk fun m => if m = 0 then 0 else
    (qDiff s (u * e) * ((s ^ (u * e * N) : Lˣ) : L)) • op s (u * m, e) (vacuum L N)

/-- The balanced geometric sum of the hook lemma. -/
theorem qDiff_mul_geomSum (d : ℤ) (r : ℕ) :
    qDiff s d * ((s ^ (d * N) : Lˣ) : L) * ((s ^ (-d) : Lˣ) : L) ^ r *
        (∑ k ∈ Finset.range r, ((s ^ (-d * ((N : ℤ) - 1 - 2 * k)) : Lˣ) : L)) =
      ((s ^ d : Lˣ) : L) ^ r - ((s ^ (-d) : Lˣ) : L) ^ r := by
  rw [Finset.mul_sum]
  have h : ∀ k : ℕ, qDiff s d * ((s ^ (d * N) : Lˣ) : L) * ((s ^ (-d) : Lˣ) : L) ^ r *
      ((s ^ (-d * ((N : ℤ) - 1 - 2 * k)) : Lˣ) : L) =
      ((s ^ (d * (2 * ((k + 1 : ℕ) : ℤ) - r)) : Lˣ) : L) -
        ((s ^ (d * (2 * (k : ℤ) - r)) : Lˣ) : L) := by
    intro k
    simp only [qDiff, sub_mul, coe_zpow_pow, ← Units.val_mul, ← zpow_add]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl fun k _ => h k,
    Finset.sum_range_sub fun k : ℕ => ((s ^ (d * (2 * (k : ℤ) - r)) : Lˣ) : L)]
  simp only [coe_zpow_pow]
  push_cast
  ring_nf

/-- **The series times the denominator.** -/
theorem offAxisSeries_mul_genProd [CharZero L] {u e : ℤ} (hu : u = 1 ∨ u = -1) :
    offAxisSeries (N := N) s u e * genProd ((s ^ (-(u * e)) : Lˣ) : L) u =
      (genProd ((s ^ (-(u * e)) : Lˣ) : L) u - genProd ((s ^ (u * e) : Lˣ) : L) u) *
        PowerSeries.C (vacuum L N) := by
  set α : L := ((s ^ (-(u * e)) : Lˣ) : L)
  set β : L := ((s ^ (u * e) : Lˣ) : L)
  set κ : L := qDiff s (u * e) * ((s ^ (u * e * N) : Lˣ) : L)
  set D : Fin N → AddMonoidAlgebra L (Fin N → ℤ) :=
    fun i => shift s (Pi.single i ((0 : ℤ), e)) (vacuum L N)
  have hser : offAxisSeries (N := N) s u e =
      ∑ i, PowerSeries.C (κ • D i) * geo (α • mono i u) := by
    ext m : 1
    rcases eq_or_ne m 0 with rfl | hm
    · simp [offAxisSeries, geo]
    · simp only [offAxisSeries, PowerSeries.coeff_mk, if_neg hm, map_sum, PowerSeries.coeff_C_mul,
        geo, op, LinearMap.sum_apply, shift_single_split, Finset.smul_sum, smul_mul_assoc]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm _ (shift s (Pi.single i ((0 : ℤ), e)) _)]
  set f : Finset (Fin N) → PowerSeries (AddMonoidAlgebra L (Fin N → ℤ)) := fun t =>
    PowerSeries.C ((-α) ^ t.card • monomialOn u t) * PowerSeries.X ^ t.card
  have hone : ∀ i, geo (α • (mono i u : AddMonoidAlgebra L (Fin N → ℤ))) * genProd α u =
      -∑ t ∈ Finset.univ.filter (fun t : Finset (Fin N) => i ∈ t), f t := by
    intro i
    rw [genProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc,
      mul_comm (geo _), one_sub_mul_geo]
    have h1 : ∏ j ∈ Finset.univ.erase i, (1 - PowerSeries.C (α • (mono j u :
        AddMonoidAlgebra L (Fin N → ℤ))) * PowerSeries.X) =
        ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin N) => ¬ i ∈ t), f t := by
      rw [prod_one_sub_eq]
      exact Finset.sum_congr (by ext t; simp [Finset.subset_erase]) fun t _ => rfl
    have h2 := prod_one_sub_eq α u (Finset.univ : Finset (Fin N))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Finset.powerset_univ,
      ← Finset.sum_filter_add_sum_filter_not _ (fun t : Finset (Fin N) => i ∈ t), sub_mul,
      one_mul] at h2
    linear_combination h1 - h2
  rw [hser, Finset.sum_mul]
  simp_rw [mul_assoc, hone, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_filter]
  rw [Finset.sum_comm, genProd, genProd, prod_one_sub_eq, prod_one_sub_eq, Finset.powerset_univ]
  ext r : 1
  simp only [← Finset.sum_filter, map_neg, map_sum, f, ← mul_assoc, ← map_mul,
    PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mul_C, map_sub]
  simp only [Finset.sum_filter, ← Finset.sum_neg_distrib, Finset.sum_mul, ite_mul, zero_mul,
    sub_mul, ← Finset.sum_sub_distrib]
  have hL : ∀ t : Finset (Fin N),
      (∑ i, -if i ∈ t then if r = t.card then κ • D i * ((-α) ^ t.card • monomialOn u t) else 0
        else 0) =
      if r = t.card then -((κ * (-α) ^ r) • (monomialOn u t * ∑ i ∈ t, D i)) else 0 := by
    intro t
    rcases eq_or_ne r t.card with rfl | h
    · simp only [if_true, Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.mul_sum,
        Finset.smul_sum]
      exact congrArg Neg.neg (Finset.sum_congr (Finset.filter_univ_mem t) fun i _ => by
        rw [smul_mul_smul_comm, mul_comm (D i)])
    · simp [h]
  rw [Finset.sum_congr rfl fun t _ => by rw [hL t]]
  rw [Finset.sum_sub_distrib]
  simp only [← Finset.sum_filter, Finset.sum_neg_distrib]
  have hset : Finset.univ.filter (fun t : Finset (Fin N) => r = t.card) =
      Finset.powersetCard r Finset.univ := by ext t; simp [eq_comm]
  rw [hset, ← Finset.smul_sum, sum_monomialOn_shift_vacuum s hu, smul_smul, ← neg_smul,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_powersetCard.1 ht).2, smul_mul_assoc, smul_mul_assoc, ← sub_smul]
  congr 1
  rw [neg_pow α, neg_pow β]
  linear_combination -(-1 : L) ^ r * qDiff_mul_geomSum s (N := N) (u * e) r

/-- **Newton's recursion.** -/
theorem newton_vacuum [CharZero L] {u e : ℤ} (hu : u = 1 ∨ u = -1) {m : ℕ} (hm : 0 < m) :
    ((m : L) * (qDiff s (u * e) * ((s ^ (u * e * N) : Lˣ) : L))) •
        op s (u * m, e) (vacuum L N) =
      qDiff s (u * e * m) • op s (u * m, 0) (vacuum L N) -
        ∑ k ∈ Finset.Ico 1 m,
          (qDiff s (u * e) * ((s ^ (u * e * N) : Lˣ) : L) * qDiff s (u * e * k)) •
            op s (u * k, 0) (op s (u * ((m - k : ℕ) : ℤ), e) (vacuum L N)) := by
  set α : L := ((s ^ (-(u * e)) : Lˣ) : L)
  set β : L := ((s ^ (u * e) : Lˣ) : L)
  set κ : L := qDiff s (u * e) * ((s ^ (u * e * N) : Lˣ) : L)
  set W := PowerSeries.C (vacuum L N) - offAxisSeries (N := N) s u e
  have hW : W * genProd α u = genProd β u * PowerSeries.C (vacuum L N) := by
    linear_combination -(offAxisSeries_mul_genProd s (N := N) (e := e) hu)
  have hu1 : IsUnit (genProd (N := N) α u) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [constantCoeff_genProd]; exact isUnit_one)
  have hD : PowerSeries.X * PowerSeries.derivative _ W = W * (genSum α u - genSum β u) := by
    refine hu1.mul_right_cancel ?_
    have h := congrArg (fun F => PowerSeries.X * PowerSeries.derivative _ F) hW
    simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C, mul_zero, zero_add,
      mul_add] at h
    linear_combination h - W * X_mul_derivative_genProd (N := N) α u +
      PowerSeries.C (vacuum L N) * X_mul_derivative_genProd (N := N) β u + genSum β u * hW
  have h := congrArg (PowerSeries.coeff m) hD
  have hq : ∀ k : ℕ, α ^ k - β ^ k = -qDiff s (u * e * k) := fun k => by
    simp only [α, β, qDiff, coe_zpow_pow, neg_sub, neg_mul]
  have hS : ∀ k : ℕ, k ≠ 0 → PowerSeries.coeff k (genSum (N := N) α u - genSum β u) =
      -(qDiff s (u * e * k) • psum (u * k)) := fun k hk => by
    rw [map_sub, coeff_genSum, coeff_genSum, if_neg hk, if_neg hk, ← sub_smul, hq, neg_smul]
  have hS0 : PowerSeries.coeff 0 (genSum (N := N) α u - genSum β u) = 0 := by
    rw [map_sub, coeff_genSum, coeff_genSum, if_pos rfl, if_pos rfl, sub_self]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hW1 : ∀ k, k < n + 1 → PowerSeries.coeff (n + 1 - k) W =
      -(κ • op s (u * ((n + 1 - k : ℕ) : ℤ), e) (vacuum L N)) := fun k hk => by
    simp [W, offAxisSeries, PowerSeries.coeff_C, show n + 1 - k ≠ 0 by omega, κ]
  have hW0 : PowerSeries.coeff 0 W = vacuum L N := by
    simp [W, offAxisSeries]
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm W,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h
  simp only [Nat.sub_self, hS0, zero_mul, zero_add, hW0, hS (n + 1) (Nat.succ_ne_zero n)] at h
  have hn : PowerSeries.coeff (n + 1) W = -(κ • op s (u * ((n + 1 : ℕ) : ℤ), e) (vacuum L N)) := by
    simpa using hW1 0 (Nat.succ_pos n)
  rw [hn, neg_mul, neg_mul, smul_mul_assoc, smul_mul_assoc, ← op_axis s,
    Finset.sum_congr rfl fun k hk => by
      rw [hS k (by have := (Finset.mem_Ico.1 hk).1; omega),
        hW1 k (Finset.mem_Ico.1 hk).2, neg_mul_neg, smul_mul_smul_comm, ← op_axis s]] at h
  rw [← Nat.cast_succ, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul L, smul_smul] at h
  have h' := congrArg Neg.neg h
  rw [neg_neg, neg_add, neg_neg] at h'
  rw [show ((n + 1 : ℕ) : L) * κ = κ * ((n.succ : ℕ) : L) from mul_comm _ _, h', add_comm,
    ← sub_eq_add_neg]
  simp only [mul_comm (qDiff s _) κ]

end EllipticHall.Difference
