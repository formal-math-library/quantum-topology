/-
The vacuum vector of the difference operators of the quantum torus.
-/
import Canon.Lemmas.EllipticHall.Difference.Model
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The vacuum of the difference operators

The vertical operators act diagonally on monomials, so the Vandermonde product is an eigenvector
of all of them.  The horizontal operators multiply by power sums.  The image of the Vandermonde
product under the operator of `(± m, ± 1)` satisfies Newton's recursion of the series
`∏ (1 - s^d z t) / (1 - s^(-d) z t)` in the power sums.

## Main definitions

* `EllipticHall.Difference.eigen`: the eigenvalue of a vertical operator at a monomial.
* `EllipticHall.Difference.quantumCount`: the sum of `N` balanced powers of `s^n`.
* `EllipticHall.Difference.evaluation`: the value at the principal point, over the Vandermonde one.

## Main results

* `EllipticHall.Difference.op_vertical_vacuum`: the vacuum eigenvalues.
* `EllipticHall.Difference.evaluation_prod_vacuum`: the values of products of power sums.
* `EllipticHall.Difference.newton_vacuum`: the recursion.
-/

noncomputable section

namespace EllipticHall.Difference

open AddMonoidAlgebra Finset

variable {L : Type*} [Field L] (s : Lˣ) {N : ℕ}

/-- The eigenvalue of the operator of `(0, n)` at the monomial of exponents `a`. -/
def eigen (n : ℤ) (a : Fin N → ℤ) : L :=
  ∑ i, ((s ^ (-(n * (2 * a i - ((N : ℤ) - 1)))) : Lˣ) : L)

/-- The eigenvalue `s^(n (N - 1)) + s^(n (N - 3)) + ⋯ + s^(- n (N - 1))` of the vacuum. -/
def quantumCount (N : ℕ) (n : ℤ) : L :=
  ∑ k ∈ Finset.range N, ((s ^ (n * ((N : ℤ) - 1 - 2 * k)) : Lˣ) : L)

/-- The weight of a vector at one variable. -/
theorem weight_single (i : Fin N) (x : ℤ × ℤ) (a : Fin N → ℤ) :
    weight (Pi.single i x) a = -(x.2 * (2 * a i + x.1 - ((N : ℤ) - 1))) := by
  rw [weight, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The first coordinates of a vector at one variable. -/
theorem fst_single (i : Fin N) (x : ℤ × ℤ) :
    (fun j => ((Pi.single i x : Fin N → ℤ × ℤ) j).1) = Pi.single i x.1 := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

/-- A horizontal vector at one variable multiplies by a monomial. -/
theorem shift_single_axis (i : Fin N) (m : ℤ) (F : AddMonoidAlgebra L (Fin N → ℤ)) :
    shift s (Pi.single i (m, 0)) F = single (Pi.single i m) 1 * F := by
  refine LinearMap.congr_fun (hom_ext (g := LinearMap.mulLeft L
    (single (Pi.single i m) (1 : L) : AddMonoidAlgebra L (Fin N → ℤ))) fun a c => ?_) F
  rw [shift_single, weight_single, fst_single, LinearMap.mulLeft_apply, single_mul_single,
    add_comm]
  simp

/-- The power sum `z₁^m + ⋯ + z_N^m`. -/
def psum (m : ℤ) : AddMonoidAlgebra L (Fin N → ℤ) :=
  ∑ i, single (Pi.single i m) 1

/-- A horizontal operator multiplies by a power sum. -/
theorem op_axis (m : ℤ) (F : AddMonoidAlgebra L (Fin N → ℤ)) :
    op s (m, 0) F = psum m * F := by
  simp [op, psum, shift_single_axis, Finset.sum_mul, LinearMap.sum_apply]

/-- A word of horizontal operators multiplies by a product of power sums. -/
theorem prod_op_axis (l : List ℤ) (F : AddMonoidAlgebra L (Fin N → ℤ)) :
    ((l.map fun m => op s (m, 0)).prod : Module.End L _) F = (l.map psum).prod * F := by
  induction l with
  | nil => simp
  | cons m l ih => simp [op_axis, ih, mul_assoc]

/-- The coefficients of the image under a vertical operator. -/
theorem coeff_op_vertical (n : ℤ) (F : AddMonoidAlgebra L (Fin N → ℤ)) (a : Fin N → ℤ) :
    (op s (0, n) F).coeff a = eigen s n a * F.coeff a := by
  simp only [op, LinearMap.sum_apply, coeff_sum, Finsupp.finsetSum_apply, coeff_shift, fst_single,
    Pi.single_zero, sub_zero, weight_single, add_zero, eigen, Finset.sum_mul]

/-- The coefficients of the image under a word of vertical operators. -/
theorem coeff_prod_op_vertical (l : List ℤ) (F : AddMonoidAlgebra L (Fin N → ℤ))
    (a : Fin N → ℤ) :
    (((l.map fun n => op s (0, n)).prod : Module.End L _) F).coeff a =
      (l.map fun n => eigen s n a).prod * F.coeff a := by
  induction l with
  | nil => simp
  | cons n l ih => simp [coeff_op_vertical, ih, mul_assoc]

/-- The eigenvalue at the exponents of the vacuum. -/
theorem eigen_rho (n : ℤ) : eigen s n (rho N) = quantumCount s N n := by
  rw [eigen, quantumCount, ← Fin.sum_univ_eq_sum_range
    (fun k : ℕ => ((s ^ (n * ((N : ℤ) - 1 - 2 * k)) : Lˣ) : L)), ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  congr 2
  simp only [rho, Fin.revPerm_apply, Fin.val_rev]
  push_cast [Nat.cast_sub (show (i : ℕ) + 1 ≤ N by omega)]
  ring

/-- The closed form of the vacuum eigenvalue. -/
theorem qDiff_mul_quantumCount (n : ℤ) :
    qDiff s n * quantumCount s N n = qDiff s (n * N) := by
  have h1 : ∀ k : ℕ, qDiff s n * ((s ^ (n * ((N : ℤ) - 1 - 2 * k)) : Lˣ) : L) =
      ((s ^ (n * ((N : ℤ) - 2 * k)) : Lˣ) : L) -
        ((s ^ (n * ((N : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))) : Lˣ) : L) := by
    intro k
    rw [qDiff, sub_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    push_cast
    ring_nf
  rw [quantumCount, Finset.mul_sum, Finset.sum_congr rfl fun k _ => h1 k,
    Finset.sum_range_sub' fun k : ℕ => ((s ^ (n * ((N : ℤ) - 2 * k)) : Lˣ) : L), qDiff]
  ring_nf

/-- **The vacuum is an eigenvector of the vertical operators.** -/
theorem op_vertical_vacuum [CharZero L] (n : ℤ) :
    op s (0, n) (vacuum L N) = quantumCount s N n • vacuum L N := by
  refine IsAlternating.ext (isAlternating_vacuum.map fun σ => permute_op s σ _) (fun σ => ?_)
    fun a ha => ?_
  · rw [map_smul, isAlternating_vacuum σ, smul_comm]
  · rw [coeff_op_vertical, coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_vacuum ha]
    split_ifs with h
    · rw [h, eigen_rho]
    · simp

/-- The value at the principal point `z_i = s^(N + 1 - 2 i)`. -/
def pointEval : AddMonoidAlgebra L (Fin N → ℤ) →ₐ[L] L :=
  AddMonoidAlgebra.lift L L (Fin N → ℤ)
    { toFun := fun a =>
        ((s ^ (∑ i : Fin N, ((N : ℤ) - 1 - 2 * (i : ℕ)) * a.toAdd i) : Lˣ) : L)
      map_one' := by simp
      map_mul' := fun a b => by
        simp [mul_add, Finset.sum_add_distrib, zpow_add] }

/-- The value of a monomial at the principal point. -/
theorem pointEval_single (a : Fin N → ℤ) (c : L) :
    pointEval s (single a c) =
      c * ((s ^ (∑ i : Fin N, ((N : ℤ) - 1 - 2 * (i : ℕ)) * a i) : Lˣ) : L) := by
  simp [pointEval, AddMonoidAlgebra.lift_single]

/-- A product of powers is the power of the sum of the exponents. -/
theorem prod_zpow {ι : Type*} (t : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ t, s ^ f i = s ^ ∑ i ∈ t, f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- An alternating sum of monomials of distinct exponents is not zero at the principal point. -/
theorem alternant_ne_zero (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Lˣ) ≠ 1) {a : Fin N → ℤ}
    (ha : Function.Injective a) :
    ∑ σ : Equiv.Perm (Fin N), ((σ.sign : ℤ) : L) *
      ((s ^ (∑ i : Fin N, ((N : ℤ) - 1 - 2 * (i : ℕ)) * a (σ i)) : Lˣ) : L) ≠ 0 := by
  set d : Fin N → L := fun j => ((s ^ (((N : ℤ) - 1) * a j) : Lˣ) : L)
  set u : Fin N → L := fun j => ((s ^ (-(2 * a j)) : Lˣ) : L)
  have hM : ∑ σ : Equiv.Perm (Fin N), ((σ.sign : ℤ) : L) *
      ((s ^ (∑ i : Fin N, ((N : ℤ) - 1 - 2 * (i : ℕ)) * a (σ i)) : Lˣ) : L) =
      (Matrix.diagonal d * Matrix.vandermonde u).det := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
    simp only [Matrix.diagonal_mul, Matrix.vandermonde_apply, d, u, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast (s ^ (_ : ℤ)), ← zpow_mul, ← Units.val_mul, ← zpow_add]
    rw [← Units.coe_prod, prod_zpow]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => Units.ne_zero _)
    (Matrix.det_vandermonde_ne_zero_iff.2 fun i j hij => ha ?_)
  by_contra hne
  refine hs (2 * a j - 2 * a i) (by omega) ?_
  have h : s ^ (-(2 * a i)) = s ^ (-(2 * a j)) := Units.ext hij
  rw [sub_eq_add_neg, zpow_add, h, ← zpow_add, add_neg_cancel, zpow_zero]

/-- The evaluation: the value at the principal point over that of the vacuum. -/
def evaluation : AddMonoidAlgebra L (Fin N → ℤ) →ₗ[L] L :=
  (pointEval s (vacuum L N))⁻¹ • (pointEval s).toLinearMap

/-- The vacuum does not vanish at the principal point. -/
theorem pointEval_vacuum_ne_zero (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Lˣ) ≠ 1) :
    pointEval s (vacuum L N) ≠ 0 := by
  simp only [vacuum, map_sum, pointEval_single]
  exact alternant_ne_zero s hs strictAnti_rho.injective

/-- The value of a power sum at the principal point. -/
theorem pointEval_psum (m : ℤ) :
    pointEval s (psum m : AddMonoidAlgebra L (Fin N → ℤ)) = quantumCount s N m := by
  rw [psum, map_sum, quantumCount, ← Fin.sum_univ_eq_sum_range
    (fun k : ℕ => ((s ^ (m * ((N : ℤ) - 1 - 2 * k)) : Lˣ) : L))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pointEval_single, one_mul, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_comm]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- **The values of the horizontal words on the vacuum.** -/
theorem evaluation_prod_vacuum (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Lˣ) ≠ 1) (l : List ℤ) :
    evaluation s (((l.map fun m => op s (m, 0)).prod : Module.End L _) (vacuum L N)) =
      (l.map (quantumCount s N)).prod := by
  simp only [evaluation, prod_op_axis, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_mul,
    map_list_prod, List.map_map, Function.comp_def, pointEval_psum, smul_eq_mul]
  field_simp [pointEval_vacuum_ne_zero s hs]

/-- The monomial of `r` variables to the power `u`. -/
def monomialOn (u : ℤ) (t : Finset (Fin N)) : AddMonoidAlgebra L (Fin N → ℤ) :=
  single (fun i => if i ∈ t then u else 0) 1

/-- The sum over the variables of a set of the vertical operators, applied to the vacuum. -/
def partialEigen (e : ℤ) (t : Finset (Fin N)) (a : Fin N → ℤ) : L :=
  ∑ i ∈ t, ((s ^ (-(e * (2 * a i - ((N : ℤ) - 1)))) : Lˣ) : L)

/-- The exponents of a shifted Vandermonde monomial that stay decreasing form a segment. -/
theorem mem_iff_of_strictAnti {u : ℤ} (hu : u = 1 ∨ u = -1) {t : Finset (Fin N)}
    (ht : StrictAnti fun i => rho N i + if i ∈ t then u else 0) (i : Fin N) :
    i ∈ t ↔ if u = 1 then (i : ℕ) < t.card else N - t.card ≤ (i : ℕ) := by
  have step : ∀ j k : Fin N, j ≤ k →
      (u = 1 → k ∈ t → j ∈ t) ∧ (u = -1 → j ∈ t → k ∈ t) := by
    intro j k hjk
    obtain ⟨d, hd⟩ : ∃ d, (k : ℕ) = j + d := Nat.exists_eq_add_of_le hjk
    induction d generalizing k with
    | zero =>
      obtain rfl : k = j := Fin.ext (by simpa using hd)
      exact ⟨fun _ h => h, fun _ h => h⟩
    | succ d ih =>
      have hk : (j : ℕ) + d < N := by omega
      obtain ⟨ih1, ih2⟩ := ih ⟨(j : ℕ) + d, hk⟩
        (Fin.le_def.2 (show (j : ℕ) ≤ j + d by omega)) rfl
      have hlt : (⟨(j : ℕ) + d, hk⟩ : Fin N) < k := Fin.lt_def.2 (show (j : ℕ) + d < k by omega)
      have h := ht hlt
      have hr : rho N ⟨(j : ℕ) + d, hk⟩ = rho N k + 1 := by
        simp only [rho]; omega
      simp only [hr] at h
      refine ⟨fun h1 hkt => ih1 h1 ?_, fun h1 hjt => ?_⟩
      · by_contra hn
        rw [if_neg hn, if_pos hkt, h1] at h
        omega
      · by_contra hn
        rw [if_pos (ih2 h1 hjt), if_neg hn, h1] at h
        omega
  rcases hu with h1 | h1
  · rw [if_pos h1]
    constructor
    · intro hi
      have : Finset.Iic i ⊆ t := fun j hj => (step j i (Finset.mem_Iic.1 hj)).1 h1 hi
      have := Finset.card_le_card this
      rw [Fin.card_Iic] at this
      omega
    · intro hi
      by_contra hn
      have : t ⊆ Finset.Iio i := fun j hj =>
        Finset.mem_Iio.2 (lt_of_not_ge fun hij => hn ((step i j hij).1 h1 hj))
      have := Finset.card_le_card this
      rw [Fin.card_Iio] at this
      omega
  · rw [if_neg (by omega)]
    constructor
    · intro hi
      have : Finset.Ici i ⊆ t := fun j hj => (step i j (Finset.mem_Ici.1 hj)).2 h1 hi
      have := Finset.card_le_card this
      rw [Fin.card_Ici] at this
      omega
    · intro hi
      by_contra hn
      have : t ⊆ Finset.Ioi i := fun j hj =>
        Finset.mem_Ioi.2 (lt_of_not_ge fun hji => hn ((step j i hji).2 h1 hj))
      have := Finset.card_le_card this
      rw [Fin.card_Ioi] at this
      omega

/-- The weight of such a segment is a balanced geometric sum. -/
theorem partialEigen_rho {u e : ℤ} (hu : u = 1 ∨ u = -1) {t : Finset (Fin N)}
    (ht : StrictAnti fun i => rho N i + if i ∈ t then u else 0) :
    partialEigen s e t (rho N) =
      ∑ k ∈ Finset.range t.card, ((s ^ (-(u * e) * ((N : ℤ) - 1 - 2 * k)) : Lˣ) : L) := by
  have hc : t.card ≤ N := (Finset.card_le_univ t).trans_eq (Fintype.card_fin N)
  have hm := mem_iff_of_strictAnti hu ht
  rcases hu with rfl | rfl
  · refine Finset.sum_bij' (fun i _ => (i : ℕ))
      (fun k hk => ⟨k, (Finset.mem_range.1 hk).trans_le hc⟩) ?_ ?_ ?_ ?_ ?_
    · exact fun i hi => Finset.mem_range.2 (by simpa using (hm i).1 hi)
    · exact fun k hk => (hm _).2 (by simpa using Finset.mem_range.1 hk)
    · exact fun i _ => rfl
    · exact fun k _ => rfl
    · intro i _
      simp only [rho]
      congr 2
      ring
  · refine Finset.sum_bij' (fun i _ => N - 1 - (i : ℕ))
      (fun k hk => ⟨N - 1 - k, by have := Finset.mem_range.1 hk; omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have : N - t.card ≤ (i : ℕ) := by simpa using (hm i).1 hi
      have := i.isLt
      exact Finset.mem_range.2 (by omega)
    · intro k hk
      have := Finset.mem_range.1 hk
      exact (hm _).2 (by simp; omega)
    · intro i _
      have := i.isLt
      exact Fin.ext (show N - 1 - (N - 1 - (i : ℕ)) = (i : ℕ) by omega)
    · intro k hk
      have := Finset.mem_range.1 hk
      show N - 1 - (N - 1 - k) = k
      omega
    · intro i _
      have := i.isLt
      simp only [rho]
      congr 2
      push_cast [Nat.cast_sub (show (i : ℕ) ≤ N - 1 by omega),
        Nat.cast_sub (show 1 ≤ N by omega)]
      ring

/-- A permutation moves a monomial of a set of variables. -/
theorem permute_monomialOn_mul (σ : Equiv.Perm (Fin N)) (u : ℤ) (t : Finset (Fin N))
    (F : AddMonoidAlgebra L (Fin N → ℤ)) :
    permute σ (monomialOn u t * F) =
      monomialOn u (t.map σ.symm.toEmbedding) * permute σ F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG => simp [mul_add, hF, hG]
  | single a c =>
    simp only [permute, monomialOn, single_mul_single, mapDomainLinearMap_single]
    congr 1
    funext i
    simp [Finset.mem_map_equiv]

/-- The symmetrised products of monomials with partial vertical operators are alternating. -/
theorem isAlternating_sum_monomialOn {u e : ℤ} (r : ℕ) :
    IsAlternating (∑ t ∈ Finset.powersetCard r Finset.univ, monomialOn u t *
      ∑ i ∈ t, shift s (Pi.single i ((0 : ℤ), e)) (vacuum L N)) := by
  intro σ
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_bij' (fun t _ => t.map σ.symm.toEmbedding)
    (fun t _ => t.map σ.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simpa using (Finset.mem_powersetCard.1 ht).2
  · intro t ht; simpa using (Finset.mem_powersetCard.1 ht).2
  · intro t _; ext i; simp
  · intro t _; ext i; simp
  · intro t _
    rw [permute_monomialOn_mul, map_sum, ← mul_smul_comm, Finset.smul_sum, Finset.sum_map]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Module.End.mul_apply, permute_shift, Module.End.mul_apply, isAlternating_vacuum σ,
      map_smul]
    congr 3
    funext j
    simp [Pi.single_apply, Equiv.eq_symm_apply]

/-- The symmetrised products of monomials with an alternating polynomial are alternating. -/
theorem isAlternating_esum {u : ℤ} (r : ℕ) :
    IsAlternating (∑ t ∈ Finset.powersetCard r Finset.univ, monomialOn u t * vacuum L N) := by
  intro σ
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_bij' (fun t _ => t.map σ.symm.toEmbedding)
    (fun t _ => t.map σ.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simpa using (Finset.mem_powersetCard.1 ht).2
  · intro t ht; simpa using (Finset.mem_powersetCard.1 ht).2
  · intro t _; ext i; simp
  · intro t _; ext i; simp
  · intro t _
    rw [permute_monomialOn_mul, isAlternating_vacuum σ, ← mul_smul_comm]

/-- **The hook lemma.** The monomials of `r` variables times the partial vertical operators on
the vacuum add up to a multiple of the elementary symmetric function times the vacuum. -/
theorem sum_monomialOn_shift_vacuum [CharZero L] {u e : ℤ} (hu : u = 1 ∨ u = -1) (r : ℕ) :
    ∑ t ∈ Finset.powersetCard r Finset.univ, monomialOn u t *
        ∑ i ∈ t, shift s (Pi.single i ((0 : ℤ), e)) (vacuum L N) =
      (∑ k ∈ Finset.range r, ((s ^ (-(u * e) * ((N : ℤ) - 1 - 2 * k)) : Lˣ) : L)) •
        ∑ t ∈ Finset.powersetCard r Finset.univ, monomialOn u t * vacuum L N := by
  refine IsAlternating.ext (isAlternating_sum_monomialOn s r) (fun σ => ?_) fun b hb => ?_
  · rw [map_smul, isAlternating_esum r σ, smul_comm]
  have hcoeff : ∀ (t : Finset (Fin N)) (G : AddMonoidAlgebra L (Fin N → ℤ)),
      (monomialOn u t * G).coeff b = G.coeff (b - fun i => if i ∈ t then u else 0) := by
    intro t G
    rw [monomialOn]
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (b - fun i => if i ∈ t then u else 0)
      fun a _ => by rw [eq_sub_iff_add_eq, add_comm], one_mul]
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    hcoeff, coeff_shift, fst_single, Pi.single_zero, sub_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.sum_mul]
  set a : Fin N → ℤ := b - fun i => if i ∈ t then u else 0 with ha
  have hle : ∀ i j : Fin N, i < j → a j ≤ a i := by
    intro i j hij
    have h := hb hij
    rcases hu with rfl | rfl <;> simp only [ha, Pi.sub_apply] <;> split_ifs <;> omega
  by_cases hinj : Function.Injective a
  · have hst : StrictAnti a := fun i j hij =>
      lt_of_le_of_ne (hle i j hij) fun h => (hinj h).not_gt hij
    rw [coeff_vacuum hst]
    split_ifs with hρ
    · have hb' : (fun i => rho N i + if i ∈ t then u else 0) = b := by
        funext i
        rw [← hρ]
        simp [ha]
      rw [← (Finset.mem_powersetCard.1 ht).2, ← partialEigen_rho s (e := e) hu (hb' ▸ hb),
        mul_one, mul_one, hρ]
      exact Finset.sum_congr rfl fun i _ => by simp [weight_single]
    · simp
  · rw [isAlternating_vacuum.coeff_eq_zero hinj, mul_zero, mul_zero]

end EllipticHall.Difference
