/-
The R-matrix of the small quantum group of sl₂ on simple modules, in matrices.
-/
import Canon.Bridge.Proofs.HenningsSmall.BraidValue
import Canon.Bridge.Proofs.HenningsSmall.OmegaTrace
import Canon.Bridge.Proofs.QuantumLie.EvenColourBracket
import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.ChargedBraid
import Canon.QuantumGroup.SmallSlTwoInvariant.Witnesses.GaussValues

/-!
# The crossings of `u_ζ(sl₂)` and of the quantum group with divided powers

On a sum of simple modules of even highest weights the small quantum group `u_ζ(sl₂)` acts by
matrices. Up to factorials in the labels of the basis vectors, the entries of its R-matrix are those
of the R-matrix of the quantum group with divided powers at `ζ⁻¹`. So the matrices of the letters of
a braid word for the two quantum groups are conjugate up to transposition.

## Main definitions

* `QuantumGroup.SmallSlTwo.sumMatrix`: the sum of the simple modules of given highest weights.
* `QuantumGroup.SmallSlTwo.smallLetter`, `QuantumGroup.SmallSlTwo.turnedLetter`: the letters of
  braid words for the two quantum groups.

## Main results

* `QuantumGroup.SmallSlTwo.pairMatrix_mul_gauge`: the entries of a crossing.
* `QuantumGroup.SmallSlTwo.tensorMatrix_mul_transpose_smallLetter`: the letters.
-/

noncomputable section

open Finset

namespace QuantumGroup.SmallSlTwo

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [hodd : Fact (Odd ℓ)]
  [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The simple module `V_n` in matrices. -/
def simpleMatrix (n : ℕ) (hn : n < ℓ) :
    SmallSlTwo ζ ℓ →ₐ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  LinearMap.toMatrixAlgEquiv'.toAlgHom.comp (simpleRep ζ ℓ n hn)

variable {ζ ℓ} {n : ℕ} (hn : n < ℓ)

theorem simpleMatrix_E : simpleMatrix ζ ℓ n hn (E ζ ℓ) = eMatrix ζ n := by
  simp [simpleMatrix, simpleRep]

theorem simpleMatrix_F : simpleMatrix ζ ℓ n hn (F ζ ℓ) = fMatrix n := by
  simp [simpleMatrix, simpleRep]

theorem simpleMatrix_K : simpleMatrix ζ ℓ n hn (K ζ ℓ) = kMatrix ζ n := by
  simp [simpleMatrix, simpleRep]

omit hodd hζ in
theorem fMatrix_pow_apply (m : ℕ) (i j : Fin (n + 1)) :
    (fMatrix (k := k) n ^ m) i j = if (j : ℕ) + m = i then 1 else 0 := by
  induction m generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ m ih =>
    have hF : ∀ a b : Fin (n + 1), fMatrix (k := k) n a b = if (b : ℕ) + 1 = a then 1 else 0 :=
      fun _ _ => rfl
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, hF, mul_ite, mul_one, mul_zero]
    by_cases hj : (j : ℕ) + 1 < n + 1
    · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩
        (fun b _ hb => if_neg fun e => hb (Fin.ext e.symm)) (by simp), if_pos rfl]
      exact if_congr (by simp only; omega) rfl rfl
    · rw [if_neg (by have := i.isLt; omega)]
      exact Finset.sum_eq_zero fun b _ => if_neg (by have := b.isLt; omega)

omit hodd hζ in
/-- The number by which `E ^ m` sends the weight vector `j` to the weight vector `j - m`. -/
theorem eMatrix_pow_apply (m : ℕ) (i j : Fin (n + 1)) :
    (eMatrix ζ n ^ m) i j = if (i : ℕ) + m = j then ∏ t ∈ range m, eWeight ζ n (j - t) else 0 := by
  induction m generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ m ih =>
    have hE : ∀ a b : Fin (n + 1), eMatrix ζ n a b = if (a : ℕ) + 1 = b then eWeight ζ n b else 0 :=
      fun _ _ => rfl
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, hE, ite_mul, zero_mul]
    by_cases hj : (i : ℕ) + 1 < n + 1
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hj⟩
        (fun b _ hb => if_neg fun e => hb (Fin.ext e.symm)) (by simp), if_pos rfl]
      by_cases h : (i : ℕ) + (m + 1) = j
      · rw [if_pos (by simp only; omega), if_pos h, prod_range_succ, mul_comm]
        congr 2
        simp only
        omega
      · rw [if_neg (by simp only; omega), if_neg h, mul_zero]
    · rw [if_neg (by have := j.isLt; omega)]
      exact Finset.sum_eq_zero fun b _ => if_neg (by have := b.isLt; omega)

/-- The Cartan factor of the R-matrix on two vectors of even weights. -/
theorem sum_cartan (p r : ℤ) :
    (ℓ : k)⁻¹ * ∑ i ∈ range ℓ, ∑ j ∈ range ℓ, (ζ : k) ^ (2 * i * j) *
        (((ζ ^ (2 * p) : kˣ) : k) ^ i * ((ζ ^ (2 * r) : kˣ) : k) ^ j) =
      ((ζ ^ (-(2 * p * r)) : kˣ) : k) := by
  classical
  have h0 : 0 < ℓ := order_pos ℓ
  have hu : IsPrimitiveRoot ζ ℓ := IsPrimitiveRoot.coe_units_iff.1 hζ.out
  have hone : ∀ i : ℤ, ζ ^ (2 * i) = 1 ↔ (ℓ : ℤ) ∣ i := fun i => by
    rw [hu.zpow_eq_one_iff_dvd]
    refine ⟨fun h => (Int.isCoprime_iff_gcd_eq_one.2 ?_).dvd_of_dvd_mul_left h,
      fun h => h.mul_left _⟩
    have := Nat.coprime_two_right.2 hodd.out
    simpa [Int.gcd] using this
  have hin : ∀ i : ℕ, ∑ j ∈ range ℓ, (ζ : k) ^ (2 * i * j) *
      (((ζ ^ (2 * p) : kˣ) : k) ^ i * ((ζ ^ (2 * r) : kˣ) : k) ^ j) =
      if (ℓ : ℤ) ∣ i + r then (ℓ : k) * ((ζ ^ (2 * p * i) : kˣ) : k) else 0 := fun i => by
    have hx : (((ζ ^ (2 * (i + r)) : kˣ) : k)) ^ ℓ = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        hu.pow_eq_one, one_zpow, Units.val_one]
    have hs := sum_pow_eq_ite ℓ hx
    rw [Units.val_eq_one, ite_congr (propext (hone _)) (fun _ => rfl) fun _ => rfl] at hs
    have ht : ∀ j : ℕ, (ζ : k) ^ (2 * i * j) *
        (((ζ ^ (2 * p) : kˣ) : k) ^ i * ((ζ ^ (2 * r) : kˣ) : k) ^ j) =
        ((ζ ^ (2 * p * i) : kˣ) : k) * ((ζ ^ (2 * (i + r)) : kˣ) : k) ^ j := fun j => by
      have e : ζ ^ (2 * i * j) * ((ζ ^ (2 * p)) ^ i * (ζ ^ (2 * r)) ^ j) =
          ζ ^ (2 * p * i) * (ζ ^ (2 * (i + r))) ^ j := by
        simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 1
        push_cast
        ring
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val e
    rw [Finset.sum_congr rfl fun j _ => ht j, ← Finset.mul_sum, hs]
    split_ifs <;> ring
  simp only [hin]
  have hmod : 0 ≤ (-r) % (ℓ : ℤ) := Int.emod_nonneg _ (by omega)
  have hlt : (-r) % (ℓ : ℤ) < ℓ := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨i₀, hi₀⟩ := Int.eq_ofNat_of_zero_le hmod
  have hdvd : (ℓ : ℤ) ∣ i₀ + r := by
    rw [← hi₀]
    exact ⟨-(-r / ℓ), by have := Int.emod_add_mul_ediv (-r) ℓ; linarith⟩
  rw [Finset.sum_eq_single i₀, if_pos hdvd, inv_mul_cancel_left₀ (natCast_order_ne_zero ζ ℓ)]
  · obtain ⟨c, hc⟩ := hdvd
    congr 1
    rw [show 2 * p * (i₀ : ℤ) = ℓ * (2 * p * c) + -(2 * p * r) by
      rw [eq_sub_of_add_eq hc]; ring, zpow_add, zpow_mul, zpow_natCast, hu.pow_eq_one, one_zpow,
      one_mul]
  · intro i hi hne
    refine if_neg fun h => hne ?_
    have h' := dvd_sub h hdvd
    rw [add_sub_add_right_eq_sub] at h'
    have hi' := Finset.mem_range.1 hi
    have := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; omega)
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

section Factorials

theorem qFactorial_ne_zero {m : ℕ} (hm : m < ℓ) : qFactorial ζ m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i hi => by
    have := Finset.mem_range.1 hi
    exact_mod_cast balancedInt_ne_zero ζ ℓ (m := i + 1) (by omega) (by omega)

omit hodd hζ in
/-- The factorials of the other part of the library at `ζ⁻¹`. -/
theorem qFactorial_inv_eq_other (m : ℕ) : Canon.qFactorial ζ⁻¹ m = qFactorial ζ m := by
  rw [Canon.qFactorial_inv, TuraevViro.qFactorial_eq_other]

omit hodd hζ in
theorem qFactorial_succ' (m : ℕ) :
    qFactorial ζ (m + 1) = qFactorial ζ m * balancedInt ζ ((m + 1 : ℕ) : ℤ) := by
  rw [qFactorial, Finset.prod_range_succ]
  push_cast
  rfl

omit hodd hζ in
/-- The product of the numbers `[i] [M + 1 - i]` along `m` steps. -/
theorem prod_eWeight_mul {M l : ℕ} (hl : l ≤ M) : ∀ {m : ℕ}, m ≤ l →
    (∏ t ∈ range m, eWeight ζ M (l - t)) * (qFactorial ζ (M - l) * qFactorial ζ (l - m)) =
      qFactorial ζ l * qFactorial ζ (M - l + m)
  | 0, _ => by simp [mul_comm]
  | m + 1, hm => by
    have ih := prod_eWeight_mul hl (m := m) (by omega)
    rw [show l - m = l - (m + 1) + 1 by omega, qFactorial_succ',
      show l - (m + 1) + 1 = l - m by omega] at ih
    rw [prod_range_succ, eWeight, ← add_assoc, qFactorial_succ',
      show M + 1 - (l - m) = M - l + m + 1 by omega]
    linear_combination balancedInt ζ ((M - l + m + 1 : ℕ) : ℤ) * ih

/-- The coefficient of `F ^ m ⊗ E ^ m` and that of the divided powers. -/
theorem coeff_mul_qFactorial_sq {A : kˣ} (hA : A ^ 2 = ζ⁻¹) {m : ℕ} (hm : m < ℓ) :
    ((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) * qFactorial ζ m) *
      (qFactorial ζ m * qFactorial ζ m) = Canon.rankOneRCoeff (A ^ 2) m := by
  have h0 := qFactorial_ne_zero (ζ := ζ) hm
  have hz := ζ.ne_zero
  have h2 : m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
    rcases m with _ | m
    · rfl
    · rw [Nat.add_sub_cancel, show (m + 1) * (m + 1 + 1) = (m + 1) * m + (m + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
  rw [Canon.rankOneRCoeff, hA, qFactorial_inv_eq_other, h2, pow_add, mul_assoc ((_ : k) ^ _),
    ← mul_pow]
  simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow, inv_inv]
  have e : (ζ : k)⁻¹ * (1 - (ζ : k) ^ 2) = (ζ : k)⁻¹ - ζ := by
    field_simp
  rw [e]
  field_simp

/-- The entries of a crossing for `F ^ m`, `E ^ m` and for the divided powers, up to factorials. -/
theorem coeff_mul_prod_eWeight {A : kˣ} (hA : A ^ 2 = ζ⁻¹) {N M u l m : ℕ} (hN : N < ℓ) (hM : M < ℓ)
    (hu : u + m ≤ N) (hl : l ≤ M) (hm : m ≤ l) :
    ((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) * qFactorial ζ m) *
        (∏ t ∈ range m, eWeight ζ M (l - t)) * (qFactorial ζ (N - u) * qFactorial ζ (M - l)) =
      Canon.rankOneRCoeff (A ^ 2) m *
          (Canon.qBinom (A ^ 2) (N - u) m * Canon.qBinom (A ^ 2) l m) *
        (qFactorial ζ (N - (u + m)) * qFactorial ζ (M - (l - m))) := by
  have h1 := prod_eWeight_mul (ζ := ζ) hl hm
  have h2 := Canon.qBinom_mul_qFactorial (A ^ 2) m (N - (u + m))
  have h3 := Canon.qBinom_mul_qFactorial (A ^ 2) m (l - m)
  rw [hA, qFactorial_inv_eq_other, qFactorial_inv_eq_other, qFactorial_inv_eq_other] at h2 h3
  rw [show m + (N - (u + m)) = N - u by omega] at h2
  rw [show m + (l - m) = l by omega] at h3
  rw [← coeff_mul_qFactorial_sq hA (show m < ℓ by omega), hA]
  rw [show M - l + m = M - (l - m) by omega] at h1
  refine mul_right_cancel₀ (qFactorial_ne_zero (ζ := ζ) (show l - m < ℓ by omega)) ?_
  set c := ((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) * qFactorial ζ m)
  linear_combination c * qFactorial ζ (N - u) * h1 -
    c * qFactorial ζ m * Canon.qBinom ζ⁻¹ l m * qFactorial ζ (l - m) *
      qFactorial ζ (M - (l - m)) * h2 - c * qFactorial ζ (N - u) * qFactorial ζ (M - (l - m)) * h3

end Factorials

section Sum

open QuantumInvariant.ChargedBraid (blockRep blockRep_apply)
open Canon.RankOneBridge (Label)

variable {J : Type*} [Fintype J] [DecidableEq J] {g : J → ℕ} (hg : ∀ j, g j < ℓ)

variable (ζ ℓ) in
/-- The sum of the simple modules of the highest weights `g`, in matrices. -/
def sumMatrix : SmallSlTwo ζ ℓ →ₐ[k] Matrix (Label g) (Label g) k :=
  blockRep fun j => simpleMatrix ζ ℓ (g j) (hg j)

theorem sumMatrix_K_pow (i : ℕ) : sumMatrix ζ ℓ hg (K ζ ℓ ^ i) =
    Matrix.diagonal fun x => ((ζ ^ ((g x.1 : ℤ) - 2 * (x.2 : ℕ)) : kˣ) : k) ^ i := by
  have h : sumMatrix ζ ℓ hg (K ζ ℓ) =
      Matrix.diagonal fun x => ((ζ ^ ((g x.1 : ℤ) - 2 * (x.2 : ℕ)) : kˣ) : k) := by
    simp only [sumMatrix, blockRep_apply, simpleMatrix_K, kMatrix]
    rw [Matrix.blockDiagonal'_diagonal]
  rw [map_pow, h, Matrix.diagonal_pow]
  rfl

theorem sumMatrix_pow_apply (z : SmallSlTwo ζ ℓ) (m : ℕ) (x y : Label g) :
    sumMatrix ζ ℓ hg (z ^ m) x y = if h : x.1 = y.1 then
      (simpleMatrix ζ ℓ (g x.1) (hg x.1) z ^ m) x.2 (h ▸ y.2) else 0 := by
  obtain ⟨j, a⟩ := x
  obtain ⟨l, b⟩ := y
  rw [sumMatrix, blockRep_apply]
  split_ifs with h
  · obtain rfl : j = l := h
    rw [Matrix.blockDiagonal'_apply_eq, map_pow]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]

open Canon.BraidBeads (pairMatrix pairMatrix_tmul)

/-- The R-matrix on the sum of modules of even highest weights. -/
theorem pairMatrix_sumMatrix_rMatrix (he : ∀ j, Even (g j)) {A : kˣ} (hA : A ^ 2 = ζ⁻¹)
    (u l u' l' : Label g) :
    pairMatrix (sumMatrix ζ ℓ hg) (rMatrix ζ ℓ) (u', l') (u, l) =
      (∑ m ∈ range ℓ, ((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) * qFactorial ζ m) *
        (sumMatrix ζ ℓ hg (F ζ ℓ ^ m) u' u * sumMatrix ζ ℓ hg (E ζ ℓ ^ m) l' l)) *
        ((A ^ (((g u.1 : ℤ) - 2 * (u.2 : ℕ)) * ((g l.1 : ℤ) - 2 * (l.2 : ℕ))) : kˣ) : k) := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ, (g u.1 : ℤ) - 2 * (u.2 : ℕ) = 2 * p := by
    obtain ⟨c, hc⟩ := he u.1
    exact ⟨c - (u.2 : ℕ), by omega⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ, (g l.1 : ℤ) - 2 * (l.2 : ℕ) = 2 * r := by
    obtain ⟨c, hc⟩ := he l.1
    exact ⟨c - (l.2 : ℕ), by omega⟩
  have hAz : A ^ (2 * p * (2 * r)) = ζ ^ (-(2 * p * r)) := by
    rw [show 2 * p * (2 * r) = (2 : ℕ) * (2 * p * r) by push_cast; ring, zpow_mul, zpow_natCast, hA,
      inv_zpow, zpow_neg]
  rw [hp, hr, hAz, ← sum_cartan (ℓ := ℓ) p r, rMatrix, Finset.sum_mul, map_sum, Matrix.sum_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.mul_sum, Finset.smul_sum, smul_smul, smul_mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    pairMatrix_tmul, map_mul (sumMatrix ζ ℓ hg), sumMatrix_K_pow, Matrix.mul_diagonal, hp, hr,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

open Canon.RankOneBridge (colouredEntry crossingEntry crossingCoeff cartanExponent)

variable (ζ) in
/-- The factorial by which the bases of the two modules differ. -/
def labelFactorial (x : Label g) : k := qFactorial ζ (g x.1 - x.2)

/-- **The crossings of the two quantum groups.** Up to factorials in the labels the R-matrix of
`u_ζ(sl₂)` has the entries of the R-matrix of the quantum group with divided powers at `ζ⁻¹`. -/
theorem pairMatrix_mul_gauge (he : ∀ j, Even (g j)) {A : kˣ} (hA : A ^ 2 = ζ⁻¹)
    (u l u' l' : Label g) :
    pairMatrix (sumMatrix ζ ℓ hg) (rMatrix ζ ℓ) (u', l') (u, l) *
        (labelFactorial ζ u * labelFactorial ζ l) =
      colouredEntry g A true u l u' l' * (labelFactorial ζ u' * labelFactorial ζ l') := by
  rw [pairMatrix_sumMatrix_rMatrix hg he hA]
  obtain ⟨j, u⟩ := u
  obtain ⟨i, l⟩ := l
  obtain ⟨j', u'⟩ := u'
  obtain ⟨i', l'⟩ := l'
  simp only [sumMatrix_pow_apply, colouredEntry]
  by_cases hj : j' = j
  · by_cases hi : i' = i
    · subst hj hi
      simp only [dif_pos, simpleMatrix_F, simpleMatrix_E, fMatrix_pow_apply, eMatrix_pow_apply,
        and_self, if_true]
      have hu' := u'.isLt
      have hl := l.isLt
      have hNj := hg j'
      have hMi := hg i'
      by_cases h : (u : ℕ) ≤ u' ∧ (u : ℕ) + l = u' + l'
      · rw [Finset.sum_eq_single ((u' : ℕ) - u) ?_ ?_]
        · rw [if_pos (by omega), if_pos (by omega), crossingEntry, if_pos h, one_mul]
          simp only [crossingCoeff, cartanExponent, if_true, labelFactorial]
          have key := coeff_mul_prod_eWeight (ζ := ζ) hA hNj hMi (u := u) (l := l)
            (m := (u' : ℕ) - u) (by omega) (by omega) (by omega)
          rw [show (u : ℕ) + (u' - u) = u' by omega, show (l : ℕ) - (u' - u) = l' by omega] at key
          linear_combination ((A ^ (((g j' : ℤ) - 2 * (u : ℕ)) * ((g i' : ℤ) - 2 * (l : ℕ))) : kˣ) :
            k) * key
        · intro m _ hm
          rw [if_neg (by omega), zero_mul, mul_zero]
        · intro h'
          exact absurd (Finset.mem_range.2 (by omega)) h'
      · rw [Finset.sum_eq_zero fun m _ => ?_, crossingEntry, if_neg h]
        · ring
        · by_cases hm : (u : ℕ) + m = u'
          · rw [if_neg (by omega) (c := (l' : ℕ) + m = l)]
            ring
          · rw [if_neg hm]
            ring
    · simp [hi, Ne.symm hi]
  · simp [hj, Ne.symm hj]

end Sum

section Words

open Matrix
open Canon.BraidBeads (positionPerm beadMatrix letterBeads positionPerm_mul_beadMatrix_letterBeads
  letterMatrix_false_mul_true)
open Canon.BraidGroup (left right)
open Canon.FormalQuantumGroup (positionMatrix tensorMatrix tensorMatrix_mul_positionMatrix
  transpose_positionMatrix positionMatrix_mul positionMatrix_one)
open Canon.RankOneBridge (Label pairMatrix_mul_pairMatrix)

variable [CharZero k] {J : Type*} [Fintype J] [DecidableEq J] {g : J → ℕ} (hg : ∀ j, g j < ℓ)
  (he : ∀ j, Even (g j)) {A : kˣ} (hA : A ^ 2 = ζ⁻¹) {N : ℕ}

variable (ζ ℓ N) in
/-- The matrix of a letter of a braid word for `u_ζ(sl₂)`. -/
def smallLetter (a : Fin (N - 1) × Bool) : Matrix (Fin N → Label g) (Fin N → Label g) k :=
  positionPerm k (Label g) (Equiv.swap (left a.1) (right a.1)) *
    beadMatrix (sumMatrix ζ ℓ hg) (Fin N)
      (letterBeads (isRibbonElement ζ ℓ).toOther a.2 (left a.1) (right a.1))

variable (g A N) in
/-- The matrix of a letter for the divided powers, its two positions exchanged. -/
def turnedLetter (a : Fin (N - 1) × Bool) : Matrix (Fin N → Label g) (Fin N → Label g) k :=
  positionMatrix ((Canon.RankOneBridge.pairMatrix g A a.2).submatrix Prod.swap Prod.swap) a.1

include he hA in
/-- Transposed and up to factorials, the letters of one quantum group are those of the other. -/
theorem tensorMatrix_mul_transpose_smallLetter (a : Fin (N - 1) × Bool) :
    tensorMatrix N (Matrix.diagonal (labelFactorial (g := g) ζ)) * (smallLetter ζ ℓ hg N a)ᵀ =
      turnedLetter g A N a * tensorMatrix N (Matrix.diagonal (labelFactorial ζ)) := by
  set W := tensorMatrix N (Matrix.diagonal (labelFactorial (g := g) ζ))
  obtain ⟨i, b⟩ := a
  have ht : W * (smallLetter ζ ℓ hg N (i, true))ᵀ = turnedLetter g A N (i, true) * W := by
    rw [smallLetter, positionPerm_mul_beadMatrix_letterBeads, transpose_positionMatrix]
    refine tensorMatrix_mul_positionMatrix (Matrix.ext fun x y => ?_) i
    have h := pairMatrix_mul_gauge hg he hA x.1 x.2 y.2 y.1
    rw [Matrix.kronecker, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, mul_comm (labelFactorial ζ x.1 * labelFactorial ζ x.2),
      mul_comm (labelFactorial ζ y.1)]
    exact h
  cases b
  · have h1 : (smallLetter ζ ℓ hg N (i, true))ᵀ * (smallLetter ζ ℓ hg N (i, false))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, smallLetter, smallLetter, letterMatrix_false_mul_true,
        Matrix.transpose_one]
    have h2 : turnedLetter g A N (i, false) * turnedLetter g A N (i, true) = 1 := by
      rw [turnedLetter, turnedLetter, positionMatrix_mul,
        show (Canon.RankOneBridge.pairMatrix g A false).submatrix Prod.swap Prod.swap *
          (Canon.RankOneBridge.pairMatrix g A true).submatrix Prod.swap Prod.swap =
            (Canon.RankOneBridge.pairMatrix g A false *
              Canon.RankOneBridge.pairMatrix g A true).submatrix Prod.swap Prod.swap from
          Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _,
        mul_eq_one_comm.1 (pairMatrix_mul_pairMatrix g A)]
      rw [show (1 : Matrix (Label g × Label g) (Label g × Label g) k).submatrix Prod.swap
        Prod.swap = 1 from Matrix.submatrix_one_equiv (Equiv.prodComm _ _), positionMatrix_one]
    calc W * (smallLetter ζ ℓ hg N (i, false))ᵀ =
        turnedLetter g A N (i, false) * turnedLetter g A N (i, true) * W *
          (smallLetter ζ ℓ hg N (i, false))ᵀ := by rw [h2, one_mul]
      _ = turnedLetter g A N (i, false) * (W * ((smallLetter ζ ℓ hg N (i, true))ᵀ *
          (smallLetter ζ ℓ hg N (i, false))ᵀ)) := by
        rw [mul_assoc (turnedLetter g A N (i, false)), ← ht]
        simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one]
  · exact ht

end Words

end QuantumGroup.SmallSlTwo

end
