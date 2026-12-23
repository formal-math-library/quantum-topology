import Canon.Lemmas.ComplementaryLemmas.BorelDouble.Centre
import Canon.Lemmas.QuantumSl2.BalancedInversion

/-!
# The central characters of the double of the quantum Borel algebra at a root of unity

Let `q = A²` be a primitive `N`-th root of unity in an algebraically closed field `k`, with `N ≠ 1`
odd.  The central elements `H = K^(-1/2) L^(-1/2)` and `γ = -(q - q⁻¹)² C H` of `D_q B`, for the
Casimir element `C`, take at a central character over the pair `g = (g₊, g₋)` of triangular matrices
values `y` and `x` with `T_N x = - tr (g₋⁻¹ g₊)` and `y ^ N` the upper left entry of `g₋ g₊`
(`Canon.Lemmas.ComplementaryLemmas.BorelDouble.Centre`).  This file proves the converse: each such pair
`(x, y)` comes from one of the `N`-dimensional modules `V (l, m, a, b)` and `Ṽ (l, m, c)`.

## Main results

* `ComplementaryLemmas.BorelDouble.nonempty_vRep`: the matrices of `V (l, m, a, b)` satisfy the relations
  of `D_q B`.
* `ComplementaryLemmas.BorelDouble.exists_character_vRep`, `exists_character_vTildeRep`: the centre acts on
  these modules by scalars.
* `ComplementaryLemmas.BorelDouble.exists_vRep_or_vTildeRep`: the converse above.
* `ComplementaryLemmas.BorelDouble.exists_character_center_iff`: both directions together.
-/

open Polynomial QuantumSl2 QuantumSl2.BorelDouble QuantumSl2.BorelGenerator

namespace ComplementaryLemmas.BorelDouble

variable {k : Type*} [Field k] {n : ℕ}

/-- The cyclic successor of `i` in `Fin (n + 1)`, written with natural numbers. -/
theorem cycle_ite {α : Type*} (x : ℕ → α) (a o : α) (i j : Fin (n + 1)) :
    (if (j : ℕ) = i + 1 then x j else if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = n + 1 then a else o) =
      if j = i + 1 then (if i = Fin.last n then a else x (i + 1)) else o := by
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · rw [if_neg (by have := j.2; rw [Fin.val_last]; omega), Fin.last_add_one, if_pos rfl]
    simp only [Fin.val_last, and_true, Fin.val_eq_zero_iff]
  · have hv : ((i + 1 : Fin (n + 1)) : ℕ) = i + 1 := by rw [Fin.val_add_one, if_neg hi]
    have hn : ¬ ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = n + 1) := fun h =>
      hi (Fin.ext (by rw [Fin.val_last]; omega))
    have hij : j = i + 1 ↔ (j : ℕ) = i + 1 := by rw [Fin.ext_iff, hv]
    rw [if_neg hn, if_neg hi]
    by_cases h : (j : ℕ) = i + 1
    · rw [if_pos h, if_pos (hij.2 h), h]
    · rw [if_neg h, if_neg (mt hij.1 h)]

/-- The matrix of `F` on `V (l, m, a, b)`: the vector `v_j` goes to `v_(j+1)`, cyclically. -/
theorem cycleUp_eq (b : k) : cycleUp (n + 1) b =
    Matrix.of fun i j => if i = j + 1 then (if j = Fin.last n then b else 1) else 0 :=
  Matrix.ext fun i j => cycle_ite (fun _ => 1) b 0 j i

/-- The matrix of `E` on `V (l, m, a, b)`: the vector `v_(i+1)` goes to a multiple of `v_i`,
cyclically. -/
theorem cycleDown_eq (c : ℕ → k) (a : k) : cycleDown (n + 1) c a =
    Matrix.of fun i j => if j = i + 1 then (if i = Fin.last n then a else c (i + 1)) else 0 :=
  Matrix.ext fun i j => cycle_ite c a 0 i j

section Matrices

variable (e f d : Fin (n + 1) → k)

theorem down_mul_up :
    (Matrix.of fun i j => if j = i + 1 then e i else 0) *
      (Matrix.of fun i j => if i = j + 1 then f j else 0) = Matrix.diagonal fun i => e i * f i := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [add_left_inj, mul_ite, mul_zero]
  split_ifs with h
  · rw [h]
  · rfl

theorem up_mul_down :
    (Matrix.of fun i j => if i = j + 1 then f j else 0) *
      (Matrix.of fun i j => if j = i + 1 then e i else 0) =
        Matrix.diagonal fun i => e (i - 1) * f (i - 1) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have h (m i : Fin (n + 1)) : i = m + 1 ↔ m = i - 1 := eq_comm.trans eq_sub_iff_add_eq.symm
  simp only [Matrix.of_apply, h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mul_ite, mul_zero, sub_left_inj, mul_comm (f _)]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [if_neg hij, if_neg hij.symm]

theorem down_mul_diagonal {r : k} (hd : ∀ i, d (i + 1) = r * d i) :
    (Matrix.of fun i j => if j = i + 1 then e i else 0) * Matrix.diagonal d =
      r • (Matrix.diagonal d * Matrix.of fun i j => if j = i + 1 then e i else 0) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · rw [h, hd]; ring
  · ring

theorem up_mul_diagonal {r : k} (hd : ∀ i, d i = r * d (i + 1)) :
    (Matrix.of fun i j => if i = j + 1 then f j else 0) * Matrix.diagonal d =
      r • (Matrix.diagonal d * Matrix.of fun i j => if i = j + 1 then f j else 0) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · rw [h, hd j]; ring
  · ring

end Matrices

/-- The powers of a root of unity of order dividing `n + 1`, indexed by `Fin (n + 1)`. -/
theorem pow_val_add_one {u : kˣ} (hu : u ^ (n + 1) = 1) (i : Fin (n + 1)) :
    (u : k) ^ ((i + 1 : Fin (n + 1)) : ℕ) = u * (u : k) ^ (i : ℕ) := by
  rw [← pow_succ']
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · rw [Fin.last_add_one, Fin.val_last, Fin.val_zero, pow_zero, ← Units.val_pow_eq_pow_val, hu,
      Units.val_one]
  · rw [Fin.val_add_one, if_neg hi]

/-- Six elements of a `k`-algebra that satisfy the defining relations of `D_q B` are the values of a
homomorphism on the generators. -/
theorem exists_algHom {B : Type*} [Ring B] [Algebra k B] (q : kˣ) {kh khi lh lhi e f : B}
    (h₁ : kh * khi = 1) (h₂ : khi * kh = 1) (h₃ : lh * lhi = 1) (h₄ : lhi * lh = 1)
    (h₅ : kh * lh = lh * kh) (h₆ : e * kh = ((q⁻¹ : kˣ) : k) • (kh * e))
    (h₇ : e * lh = (q : k) • (lh * e)) (h₈ : f * kh = (q : k) • (kh * f))
    (h₉ : f * lh = ((q⁻¹ : kˣ) : k) • (lh * f))
    (h₁₀ : ((q : k) - ((q⁻¹ : kˣ) : k)) • (e * f - f * e) = kh ^ 2 - lh ^ 2) :
    ∃ ρ : BorelDouble q →ₐ[k] B, ρ (gen q kHalf) = kh ∧ ρ (gen q lHalf) = lh ∧
      ρ (gen q E) = e ∧ ρ (gen q F) = f := by
  let v : BorelGenerator → B := fun
    | kHalf => kh | kHalfInv => khi | lHalf => lh | lHalfInv => lhi | E => e | F => f
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k v, fun x y r => ?_⟩, ?_, ?_, ?_, ?_⟩
  · cases r <;>
      simp only [map_mul, map_sub, map_pow, map_smul, map_one, FreeAlgebra.lift_ι_apply, v] <;>
      assumption
  all_goals simp [QuantumSl2.BorelDouble.gen, v]

/-- The coefficients of the module `V (l, m, a, b)`, without fractions. -/
theorem vCoeff_mul_sq {A : kˣ} (hA : ((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k) ≠ 0)
    (l m : kˣ) (j : ℕ) :
    vCoeff A l m j * (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) ^ 2 =
      ((A ^ 2 : kˣ) * (((A ^ 2)⁻¹ : kˣ) : k) ^ j * l ^ 2 -
        (((A ^ 2)⁻¹ : kˣ) : k) * ((A ^ 2 : kˣ) : k) ^ j * m ^ 2) *
      (((A ^ 2 : kˣ) : k) ^ j - (((A ^ 2)⁻¹ : kˣ) : k) ^ j) := by
  have h := balancedInt_natCast_mul_sub (A ^ 2) j
  rw [vCoeff, ← h]
  have h1 : (((A ^ 2) ^ (1 - (j : ℤ)) * l ^ 2 : kˣ) : k) =
      (A ^ 2 : kˣ) * (((A ^ 2)⁻¹ : kˣ) : k) ^ j * l ^ 2 := by
    rw [zpow_sub, zpow_one, zpow_natCast, ← inv_pow]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  have h2 : (((A ^ 2) ^ ((j : ℤ) - 1) * m ^ 2 : kˣ) : k) =
      (((A ^ 2)⁻¹ : kˣ) : k) * ((A ^ 2 : kˣ) : k) ^ j * m ^ 2 := by
    rw [zpow_sub, zpow_one, zpow_natCast, mul_comm ((A ^ 2) ^ j)]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  rw [h1, h2]
  field_simp

/-- The diagonal matrix `diag (1, A⁻², A⁻⁴, …)`. -/
theorem weightKHalf_zero (A : kˣ) (d : ℕ) :
    weightKHalf A 0 d = Matrix.diagonal fun i : Fin d => (((A ^ 2)⁻¹ : kˣ) : k) ^ (i : ℕ) := by
  rw [weightKHalf]
  congr 1
  ext i
  rw [← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, zero_sub, zpow_neg]
  norm_cast

section VRep

variable {A : kˣ} (hA : (A ^ 2) ^ (n + 1) = 1)
  (hδ : ((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k) ≠ 0) (l m : kˣ) (a b : k)
include hA hδ

/-- The coefficients of `V (l, m, a, b)` vanish at `N`. -/
theorem vCoeff_succ_last : vCoeff A l m (n + 1) = 0 := by
  have h1 := vCoeff_mul_sq hδ l m (n + 1)
  have h2 : ((A ^ 2 : kˣ) : k) ^ (n + 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA, Units.val_one]
  have h3 : (((A ^ 2)⁻¹ : kˣ) : k) ^ (n + 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hA, inv_one, Units.val_one]
  rw [h2, h3, sub_self, mul_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 hδ)

/-- The products of the entries of the matrices of `E` and `F` on `V (l, m, a, b)`. -/
theorem vCoeff_entries (i : Fin (n + 1)) :
    (if i = Fin.last n then a else vCoeff A l m (i + 1) + a * b) *
      (if i = Fin.last n then b else 1) = vCoeff A l m (i + 1) + a * b := by
  split_ifs with h
  · rw [h, Fin.val_last, vCoeff_succ_last hA hδ, zero_add]
  · rw [mul_one]

/-- The coefficients of `V (l, m, a, b)` are periodic. -/
theorem vCoeff_sub_one (i : Fin (n + 1)) :
    vCoeff A l m (((i - 1 : Fin (n + 1)) : ℕ) + 1) = vCoeff A l m i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  rw [add_sub_cancel_right, Fin.val_add_one]
  split_ifs with h
  · rw [h, Fin.val_last, vCoeff_succ_last hA hδ]
    have h1 := vCoeff_mul_sq hδ l m 0
    rw [pow_zero, pow_zero, sub_self, mul_zero] at h1
    exact ((mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 hδ)).symm
  · rfl

end VRep

/-- The matrix of `K^(1/2)` on `V (l, m, a, b)`. -/
theorem smul_weightKHalf (A l : kˣ) (d : ℕ) : (l : k) • weightKHalf A 0 d =
    Matrix.diagonal fun i : Fin d => (l : k) * (((A ^ 2)⁻¹ : kˣ) : k) ^ (i : ℕ) := by
  rw [weightKHalf_zero, ← Matrix.diagonal_smul]
  rfl

/-- The matrix of `L^(1/2)` on `V (l, m, a, b)`. -/
theorem smul_weightKHalf_inv (A m : kˣ) (d : ℕ) : (m : k) • weightKHalf A⁻¹ 0 d =
    Matrix.diagonal fun i : Fin d => (m : k) * ((A ^ 2 : kˣ) : k) ^ (i : ℕ) := by
  rw [smul_weightKHalf, inv_pow, inv_inv]

/-- The module `V (l, m, a, b)` exists when `A ^ (2 N) = 1` and `A ^ 4 ≠ 1`. -/
theorem nonempty_vRep {A : kˣ} (hA : (A ^ 2) ^ (n + 1) = 1)
    (hδ : ((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k) ≠ 0) (l m : kˣ) (a b : k) :
    Nonempty (VRep A l m a b (n + 1)) := by
  have hA' : (A ^ 2)⁻¹ ^ (n + 1) = 1 := by rw [inv_pow, hA, inv_one]
  have hk := smul_weightKHalf A l (n + 1)
  have hl := smul_weightKHalf_inv A m (n + 1)
  have hq := (A ^ 2).mul_inv
  have hq' := (A ^ 2).inv_mul
  have hlk : ∀ i : ℕ, ((A ^ 2 : kˣ) : k) ^ i * (((A ^ 2)⁻¹ : kˣ) : k) ^ i = 1 := fun i => by
    rw [← mul_pow, hq, one_pow]
  refine (exists_algHom (A ^ 2)
    (kh := (l : k) • weightKHalf A 0 (n + 1))
    (khi := Matrix.diagonal fun i : Fin (n + 1) => ((l⁻¹ : kˣ) : k) * ((A ^ 2 : kˣ) : k) ^ (i : ℕ))
    (lh := (m : k) • weightKHalf A⁻¹ 0 (n + 1))
    (lhi := Matrix.diagonal fun i : Fin (n + 1) =>
      ((m⁻¹ : kˣ) : k) * (((A ^ 2)⁻¹ : kˣ) : k) ^ (i : ℕ))
    (e := cycleDown (n + 1) (fun j => vCoeff A l m j + a * b) a) (f := cycleUp (n + 1) b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).elim fun ρ h => ⟨ρ, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · rw [hk, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    linear_combination (l * ((l⁻¹ : kˣ) : k)) * hlk i + l.mul_inv
  · rw [hk, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    linear_combination (l * ((l⁻¹ : kˣ) : k)) * hlk i + l.mul_inv
  · rw [hl, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    linear_combination (m * ((m⁻¹ : kˣ) : k)) * hlk i + m.mul_inv
  · rw [hl, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    linear_combination (m * ((m⁻¹ : kˣ) : k)) * hlk i + m.mul_inv
  · rw [hk, hl, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    ring
  · rw [hk, cycleDown_eq]
    refine down_mul_diagonal _ _ fun i => ?_
    rw [pow_val_add_one hA']
    ring
  · rw [hl, cycleDown_eq]
    refine down_mul_diagonal _ _ fun i => ?_
    rw [pow_val_add_one hA]
    ring
  · rw [hk, cycleUp_eq]
    refine up_mul_diagonal _ _ fun i => ?_
    rw [pow_val_add_one hA']
    linear_combination -(l * (((A ^ 2)⁻¹ : kˣ) : k) ^ (i : ℕ)) * hq
  · rw [hl, cycleUp_eq]
    refine up_mul_diagonal _ _ fun i => ?_
    rw [pow_val_add_one hA]
    linear_combination -(m * ((A ^ 2 : kˣ) : k) ^ (i : ℕ)) * hq
  · rw [hk, hl, cycleDown_eq, cycleUp_eq, down_mul_up, up_mul_down, Matrix.diagonal_pow,
      Matrix.diagonal_pow, Matrix.diagonal_sub, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 1
    ext i
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, vCoeff_entries hA hδ]
    rw [vCoeff_sub_one hA hδ]
    have h1 := vCoeff_mul_sq hδ l m (i + 1)
    have h0 := vCoeff_mul_sq hδ l m i
    simp only [pow_succ _ (i : ℕ)] at h1
    apply mul_right_cancel₀ (pow_ne_zero 2 hδ)
    generalize ((A ^ 2 : kˣ) : k) = q at *
    generalize (((A ^ 2)⁻¹ : kˣ) : k) = q' at *
    linear_combination (q - q') * h1 - (q - q') * h0 + (q - q') *
      ((l : k) ^ 2 * (q * q ^ (i : ℕ) * q' ^ (i : ℕ) - q' * q' ^ (i : ℕ) * q' ^ (i : ℕ)) -
        (m : k) ^ 2 * (q * q ^ (i : ℕ) * q ^ (i : ℕ) - q' * q ^ (i : ℕ) * q' ^ (i : ℕ))) * hq

/-- The automorphism of `D_q B` that exchanges `K` with `L` and `E` with `F`. -/
theorem exists_swap (q : kˣ) : ∃ σ : BorelDouble q →ₐ[k] BorelDouble q,
    σ (gen q kHalf) = gen q lHalf ∧ σ (gen q lHalf) = gen q kHalf ∧ σ (gen q E) = gen q F ∧
      σ (gen q F) = gen q E := by
  refine exists_algHom q (lHalf_mul_lHalfInv q) (lHalfInv_mul_lHalf q) (kHalf_mul_kHalfInv q)
    (kHalfInv_mul_kHalf q) (kHalf_commute_lHalf q).symm (F_mul_lHalf q) (F_mul_kHalf q)
    (E_mul_lHalf q) (E_mul_kHalf q) ?_
  rw [← neg_sub (gen q E * gen q F), smul_neg, smul_E_mul_F_sub, neg_sub]

/-- The module `Ṽ (l, m, c)` is `V (m, l, 0, c)` with `K` and `L`, and `E` and `F`, exchanged. -/
theorem exists_vTildeRep {A : kˣ} {N : ℕ} {l m : kˣ} {c : k} (r : VRep A m l 0 c N)
    {σ : BorelDouble (A ^ 2) →ₐ[k] BorelDouble (A ^ 2)}
    (h₁ : σ (gen (A ^ 2) kHalf) = gen (A ^ 2) lHalf)
    (h₂ : σ (gen (A ^ 2) lHalf) = gen (A ^ 2) kHalf)
    (h₃ : σ (gen (A ^ 2) E) = gen (A ^ 2) F) (h₄ : σ (gen (A ^ 2) F) = gen (A ^ 2) E) :
    ∃ r' : VTildeRep A l m c N, r'.toAlgHom = r.toAlgHom.comp σ := by
  refine ⟨⟨r.toAlgHom.comp σ, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [AlgHom.comp_apply, h₁, r.map_lHalf]
  · rw [AlgHom.comp_apply, h₂, r.map_kHalf]
  · rw [AlgHom.comp_apply, h₃, r.map_F]
  · rw [AlgHom.comp_apply, h₄, r.map_E]
    simp only [zero_mul, add_zero]

/-- If a subalgebra acts by scalars, then it acts through a character. -/
theorem exists_character {R B : Type*} [Ring R] [Algebra k R] [Ring B] [Nontrivial B] [Algebra k B]
    (S : Subalgebra k R) (ρ : R →ₐ[k] B) (h : ∀ z ∈ S, ∃ c, ρ z = algebraMap k B c) :
    ∃ χ : S →ₐ[k] k, ∀ z : S, ρ z = algebraMap k B (χ z) := by
  have inj := FaithfulSMul.algebraMap_injective k B
  have h' (z : S) : (ρ.comp S.val) z ∈ (⊥ : Subalgebra k B) := by
    obtain ⟨c, hc⟩ := h z z.2
    exact Algebra.mem_bot.2 ⟨c, hc.symm⟩
  refine ⟨(Algebra.botEquivOfInjective inj).toAlgHom.comp ((ρ.comp S.val).codRestrict ⊥ h'),
    fun z => ?_⟩
  exact (congrArg Subtype.val
    ((Algebra.botEquivOfInjective inj).symm_apply_apply (((ρ.comp S.val).codRestrict ⊥ h') z))).symm

/-- A matrix that commutes with a diagonal matrix with distinct entries and with the matrix of `F`
on `V (l, m, a, b)` is a scalar matrix. -/
theorem exists_eq_algebraMap_of_commute {d : Fin (n + 1) → k} (hd : Function.Injective d) (b : k)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (h₁ : Commute M (Matrix.diagonal d))
    (h₂ : Commute M (cycleUp (n + 1) b)) : M = algebraMap k _ (M 0 0) := by
  have hM (i j : Fin (n + 1)) (hij : i ≠ j) : M i j = 0 := by
    have h := congrFun (congrFun h₁.eq i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    by_contra h0
    exact hij (hd (mul_right_cancel₀ h0 (h.symm.trans (mul_comm _ _))))
  have hM' : M = Matrix.diagonal fun i => M i i := by
    ext i j
    rw [Matrix.diagonal_apply]
    split_ifs with h
    · rw [h]
    · exact hM i j h
  have hs (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : M (i + 1) (i + 1) = M i i := by
    have h := congrFun (congrFun h₂.eq (i + 1)) i
    rw [hM', Matrix.mul_diagonal, Matrix.diagonal_mul, cycleUp_eq, Matrix.of_apply, if_pos rfl,
      if_neg hi] at h
    simpa using h
  have h0 (i : Fin (n + 1)) : M i i = M 0 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih, ← hs i.castSucc (Fin.castSucc_lt_last i).ne, Fin.coeSucc_eq_succ]
  rw [Matrix.algebraMap_eq_diagonal]
  nth_rw 1 [hM']
  congr 1
  ext i
  exact h0 i

/-- `F ^ m v_0 = v_m` on `V (l, m, a, b)`, for `m < N`. -/
theorem cycleUp_pow_apply (b : k) (m : ℕ) (hm : m ≤ n) (i : Fin (n + 1)) :
    (cycleUp (n + 1) b ^ m) i 0 = if i = (⟨m, by omega⟩ : Fin (n + 1)) then 1 else 0 := by
  induction m generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]; rfl
  | succ m ih =>
    have h (j : Fin (n + 1)) := ih (by omega) j
    rw [pow_succ', Matrix.mul_apply]
    simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hm1 : (⟨m, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_last] at this
      change m = n at this
      omega
    rw [cycleUp_eq, Matrix.of_apply, if_neg hm1]
    congr 1
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_add_one, if_neg hm1]

/-- `F ^ N v_0 = b v_0` on `V (l, m, a, b)`. -/
theorem cycleUp_pow_succ_apply (b : k) : (cycleUp (n + 1) b ^ (n + 1)) 0 0 = b := by
  rw [pow_succ', Matrix.mul_apply]
  simp only [cycleUp_pow_apply b n le_rfl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [cycleUp_eq, Matrix.of_apply, h, Fin.last_add_one, if_pos rfl, if_pos rfl]

section Values

variable {A l m : kˣ} {a b : k} (r : VRep A l m a b (n + 1))

/-- At a root of unity the centre acts on `V (l, m, a, b)` by scalars. -/
theorem exists_character_vRep (hq : IsPrimitiveRoot ((A ^ 2 : kˣ) : k) (n + 1)) :
    ∃ χ : Subalgebra.center k (BorelDouble (A ^ 2)) →ₐ[k] k,
      ∀ z : Subalgebra.center k (BorelDouble (A ^ 2)), r.toAlgHom z = algebraMap k _ (χ z) := by
  refine exists_character _ _ fun z hz => ⟨_, exists_eq_algebraMap_of_commute
    (d := fun i : Fin (n + 1) => (l : k) * (((A ^ 2)⁻¹ : kˣ) : k) ^ (i : ℕ))
    (fun i j h => ?_) b ?_ ?_⟩
  · have hq' : IsPrimitiveRoot (((A ^ 2)⁻¹ : kˣ) : k) (n + 1) := by
      rw [Units.val_inv_eq_inv_val]
      exact hq.inv
    exact Fin.ext (hq'.pow_inj i.2 j.2 (mul_left_cancel₀ l.ne_zero h))
  · have h : Commute (r.toAlgHom z) (r.toAlgHom (gen (A ^ 2) kHalf)) :=
      (Commute.map (Subalgebra.mem_center_iff.1 hz _) r.toAlgHom).symm
    rw [r.map_kHalf] at h
    generalize r.toAlgHom z = M at h ⊢
    rwa [smul_weightKHalf] at h
  · have h : Commute (r.toAlgHom z) (r.toAlgHom (gen (A ^ 2) F)) :=
      (Commute.map (Subalgebra.mem_center_iff.1 hz _) r.toAlgHom).symm
    rwa [r.map_F] at h

theorem vRep_kHalf_pow (N : ℕ) : r.toAlgHom (gen (A ^ 2) kHalf ^ N) 0 0 = (l : k) ^ N := by
  rw [map_pow, r.map_kHalf, smul_weightKHalf, Matrix.diagonal_pow, Matrix.diagonal_apply_eq]
  simp

theorem vRep_lHalf_pow (N : ℕ) : r.toAlgHom (gen (A ^ 2) lHalf ^ N) 0 0 = (m : k) ^ N := by
  rw [map_pow, r.map_lHalf, smul_weightKHalf_inv, Matrix.diagonal_pow, Matrix.diagonal_apply_eq]
  simp

theorem vRep_F_pow : r.toAlgHom (gen (A ^ 2) F ^ (n + 1)) 0 0 = b := by
  rw [map_pow, r.map_F, cycleUp_pow_succ_apply]

theorem vRep_kHalf_mul_lHalf :
    r.toAlgHom (gen (A ^ 2) kHalf * gen (A ^ 2) lHalf) 0 0 = (l : k) * m := by
  rw [map_mul, r.map_kHalf, r.map_lHalf, smul_weightKHalf_inv, smul_weightKHalf,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
  simp

/-- The Casimir element acts on `V (l, m, a, b)` by `a b + (q l² + q⁻¹ m²) / (q - q⁻¹)²`. -/
theorem vRep_casimir (hA : (A ^ 2) ^ (n + 1) = 1)
    (hδ : ((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k) ≠ 0) :
    r.toAlgHom (casimir (A ^ 2)) 0 0 * (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) ^ 2 =
      a * b * (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) ^ 2 +
        (((A ^ 2 : kˣ) : k) * (l : k) ^ 2 + (((A ^ 2)⁻¹ : kˣ) : k) * (m : k) ^ 2) := by
  have h1 := vCoeff_mul_sq hδ l m 1
  rw [QuantumSl2.BorelDouble.casimir, map_add, map_mul, map_smul, map_add, map_smul, map_smul,
    map_pow, map_pow, r.map_kHalf, r.map_lHalf, r.map_E, r.map_F, smul_weightKHalf_inv,
    smul_weightKHalf, cycleDown_eq, cycleUp_eq, down_mul_up, Matrix.diagonal_pow,
    Matrix.diagonal_pow]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Pi.pow_apply,
    smul_eq_mul, vCoeff_entries hA hδ, Fin.val_zero, zero_add, pow_zero, mul_one]
  have hq := (A ^ 2).mul_inv
  have hδ' := inv_mul_cancel₀ (pow_ne_zero 2 hδ)
  rw [pow_one, pow_one] at h1
  generalize ((A ^ 2 : kˣ) : k) = q at *
  generalize (((A ^ 2)⁻¹ : kˣ) : k) = q' at *
  linear_combination h1 + (q * (m : k) ^ 2 + q' * (l : k) ^ 2) * hδ' +
    (q - q') * ((l : k) ^ 2 - (m : k) ^ 2) * hq

end Values

section TildeValues

variable {A l m : kˣ} {c : k} (r : VTildeRep A l m c (n + 1))

/-- At a root of unity the centre acts on `Ṽ (l, m, c)` by scalars. -/
theorem exists_character_vTildeRep (hq : IsPrimitiveRoot ((A ^ 2 : kˣ) : k) (n + 1)) :
    ∃ χ : Subalgebra.center k (BorelDouble (A ^ 2)) →ₐ[k] k,
      ∀ z : Subalgebra.center k (BorelDouble (A ^ 2)), r.toAlgHom z = algebraMap k _ (χ z) := by
  refine exists_character _ _ fun z hz => ⟨_, exists_eq_algebraMap_of_commute
    (d := fun i : Fin (n + 1) => (m : k) * (((A ^ 2)⁻¹ : kˣ) : k) ^ (i : ℕ))
    (fun i j h => ?_) c ?_ ?_⟩
  · have hq' : IsPrimitiveRoot (((A ^ 2)⁻¹ : kˣ) : k) (n + 1) := by
      rw [Units.val_inv_eq_inv_val]
      exact hq.inv
    exact Fin.ext (hq'.pow_inj i.2 j.2 (mul_left_cancel₀ m.ne_zero h))
  · have h : Commute (r.toAlgHom z) (r.toAlgHom (gen (A ^ 2) lHalf)) :=
      (Commute.map (Subalgebra.mem_center_iff.1 hz _) r.toAlgHom).symm
    rw [r.map_lHalf] at h
    generalize r.toAlgHom z = M at h ⊢
    rwa [smul_weightKHalf] at h
  · have h : Commute (r.toAlgHom z) (r.toAlgHom (gen (A ^ 2) E)) :=
      (Commute.map (Subalgebra.mem_center_iff.1 hz _) r.toAlgHom).symm
    rwa [r.map_E] at h

theorem vTildeRep_kHalf_pow (N : ℕ) : r.toAlgHom (gen (A ^ 2) kHalf ^ N) 0 0 = (l : k) ^ N := by
  rw [map_pow, r.map_kHalf, smul_weightKHalf_inv, Matrix.diagonal_pow, Matrix.diagonal_apply_eq]
  simp

theorem vTildeRep_lHalf_pow (N : ℕ) : r.toAlgHom (gen (A ^ 2) lHalf ^ N) 0 0 = (m : k) ^ N := by
  rw [map_pow, r.map_lHalf, smul_weightKHalf, Matrix.diagonal_pow, Matrix.diagonal_apply_eq]
  simp

theorem vTildeRep_E_pow : r.toAlgHom (gen (A ^ 2) E ^ (n + 1)) 0 0 = c := by
  rw [map_pow, r.map_E, cycleUp_pow_succ_apply]

/-- The first column of the matrix of `F` on `Ṽ (l, m, c)` is zero. -/
theorem cycleDown_zero_apply (c : ℕ → k) (i : Fin (n + 1)) : cycleDown (n + 1) c 0 i 0 = 0 := by
  rw [cycleDown_eq, Matrix.of_apply]
  split_ifs with h h'
  · rfl
  · have h1 := congrArg Fin.val h
    rw [Fin.val_add_one, if_neg h', Fin.val_zero] at h1
    omega
  · rfl

theorem vTildeRep_F_pow : r.toAlgHom (gen (A ^ 2) F ^ (n + 1)) 0 0 = 0 := by
  rw [map_pow, r.map_F, pow_succ, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [cycleDown_zero_apply, mul_zero]

theorem vTildeRep_kHalf_mul_lHalf :
    r.toAlgHom (gen (A ^ 2) kHalf * gen (A ^ 2) lHalf) 0 0 = (l : k) * m := by
  rw [map_mul, r.map_kHalf, r.map_lHalf, smul_weightKHalf_inv, smul_weightKHalf,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
  simp

/-- The Casimir element acts on `Ṽ (l, m, c)` by `(q m² + q⁻¹ l²) / (q - q⁻¹)²`. -/
theorem vTildeRep_casimir (hδ : ((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k) ≠ 0) :
    r.toAlgHom (casimir (A ^ 2)) 0 0 * (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) ^ 2 =
      ((A ^ 2 : kˣ) : k) * (m : k) ^ 2 + (((A ^ 2)⁻¹ : kˣ) : k) * (l : k) ^ 2 := by
  have h : (cycleUp (n + 1) c * cycleDown (n + 1) (vCoeff A m l) 0) 0 0 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [cycleDown_zero_apply, mul_zero]
  rw [QuantumSl2.BorelDouble.casimir, map_add, map_mul, map_smul, map_add, map_smul, map_smul,
    map_pow, map_pow, r.map_kHalf, r.map_lHalf, r.map_E, r.map_F, smul_weightKHalf_inv,
    smul_weightKHalf, Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.add_apply, h]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Pi.pow_apply,
    smul_eq_mul, Fin.val_zero, zero_add, pow_zero, mul_one]
  have hδ' := inv_mul_cancel₀ (pow_ne_zero 2 hδ)
  linear_combination (((A ^ 2 : kˣ) : k) * (m : k) ^ 2 +
    (((A ^ 2)⁻¹ : kˣ) : k) * (l : k) ^ 2) * hδ'

end TildeValues

section TriangularPair

/-- The diagonal entries of a triangular matrix of determinant one are inverse to each other. -/
theorem triangularPair_diag (g : TriangularPair k) :
    g.1.1.1 0 0 * g.1.1.1 1 1 = 1 ∧ g.1.2.1 0 0 * g.1.2.1 1 1 = 1 := by
  have h1 := g.1.1.2
  have h2 := g.1.2.2
  have h3 : g.1.1.1 1 0 = 0 := g.2.1
  have h4 : g.1.2.1 0 1 = 0 := g.2.2
  rw [Matrix.det_fin_two] at h1 h2
  rw [h3, mul_zero, sub_zero] at h1
  rw [h4, zero_mul, sub_zero] at h2
  exact ⟨h1, h2⟩

/-- The trace of `g₋⁻¹ g₊`. -/
theorem trace_phi (g : TriangularPair k) : Matrix.trace (g.phi : Matrix (Fin 2) (Fin 2) k) =
    g.1.2.1 1 1 * g.1.1.1 0 0 + g.1.2.1 0 0 * g.1.1.1 1 1 - g.1.2.1 1 0 * g.1.1.1 0 1 := by
  have h3 : g.1.1.1 1 0 = 0 := g.2.1
  have h4 : g.1.2.1 0 1 = 0 := g.2.2
  rw [TriangularPair.phi, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
  simp [Fin.sum_univ_two, h3, h4]
  ring

/-- A pair of triangular matrices of determinant one is determined by four entries. -/
theorem triangularPair_ext {g g' : TriangularPair k} (h₁ : g.1.1.1 1 1 = g'.1.1.1 1 1)
    (h₂ : g.1.2.1 1 1 = g'.1.2.1 1 1) (h₃ : g.1.1.1 0 1 = g'.1.1.1 0 1)
    (h₄ : g.1.2.1 1 0 = g'.1.2.1 1 0) : g = g' := by
  have hg := triangularPair_diag g
  have hg' := triangularPair_diag g'
  have h₅ : g.1.1.1 0 0 = g'.1.1.1 0 0 := by
    have h := hg.1.trans hg'.1.symm
    rw [h₁] at h
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hg'.1) h
  have h₆ : g.1.2.1 0 0 = g'.1.2.1 0 0 := by
    have h := hg.2.trans hg'.2.symm
    rw [h₂] at h
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hg'.2) h
  have h₇ : g.1.1.1 1 0 = g'.1.1.1 1 0 := Eq.trans (b := 0) g.2.1 (Eq.symm g'.2.1)
  have h₈ : g.1.2.1 0 1 = g'.1.2.1 0 1 := Eq.trans (b := 0) g.2.2 (Eq.symm g'.2.2)
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · ext i j
    fin_cases i <;> fin_cases j
    exacts [h₅, h₃, h₇, h₁]
  · ext i j
    fin_cases i <;> fin_cases j
    exacts [h₆, h₈, h₄, h₂]

/-- A pair of triangular matrices with nonzero lower left entry is determined by its other entries
and by the trace of `g₋⁻¹ g₊`. -/
theorem triangularPair_ext_of_trace {g g' : TriangularPair k} (h₁ : g.1.1.1 1 1 = g'.1.1.1 1 1)
    (h₂ : g.1.2.1 1 1 = g'.1.2.1 1 1) (h₄ : g.1.2.1 1 0 = g'.1.2.1 1 0) (h0 : g'.1.2.1 1 0 ≠ 0)
    (htr : Matrix.trace (g.phi : Matrix (Fin 2) (Fin 2) k) =
      Matrix.trace (g'.phi : Matrix (Fin 2) (Fin 2) k)) : g = g' := by
  have hg := triangularPair_diag g
  have hg' := triangularPair_diag g'
  rw [h₁, h₂] at hg
  have h₅ := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hg'.1) (hg.1.trans hg'.1.symm)
  have h₆ := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hg'.2) (hg.2.trans hg'.2.symm)
  rw [trace_phi, trace_phi, h₁, h₂, h₄, h₅, h₆] at htr
  exact triangularPair_ext h₁ h₂ (mul_left_cancel₀ h0 (sub_right_injective htr)) h₄

end TriangularPair

/-- The entries of the pair of triangular matrices of a central character. -/
theorem ofCharacter_apply {q : kˣ} {N : ℕ} (hq : IsPrimitiveRoot (q : k) N) (hN : Odd N)
    (hN1 : N ≠ 1) (χ : Subalgebra.center k (BorelDouble q) →ₐ[k] k) {g : TriangularPair k}
    (hg : g = TriangularPair.ofCharacter q N
      (χ.comp (Subalgebra.inclusion (adjoin_pow_le_center q hq hN hN1)))) :
    g.1.1.1 1 1 = χ ⟨gen q kHalf ^ N, gen_pow_mem_center q hq hN hN1 _⟩ ∧
      g.1.2.1 1 1 = χ ⟨gen q lHalf ^ N, gen_pow_mem_center q hq hN hN1 _⟩ ∧
      g.1.1.1 0 1 = -((q : k) - ((q⁻¹ : kˣ) : k)) ^ N *
        χ ⟨gen q E ^ N, gen_pow_mem_center q hq hN hN1 _⟩ * g.1.1.1 0 0 ∧
      g.1.2.1 1 0 = ((q : k) - ((q⁻¹ : kˣ) : k)) ^ N * g.1.2.1 0 0 *
        χ ⟨gen q F ^ N, gen_pow_mem_center q hq hN hN1 _⟩ := by
  subst hg
  exact ⟨rfl, rfl, rfl, rfl⟩

section Character

variable {q : kˣ} {ρ : BorelDouble q →ₐ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k}
  {χ : Subalgebra.center k (BorelDouble q) →ₐ[k] k}
  (hχ : ∀ z : Subalgebra.center k (BorelDouble q), ρ z = algebraMap k _ (χ z))
include hχ

/-- A central character is the upper left entry of the matrices. -/
theorem character_eq_apply (z : Subalgebra.center k (BorelDouble q)) : χ z = ρ z 0 0 := by
  rw [hχ, Matrix.algebraMap_matrix_apply, if_pos rfl, Algebra.algebraMap_self_apply]

/-- The value of a central character on `K^(-1/2) L^(-1/2)`. -/
theorem character_boundaryElement {c : k} (hc : ρ (gen q kHalf * gen q lHalf) 0 0 = c) :
    χ ⟨boundaryElement q, boundaryElement_mem_center q⟩ * c = 1 := by
  have h1 : boundaryElement q * (gen q kHalf * gen q lHalf) = 1 := by
    rw [boundaryElement, (kHalfInv_commute_lHalfInv q).eq, mul_assoc, ← mul_assoc (gen q kHalfInv),
      kHalfInv_mul_kHalf, one_mul, lHalfInv_mul_lHalf]
  have h2 := congrFun (congrFun (congrArg ρ h1) 0) 0
  rw [map_mul, hχ ⟨boundaryElement q, boundaryElement_mem_center q⟩, map_one,
    Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, hc, Matrix.one_apply_eq] at h2
  exact h2

/-- The value of a central character on `γ = -(q - q⁻¹)² C H`. -/
theorem character_puncture {y : k}
    (hy : χ ⟨boundaryElement q, boundaryElement_mem_center q⟩ = y)
    (h : -(((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 • (casimir q * boundaryElement q)) ∈
      Subalgebra.center k (BorelDouble q)) :
    χ ⟨_, h⟩ = -(ρ (casimir q) 0 0 * ((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 * y) := by
  rw [character_eq_apply hχ, map_neg, map_smul, map_mul,
    hχ ⟨boundaryElement q, boundaryElement_mem_center q⟩, hy, Matrix.algebraMap_eq_diagonal,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  change -(_ * (_ * y)) = _
  ring

end Character

/-- A number `x` with `T_N x = -(w + w⁻¹)`, `N` odd, is `-(z + z⁻¹)` for a `z` with `z ^ N = w`. -/
theorem exists_pow_eq_of_eval_chebyshev [IsAlgClosed k] {N : ℕ} (hN : Odd N) {x w w' : k}
    (hw : w * w' = 1) (hx : (Chebyshev.C k N).eval x = -(w + w')) :
    ∃ z z' : k, z * z' = 1 ∧ z + z' = -x ∧ z ^ N = w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (C (1 : k) * X ^ 2 + C x * X + C 1)
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  rw [IsRoot.def] at hz
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hz
  have h1 : z * (-x - z) = 1 := by linear_combination -hz
  have h2 : z ^ N + (-x - z) ^ N = w + w' := by
    rw [← Chebyshev.eval_C_add_of_mul_eq_one h1, show z + (-x - z) = -x by ring,
      Chebyshev.C_eval_neg, hN.neg_one_pow, hx]
    ring
  have h3 : z ^ N * (-x - z) ^ N = 1 := by rw [← mul_pow, h1, one_pow]
  have h4 : (z ^ N - w) * (z ^ N - w') = 0 := by
    linear_combination z ^ N * h2 - h3 + hw
  rcases mul_eq_zero.1 h4 with h | h
  · exact ⟨z, -x - z, h1, by ring, sub_eq_zero.1 h⟩
  · refine ⟨-x - z, z, (mul_comm _ _).trans h1, by ring, ?_⟩
    rw [sub_eq_zero.1 h] at h2
    linear_combination h2

open scoped MatrixGroups in
/-- Let `q = A²` be a primitive `N`-th root of unity in an algebraically closed field, `N ≠ 1` odd.
If `T_N x = - tr (g₋⁻¹ g₊)` and `y ^ N` is the upper left entry of `g₋ g₊`, then the centre of
`D_q B` acts on one of the modules `V (l, m, a, b)` and `Ṽ (l, m, c)` by a character over
`g = (g₊, g₋)` with the value `x` at `γ = -(q - q⁻¹)² C H` and the value `y` at
`H = K^(-1/2) L^(-1/2)`. -/
theorem exists_vRep_or_vTildeRep [IsAlgClosed k] {A : kˣ} {N : ℕ}
    (hq : IsPrimitiveRoot ((A ^ 2 : kˣ) : k) N) (hN : Odd N) (hN1 : N ≠ 1) (g : TriangularPair k)
    {x y : k}
    (hx : (Chebyshev.C k N).eval x = -Matrix.trace (g.phi : Matrix (Fin 2) (Fin 2) k))
    (hy : y ^ N = (g.1.2 * g.1.1 : SL(2, k)).1 0 0) :
    ∃ (ρ : BorelDouble (A ^ 2) →ₐ[k] Matrix (Fin N) (Fin N) k)
      (χ : Subalgebra.center k (BorelDouble (A ^ 2)) →ₐ[k] k),
      ((∃ l m a b, ∃ r : VRep A l m a b N, r.toAlgHom = ρ) ∨
        ∃ l m c, ∃ r : VTildeRep A l m c N, r.toAlgHom = ρ) ∧
      (∀ z : Subalgebra.center k (BorelDouble (A ^ 2)), ρ z = algebraMap k _ (χ z)) ∧
      TriangularPair.ofCharacter (A ^ 2) N
        (χ.comp (Subalgebra.inclusion (adjoin_pow_le_center (A ^ 2) hq hN hN1))) = g ∧
      (∀ h, χ ⟨-((((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) ^ 2 •
        (casimir (A ^ 2) * boundaryElement (A ^ 2))), h⟩ = x) ∧
      χ ⟨boundaryElement (A ^ 2), boundaryElement_mem_center _⟩ = y := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hN.pos; omega⟩
  have hA : (A ^ 2) ^ (n + 1) = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have hδ := sub_inv_ne_zero (A ^ 2) (sq_ne_one (A ^ 2) hq hN hN1)
  have hg := triangularPair_diag g
  have hy' : y ^ (n + 1) = g.1.2.1 0 0 * g.1.1.1 0 0 := by
    rw [hy, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      show g.1.2.1 0 1 = 0 from g.2.2, zero_mul, add_zero]
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow n.succ_ne_zero] at hy'
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hg.2) (left_ne_zero_of_mul_eq_one hg.1) hy'.symm
  set q := ((A ^ 2 : kˣ) : k) with hqdef
  set q' := (((A ^ 2)⁻¹ : kˣ) : k) with hq'def
  have hqq : q * q' = 1 := (A ^ 2).mul_inv
  by_cases hf : g.1.2.1 1 0 = 0
  · have hx' : (Chebyshev.C k (n + 1 : ℕ)).eval x =
        -(g.1.2.1 1 1 * g.1.1.1 0 0 + g.1.2.1 0 0 * g.1.1.1 1 1) := by
      rw [hx, trace_phi, hf]
      ring
    obtain ⟨z, z', hzz, hzx, hz⟩ := exists_pow_eq_of_eval_chebyshev hN (by
      linear_combination (g.1.2.1 0 0 * g.1.2.1 1 1) * hg.1 + hg.2) hx'
    have hz' : z' ^ (n + 1) = g.1.2.1 0 0 * g.1.1.1 1 1 := by
      have h : z ^ (n + 1) * z' ^ (n + 1) = 1 := by rw [← mul_pow, hzz, one_pow]
      rw [hz] at h
      linear_combination (g.1.2.1 0 0 * g.1.1.1 1 1) * h -
        z' ^ (n + 1) * ((g.1.2.1 0 0 * g.1.2.1 1 1) * hg.1 + hg.2)
    obtain ⟨l₀, hl₀, hl₀'⟩ : ∃ l₀ : k, l₀ ^ 2 * y = q * z' ∧ l₀ ^ (n + 1) = g.1.1.1 1 1 := by
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (q * z' * y⁻¹) two_pos
      have ht1 : t ^ 2 * y = q * z' := by rw [ht, inv_mul_cancel_right₀ hy0]
      have ht2 : (t ^ (n + 1)) ^ 2 = g.1.1.1 1 1 ^ 2 := by
        have h := congrArg (· ^ (n + 1)) ht1
        simp only [mul_pow] at h
        rw [hq.pow_eq_one, one_mul, hz', hy', ← pow_mul, mul_comm 2, pow_mul] at h
        linear_combination (g.1.2.1 1 1 * g.1.1.1 1 1) * h -
          (t ^ (n + 1)) ^ 2 * ((g.1.2.1 0 0 * g.1.2.1 1 1) * hg.1 + hg.2) +
          g.1.1.1 1 1 ^ 2 * hg.2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht2 with h | h
      · exact ⟨t, ht1, h⟩
      · exact ⟨-t, by rw [neg_sq, ht1], by rw [hN.neg_pow, h, neg_neg]⟩
    have hl0 : l₀ ≠ 0 := by
      rintro rfl
      rw [zero_pow n.succ_ne_zero] at hl₀'
      exact right_ne_zero_of_mul_eq_one hg.1 hl₀'.symm
    let l : kˣ := Units.mk0 l₀ hl0
    let m : kˣ := Units.mk0 (l₀ * y)⁻¹ (inv_ne_zero (mul_ne_zero hl0 hy0))
    have hm : (m : k) = (l₀ * y)⁻¹ := rfl
    have hm' : (m : k) ^ (n + 1) = g.1.2.1 1 1 := by
      rw [hm, inv_pow, mul_pow, hl₀', hy']
      refine inv_eq_of_mul_eq_one_right ?_
      linear_combination (g.1.2.1 0 0 * g.1.2.1 1 1) * hg.1 + hg.2
    let c : k := -g.1.1.1 0 1 * g.1.1.1 1 1 / (q - q') ^ (n + 1)
    obtain ⟨r₀⟩ := nonempty_vRep hA hδ m l 0 c
    obtain ⟨σ, hσ₁, hσ₂, hσ₃, hσ₄⟩ := exists_swap (A ^ 2)
    obtain ⟨r, -⟩ := exists_vTildeRep r₀ hσ₁ hσ₂ hσ₃ hσ₄
    obtain ⟨χ, hχ⟩ := exists_character_vTildeRep r hq
    have hlm : (l : k) * m * y = 1 := by
      rw [hm]
      change l₀ * (l₀ * y)⁻¹ * y = 1
      field_simp
    have hH : χ ⟨boundaryElement (A ^ 2), boundaryElement_mem_center _⟩ = y := by
      have h := character_boundaryElement hχ (vTildeRep_kHalf_mul_lHalf r)
      linear_combination y * h - χ ⟨boundaryElement (A ^ 2), boundaryElement_mem_center _⟩ * hlm
    have hγ (h) : χ ⟨-((q - q') ^ 2 • (casimir (A ^ 2) * boundaryElement (A ^ 2))), h⟩ = x := by
      rw [character_puncture hχ hH h, vTildeRep_casimir r hδ, ← hqdef, ← hq'def]
      have hM : l₀ * m * y = 1 := hlm
      change -((q * m ^ 2 + q' * l₀ ^ 2) * y) = x
      linear_combination q * m ^ 2 * y * hzz + z * m ^ 2 * y * hl₀ - z * (l₀ * m * y + 1) * hM -
        q' * hl₀ - z' * hqq - hzx
    refine ⟨r.toAlgHom, χ, Or.inr ⟨l, m, c, r, rfl⟩, hχ, ?_, hγ, hH⟩
    obtain ⟨G, hG⟩ : ∃ G, G = TriangularPair.ofCharacter (A ^ 2) (n + 1) (χ.comp
      (Subalgebra.inclusion (adjoin_pow_le_center (A ^ 2) hq hN hN1))) := ⟨_, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ofCharacter_apply hq hN hN1 χ hG
    rw [← hG]
    have h₅ := (triangularPair_diag G).1
    rw [character_eq_apply hχ, vTildeRep_kHalf_pow] at h₁
    rw [character_eq_apply hχ, vTildeRep_lHalf_pow, hm'] at h₂
    rw [character_eq_apply hχ, vTildeRep_E_pow, ← hqdef, ← hq'def] at h₃
    rw [character_eq_apply hχ, vTildeRep_F_pow, mul_zero] at h₄
    refine triangularPair_ext (h₁.trans hl₀') h₂ ?_ (h₄.trans hf.symm)
    rw [h₃]
    rw [h₁.trans hl₀'] at h₅
    simp only [c]
    field_simp
    linear_combination g.1.1.1 0 1 * h₅
  · obtain ⟨l₀, hl₀⟩ := IsAlgClosed.exists_pow_nat_eq (g.1.1.1 1 1) n.succ_pos
    have hl0 : l₀ ≠ 0 := by
      rintro rfl
      rw [zero_pow n.succ_ne_zero] at hl₀
      exact right_ne_zero_of_mul_eq_one hg.1 hl₀.symm
    let l : kˣ := Units.mk0 l₀ hl0
    let m : kˣ := Units.mk0 (l₀ * y)⁻¹ (inv_ne_zero (mul_ne_zero hl0 hy0))
    have hm : (m : k) = (l₀ * y)⁻¹ := rfl
    have hm' : (m : k) ^ (n + 1) = g.1.2.1 1 1 := by
      rw [hm, inv_pow, mul_pow, hl₀, hy']
      refine inv_eq_of_mul_eq_one_right ?_
      linear_combination (g.1.2.1 0 0 * g.1.2.1 1 1) * hg.1 + hg.2
    let b : k := g.1.2.1 1 0 * g.1.2.1 1 1 / (q - q') ^ (n + 1)
    have hb0 : b ≠ 0 :=
      div_ne_zero (mul_ne_zero hf (right_ne_zero_of_mul_eq_one hg.2)) (pow_ne_zero _ hδ)
    let a : k := (-x * l₀ * m - (q * l₀ ^ 2 + q' * m ^ 2)) / ((q - q') ^ 2 * b)
    obtain ⟨r⟩ := nonempty_vRep hA hδ l m a b
    obtain ⟨χ, hχ⟩ := exists_character_vRep r hq
    have hlm : (l : k) * m * y = 1 := by
      rw [hm]
      change l₀ * (l₀ * y)⁻¹ * y = 1
      field_simp
    have hH : χ ⟨boundaryElement (A ^ 2), boundaryElement_mem_center _⟩ = y := by
      have h := character_boundaryElement hχ (vRep_kHalf_mul_lHalf r)
      linear_combination y * h - χ ⟨boundaryElement (A ^ 2), boundaryElement_mem_center _⟩ * hlm
    have hγ (h) : χ ⟨-((q - q') ^ 2 • (casimir (A ^ 2) * boundaryElement (A ^ 2))), h⟩ = x := by
      rw [character_puncture hχ hH h, vRep_casimir r hA hδ]
      have ha : a * b * (q - q') ^ 2 = -x * l₀ * m - (q * l₀ ^ 2 + q' * m ^ 2) := by
        simp only [a]
        field_simp
      rw [← hqdef, ← hq'def, ha]
      change -((-x * l * m - (q * l ^ 2 + q' * m ^ 2) +
        (q * (l : k) ^ 2 + q' * (m : k) ^ 2)) * y) = x
      linear_combination x * hlm
    refine ⟨r.toAlgHom, χ, Or.inl ⟨l, m, a, b, r, rfl⟩, hχ, ?_, hγ, hH⟩
    have hγmem := neg_mem ((Subalgebra.center k (BorelDouble (A ^ 2))).smul_mem (mul_mem
      (casimir_mem_center (A ^ 2) (sq_ne_one (A ^ 2) hq hN hN1))
      (boundaryElement_mem_center (A ^ 2))) ((q - q') ^ 2))
    have htr := eval_chebyshev_character (A ^ 2) (adjoin_pow_le_center (A ^ 2) hq hN hN1) χ hq hN
      hN1 hγmem
    obtain ⟨G, hG⟩ : ∃ G, G = TriangularPair.ofCharacter (A ^ 2) (n + 1) (χ.comp
      (Subalgebra.inclusion (adjoin_pow_le_center (A ^ 2) hq hN hN1))) := ⟨_, rfl⟩
    obtain ⟨h₁, h₂, -, h₄⟩ := ofCharacter_apply hq hN hN1 χ hG
    rw [← hG] at htr ⊢
    have h₅ := (triangularPair_diag G).2
    rw [character_eq_apply hχ, vRep_kHalf_pow] at h₁
    rw [character_eq_apply hχ, vRep_lHalf_pow, hm'] at h₂
    rw [character_eq_apply hχ, vRep_F_pow, ← hqdef, ← hq'def] at h₄
    refine triangularPair_ext_of_trace (h₁.trans hl₀) h₂ ?_ hf ?_
    · rw [h₄]
      rw [h₂] at h₅
      simp only [b]
      field_simp
      linear_combination h₅
    · rw [hγ hγmem, hx] at htr
      exact neg_injective htr.symm

open scoped MatrixGroups in
/-- Let `q` be a primitive `N`-th root of unity in an algebraically closed field, `N ≠ 1` odd.  The
values `(x, y)` of `γ = -(q - q⁻¹)² C H` and `H = K^(-1/2) L^(-1/2)` at the central characters of
`D_q B` over a pair `g = (g₊, g₋)` are the pairs with `T_N x = - tr (g₋⁻¹ g₊)` and `y ^ N` the upper
left entry of `g₋ g₊`. -/
theorem exists_character_center_iff [IsAlgClosed k] {q : kˣ} {N : ℕ}
    (hq : IsPrimitiveRoot (q : k) N) (hN : Odd N) (hN1 : N ≠ 1) (g : TriangularPair k)
    (hγ : -(((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 • (casimir q * boundaryElement q)) ∈
      Subalgebra.center k (BorelDouble q)) {x y : k} :
    (∃ χ : Subalgebra.center k (BorelDouble q) →ₐ[k] k,
      TriangularPair.ofCharacter q N
        (χ.comp (Subalgebra.inclusion (adjoin_pow_le_center q hq hN hN1))) = g ∧
      χ ⟨_, hγ⟩ = x ∧ χ ⟨boundaryElement q, boundaryElement_mem_center q⟩ = y) ↔
    (Chebyshev.C k N).eval x = -Matrix.trace (g.phi : Matrix (Fin 2) (Fin 2) k) ∧
      y ^ N = (g.1.2 * g.1.1 : SL(2, k)).1 0 0 := by
  constructor
  · rintro ⟨χ, rfl, rfl, rfl⟩
    exact ⟨eval_chebyshev_character q _ χ hq hN hN1 hγ, character_boundaryElement_pow q _ χ _⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨A₀, hA₀⟩ := IsAlgClosed.exists_pow_nat_eq (q : k) two_pos
    have hA0 : A₀ ≠ 0 := by
      rintro rfl
      exact q.ne_zero (by rw [← hA₀, zero_pow two_ne_zero])
    obtain ⟨A, rfl⟩ : ∃ A : kˣ, q = A ^ 2 :=
      ⟨Units.mk0 A₀ hA0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hA₀])⟩
    obtain ⟨-, χ, -, -, h₁, h₂, h₃⟩ := exists_vRep_or_vTildeRep hq hN hN1 g hx hy
    exact ⟨χ, h₁, h₂ _, h₃⟩

end ComplementaryLemmas.BorelDouble
