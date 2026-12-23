/-
The two steps that raise a joint eigenvector of the Y by one box.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Intertwiner

/-!
# Raising steps

The element `X_1 π` carries a joint eigenvector with eigenvalues `z` to one with eigenvalues
`q⁻¹ z (N-1), z 0, …, z (N-2)`.  Composed with the intertwiners along a tail this gives the two
steps that add a box.

## Main results

* `DAHA.TypeA.zeroStep`: the step that opens a new row.
* `DAHA.TypeA.nonzeroStep`: the step that lengthens the row at the slot before the tail.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v c : Kˣ}

/-! ### Compatibility of the `T` with the evaluation and the twist -/

/-- The evaluation of `T f`. -/
theorem evalRho_heckeUnit (hv : (v : K) ^ 2 ≠ 1) {i : ℕ} (hi : i < n) (f : Laurent K n) :
    evalRho v ((heckeUnit v i).val f) = (v : K) * evalRho v f := by
  have h1 := evaluation_mul_ofLaurent (q := 1) (e := 1) (v := v)
    ((tUnit i : (ScaledAlgebra n (1 : Kˣ) 1 v)ˣ) : ScaledAlgebra n (1 : Kˣ) 1 v) f
  have h2 := evaluation_mul_ofLaurent (q := 1) (e := 1) (v := v) 1 f
  rw [polynomialRep_tUnit_apply] at h1
  rw [one_mul, map_one, Module.End.one_apply] at h2
  rw [← h1, evaluation_tUnit_mul hv hi, h2]

/-- The evaluation of `T⁻¹ f`. -/
theorem evalRho_heckeInv (hv : (v : K) ^ 2 ≠ 1) {i : ℕ} (hi : i < n) (f : Laurent K n) :
    evalRho v (((heckeUnit v i)⁻¹).val f) = (↑v⁻¹ : K) * evalRho v f := by
  have h := evalRho_heckeUnit hv hi (((heckeUnit v i)⁻¹).val f)
  rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply] at h
  rw [h, Units.inv_mul_cancel_left]

/-- The evaluation after consecutive `T`. -/
theorem evalRho_chain (hv : (v : K) ^ 2 ≠ 1) {p k : ℕ} (hk : p + k ≤ n) (f : Laurent K n) :
    evalRho v ((Words.down (fun i => heckeUnit v (p + i)) k).val f) =
        (v : K) ^ k * evalRho v f ∧
      evalRho v ((Words.up (fun i => heckeUnit v (p + i)) k).val f) =
        (v : K) ^ k * evalRho v f ∧
      evalRho v (((Words.up (fun i => heckeUnit v (p + i)) k)⁻¹).val f) =
        (↑v⁻¹ : K) ^ k * evalRho v f := by
  induction k generalizing f with
  | zero => simp [Words.down, Words.up]
  | succ k ih =>
    simp only [Words.down, Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply,
      evalRho_heckeUnit hv (show p + k < n by omega), evalRho_heckeInv hv (show p + k < n by omega),
      (ih (by omega) _).1, (ih (by omega) _).2.1, (ih (by omega) _).2.2]
    exact ⟨by ring, by ring, by ring⟩

/-- The twist commutes with the `T`. -/
theorem minusTwist_heckeUnit (i : ℕ) (f : Laurent K n) :
    minusTwist (q := q) (e := e) (v := v) c ((heckeUnit v i).val f) =
        (heckeUnit v i).val (minusTwist (q := q) (e := e) (v := v) c f) ∧
      minusTwist (q := q) (e := e) (v := v) c (((heckeUnit v i)⁻¹).val f) =
        ((heckeUnit v i)⁻¹).val (minusTwist (q := q) (e := e) (v := v) c f) := by
  have h : minusEquiv (n := n) (q := q) (e := e) (v := v) c (tUnit i : (ScaledAlgebra n q e v)ˣ) =
      ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) :=
    congrArg Units.val ((xHom_apply c).2.2 i)
  have h' : minusEquiv (n := n) (q := q) (e := e) (v := v) c
      (↑(tUnit i : (ScaledAlgebra n q e v)ˣ)⁻¹ : ScaledAlgebra n q e v) =
      (↑(tUnit i : (ScaledAlgebra n q e v)ˣ)⁻¹ : ScaledAlgebra n q e v) :=
    congrArg Units.inv ((xHom_apply (n := n) (q := q) (e := e) (v := v) c).2.2 i)
  constructor
  · rw [← polynomialRep_tUnit_apply (q := q) (e := e), minusTwist_apply, h,
      polynomialRep_tUnit_apply]
  · rw [← polynomialRep_tUnit_inv_apply (q := q) (e := e), minusTwist_apply, h',
      polynomialRep_tUnit_inv_apply]

/-- The twist commutes with consecutive `T`. -/
theorem minusTwist_chain (p k : ℕ) (f : Laurent K n) :
    minusTwist (q := q) (e := e) (v := v) c
          ((Words.down (fun i => heckeUnit v (p + i)) k).val f) =
        (Words.down (fun i => heckeUnit v (p + i)) k).val
          (minusTwist (q := q) (e := e) (v := v) c f) ∧
      minusTwist (q := q) (e := e) (v := v) c
          (((Words.up (fun i => heckeUnit v (p + i)) k)⁻¹).val f) =
        ((Words.up (fun i => heckeUnit v (p + i)) k)⁻¹).val
          (minusTwist (q := q) (e := e) (v := v) c f) := by
  induction k generalizing f with
  | zero => simp [Words.down, Words.up]
  | succ k ih =>
    simp only [Words.down, Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply]
    exact ⟨by rw [(minusTwist_heckeUnit _ _).1, (ih f).1],
      by rw [(minusTwist_heckeUnit _ _).2, (ih f).2]⟩

/-- Consecutive `T` that act by `v`. -/
theorem up_apply_eigen {p k : ℕ} {f : Laurent K n}
    (h : ∀ i < k, (heckeUnit (n := n) v (p + i)).val f = (v : K) • f) :
    (Words.up (fun i => heckeUnit v (p + i)) k).val f = (v : K) ^ k • f := by
  induction k with
  | zero => simp [Words.up]
  | succ k ih =>
    rw [Words.up, Units.val_mul, Module.End.mul_apply, h k k.lt_succ_self, map_smul,
      ih fun i hi => h i (by omega), smul_smul, pow_succ']

/-! ### The raising element on eigenvectors -/

/-- The raising element acts by `π` followed by multiplication with `X_1`. -/
theorem polynomialRep_raise (f : Laurent K n) :
    scaledRep n q e v ((xUnit * piUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) f =
      laurentVar K n 0 * scaledShift q e f := by
  obtain ⟨hx, hp, -⟩ := polynomialRep_units n q e v
  rw [Units.val_mul, map_mul, Module.End.mul_apply]
  refine (LinearMap.congr_fun (congrArg Units.val hx) _).trans ?_
  rw [monUnit_apply]
  exact congrArg (fun g => mon (eps 0) * g) (LinearMap.congr_fun (congrArg Units.val hp) f)

/-- The word `T_1 ⋯ T_k` acts by the operators. -/
theorem polynomialRep_up_apply (k : ℕ) (f : Laurent K n) :
    scaledRep n q e v (Words.up tUnit k : (ScaledAlgebra n q e v)ˣ) f =
      (Words.up (heckeUnit (n := n) v) k).val f := by
  refine LinearMap.congr_fun (congrArg Units.val ((Words.map_up (Units.map
    (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n))) tUnit k).trans ?_)) f
  exact congrArg (fun g => Words.up g k) (funext (polynomialRep_units n q e v).2.2)

/-- The word `T_1 ⋯ T_k Y_(k+1)` on a polynomial. -/
theorem up_polynomialRep_y {k : ℕ} (hk : k ≤ n) (f : Laurent K n) :
    (Words.up (heckeUnit (n := n) v) k).val
        (scaledRep n q e v (y k : (ScaledAlgebra n q e v)ˣ) f) =
      scaledShift q e ((Words.down (fun i => heckeUnit v (k + i)) (n - k)).val f) := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n q e v
  have h := congrArg (Units.map
    (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n)))
    (up_mul_y (q := q) (e := e) (v := v) hk)
  rw [map_mul, map_mul, Words.map_down, hp] at h
  rw [← polynomialRep_up_apply (q := q) (e := e)]
  refine (LinearMap.congr_fun (congrArg Units.val h) f).trans ?_
  rw [show (_ ∘ fun i => tUnit (k + i)) = fun i => heckeUnit (n := n) v (k + i) from
    funext fun i => ht (k + i)]
  rfl

variable {z : ℕ → K} {f : Laurent K n}

/-- On a joint eigenvector `π` is `z (N - 1) T_1 ⋯ T_n`. -/
theorem IsEigen.shift_eq (hf : IsEigen q v z f) :
    scaledShift q 1 f = z n • (Words.up (heckeUnit (n := n) v) n).val f := by
  have h := up_polynomialRep_y (q := q) (e := 1) (v := v) (le_refl n) f
  rw [hf n le_rfl, map_smul, Nat.sub_self] at h
  rw [h]
  simp [Words.down]

/-- The raising element moves the last eigenvalue to the front and divides it by `q`. -/
theorem IsEigen.raise (hf : IsEigen q v z f) :
    IsEigen q v (fun i => if i = 0 then (↑q⁻¹ : K) * z n else z (i - 1))
      (laurentVar K n 0 * scaledShift q 1 f) := by
  intro i hi
  rw [← polynomialRep_raise (v := v), ← Module.End.mul_apply, ← map_mul, ← Units.val_mul]
  rcases i with - | i
  · rw [y_zero_mul_raise, Units.val_mul, Units.val_mul, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, hf n le_rfl, map_smul, map_smul, one_mul, scalar, Units.coe_map]
    simp [smul_smul, mul_comm (z n)]
  · rw [y_succ_mul_raise hi, show scalar (ScaledAlgebra n q 1 v) (1 : Kˣ) = 1 from map_one _, one_mul,
      Units.val_mul, map_mul, Module.End.mul_apply, hf i (by omega), map_smul]
    simp

/-- The raising element shifts the index of an eigenvalue `v` of `T`. -/
theorem heckeUnit_raise {j : ℕ} (hj : j + 1 < n)
    (h : (heckeUnit (n := n) v j).val f = (v : K) • f) :
    (heckeUnit (n := n) v (j + 1)).val (laurentVar K n 0 * scaledShift q e f) =
      (v : K) • (laurentVar K n 0 * scaledShift q e f) := by
  rw [← polynomialRep_raise (v := v), ← polynomialRep_tUnit_apply (q := q) (e := e),
    ← Module.End.mul_apply, ← map_mul, ← Units.val_mul, ← raise_mul_tUnit hj, Units.val_mul,
    map_mul, Module.End.mul_apply, polynomialRep_tUnit_apply, h, map_smul]

/-- The evaluation of the raised eigenvector. -/
theorem IsEigen.evalRho_raise (hv : (v : K) ^ 2 ≠ 1) (hf : IsEigen q v z f) :
    evalRho v (laurentVar K n 0 * scaledShift q 1 f) = z n * evalRho v f := by
  have h0 : evalRho v (laurentVar K n 0) = (↑v⁻¹ : K) ^ n := by
    rw [show (0 : ℕ) = ((0 : Fin (n + 1)) : ℕ) from rfl, laurentVar_val]
    simp [evalRho, mon, rhoScalar, eps, Pi.single_apply]
  have h := (evalRho_chain hv (p := 0) (k := n) (by omega) f).2.1
  simp only [Nat.zero_add] at h
  rw [map_mul, h0, hf.shift_eq, map_smul, h, smul_eq_mul]
  rw [mul_left_comm, ← mul_assoc ((↑v⁻¹ : K) ^ n), ← mul_pow, Units.inv_mul, one_pow, one_mul]

/-- The twist of the raised eigenvector. -/
theorem IsEigen.minusTwist_raise (hq : c * c = q) (hf : IsEigen q v z f) {κ : K}
    (hκ : minusTwist (q := q) (e := 1) (v := v) c f = κ • f) :
    minusTwist (q := q) (e := 1) (v := v) c (laurentVar K n 0 * scaledShift q 1 f) =
      (κ * ((↑c⁻¹ : K) * z n)) • (laurentVar K n 0 * scaledShift q 1 f) := by
  have hy := hf.raise 0 (Nat.zero_le n)
  have ht : minusEquiv (n := n) (q := q) (e := (1 : Kˣ)) (v := v) c
      ((xUnit * piUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) =
      ((scalar _ c * y 0 * (xUnit * piUnit) : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) := by
    rw [← mul_assoc _ xUnit]
    simp only [Units.val_mul, map_mul]
    exact congrArg₂ (· * ·) (congrArg Units.val (xHom_apply c).1)
      (congrArg Units.val (xHom_apply c).2.1)
  dsimp only at hy
  rw [if_pos rfl, ← polynomialRep_raise (v := v)] at hy
  rw [← polynomialRep_raise (v := v), minusTwist_apply, ht, hκ, map_smul, Units.val_mul,
    Units.val_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hy, scalar,
    Units.coe_map]
  have hc : (c : K) * (↑q⁻¹ : K) = ↑c⁻¹ := by
    rw [← hq, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]
  simp [smul_smul, ← hc]
  congr 1
  ring

/-! ### The two steps -/

/-- The step that opens a new row: with a tail from `s` on, `x_0 v^s T_1 ⋯ T_s` is the raising
element. -/
theorem zeroStep (hv : (v : K) ^ 2 ≠ 1) (hq : c * c = q) {s : ℕ} (hs : s ≤ n)
    (hf : IsEigen q v z f)
    (hT : ∀ j, s ≤ j → j < n → (heckeUnit (n := n) v j).val f = (v : K) • f)
    (hz : z n = ((v ^ (2 * (s : ℤ) - n) : Kˣ) : K)) :
    let f' := laurentVar K n 0 *
      (((v ^ s : Kˣ) : K) • (Words.up (heckeUnit (n := n) v) s).val f)
    f' = laurentVar K n 0 * scaledShift q 1 f ∧
      IsEigen q v (fun i => if i = 0 then (↑q⁻¹ : K) * z n else z (i - 1)) f' ∧
      (∀ j, s < j → j < n → (heckeUnit (n := n) v j).val f' = (v : K) • f') ∧
      evalRho v f' = z n * evalRho v f ∧
      ∀ κ : K, minusTwist (q := q) (e := 1) (v := v) c f = κ • f →
        minusTwist (q := q) (e := 1) (v := v) c f' = (κ * ((↑c⁻¹ : K) * z n)) • f' := by
  intro f'
  have hf' : f' = laurentVar K n 0 * scaledShift q 1 f := by
    have hup := Words.up_add (heckeUnit (n := n) v) s (n - s)
    rw [Nat.add_sub_cancel' hs] at hup
    rw [hf.shift_eq, hz, hup, Units.val_mul,
      Module.End.mul_apply, up_apply_eigen fun i hi => hT (s + i) (by omega) (by omega), map_smul,
      smul_smul]
    simp only [f']
    congr 2
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 2
    omega
  rw [hf']
  refine ⟨rfl, hf.raise, fun j h1 h2 => ?_, hf.evalRho_raise hv,
    fun κ hκ => hf.minusTwist_raise hq hκ⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact heckeUnit_raise h2 (hT i (by omega) (by omega))

/-- The step that lengthens the row at the slot `p` before the tail. -/
theorem nonzeroStep (hv : (v : K) ^ 2 ≠ 1) (hq : c * c = q) {p : ℕ} (hp : p ≤ n)
    (hf : IsEigen q v z f)
    (hT : ∀ j, p < j → j < n → (heckeUnit (n := n) v j).val f = (v : K) • f)
    (hz : ∀ j, p < j → j ≤ n → z j = ((v ^ ((n : ℤ) + 2 * p + 2 - 2 * j) : Kˣ) : K))
    (ha : ∀ m : ℤ, z p ≠ ((v ^ m : Kˣ) : K)) (hz0 : z p ≠ 0) :
    let f' := laurentVar K n 0 *
      (((v ^ (n - p) : Kˣ) : K) •
          scaledShift q 1 (((Words.up (fun i => heckeUnit (n := n) v (p + i)) (n - p))⁻¹).val f) -
        (v : K) ^ 2 • (((v ^ p : Kˣ) : K) • (Words.up (heckeUnit (n := n) v) p).val f))
    IsEigen q v (fun i => if i = 0 then (↑q⁻¹ : K) * z p else if i ≤ p then z (i - 1) else z i)
        f' ∧
      (∀ j, p < j → j < n → (heckeUnit (n := n) v j).val f' = (v : K) • f') ∧
      evalRho v f' = (z p - ((v ^ (n + 2) : Kˣ) : K)) * evalRho v f ∧
      ∀ κ : K, minusTwist (q := q) (e := 1) (v := v) c f = κ • f →
        minusTwist (q := q) (e := 1) (v := v) c f' = (κ * ((↑c⁻¹ : K) * z p)) • f' := by
  intro f'
  set k := n - p with hk
  have hn : n = p + k := by omega
  set u := (Words.down (fun i => heckeUnit (n := n) v (p + i)) k).val f with hu
  set w := ((Words.up (fun i => heckeUnit (n := n) v (p + i)) k)⁻¹).val f with hw
  set b := ((v ^ ((n : ℤ) + 2 - 2 * k) : Kˣ) : K) with hb
  set g := (-((v : K) ^ k / z p)) • (b • u - z p • w) with hg
  have hge : IsEigen q v (moveSlot z p k) g :=
    (isEigen_combination hT hf hz ha (le_of_eq hn.symm)).smul _
  have hgn : moveSlot z p k n = z p := by
    rw [moveSlot, if_neg (by omega), if_neg (by omega), if_pos hn]
  have hbv : (v : K) ^ k * b = (v : K) ^ 2 * (v : K) ^ p := by
    rw [hb, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← pow_add, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_add, ← zpow_natCast]
    congr 2
    omega
  have hf' : f' = laurentVar K n 0 * scaledShift q 1 g := by
    have hπ := up_polynomialRep_y (q := q) (e := 1) (v := v) hp f
    rw [hf p hp, map_smul, ← hk, ← hu] at hπ
    have hg1 : scaledShift q 1 g = (-((v : K) ^ k / z p)) • (b • scaledShift q 1 u - z p • scaledShift q 1 w) := by
      rw [hg, map_smul, map_sub, map_smul, map_smul]
    rw [hg1, ← hπ]
    simp only [f', ← hk, ← hw]
    congr 1
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    match_scalars
    · field_simp
    · field_simp
      linear_combination (norm := ring_nf) hbv
  have hgT : ∀ j, p ≤ j → j + 1 < n → (heckeUnit (n := n) v j).val g = (v : K) • g := by
    intro j h1 h2
    have R := operator_rels (n := n) (1 : Kˣ) 1 v
    have hd := congrArg Units.val (R.down_shift_from (k := n - p) h1 (by omega) (by omega))
    have hU := R.up_shift_from h1 h2
    have hU' := congrArg Units.val
      (show (Words.up (fun i => heckeUnit (n := n) v (p + i)) k)⁻¹ * heckeUnit v (j + 1) =
          heckeUnit v j * (Words.up (fun i => heckeUnit (n := n) v (p + i)) k)⁻¹ by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hk, hU]; group)
    rw [Units.val_mul, Units.val_mul] at hd hU'
    have e1 : (heckeUnit (n := n) v j).val u = (v : K) • u := by
      rw [hu, hk, ← Module.End.mul_apply, ← hd, Module.End.mul_apply,
        hT (j + 1) (by omega) h2, map_smul]
    have e2 : (heckeUnit (n := n) v j).val w = (v : K) • w := by
      rw [hw, ← Module.End.mul_apply, ← hU', Module.End.mul_apply,
        hT (j + 1) (by omega) h2, map_smul]
    rw [hg, map_smul, map_sub, map_smul, map_smul, e1, e2]
    module
  have hgR : z p * evalRho v g = (z p - ((v ^ (n + 2) : Kˣ) : K)) * evalRho v f := by
    obtain ⟨h1, -, h2⟩ := evalRho_chain hv (le_of_eq hn.symm) f
    rw [← hu] at h1
    rw [← hw] at h2
    have e : (v : K) ^ k * b * (v : K) ^ k = ((v ^ (n + 2) : Kˣ) : K) := by
      rw [hbv, Units.val_pow_eq_pow_val, ← pow_add, ← pow_add]
      congr 1
      omega
    have e' : (v : K) ^ k * (↑v⁻¹ : K) ^ k = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hg, map_smul, map_sub, map_smul, map_smul, h1, h2, ← e]
    simp only [smul_eq_mul]
    field_simp
    linear_combination (z p * evalRho v f) * e'
  rw [hf']
  refine ⟨hge.raise.congr fun i hi => ?_, fun j h1 h2 => ?_, ?_, fun κ hκ => ?_⟩
  · rw [hgn]
    split_ifs with h0 h1
    · rfl
    · rw [moveSlot, if_pos (by omega)]
    · rw [moveSlot, if_neg (by omega), if_pos (by omega), Nat.sub_add_cancel (by omega)]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact heckeUnit_raise h2 (hgT i (by omega) h2)
  · rw [hge.evalRho_raise hv, hgn, hgR]
  · rw [← hgn]
    refine hge.minusTwist_raise hq ?_
    rw [hg, map_smul, map_sub, map_smul, map_smul, hu, hw, (minusTwist_chain p k f).1,
      (minusTwist_chain p k f).2, hκ, map_smul, map_smul]
    module

end DAHA.TypeA
