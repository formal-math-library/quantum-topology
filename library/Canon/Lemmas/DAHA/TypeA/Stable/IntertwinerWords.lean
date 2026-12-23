/-
The raising element X_1 π and its relations with the Y.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Representation

/-!
# Relations of the raising element

With `Φ = X_1 π` one has `Y_1 Φ = e q⁻¹ Φ Y_N` and `Y_(i+1) Φ = e Φ Y_i`, and `Φ` moves `T_i` to
`T_(i+1)`.

## Main results

* `DAHA.TypeA.up_mul_y`: `T_1 ⋯ T_k Y_(k+1) = π T_n ⋯ T_(k+1)`.
* `DAHA.TypeA.y_zero_mul_raise`, `DAHA.TypeA.y_succ_mul_raise`: the relations with `Φ`.
* `DAHA.TypeA.commute_tUnit_yLaurent_of_fixed`: `T_(j+1)` commutes with `f(Y)` for `f` fixed by
  `s_j`.
* `DAHA.TypeA.commute_tUnit_y`: `T_(j+1)` commutes with `Y_(i+1)` for `i ≠ j, j + 1`.
-/

noncomputable section

namespace DAHA.TypeA

namespace Words

/-- A product `t (p + k - 1) ⋯ t 0` splits at `p`. -/
theorem down_add {G : Type*} [Monoid G] (t : ℕ → G) (p k : ℕ) :
    down t (p + k) = down (fun i => t (p + i)) k * down t p := by
  induction k with
  | zero => simp [down]
  | succ k ih => rw [← Nat.add_assoc, down, down, ih, mul_assoc]

/-- A product `t 0 ⋯ t (p + k - 1)` splits at `p`. -/
theorem up_add {G : Type*} [Monoid G] (t : ℕ → G) (p k : ℕ) :
    up t (p + k) = up t p * up (fun i => t (p + i)) k := by
  induction k with
  | zero => simp [up]
  | succ k ih => rw [← Nat.add_assoc, up, up, ih, mul_assoc]

variable {G : Type*} [Group G] {n : ℕ} {t : ℕ → G} {x p e z : G}

/-- Moving a letter through `t (m + k - 1) ⋯ t m`. -/
theorem Rels.down_shift_from (R : Rels n t x p e z) {m j k : ℕ} (hm : m ≤ j) (hj : j + 1 < m + k)
    (hk : m + k ≤ n) :
    down (fun i => t (m + i)) k * t (j + 1) = t j * down (fun i => t (m + i)) k := by
  have hc : Commute (t (j + 1)) (down t m) :=
    commute_down t _ m fun i hi => (R.far i (j + 1) (by omega) (by omega)).symm
  have h := R.down_shift hj hk
  rw [down_add, mul_assoc, ← hc.eq, ← mul_assoc, ← mul_assoc] at h
  exact mul_right_cancel h

/-- Moving a letter through `t m ⋯ t (n - 1)`. -/
theorem Rels.up_shift_from (R : Rels n t x p e z) {m j : ℕ} (hm : m ≤ j) (hj : j + 1 < n) :
    up (fun i => t (m + i)) (n - m) * t j = t (j + 1) * up (fun i => t (m + i)) (n - m) := by
  have hc : Commute (t (j + 1)) (up t m) :=
    commute_up t _ m fun i hi => (R.far i (j + 1) (by omega) hj).symm
  have h := R.up_shift hj le_rfl
  conv at h => lhs; rw [show n = m + (n - m) by omega, up_add, mul_assoc]
  conv at h => rhs; rw [show n = m + (n - m) by omega, up_add, ← mul_assoc, hc.eq, mul_assoc]
  exact mul_left_cancel h

end Words

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The product `T_1 ⋯ T_k Y_(k+1)` is `π T_n ⋯ T_(k+1)`. -/
theorem up_mul_y {k : ℕ} (hk : k ≤ n) :
    Words.up (tUnit (n := n) (q := q) (e := e) (v := v)) k * y k =
      piUnit * Words.down (fun i => tUnit (k + i)) (n - k) := by
  induction k with
  | zero => simp [Words.up, y]
  | succ k ih =>
    have hs : Words.down (fun i => tUnit (n := n) (q := q) (e := e) (v := v) (k + i)) (n - k) =
        Words.down (fun i => tUnit (k + 1 + i)) (n - (k + 1)) * tUnit k := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Words.down_succ]
      simp [add_comm, add_left_comm]
    calc Words.up tUnit (k + 1) * y (k + 1)
        = Words.up tUnit k * y k * (tUnit k)⁻¹ := by rw [Words.up, y]; group
      _ = _ := by rw [ih (by omega), hs]; group

/-- The last element satisfies `T_1 ⋯ T_n Y_N = π`. -/
theorem up_mul_y_last :
    Words.up (tUnit (n := n) (q := q) (e := e) (v := v)) n * y n = piUnit := by
  simp [up_mul_y (le_refl n), Words.down]

/-- The raising element moves `T_(i+1)` to `T_(i+2)`. -/
theorem raise_mul_tUnit {i : ℕ} (hi : i + 1 < n) :
    (xUnit * piUnit : (ScaledAlgebra n q e v)ˣ) * tUnit i = tUnit (i + 1) * (xUnit * piUnit) := by
  have R := rels (n := n) (q := q) (e := e) (v := v)
  rw [mul_assoc, R.p_shift i hi, ← mul_assoc, (R.x_far (i + 1) (by omega) hi).eq, mul_assoc]

/-- The relation `Y_1 Φ = e q⁻¹ Φ Y_N`. -/
theorem y_zero_mul_raise :
    y 0 * (xUnit * piUnit : (ScaledAlgebra n q e v)ˣ) =
      scalar _ (e * q⁻¹) * (xUnit * piUnit) * y n := by
  have R := rels (n := n) (q := q) (e := e) (v := v)
  have hy : y n = (Words.up (tUnit (n := n) (q := q) (e := e) (v := v)) n)⁻¹ * piUnit :=
    eq_inv_mul_of_mul_eq up_mul_y_last
  calc y 0 * (xUnit * piUnit)
      = piUnit * Words.down tUnit n * xUnit * Words.up tUnit n *
          ((Words.up (tUnit (n := n) (q := q) (e := e) (v := v)) n)⁻¹ * piUnit) := by
        rw [y]; group
    _ = _ := by rw [R.y_x_up, hy]; group

/-- The relation `Y_(i+2) Φ = e Φ Y_(i+1)`. -/
theorem y_succ_mul_raise {i : ℕ} (hi : i < n) :
    y (i + 1) * (xUnit * piUnit : (ScaledAlgebra n q e v)ˣ) =
      scalar _ e * (xUnit * piUnit) * y i := by
  have R := rels (n := n) (q := q) (e := e) (v := v)
  induction i with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set t := tUnit (n := m + 1) (q := q) (e := e) (v := v)
    set W := Words.down (fun i => t (i + 1)) m with hW
    have hx : Commute xUnit W :=
      Words.commute_down _ _ m fun i hi => R.x_far (i + 1) (by omega) (by omega)
    have hp : piUnit * Words.down t m = W * piUnit :=
      Words.shift_down piUnit m fun i hi => R.p_shift i (by omega)
    simp only [y]
    rw [show (tUnit : ℕ → _) = t from rfl, Words.down_succ, ← hW]
    calc (t 0)⁻¹ * (piUnit * (W * t 0)) * (t 0)⁻¹ * (xUnit * piUnit)
        = (t 0)⁻¹ * piUnit * (W * xUnit) * piUnit := by group
      _ = (t 0)⁻¹ * (piUnit * xUnit) * (W * piUnit) := by rw [← hx.eq]; group
      _ = ((t 0)⁻¹ * scalar _ e) * (t 0 * xUnit * t 0) * piUnit * (W * piUnit) := by
          rw [R.p_x (by omega)]; group
      _ = scalar _ e * xUnit * (t 0 * (piUnit * piUnit)) * Words.down t m := by
          rw [← (R.e_central (t 0)⁻¹).eq, ← hp]; group
      _ = scalar _ e * xUnit * (piUnit * piUnit * t m) * Words.down t m := by
          rw [← R.p_sq m rfl]
      _ = scalar _ e * (xUnit * piUnit) * (piUnit * (W * t 0)) := by
          rw [show W * t 0 = t m * Words.down t m from (Words.down_succ t m).symm]; group
  | succ i ih =>
    have hF : (tUnit (i + 1))⁻¹ * (xUnit * piUnit : (ScaledAlgebra n q e v)ˣ) =
        (xUnit * piUnit) * (tUnit i)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← raise_mul_tUnit hi]
      group
    set F := (xUnit * piUnit : (ScaledAlgebra n q e v)ˣ)
    calc y (i + 1 + 1) * F = (tUnit (i + 1))⁻¹ * y (i + 1) * ((tUnit (i + 1))⁻¹ * F) := by
          rw [y]; group
      _ = (tUnit (i + 1))⁻¹ * (y (i + 1) * F) * (tUnit i)⁻¹ := by rw [hF]; group
      _ = ((tUnit (i + 1))⁻¹ * scalar _ e) * F * y i * (tUnit i)⁻¹ := by
          rw [ih (by omega)]; group
      _ = scalar _ e * ((tUnit (i + 1))⁻¹ * F) * y i * (tUnit i)⁻¹ := by
          rw [← (R.e_central _).eq]; group
      _ = scalar _ e * F * y (i + 1) := by rw [hF, y]; group

/-- The letter `T_(j+1)` commutes with `f(Y)` when `s_j` fixes `f`. -/
theorem commute_tUnit_yLaurent_of_fixed {j : ℕ} (hj : j < n) {f : Laurent K n}
    (hf : simpleSwap ⟨j, hj⟩ f = f) :
    Commute ((tUnit j : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) (yLaurent f) := by
  set g : Laurent K n := invertVars f
  have hs : (simpleSwap (⟨j, hj⟩ : Fin n)).toAlgHom.comp (invertVars (K := K)).toAlgHom =
      (invertVars (K := K)).toAlgHom.comp (simpleSwap (⟨j, hj⟩ : Fin n)).toAlgHom :=
    AddMonoidAlgebra.algHom_ext (fun a => by
      simp [invertVars, simpleSwap]) (Subsingleton.elim _ _)
  have hg : simpleSwap ⟨j, hj⟩ g = g :=
    (AlgHom.congr_fun hs f).trans (congrArg invertVars hf)
  have hd : dividedDifference ⟨j, hj⟩ g = 0 := by
    refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero ⟨j, hj⟩)) ?_
    rw [dividedDifference_spec, hg, sub_self, mul_zero]
  have h := tUnit_mul_ofLaurent (q := q) (e := e) (v := v) ⟨j, hj⟩ g
  rw [hg, hd, map_zero, smul_zero, add_zero] at h
  have hr := congrArg MulOpposite.unop (congrArg (reverseHom (n := n) (q := q) (e := e) (v := v)) h)
  simp only [map_mul, MulOpposite.unop_mul] at hr
  have ht : (reverseHom (n := n) (q := q) (e := e) (v := v)
      ((tUnit j : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)).unop = (tUnit j : (ScaledAlgebra n q e v)ˣ) :=
    congrArg MulOpposite.unop (congrArg Units.val (reverseHom_apply.2.2 j))
  rw [ht, ← yLaurent_apply] at hr
  exact hr.symm

/-- The letter `T_(j+1)` commutes with `Y_(i+1)` for `i ≠ j, j + 1`. -/
theorem commute_tUnit_y {i j : ℕ} (hj : j < n) (hi : i ≤ n) (h1 : i ≠ j) (h2 : i ≠ j + 1) :
    Commute ((tUnit j : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) (y i : (ScaledAlgebra n q e v)ˣ) := by
  have h := commute_tUnit_yLaurent_of_fixed (q := q) (e := e) (v := v) hj
    (f := mon (eps ⟨i, by omega⟩)) (by
      rw [simpleSwap_mon, swapExponent_eps_of_ne _ (by simp [Fin.ext_iff, h1])
        (by simp [Fin.ext_iff, h2])])
  rwa [yLaurent_mon_eps] at h

end DAHA.TypeA
