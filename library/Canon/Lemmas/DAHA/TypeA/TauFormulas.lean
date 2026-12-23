/-
Cherednik's formulas determine the automorphisms τ₊ and τ₋.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.DAHA.TypeA.WeightTau

/-!
# The formulas that determine `τ₊` and `τ₋`

For the fundamental weight `ω_k` put `X_(ω_k) = X_1 ⋯ X_k` and `Y_(ω_k) = Y_1 ⋯ Y_k`.  Cherednik
gives `τ₊` by its values on the `X_b`, the `T_i` and the `Y_(ω_k)`, and `τ₋` by those on the `Y_b`,
the `T_i` and the `X_(ω_k)`.  Each of the two is the only automorphism with his values, in the form
of `GL_N` and on the weight lattice of `A_n`.

The products are powers, `X_1 ⋯ X_(k+1) = (X_1 T_1 ⋯ T_k)^(k+1)` and, by the anti-involution,
`Y_1 ⋯ Y_(k+1) = (Y_1 T_1⁻¹ ⋯ T_k⁻¹)^(k+1)`, and the base of each power moves the factors of the
other product one step on.

## Main results

* `DAHA.TypeA.eq_tauPlus_iff`, `DAHA.TypeA.eq_tauMinus_iff`: the form of `GL_N`.
* `DAHA.TypeA.eq_weightTauPlus_iff`, `DAHA.TypeA.eq_weightTauMinus_iff`: the weight lattice.
-/

noncomputable section

namespace DAHA.TypeA

/-- If `p` moves `a i` to `a (i + 1)` up to a central factor, the powers of `a 0 * p` are the
products of the `a i` times the powers of `p`. -/
theorem mul_pow_of_shift {G : Type*} [Group G] {p c : G} {a : ℕ → G} (hc : ∀ g, Commute c g)
    {k : ℕ} (h : ∀ i < k, p * a i = c * a (i + 1) * p) {j : ℕ} (hj : j ≤ k + 1) :
    (a 0 * p) ^ j = c ^ j.choose 2 * ((List.range j).map a).prod * p ^ j := by
  have hs (m) : ((List.range (m + 1)).map a).prod = ((List.range m).map a).prod * a m := by
    simp [List.range_succ]
  have move (m) (hm : m ≤ k) : a 0 * p * ((List.range m).map a).prod =
      c ^ m * ((List.range (m + 1)).map a).prod * p := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hcm := (hc ((List.range (m + 1)).map a).prod).eq
      rw [hs m, ← mul_assoc, ih (by omega), mul_assoc, h m (by omega), hs (m + 1), pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc _ c, ← hcm, mul_assoc]
  induction j with
  | zero => simp
  | succ j ih =>
    have hcj := ((hc (a 0 * p)).pow_left (j.choose 2)).eq
    have hb : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right, add_comm]
    rw [pow_succ', ih (by omega), ← mul_assoc, ← mul_assoc, ← hcj, mul_assoc _ (a 0 * p),
      move j (by omega), hb, pow_add, pow_succ' p]
    simp only [mul_assoc]

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- `X_1 ⋯ X_(k+1) = (X_1 T_1 ⋯ T_k)^(k+1)`. -/
theorem prod_x {k : ℕ} (hk : k ≤ n) :
    ((List.range (k + 1)).map (x : ℕ → (ScaledAlgebra n q e v)ˣ)).prod =
      (xUnit * Words.up tUnit k) ^ (k + 1) := by
  have h (m) : ((List.range m).map (x : ℕ → (ScaledAlgebra n q e v)ˣ)).prod =
      Words.liftProd tUnit xUnit m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.range_succ, ih, Words.liftProd, x]
  rw [rels.pow_x_up hk, h]

/-- `Y_1 ⋯ Y_(k+1) = (Y_1 T_1⁻¹ ⋯ T_k⁻¹)^(k+1)`. -/
theorem prod_y {k : ℕ} (hk : k ≤ n) :
    ((List.range (k + 1)).map (y : ℕ → (ScaledAlgebra n q e v)ˣ)).prod =
      (y 0 * (Words.down tUnit k)⁻¹) ^ (k + 1) := by
  let t : ℕ → (ScaledAlgebra n q e v)ˣ := tUnit
  let F := Units.map (reverseHom (n := n) (q := q) (e := e) (v := v)).toMonoidHom
  let φ (g : (ScaledAlgebra n q e v)ˣ) := opUnit (MulOpposite.op g)
  have hφ (g h) : φ (g * h) = φ h * φ g := by simp [φ]
  obtain ⟨hx, -, ht⟩ := reverseHom_apply (n := n) (q := q) (e := e) (v := v)
  have hup (i) : F (Words.up t i) = φ (Words.down t i) := by
    induction i with
    | zero => exact (map_one F).trans (map_one opUnit).symm
    | succ i ih => rw [Words.up, Words.down, map_mul, ih, hφ]; exact congrArg _ (ht i)
  have hdown (i) : F (Words.down t i) = φ (Words.up t i) := by
    induction i with
    | zero => exact (map_one F).trans (map_one opUnit).symm
    | succ i ih => rw [Words.up, Words.down, map_mul, ih, hφ]; exact congrArg (· * _) (ht i)
  have hxi (i) : F (x i) = φ (y i)⁻¹ := by
    rw [y_eq i, x, Words.lift, map_mul, map_mul, hup, hdown, show F xUnit = φ (y 0)⁻¹ from hx,
      ← hφ, ← hφ, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
  have hprod (m) : F ((List.range m).map x).prod = φ ((List.range m).map y).prod⁻¹ := by
    induction m with
    | zero => exact (map_one F).trans (map_one opUnit).symm
    | succ m ih => simp [List.range_succ, ih, hxi, hφ]
  have h := hprod (k + 1)
  rw [prod_x hk, map_pow, map_mul, hup, show F xUnit = φ (y 0)⁻¹ from hx, ← hφ,
    show φ _ ^ (k + 1) = φ ((Words.down t k * (y 0)⁻¹) ^ (k + 1)) from
      (map_pow opUnit _ _).symm] at h
  rw [← inv_inj, ← MulOpposite.op_injective (Units.opEquiv.symm.injective h), ← inv_pow,
    mul_inv_rev, inv_inv]

/-- `Y_1 T_1⁻¹ ⋯ T_k⁻¹ = π T_n ⋯ T_(k+1)` moves `X_1, …, X_k` one step on. -/
theorem y_down_inv_mul_x {i k : ℕ} (hi : i < k) (hk : k ≤ n) :
    y 0 * (Words.down tUnit k)⁻¹ * (x i : (ScaledAlgebra n q e v)ˣ) =
      scalar _ e * x (i + 1) * (y 0 * (Words.down tUnit k)⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have R := rels (n := k + m) (q := q) (e := e) (v := v)
  let t : ℕ → (ScaledAlgebra (k + m) q e v)ˣ := tUnit
  have hd : Commute (x i) (Words.down (fun i => t (k + i)) m) :=
    Words.commute_down _ _ _ fun j hj => (R.t_lift (by omega) (by omega) (by omega) (by omega)).symm
  rw [show (y 0 : (ScaledAlgebra (k + m) q e v)ˣ) = piUnit * Words.down t (k + m) from rfl,
    Words.down_add, ← mul_assoc, mul_inv_cancel_right, mul_assoc, ← hd.eq, ← mul_assoc, ← mul_assoc,
    show piUnit * x i = _ from R.p_lift (by omega)]
  rfl

/-- `X_1 T_1 ⋯ T_k` moves `Y_1, …, Y_k` one step on. -/
theorem x_up_mul_y {i k : ℕ} (hi : i < k) (hk : k ≤ n) :
    xUnit * Words.up tUnit k * (y i : (ScaledAlgebra n q e v)ˣ) =
      (scalar _ e)⁻¹ * y (i + 1) * (xUnit * Words.up tUnit k) := by
  have R := rels (n := n) (q := q) (e := e) (v := v)
  let t : ℕ → (ScaledAlgebra n q e v)ˣ := tUnit
  induction i with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hi)
    have hu : Commute (y 0) (Words.up (fun i => t (1 + i)) m) :=
      Words.commute_up _ _ _ fun j hj => R.y_far (by omega) (by omega)
    rw [Words.up_add, show Words.up tUnit 1 = t 0 by simp [Words.up, t], mul_assoc, mul_assoc,
      ← hu.eq, ← mul_assoc, ← mul_assoc, show xUnit * t 0 * y 0 = _ from R.x_t_y (by omega)]
    simp only [y, mul_assoc, t]
  | succ i ih =>
    have h : xUnit * Words.up t k * (t i)⁻¹ = (t (i + 1))⁻¹ * (xUnit * Words.up t k) := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq, mul_assoc, R.up_shift hi hk,
        ← mul_assoc, ← mul_assoc, (R.x_far (i + 1) (by omega) (by omega)).eq]
    have he := (R.e_central (t (i + 1))).inv_inv.eq
    have ih := ih (by omega)
    change xUnit * Words.up t k * ((t i)⁻¹ * y i * (t i)⁻¹) =
      (scalar _ e)⁻¹ * ((t (i + 1))⁻¹ * y (i + 1) * (t (i + 1))⁻¹) * (xUnit * Words.up t k)
    change xUnit * Words.up t k * y i = _ at ih
    generalize xUnit * Words.up t k = w at h ih ⊢
    calc w * ((t i)⁻¹ * y i * (t i)⁻¹) = w * (t i)⁻¹ * y i * (t i)⁻¹ := by simp only [mul_assoc]
      _ = (t (i + 1))⁻¹ * (scalar _ e)⁻¹ * y (i + 1) * (w * (t i)⁻¹) := by
          rw [h, mul_assoc _ w, ih, ← h]
          simp only [mul_assoc]
      _ = _ := by
          rw [h, ← he]
          simp only [mul_assoc]

/-- The value of `π ↦ c X_1 π` at `Y_1 ⋯ Y_k`. -/
theorem map_piHom_prod_y (c : Kˣ) {k : ℕ} (hk : k ≤ n + 1) :
    Units.map (piHom c).toMonoidHom ((List.range k).map y).prod =
      scalar (ScaledAlgebra n q e v) (c ^ k * e ^ k.choose 2) *
        (((List.range k).map x).prod * ((List.range k).map y).prod) := by
  rcases k with _ | k
  · simp [scalar]
  let F := Units.map (piHom (n := n) (q := q) (e := e) (v := v) c).toMonoidHom
  obtain ⟨-, hp, ht⟩ := piHom_apply (n := n) (q := q) (e := e) (v := v) c
  have hd (i) : F (Words.down tUnit i) = Words.down tUnit i :=
    (Words.map_down F _ i).trans (congrArg (fun t => Words.down t i) (funext ht))
  have h : F (y 0 * (Words.down tUnit k)⁻¹) =
      scalar _ c * (x 0 * (y 0 * (Words.down tUnit k)⁻¹)) := by
    rw [map_mul, map_inv, hd, show F (y 0) = F piUnit * F (Words.down tUnit n) from map_mul F _ _,
      hd, show F piUnit = _ from hp, x, Words.lift_zero, y]
    simp only [mul_assoc]
  rw [prod_y (by omega), map_pow, show Units.map _ _ = _ from h, (scalar_central c _).mul_pow,
    mul_pow_of_shift (a := x) (scalar_central e) (fun i hi => y_down_inv_mul_x hi (by omega))
      le_rfl, ← mul_assoc, ← mul_assoc, ← mul_assoc, scalar, scalar, scalar, map_mul, map_pow,
    map_pow]

/-- The value of `X_1 ↦ c Y_1 X_1` at `X_1 ⋯ X_k`. -/
theorem map_xHom_prod_x (c : Kˣ) {k : ℕ} (hk : k ≤ n + 1) :
    Units.map (xHom c).toMonoidHom ((List.range k).map x).prod =
      scalar (ScaledAlgebra n q e v) (c ^ k * e⁻¹ ^ k.choose 2) *
        (((List.range k).map y).prod * ((List.range k).map x).prod) := by
  rcases k with _ | k
  · simp [scalar]
  let F := Units.map (xHom (n := n) (q := q) (e := e) (v := v) c).toMonoidHom
  obtain ⟨hx, -, ht⟩ := xHom_apply (n := n) (q := q) (e := e) (v := v) c
  have h : F (xUnit * Words.up tUnit k) = scalar _ c * (y 0 * (xUnit * Words.up tUnit k)) := by
    rw [map_mul, show F xUnit = _ from hx, (Words.map_up F _ k).trans
      (congrArg (fun t => Words.up t k) (funext ht))]
    simp only [mul_assoc]
  rw [prod_x (by omega), map_pow, show Units.map _ _ = _ from h, (scalar_central c _).mul_pow,
    mul_pow_of_shift (a := y) (c := (scalar _ e)⁻¹) (fun g => (scalar_central e g).inv_left)
      (fun i hi => x_up_mul_y hi (by omega)) le_rfl, ← mul_assoc, ← mul_assoc, ← mul_assoc, scalar,
    scalar, scalar, map_mul, map_pow, map_pow, map_inv]

/-- The values of `π ↦ c X_1 π`. -/
theorem plusEquiv_values (c : Kˣ) (i : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    plusEquiv c (x i).val = (x i : (ScaledAlgebra n q e v)ˣ).val ∧
      plusEquiv c (tUnit i).val = (tUnit i : (ScaledAlgebra n q e v)ˣ).val ∧
      plusEquiv c ((List.range k).map y).prod.val = (c ^ k * e ^ k.choose 2) •
        (((List.range k).map x).prod * ((List.range k).map y).prod :
          (ScaledAlgebra n q e v)ˣ).val := by
  let F := Units.map (piHom (n := n) (q := q) (e := e) (v := v) c).toMonoidHom
  obtain ⟨hx, -, ht⟩ := piHom_apply (n := n) (q := q) (e := e) (v := v) c
  refine ⟨congrArg Units.val (show F (x i) = x i from ?_), congrArg Units.val (ht i),
    (congrArg Units.val (map_piHom_prod_y c hk)).trans ?_⟩
  · exact (Words.map_lift F _ _ i).trans (congrArg₂ (fun t a => Words.lift t a i) (funext ht) hx)
  · rw [Units.smul_def, Algebra.smul_def]
    rfl

/-- The values of `X_1 ↦ c Y_1 X_1`. -/
theorem minusEquiv_values (c : Kˣ) (i : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    minusEquiv c (y i).val = (y i : (ScaledAlgebra n q e v)ˣ).val ∧
      minusEquiv c (tUnit i).val = (tUnit i : (ScaledAlgebra n q e v)ˣ).val ∧
      minusEquiv c ((List.range k).map x).prod.val = (c ^ k * e⁻¹ ^ k.choose 2) •
        (((List.range k).map y).prod * ((List.range k).map x).prod :
          (ScaledAlgebra n q e v)ˣ).val := by
  let F := Units.map (xHom (n := n) (q := q) (e := e) (v := v) c).toMonoidHom
  obtain ⟨-, hp, ht⟩ := xHom_apply (n := n) (q := q) (e := e) (v := v) c
  refine ⟨congrArg Units.val (show F (y i) = y i from ?_), congrArg Units.val (ht i),
    (congrArg Units.val (map_xHom_prod_x c hk)).trans ?_⟩
  · induction i with
    | zero => exact map_y_zero hp ht
    | succ i ih =>
      rw [y, map_mul, map_mul, map_inv]
      exact congrArg₂ (fun t w => t⁻¹ * w * t⁻¹) (ht i) ih
  · rw [Units.smul_def, Algebra.smul_def]
    rfl

/-- Algebra maps agree as soon as they agree on `X_1`, `Y_1` and the `T_i`. -/
theorem hom_ext_y {B : Type*} [Ring B] [_root_.Algebra K B] {f g : ScaledAlgebra n q e v →ₐ[K] B}
    (hx : f (x 0).val = g (x 0).val) (hy : f (y 0).val = g (y 0).val)
    (ht : ∀ i < n, f (tUnit i).val = g (tUnit i).val) : f = g := by
  let F := Units.map f.toMonoidHom
  let G := Units.map g.toMonoidHom
  have hd (k) (hk : k ≤ n) : F (Words.down tUnit k) = G (Words.down tUnit k) := by
    induction k with
    | zero => exact (map_one F).trans (map_one G).symm
    | succ k ih =>
      rw [Words.down, map_mul, map_mul, ih (by omega)]
      exact congrArg (· * _) (Units.ext (ht k hk))
  refine hom_ext (by rwa [show x 0 = xUnit from Words.lift_zero _ _] at hx) ?_ ht
  have h : F (y 0) = G (y 0) := Units.ext hy
  rw [y, map_mul, map_mul, hd n le_rfl] at h
  exact congrArg Units.val (mul_right_cancel h)

variable {r u : Kˣ}

/-- **Cherednik's formulas determine `τ₊`.** An automorphism is `τ₊` exactly when it fixes the
`X_i` and the `T_i` and sends `Y_(ω_k)` to `q^(-(ω_k, ω_k)/2) X_(ω_k) Y_(ω_k)` for every fundamental
weight `ω_k`, with `q = r²`, `X_(ω_k) = X_1 ⋯ X_k`, `Y_(ω_k) = Y_1 ⋯ Y_k` and `(ω_k, ω_k) = k`. -/
theorem eq_tauPlus_iff {f : Algebra n (r ^ 2) v ≃ₐ[K] Algebra n (r ^ 2) v} :
    f = tauPlus r ↔
      (∀ i ≤ n, f (x i).val = (x i).val) ∧ (∀ i < n, f (tUnit i).val = (tUnit i).val) ∧
      ∀ k ≤ n + 1, f ((List.range k).map y).prod.val =
        (r ^ k)⁻¹ • (((List.range k).map x).prod * ((List.range k).map y).prod).val := by
  have h (i) {k} (hk : k ≤ n + 1) := plusEquiv_values (q := r ^ 2) (e := 1) (v := v) r⁻¹ i hk
  simp only [one_pow, mul_one, inv_pow] at h
  refine ⟨?_, fun ⟨hx, ht, hy⟩ => AlgEquiv.coe_toAlgHom_injective
    (hom_ext_y ((hx 0 n.zero_le).trans (h 0 le_rfl).1.symm) ?_
      fun i hi => (ht i hi).trans (h i le_rfl).2.1.symm)⟩
  · rintro rfl
    exact ⟨fun i _ => (h i le_rfl).1, fun i _ => (h i le_rfl).2.1, fun k hk => (h 0 hk).2.2⟩
  · change f (y 0).val = plusEquiv r⁻¹ (y 0).val
    simpa using (hy 1 (by omega)).trans (h 0 (by omega)).2.2.symm

/-- **Cherednik's formulas determine `τ₋`.** An automorphism is `τ₋` exactly when it fixes the
`Y_i` and the `T_i` and sends `X_(ω_k)` to `q^((ω_k, ω_k)/2) Y_(ω_k) X_(ω_k)` for every fundamental
weight `ω_k`, with `q = r²`, `X_(ω_k) = X_1 ⋯ X_k`, `Y_(ω_k) = Y_1 ⋯ Y_k` and `(ω_k, ω_k) = k`. -/
theorem eq_tauMinus_iff {f : Algebra n (r ^ 2) v ≃ₐ[K] Algebra n (r ^ 2) v} :
    f = tauMinus r ↔
      (∀ i ≤ n, f (y i).val = (y i).val) ∧ (∀ i < n, f (tUnit i).val = (tUnit i).val) ∧
      ∀ k ≤ n + 1, f ((List.range k).map x).prod.val =
        r ^ k • (((List.range k).map y).prod * ((List.range k).map x).prod).val := by
  have h (i) {k} (hk : k ≤ n + 1) := minusEquiv_values (q := r ^ 2) (e := 1) (v := v) r i hk
  simp only [inv_one, one_pow, mul_one] at h
  refine ⟨?_, fun ⟨hy, ht, hx⟩ => AlgEquiv.coe_toAlgHom_injective
    (hom_ext_y ?_ ((hy 0 n.zero_le).trans (h 0 le_rfl).1.symm)
      fun i hi => (ht i hi).trans (h i le_rfl).2.1.symm)⟩
  · rintro rfl
    exact ⟨fun i _ => (h i le_rfl).1, fun i _ => (h i le_rfl).2.1, fun k hk => (h 0 hk).2.2⟩
  · change f (x 0).val = minusEquiv r (x 0).val
    simpa using (hx 1 (by omega)).trans (h 0 (by omega)).2.2.symm

/-- On the weight lattice `(ω_k, ω_k) = k (N - k) / N`, so `n k = N (ω_k, ω_k) + k (k - 1)`. -/
theorem mul_eq_add_choose {k : ℕ} (hk : k ≤ n + 1) :
    n * k = k * (n + 1 - k) + 2 * k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_succ_le_succ hk)
    have h := ih (by omega)
    rw [show m + k + 1 - k = m + 1 by omega] at h
    rw [show m + k + 1 - (k + 1) = m by omega, Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    linarith

/-- **Cherednik's formulas determine `τ₊`** on the weight lattice of `A_n`: an automorphism is `τ₊`
exactly when it fixes the `X_b` and the `T_i` and sends `Y_(ω_k)` to
`q^(-(ω_k, ω_k)/2) X_(ω_k) Y_(ω_k)` for every fundamental weight `ω_k`, with `q = u^(2N)` and
`(ω_k, ω_k) = k (N - k) / N`. -/
theorem eq_weightTauPlus_iff {f : WeightAlgebra n u v ≃ₐ[K] WeightAlgebra n u v} :
    f = weightTauPlus n u v ↔
      (∀ i ≤ n, f (toWeight n u v (x i).val) = toWeight n u v (x i).val) ∧
      (∀ i < n, f (toWeight n u v (tUnit i).val) = toWeight n u v (tUnit i).val) ∧
      ∀ k ≤ n + 1, f (toWeight n u v ((List.range k).map y).prod.val) =
        (u ^ (k * (n + 1 - k)))⁻¹ • toWeight n u v
          (((List.range k).map x).prod * ((List.range k).map y).prod).val := by
  have h (i) {k} (hk : k ≤ n + 1) := plusEquiv_values (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
    (u ^ n)⁻¹ i hk
  have hx' (i) : weightTauPlus n u v (toWeight n u v (x i).val) = toWeight n u v (x i).val := by
    rw [weightTauPlus_toWeight, (h i le_rfl).1]
  have ht' (i) : weightTauPlus n u v (toWeight n u v (tUnit i).val) =
      toWeight n u v (tUnit i).val := by
    rw [weightTauPlus_toWeight, (h i le_rfl).2.1]
  have hy' (k) (hk : k ≤ n + 1) :
      weightTauPlus n u v (toWeight n u v ((List.range k).map y).prod.val) =
        (u ^ (k * (n + 1 - k)))⁻¹ • toWeight n u v
          (((List.range k).map x).prod * ((List.range k).map y).prod).val := by
    have hu : (u ^ n)⁻¹ ^ k * (u ^ 2) ^ k.choose 2 = (u ^ (k * (n + 1 - k)))⁻¹ := by
      rw [inv_pow, ← pow_mul, ← pow_mul, mul_eq_add_choose hk, pow_add, mul_inv,
        inv_mul_cancel_right]
    rw [weightTauPlus_toWeight, (h 0 hk).2.2, hu, Units.smul_def, map_smul]
    rfl
  refine ⟨?_, fun ⟨hx, ht, hy⟩ => AlgEquiv.coe_toAlgHom_injective (RingQuot.ringQuot_ext' K _ _
    (hom_ext_y ((hx 0 n.zero_le).trans (hx' 0).symm) ?_ fun i hi => (ht i hi).trans (ht' i).symm))⟩
  · rintro rfl
    exact ⟨fun i _ => hx' i, fun i _ => ht' i, hy'⟩
  · change f (toWeight n u v (y 0).val) = weightTauPlus n u v (toWeight n u v (y 0).val)
    simpa using (hy 1 (by omega)).trans (hy' 1 (by omega)).symm

/-- **Cherednik's formulas determine `τ₋`** on the weight lattice of `A_n`: an automorphism is `τ₋`
exactly when it fixes the `Y_b` and the `T_i` and sends `X_(ω_k)` to
`q^((ω_k, ω_k)/2) Y_(ω_k) X_(ω_k)` for every fundamental weight `ω_k`, with `q = u^(2N)` and
`(ω_k, ω_k) = k (N - k) / N`. -/
theorem eq_weightTauMinus_iff {f : WeightAlgebra n u v ≃ₐ[K] WeightAlgebra n u v} :
    f = weightTauMinus n u v ↔
      (∀ i ≤ n, f (toWeight n u v (y i).val) = toWeight n u v (y i).val) ∧
      (∀ i < n, f (toWeight n u v (tUnit i).val) = toWeight n u v (tUnit i).val) ∧
      ∀ k ≤ n + 1, f (toWeight n u v ((List.range k).map x).prod.val) =
        u ^ (k * (n + 1 - k)) • toWeight n u v
          (((List.range k).map y).prod * ((List.range k).map x).prod).val := by
  have h (i) {k} (hk : k ≤ n + 1) := minusEquiv_values (q := u ^ (2 * (n + 1))) (e := u ^ 2)
    (v := v) (u ^ n) i hk
  have hy' (i) : weightTauMinus n u v (toWeight n u v (y i).val) = toWeight n u v (y i).val := by
    rw [weightTauMinus_toWeight, (h i le_rfl).1]
  have ht' (i) : weightTauMinus n u v (toWeight n u v (tUnit i).val) =
      toWeight n u v (tUnit i).val := by
    rw [weightTauMinus_toWeight, (h i le_rfl).2.1]
  have hx' (k) (hk : k ≤ n + 1) :
      weightTauMinus n u v (toWeight n u v ((List.range k).map x).prod.val) =
        u ^ (k * (n + 1 - k)) • toWeight n u v
          (((List.range k).map y).prod * ((List.range k).map x).prod).val := by
    have hu : (u ^ n) ^ k * (u ^ 2)⁻¹ ^ k.choose 2 = u ^ (k * (n + 1 - k)) := by
      rw [inv_pow, ← pow_mul, ← pow_mul, mul_eq_add_choose hk, pow_add, mul_inv_cancel_right]
    rw [weightTauMinus_toWeight, (h 0 hk).2.2, hu, Units.smul_def, map_smul]
    rfl
  refine ⟨?_, fun ⟨hy, ht, hx⟩ => AlgEquiv.coe_toAlgHom_injective (RingQuot.ringQuot_ext' K _ _
    (hom_ext_y ?_ ((hy 0 n.zero_le).trans (hy' 0).symm) fun i hi => (ht i hi).trans (ht' i).symm))⟩
  · rintro rfl
    exact ⟨fun i _ => hy' i, fun i _ => ht' i, hx'⟩
  · change f (toWeight n u v (x 0).val) = weightTauMinus n u v (toWeight n u v (x 0).val)
    simpa using (hx 1 (by omega)).trans (hx' 1 (by omega)).symm

end DAHA.TypeA
