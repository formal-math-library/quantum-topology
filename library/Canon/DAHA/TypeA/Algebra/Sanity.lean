import Canon.DAHA.RankOne.Presented
import Canon.DAHA.TypeA.Algebra
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.DAHA.TypeA.TauValues
import Canon.Lemmas.DAHA.TypeA.WeightReverse
import Canon.Lemmas.DAHA.TypeA.WeightTau
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Tests for the automorphisms of the double affine Hecke algebra of type A

The products `Y_1 ⋯ Y_k` are Cherednik's `Y_(ω_k) = T_(ω_k)`, and his formulas for `τ₊(Y_(ω_k))` and
`τ₋(X_(ω_k))` hold at every fundamental weight, in the form of `GL_N` and on the weight lattice.  So do
those for `τ₊(T_0)` and `τ₋(X_θ)`, the relation `τ₊ τ₋⁻¹ τ₊ = τ₋⁻¹ τ₊ τ₋⁻¹` and the exchange of `τ₊` and
`τ₋` by the anti-involution `φ`.  Characters and a representation by `2 × 2` matrices at `q = -1`
tell the scalars apart.  On the weight lattice the `X_b` are all different, `π` has order `N` and the
polynomial representation is faithful.
-/

namespace DAHA.TypeA.AlgebraSanity

variable {K : Type*} [Field K] {n : ℕ}

/-- `X_2 = T_1 X_1 T_1`. -/
theorem x_one (q e v : Kˣ) :
    (x 1 : (ScaledAlgebra n q e v)ˣ) = tUnit 0 * xUnit * tUnit 0 := by
  rw [x, Words.lift_succ, Words.lift_zero]

/-- In one variable `π X = e q⁻¹ X π`. -/
theorem one_variable_rel (q e v : Kˣ) :
    (piUnit * xUnit : (ScaledAlgebra 0 q e v)ˣ) = scalar _ (e * q⁻¹) * xUnit * piUnit := by
  simpa [Words.lift_zero] using (rels (n := 0) (q := q) (e := e) (v := v)).p_last

/-- `Y_2 = T_1⁻¹ Y_1 T_1⁻¹` and `Y_1 = π T_2 T_1` in three variables. -/
theorem y_values (q e v : Kˣ) :
    (y 0 : (ScaledAlgebra 2 q e v)ˣ) = piUnit * (tUnit 1 * tUnit 0) ∧
      (y 1 : (ScaledAlgebra 2 q e v)ˣ) = (tUnit 0)⁻¹ * y 0 * (tUnit 0)⁻¹ :=
  ⟨by simp [y, Words.down], rfl⟩

/-- `Y_1` and `Y_2` commute in every rank. -/
theorem y_zero_one_comm (q e v : Kˣ) (hn : 0 < n) :
    Commute (y 0 : (ScaledAlgebra n q e v)ˣ) (y 1) := by
  have h := (rels (n := n) (q := q) (e := e) (v := v)).y_pair hn
  show y 0 * ((tUnit 0)⁻¹ * y 0 * (tUnit 0)⁻¹) = (tUnit 0)⁻¹ * y 0 * (tUnit 0)⁻¹ * y 0
  simp only [y]
  generalize piUnit * Words.down (tUnit (n := n) (q := q) (e := e) (v := v)) n = w at h ⊢
  calc w * ((tUnit 0)⁻¹ * w * (tUnit 0)⁻¹)
      = (tUnit 0)⁻¹ * (tUnit 0 * (w * (tUnit 0)⁻¹ * w * (tUnit 0)⁻¹)) := by group
    _ = _ := by rw [← h.eq]; group

/-- `Y_1 ⋯ Y_k` is Cherednik's `Y_(ω_k) = T_(ω_k)`, the product of `π^k` and of a reduced word with
`k (N - k)` letters, in particular `Y_1 = π T_n ⋯ T_1` and `Y_1 ⋯ Y_N = π^N`. -/
theorem y_fundamental (q e v : Kˣ) {k : ℕ} (hk : k ≤ n + 1) :
    ((List.range k).map (y : ℕ → (ScaledAlgebra n q e v)ˣ)).prod =
      piUnit ^ k *
        ((List.range k).map fun j => Words.down (fun i => tUnit (i + j)) (n + 1 - k)).prod := by
  have R := rels (n := n) (q := q) (e := e) (v := v)
  let t : ℕ → (ScaledAlgebra n q e v)ˣ := tUnit
  -- `Y_(k+1) = T_k⁻¹ ⋯ T_1⁻¹ π T_n ⋯ T_(k+1)`
  have hy : ∀ k ≤ n, (y k : (ScaledAlgebra n q e v)ˣ) =
      (Words.up t k)⁻¹ * piUnit * Words.down (fun i => t (i + k)) (n - k) := by
    intro k hk
    have hd : ∀ m, Words.down t (m + k) = Words.down (fun i => t (i + k)) m * Words.down t k := by
      intro m
      induction m with
      | zero => simp [Words.down]
      | succ m ih => rw [Nat.add_right_comm, Words.down, ih, Words.down, mul_assoc]
    have h := hd (n - k)
    rw [Nat.sub_add_cancel hk] at h
    rw [y_eq, y, show (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ) = t from rfl, h]
    group
  -- `π` moves the letters of a word one step on
  have hp : ∀ j m, j + m < n → piUnit * Words.down (fun i => t (i + j)) m =
      Words.down (fun i => t (i + (j + 1))) m * piUnit := by
    intro j m hm
    have h := Words.shift_down (t := fun i => t (i + j)) (piUnit : (ScaledAlgebra n q e v)ˣ) m
      fun i hi => by
        have := R.p_shift (i + j) (by omega)
        rw [this, show i + j + 1 = i + 1 + j by omega]
    rw [h]
    congr 2
    funext i
    exact congrArg t (by omega)
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ∀ m ≤ k, ((List.range m).map fun j => Words.down (fun i => t (i + j)) (n + 1 - k)).prod =
        ((List.range m).map fun j => Words.down (fun i => t (i + (j + 1))) (n - k)).prod *
          Words.up t m := by
      intro m hm
      induction m with
      | zero => simp [Words.up]
      | succ m mh =>
        have hc : Commute (Words.up t m) (Words.down (fun i => t (i + (m + 1))) (n - k)) :=
          Words.commute_down _ _ _ fun i hi => (Words.commute_up _ _ _ fun j hj =>
            (R.far j (i + (m + 1)) (by omega) (by omega)).symm).symm
        rw [List.range_succ, List.map_append, List.prod_append, mh (by omega), List.map_append,
          List.prod_append]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [show n + 1 - k = n - k + 1 by omega, Words.down_succ, Words.up,
          show (fun i => (fun i => t (i + m)) (i + 1)) = fun i => t (i + (m + 1)) from
            funext fun i => congrArg t (by omega),
          Nat.zero_add, mul_assoc, ← mul_assoc (Words.up t m), hc.eq]
        simp only [mul_assoc]
    have hm : ∀ m ≤ k, piUnit *
        ((List.range m).map fun j => Words.down (fun i => t (i + j)) (n - k)).prod =
          ((List.range m).map fun j => Words.down (fun i => t (i + (j + 1))) (n - k)).prod *
            piUnit := by
      intro m hm
      induction m with
      | zero => simp
      | succ m mh =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
          ← mul_assoc, mh (by omega)]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [mul_assoc, hp m _ (by omega), mul_assoc]
    rw [List.range_succ, List.map_append, List.prod_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.map_append,
      List.prod_append]
    rw [hy k (by omega)]
    have h1 := hs k le_rfl
    have h2 := hm k le_rfl
    simp only [t] at h1 h2 ⊢
    rw [h1, show n + 1 - (k + 1) = n - k by omega, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc piUnit (List.prod _), h2]
    simp only [mul_assoc, mul_inv_cancel_left]

/-- `τ₊` fixes every `X_i` and `T_i` and sends `Y_1` to `q^(-1/2) X_1 Y_1`. -/
theorem tauPlus_values (r v : Kˣ) (i : ℕ) :
    tauPlus (n := n) (v := v) r (x i : (Algebra n (r ^ 2) v)ˣ) =
        (x i : (Algebra n (r ^ 2) v)ˣ) ∧
      tauPlus (n := n) (v := v) r (y 0 : (Algebra n (r ^ 2) v)ˣ) =
        ((scalar _ r⁻¹ * x 0 * y 0 : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) := by
  constructor
  · show (Units.map ((piHom r⁻¹ : Algebra n (r ^ 2) v →ₐ[K] Algebra n (r ^ 2) v) :
        Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v) (x i)).val = _
    rw [x, Words.map_lift, (piHom_apply r⁻¹).1]
    exact congrArg (fun t => (Words.lift t xUnit i).val) (funext (piHom_apply r⁻¹).2.2)
  · show (Units.map ((piHom r⁻¹ : Algebra n (r ^ 2) v →ₐ[K] Algebra n (r ^ 2) v) :
        Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v) (y 0)).val = _
    rw [y, map_mul, Words.map_down, (piHom_apply r⁻¹).2.1, x, Words.lift_zero]
    rw [show ⇑(Units.map ((piHom r⁻¹ : Algebra n (r ^ 2) v →ₐ[K] Algebra n (r ^ 2) v) :
        Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v)) ∘ tUnit = tUnit from
      funext (piHom_apply r⁻¹).2.2]
    simp only [mul_assoc]

/-- `τ₋` fixes every `Y_i` and sends `X_1` to `q^(1/2) Y_1 X_1`. -/
theorem tauMinus_values (r v : Kˣ) (i : ℕ) :
    tauMinus (n := n) (v := v) r (y i : (Algebra n (r ^ 2) v)ˣ) =
        (y i : (Algebra n (r ^ 2) v)ˣ) ∧
      tauMinus (n := n) (v := v) r (x 0 : (Algebra n (r ^ 2) v)ˣ) =
        ((scalar _ r * y 0 * x 0 : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) := by
  constructor
  · suffices h : Units.map ((xHom r : Algebra n (r ^ 2) v →ₐ[K] Algebra n (r ^ 2) v) :
        Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v) (y i) = y i from
      congrArg Units.val h
    induction i with
    | zero => exact map_y_zero (xHom_apply r).2.1 (xHom_apply r).2.2
    | succ i ih => rw [y, map_mul, map_mul, map_inv, ih, (xHom_apply r).2.2]
  · show (Units.map ((xHom r : Algebra n (r ^ 2) v →ₐ[K] Algebra n (r ^ 2) v) :
        Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v) (x 0)).val = _
    rw [x, Words.lift_zero, (xHom_apply r).1]

/-- The anti-involution `φ` exchanges `X_1 ⋯ X_k` and the inverse of `Y_1 ⋯ Y_k`. -/
theorem phi_fundamental (q e v : Kˣ) (k : ℕ) :
    let A := ScaledAlgebra n q e v
    let X : Aˣ := ((List.range k).map x).prod
    let Y : Aˣ := ((List.range k).map y).prod
    (reverseHom (X : A)).unop = (Y⁻¹ : Aˣ) ∧ (reverseHom (Y : A)).unop = (X⁻¹ : Aˣ) := by
  intro A X Y
  let F : Aˣ →* (Aᵐᵒᵖ)ˣ := Units.map ((reverseHom : A →ₐ[K] Aᵐᵒᵖ) : A →* Aᵐᵒᵖ)
  obtain ⟨hx, -, ht⟩ := reverseHom_apply (n := n) (q := q) (e := e) (v := v)
  have hX : ∀ i, F (x i) = opUnit (MulOpposite.op (y i)⁻¹) := by
    intro i
    induction i with
    | zero => rw [show (x 0 : Aˣ) = xUnit from Words.lift_zero _ _]; exact hx
    | succ i ih =>
      rw [show (x (i + 1) : Aˣ) = tUnit i * x i * tUnit i from Words.lift_succ _ _ i, map_mul,
        map_mul, ih, show F (tUnit i) = _ from ht i, ← map_mul, ← map_mul, ← MulOpposite.op_mul,
        ← MulOpposite.op_mul, y, mul_inv_rev, mul_inv_rev, inv_inv]
  have hprod : ∀ (a b : ℕ → Aˣ), (∀ i, F (a i) = opUnit (MulOpposite.op (b i)⁻¹)) → ∀ m,
      F ((List.range m).map a).prod = opUnit (MulOpposite.op (((List.range m).map b).prod)⁻¹) := by
    intro a b h m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, map_mul, ih, h, mul_inv_rev, MulOpposite.op_mul]
  exact ⟨congrArg (fun z : (Aᵐᵒᵖ)ˣ => z.val.unop) (hprod x y hX k),
    congrArg (fun z : (Aᵐᵒᵖ)ˣ => z.val.unop) (hprod y x reverseHom_y k)⟩

/-- The value of `π ↦ c X_1 π` at `Y_1 ⋯ Y_k`. -/
theorem plus_fundamental (q e v c : Kˣ) {k : ℕ} (hk : k ≤ n + 1) :
    let A := ScaledAlgebra n q e v
    let X : Aˣ := ((List.range k).map x).prod
    let Y : Aˣ := ((List.range k).map y).prod
    piHom c (Y : A) = (scalar A (c ^ k * e ^ k.choose 2) * X * Y : Aˣ) := by
  intro A X Y
  have R := rels (n := n) (q := q) (e := e) (v := v)
  obtain ⟨-, fp, ft⟩ := piHom_apply (n := n) (q := q) (e := e) (v := v) c
  let F : Aˣ →* Aˣ := Units.map ((piHom c : A →ₐ[K] A) : A →* A)
  have hX : X = Words.liftProd tUnit xUnit k := by
    have : ∀ m, ((List.range m).map (x : ℕ → Aˣ)).prod = Words.liftProd tUnit xUnit m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [List.range_succ, List.map_append, List.prod_append, ih]; simp [Words.liftProd, x]
    exact this k
  suffices h : F Y = scalar A (c ^ k * e ^ k.choose 2) * X * Y from congrArg Units.val h
  have hW : ∀ j m, F (Words.down (fun i => tUnit (i + j)) m) = Words.down (fun i => tUnit (i + j)) m :=
    fun j m => (Words.map_down F _ m).trans
      (congrArg (fun t => Words.down t m) (funext fun i => ft (i + j)))
  have hpow : F piUnit ^ k = scalar A (c ^ k * e ^ k.choose 2) * X * piUnit ^ k := by
    rw [show F piUnit = scalar A c * (xUnit * piUnit) from fp.trans (mul_assoc _ _ _),
      (scalar_central c (xUnit * piUnit : Aˣ)).mul_pow, R.pow_x_p hk, ← hX, scalar, scalar, scalar,
      map_mul, map_pow, map_pow]
    simp only [mul_assoc]
    rfl
  simp only [Y]
  rw [y_fundamental q e v hk, map_mul, map_pow, hpow, map_list_prod, List.map_map,
    show (⇑F ∘ fun j => Words.down (fun i => tUnit (i + j)) (n + 1 - k)) =
      fun j => Words.down (fun i => tUnit (i + j)) (n + 1 - k) from funext fun j => hW j _]
  simp only [mul_assoc]

/-- The value of `X_1 ↦ c Y_1 X_1` at `X_1 ⋯ X_k`. -/
theorem minus_fundamental (q e v c : Kˣ) {k : ℕ} (hk : k ≤ n + 1) :
    let A := ScaledAlgebra n q e v
    let X : Aˣ := ((List.range k).map x).prod
    let Y : Aˣ := ((List.range k).map y).prod
    xHom c (X : A) = (scalar A (c ^ k * (e ^ k.choose 2)⁻¹) * Y * X : Aˣ) := by
  intro A X Y
  obtain ⟨hX, hY⟩ := phi_fundamental (n := n) q e v k
  have inv : ∀ (a b : Aˣ), (reverseHom (a : A)).unop = (b : A) →
      (reverseHom ((a⁻¹ : Aˣ) : A)).unop = ((b⁻¹ : Aˣ) : A) := by
    intro a b h
    have h1 : (reverseHom ((a⁻¹ : Aˣ) : A)).unop * (b : A) = 1 := by
      rw [← h, ← MulOpposite.unop_mul, ← map_mul, Units.mul_inv, map_one, MulOpposite.unop_one]
    exact left_inv_eq_right_inv h1 (Units.mul_inv b)
  have hT : piHom c⁻¹ ((Y⁻¹ : Aˣ) : A) =
      ((scalar A (c⁻¹ ^ k * e ^ k.choose 2) * X * Y)⁻¹ : Aˣ) := by
    have h := plus_fundamental (n := n) q e v c⁻¹ hk
    have h1 : piHom c⁻¹ ((Y⁻¹ : Aˣ) : A) *
        ((scalar A (c⁻¹ ^ k * e ^ k.choose 2) * X * Y : Aˣ) : A) = 1 := by
      rw [← h, ← map_mul, Units.inv_mul, map_one]
    exact left_inv_eq_right_inv h1 (Units.mul_inv _)
  have h : (reverseHom (piHom c⁻¹ ((Y⁻¹ : Aˣ) : A))).unop =
      xHom c (reverseHom ((Y⁻¹ : Aˣ) : A)).unop := by
    have h := reverseHom_scalarTauWord (c := c) (FreeGroup.of 0) ((Y⁻¹ : Aˣ) : A)
    rwa [show swapLetters (FreeGroup.of 0) = FreeGroup.of 1 by simp [swapLetters]] at h
  rw [inv Y _ hY, inv_inv] at h
  refine h.symm.trans ?_
  rw [hT, mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul, map_mul, map_mul,
    MulOpposite.unop_mul, MulOpposite.unop_mul, inv Y _ hY, inv X _ hX, inv_inv, inv_inv]
  have hs : ((scalar A (c⁻¹ ^ k * e ^ k.choose 2))⁻¹ : Aˣ) =
      scalar A (c ^ k * (e ^ k.choose 2)⁻¹) := by
    rw [scalar, scalar, ← map_inv, mul_inv, inv_pow, inv_inv]
  rw [hs, Units.val_mul, Units.val_mul]
  have hc : (reverseHom ((scalar A (c ^ k * (e ^ k.choose 2)⁻¹) : Aˣ) : A)).unop =
      ((scalar A (c ^ k * (e ^ k.choose 2)⁻¹) : Aˣ) : A) :=
    congrArg MulOpposite.unop ((reverseHom : A →ₐ[K] Aᵐᵒᵖ).commutes _)
  rw [hc]

/-- Cherednik's formulas at every fundamental weight, in the form of `GL_N`:
`τ₊(Y_(ω_k)) = q^(-(ω_k,ω_k)/2) X_(ω_k) Y_(ω_k)` and `τ₋(X_(ω_k)) = q^((ω_k,ω_k)/2) Y_(ω_k) X_(ω_k)`,
where `X_(ω_k) = X_1 ⋯ X_k` and `(ω_k, ω_k) = k`.  His `Y_(ω_k) = T_(ω_k)` is the product of `π^k` and of
a reduced word with `k (N - k)` letters, and equal to `Y_1 ⋯ Y_k`. -/
theorem tau_fundamental (r v : Kˣ) {k : ℕ} (hk : k ≤ n + 1) :
    let A := Algebra n (r ^ 2) v
    let X : Aˣ := ((List.range k).map x).prod
    let Y : Aˣ := piUnit ^ k *
      ((List.range k).map fun j => Words.down (fun i => tUnit (i + j)) (n + 1 - k)).prod
    Y = ((List.range k).map y).prod ∧
      tauPlus r (Y : A) = (scalar A (r ^ k)⁻¹ * X * Y : Aˣ) ∧
        tauMinus r (X : A) = (scalar A (r ^ k) * Y * X : Aˣ) := by
  intro A X Y
  have hY : Y = ((List.range k).map y).prod := (y_fundamental (r ^ 2) 1 v hk).symm
  refine ⟨hY, ?_, ?_⟩ <;> rw [hY]
  · refine (plus_fundamental (r ^ 2) 1 v r⁻¹ hk).trans ?_
    rw [one_pow, mul_one, inv_pow]
  · refine (minus_fundamental (r ^ 2) 1 v r hk).trans ?_
    rw [one_pow, inv_one, mul_one]

/-- In one variable with `q = r²` both forms of `σ` send `X` to `Y⁻¹` and `Y` to `X`. -/
theorem sigma_one_variable (r v : Kˣ) :
    let A := Algebra 0 (r ^ 2) v
    let p : A ≃ₐ[K] A := tauPlus r
    let m : A ≃ₐ[K] A := tauMinus r
    (p (m.symm (p (xUnit : Aˣ))) = ((y 0)⁻¹ : Aˣ) ∧ p (m.symm (p (y 0 : Aˣ))) = (xUnit : Aˣ)) ∧
      (m.symm (p (m.symm (xUnit : Aˣ))) = ((y 0)⁻¹ : Aˣ) ∧
        m.symm (p (m.symm (y 0 : Aˣ))) = (xUnit : Aˣ)) := by
  intro A p m
  let P : Aˣ →* Aˣ := Units.map ((piHom r⁻¹ : A →ₐ[K] A) : A →* A)
  let M : Aˣ →* Aˣ := Units.map ((xInvHom r⁻¹ : A →ₐ[K] A) : A →* A)
  suffices h : (P (M (P xUnit)) = (y 0)⁻¹ ∧ P (M (P (y 0))) = xUnit) ∧
      (M (P (M xUnit)) = (y 0)⁻¹ ∧ M (P (M (y 0))) = xUnit) from
    ⟨⟨congrArg Units.val h.1.1, congrArg Units.val h.1.2⟩,
      congrArg Units.val h.2.1, congrArg Units.val h.2.2⟩
  obtain ⟨p1, p2, -⟩ := piHom_apply (n := 0) (q := r ^ 2) (e := 1) (v := v) r⁻¹
  obtain ⟨m1, m2, -⟩ := xInvHom_apply (n := 0) (q := r ^ 2) (e := 1) (v := v) r⁻¹
  have y0 : (y 0 : Aˣ) = piUnit := by simp [y, Words.down]
  have P1 : P xUnit = xUnit := p1
  have P2 : P piUnit = scalar A r⁻¹ * xUnit * piUnit := p2
  have M1 : M xUnit = scalar A r⁻¹ * piUnit⁻¹ * xUnit := by
    rw [← y0]; exact m1
  have M2 : M piUnit = piUnit := m2
  have sP : ∀ c : Kˣ, P (scalar A c) = scalar A c := fun c => map_scalar _ c
  have sM : ∀ c : Kˣ, M (scalar A c) = scalar A c := fun c => map_scalar _ c
  have rel : (piUnit : Aˣ) * xUnit = scalar A (1 * (r ^ 2)⁻¹) * xUnit * piUnit :=
    one_variable_rel (r ^ 2) 1 v
  have c : ∀ (a : Kˣ) (g : Aˣ), scalar A a * g = g * scalar A a := fun a g => (scalar_central a g).eq
  have mul : ∀ a b : Kˣ, scalar A a * scalar A b = scalar A (a * b) := fun a b =>
    (map_mul (Units.map (algebraMap K A).toMonoidHom) a b).symm
  have one : scalar A (1 : Kˣ) = 1 := map_one (Units.map (algebraMap K A).toMonoidHom)
  have inv : ∀ a : Kˣ, (scalar A a)⁻¹ = scalar A a⁻¹ := fun a =>
    (map_inv (Units.map (algebraMap K A).toMonoidHom) a).symm
  have e1 : scalar A r⁻¹ * (scalar A r⁻¹ * xUnit * piUnit)⁻¹ * xUnit = piUnit⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, inv, inv_inv, ← mul_assoc (piUnit⁻¹), c r⁻¹]
    simp [mul_assoc, c r, mul, one]
  have e2 : scalar A r⁻¹ * (scalar A r⁻¹ * piUnit⁻¹ * xUnit) * piUnit = xUnit := by
    have : xUnit * piUnit = scalar A (r ^ 2) * (piUnit * xUnit) := by
      rw [rel, ← mul_assoc, ← mul_assoc, mul, one_mul, mul_inv_cancel, one, one_mul]
    rw [mul_assoc, mul_assoc _ xUnit, this, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_assoc (scalar A r⁻¹), mul_assoc (scalar A r⁻¹), ← c (r ^ 2)]
    simp only [← mul_assoc, mul]
    rw [show r⁻¹ * r ^ 2 * r⁻¹ = 1 by rw [sq, inv_mul_cancel_left, mul_inv_cancel],
      one, one_mul]
    simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [y0, P1, M1]
    simp only [map_mul, map_inv, sP, P1, P2]
    exact e1
  · rw [y0, P2]
    rw [map_mul M, map_mul M, sM, M1, M2, e2, P1]
  · rw [y0, M1]
    rw [map_mul P, map_mul P, map_inv P, sP, P2, P1, e1, map_inv, M2]
  · rw [y0, M2, P2]
    simp only [map_mul, sM, M1, M2]
    exact e2

/-- Both forms of `σ` agree in every rank, and `σ` carries `X_1` to `Y_1⁻¹`. -/
theorem sigma_forms (q e v c : Kˣ) :
    let A := ScaledAlgebra n q e v
    let f : A ≃ₐ[K] A := plusEquiv c⁻¹
    let g : A ≃ₐ[K] A := minusEquiv c
    f * g⁻¹ * f = g⁻¹ * f * g⁻¹ ∧ f (g.symm (f (xUnit : Aˣ))) = ((y 0)⁻¹ : Aˣ) := by
  intro A f g
  let F : Aˣ →* Aˣ := Units.map ((piHom c⁻¹ : A →ₐ[K] A) : A →* A)
  let G : Aˣ →* Aˣ := Units.map ((xInvHom c⁻¹ : A →ₐ[K] A) : A →* A)
  obtain ⟨fx, fp, ft⟩ := piHom_apply (n := n) (q := q) (e := e) (v := v) c⁻¹
  obtain ⟨gx, gp, gt⟩ := xInvHom_apply (n := n) (q := q) (e := e) (v := v) c⁻¹
  have fs : ∀ a : Kˣ, F (scalar A a) = scalar A a := fun a => map_scalar _ a
  have gs : ∀ a : Kˣ, G (scalar A a) = scalar A a := fun a => map_scalar _ a
  have gy : G (y 0) = y 0 := map_y_zero gp gt
  have fy : F (y 0) = scalar A c⁻¹ * (xUnit * y 0) := by
    simp only [F, y, _root_.map_mul, Words.map_down, fp]
    rw [show (⇑(Units.map ((piHom c⁻¹ : A →ₐ[K] A) : A →* A)) ∘ tUnit) = tUnit from funext ft]
    simp only [mul_assoc]
    rfl
  have left : ∀ a b : Aˣ, a * (scalar A c⁻¹ * b) = scalar A c⁻¹ * (a * b) := fun a b =>
    ((scalar_central c⁻¹ a).left_comm b).symm
  have hx : F (G (F xUnit)) = (y 0)⁻¹ := by
    rw [show F xUnit = xUnit from fx, show G xUnit = _ from gx, _root_.map_mul, _root_.map_mul,
      map_inv, fs, fy, show F xUnit = xUnit from fx, mul_inv_rev,
      ← ((scalar_central c⁻¹ _).inv_left).eq]
    group
  have hx' : G (F (G xUnit)) = (y 0)⁻¹ := by
    rw [show F xUnit = xUnit from fx] at hx
    rw [hx, map_inv, gy]
  have hp : F (G (F piUnit)) = G (F (G piUnit)) := by
    rw [show F xUnit = xUnit from fx] at hx
    have hP : F piUnit = scalar A c⁻¹ * xUnit * piUnit := fp
    have gX : G xUnit = scalar A c⁻¹ * (y 0)⁻¹ * xUnit := gx
    simp only [show G piUnit = piUnit from gp, hP, _root_.map_mul, gs, fs, hx, mul_assoc, left]
    simp only [gX, mul_assoc, left]
  refine ⟨AlgEquiv.ext (AlgHom.congr_fun (φ₁ := (((piHom c⁻¹).comp (xInvHom c⁻¹)).comp
      (piHom c⁻¹) : A →ₐ[K] A)) (φ₂ := ((xInvHom c⁻¹).comp (piHom c⁻¹)).comp (xInvHom c⁻¹))
    (hom_ext_units ?_ ?_ fun i => ?_)), congrArg Units.val hx⟩ <;> simp only [map_comp]
  · exact hx.trans hx'.symm
  · exact hp
  · simp only [ft, gt]

/-- In every rank `τ₊ τ₋⁻¹ τ₊ = τ₋⁻¹ τ₊ τ₋⁻¹`, and this `σ` carries `X_1` to `Y_1⁻¹`. -/
theorem tau_braid (r v : Kˣ) :
    let A := Algebra n (r ^ 2) v
    let p : A ≃ₐ[K] A := tauPlus r
    let m : A ≃ₐ[K] A := tauMinus r
    p * m⁻¹ * p = m⁻¹ * p * m⁻¹ ∧ p (m.symm (p (xUnit : Aˣ))) = ((y 0)⁻¹ : Aˣ) :=
  sigma_forms (r ^ 2) 1 v r

/-- In every rank the anti-involution `φ` with `T_i ↦ T_i` and `X_1 ↦ Y_1⁻¹` exchanges `τ₊`
and `τ₋`: `φ τ₊ = τ₋ φ` and `φ τ₋ = τ₊ φ`. -/
theorem tau_phi (r v : Kˣ) (i : ℕ) (a : Algebra n (r ^ 2) v) :
    let A := Algebra n (r ^ 2) v
    (reverseHom (xUnit : Aˣ).val).unop = ((y 0)⁻¹ : Aˣ).val ∧
      (reverseHom (tUnit i : Aˣ).val).unop = (tUnit i : Aˣ).val ∧
        (reverseHom (tauPlus r a)).unop = tauMinus r (reverseHom a).unop ∧
          (reverseHom (tauMinus r a)).unop = tauPlus r (reverseHom a).unop :=
  ⟨congrArg (fun b : (Algebra n (r ^ 2) v)ᵐᵒᵖˣ => b.val.unop) reverseHom_apply.1,
    congrArg (fun b : (Algebra n (r ^ 2) v)ᵐᵒᵖˣ => b.val.unop) (reverseHom_apply.2.2 i),
    reverseHom_tauPlus a, reverseHom_tauMinus a⟩

/-- The identities among invertible elements behind `plus_zero` and `minus_theta`. -/
theorem theta_word {G : Type*} [Group G] {t : ℕ → G} {x p e z : G} {m : ℕ}
    (R : Words.Rels (m + 1) t x p e z) :
    p * t m * p⁻¹ * Words.lift t x (m + 1) * (p * t m * p⁻¹) = e⁻¹ * z * x ∧
      p * Words.down t (m + 1) * x * (Words.up t (m + 1))⁻¹ *
          (p * Words.down t (m + 1) * x)⁻¹ * (Words.down t (m + 1))⁻¹ =
        (e⁻¹ * z)⁻¹ * (p * t m * p⁻¹) * (x * (Words.lift t x (m + 1))⁻¹)⁻¹ *
          (Words.up t m * t m * Words.down t m)⁻¹ := by
  have hlast := R.p_last
  have hlift := R.p_lift (i := m) (by omega)
  have hV : ∀ k ≤ m, p * Words.up t k = Words.up (fun i => t (i + 1)) k * p := by
    intro k hk
    induction k with
    | zero => simp [Words.up]
    | succ k ih =>
      rw [Words.up, ← mul_assoc, ih (by omega), mul_assoc, R.p_shift k (by omega), Words.up,
        mul_assoc]
  have hD : ∀ k ≤ m, Words.down t (m + 1) * Words.up (fun i => t (i + 1)) k =
      Words.up t k * Words.down t (m + 1) := by
    intro k hk
    induction k with
    | zero => simp [Words.up]
    | succ k ih =>
      rw [Words.up, ← mul_assoc, ih (by omega), mul_assoc, R.down_shift (by omega) le_rfl,
        Words.up, mul_assoc]
  have hc : Commute x (Words.up (fun i => t (i + 1)) m) :=
    Words.commute_up _ x m fun i hi => R.x_far (i + 1) (by omega) (by omega)
  have hS : Words.up t m * t m * Words.down t m =
      Words.down t (m + 1) * Words.up (fun i => t (i + 1)) m := by
    rw [hD m le_rfl, Words.down, mul_assoc]
  have hN : Words.lift t x (m + 1) = Words.down t (m + 1) * x * Words.up t (m + 1) := rfl
  have hU : p * Words.up t (m + 1) = Words.up (fun i => t (i + 1)) m * (p * t m * p⁻¹) * p := by
    rw [Words.up, ← mul_assoc, hV m le_rfl]; group
  have he : ∀ g, e⁻¹ * g = g * e⁻¹ := fun g => (R.e_central g).inv_left.eq
  -- `T_0 X_N T_0 = e⁻¹ z X_1`
  have hzero : p * t m * p⁻¹ * Words.lift t x (m + 1) * (p * t m * p⁻¹) = e⁻¹ * z * x := by
    have h : Words.lift t x (m + 1) * p = e⁻¹ * (p * Words.lift t x m) := by rw [hlift]; group
    calc p * t m * p⁻¹ * Words.lift t x (m + 1) * (p * t m * p⁻¹)
        = p * t m * p⁻¹ * (Words.lift t x (m + 1) * p) * t m * p⁻¹ := by group
      _ = e⁻¹ * (p * (t m * Words.lift t x m * t m) * p⁻¹) := by
        rw [h, ← mul_assoc (p * t m * p⁻¹), ← he]; group
      _ = e⁻¹ * z * x := by rw [← Words.lift_succ, hlast, mul_inv_cancel_right, mul_assoc]
  refine ⟨hzero, ?_⟩
  rw [hS]
  generalize Words.lift t x (m + 1) = L at *
  generalize Words.down t (m + 1) = D at *
  generalize Words.up (fun i => t (i + 1)) m = V at *
  generalize Words.up t (m + 1) = U at *
  generalize p * t m * p⁻¹ = T at *
  have hz : ∀ g, z * g = g * z := fun g => (R.z_central g).eq
  subst hN
  have h1 : p * D * x = z * x * p * U⁻¹ := by rw [← hlast]; group
  have h2 : (e⁻¹ * z)⁻¹ * T * (D * x * U) = x * T⁻¹ := by
    calc (e⁻¹ * z)⁻¹ * T * (D * x * U) = (e⁻¹ * z)⁻¹ * (T * (D * x * U) * T) * T⁻¹ := by group
      _ = x * T⁻¹ := by rw [hzero]; group
  calc p * D * x * U⁻¹ * (p * D * x)⁻¹ * D⁻¹
      = z * (x * p * (p * U)⁻¹ * x⁻¹) * z⁻¹ * D⁻¹ := by rw [h1]; group
    _ = x * p * (V * T * p)⁻¹ * x⁻¹ * D⁻¹ := by rw [hz, hU, mul_inv_cancel_right]
    _ = x * T⁻¹ * (V⁻¹ * x⁻¹) * D⁻¹ := by group
    _ = (e⁻¹ * z)⁻¹ * T * (D * x * U) * (x⁻¹ * V⁻¹) * D⁻¹ := by
      rw [h2, hc.inv_inv.eq]
    _ = (e⁻¹ * z)⁻¹ * T * (x * (D * x * U)⁻¹)⁻¹ * (D * V)⁻¹ := by group

/-- The value of `π ↦ c X_1 π` at `T_0 = π T_n π⁻¹`, with `X_θ = X_1 X_N⁻¹`. -/
theorem plus_zero (q e v c : Kˣ) (m : ℕ) :
    let A := ScaledAlgebra (m + 1) q e v
    let θ : Aˣ := x 0 * (x (m + 1))⁻¹
    let T₀ : Aˣ := piUnit * tUnit m * piUnit⁻¹
    piHom c (T₀ : A) = ((scalar A q)⁻¹ * θ * T₀⁻¹ : Aˣ) := by
  intro A θ T₀
  obtain ⟨-, fp, ft⟩ := piHom_apply (n := m + 1) (q := q) (e := e) (v := v) c
  let F : Aˣ →* Aˣ := Units.map ((piHom c : A →ₐ[K] A) : A →* A)
  suffices h : F T₀ = (scalar A q)⁻¹ * θ * T₀⁻¹ from congrArg Units.val h
  have hx : (x 0 : Aˣ) = xUnit := Words.lift_zero _ _
  have hq : (scalar A e)⁻¹ * scalar A (e * q⁻¹) = (scalar A q)⁻¹ := by
    rw [scalar, scalar, scalar, ← map_inv, ← map_inv, ← map_mul, inv_mul_cancel_left]
  have key : T₀ * x (m + 1) * T₀ = (scalar A q)⁻¹ * xUnit := hq ▸ (theta_word rels).1
  have hc : ∀ (c : Kˣ) (g : Aˣ), scalar A c * g = g * scalar A c := fun c g =>
    (scalar_central c g).eq
  have h1 : F T₀ = xUnit * T₀ * (xUnit : Aˣ)⁻¹ := by
    simp only [T₀]
    rw [map_mul, map_mul, map_inv, show F (tUnit m) = tUnit m from ft m,
      show F piUnit = scalar A c * xUnit * piUnit from fp]
    calc scalar A c * xUnit * piUnit * tUnit m * (scalar A c * xUnit * piUnit)⁻¹
        = scalar A c * (xUnit * (piUnit * tUnit m * piUnit⁻¹) * xUnit⁻¹) * (scalar A c)⁻¹ := by
          group
      _ = xUnit * (piUnit * tUnit m * piUnit⁻¹) * xUnit⁻¹ := by rw [hc, mul_inv_cancel_right]
  have h2 : T₀ * (xUnit : Aˣ)⁻¹ * T₀ = (scalar A q)⁻¹ * (x (m + 1))⁻¹ := by
    calc T₀ * (xUnit : Aˣ)⁻¹ * T₀ = T₀ * (T₀ * x (m + 1) * T₀)⁻¹ * (scalar A q)⁻¹ * T₀ := by
          rw [key]; group
      _ = (x (m + 1))⁻¹ * (T₀⁻¹ * (scalar A q)⁻¹) * T₀ := by group
      _ = (x (m + 1))⁻¹ * (scalar A q)⁻¹ := by
          rw [← ((scalar_central q T₀⁻¹).inv_left).eq]; group
      _ = (scalar A q)⁻¹ * (x (m + 1))⁻¹ :=
          ((scalar_central q (x (m + 1))⁻¹).inv_left).eq.symm
  rw [h1, show xUnit * T₀ * (xUnit : Aˣ)⁻¹ = xUnit * (T₀ * xUnit⁻¹ * T₀) * T₀⁻¹ by group, h2]
  simp only [θ, hx]
  rw [← mul_assoc, ← ((scalar_central q (xUnit : Aˣ)).inv_left).eq, mul_assoc (scalar A _)⁻¹]

/-- The value of `X_1 ↦ c Y_1 X_1` at `X_θ = X_1 X_N⁻¹`, with `T_0 = π T_n π⁻¹` and
`s_θ = s_1 ⋯ s_(n-1) s_n s_(n-1) ⋯ s_1`. -/
theorem minus_theta (q e v c : Kˣ) (m : ℕ) :
    let A := ScaledAlgebra (m + 1) q e v
    let θ : Aˣ := x 0 * (x (m + 1))⁻¹
    let T₀ : Aˣ := piUnit * tUnit m * piUnit⁻¹
    let S : Aˣ := Words.up tUnit m * tUnit m * Words.down tUnit m
    xHom c (θ : A) = (scalar A q * T₀ * θ⁻¹ * S⁻¹ : Aˣ) := by
  intro A θ T₀ S
  obtain ⟨gx, -, gt⟩ := xHom_apply (n := m + 1) (q := q) (e := e) (v := v) c
  let M : Aˣ →* Aˣ := Units.map ((xHom c : A →ₐ[K] A) : A →* A)
  suffices h : M θ = scalar A q * T₀ * θ⁻¹ * S⁻¹ from congrArg Units.val h
  have hx : (x 0 : Aˣ) = xUnit := Words.lift_zero _ _
  have hq : ((scalar A e)⁻¹ * scalar A (e * q⁻¹))⁻¹ = scalar A q := by
    rw [scalar, scalar, scalar, ← map_inv, ← map_mul, inv_mul_cancel_left, ← map_inv, inv_inv]
  have hc : ∀ g : Aˣ, scalar A c * g = g * scalar A c := fun g => (scalar_central c g).eq
  have hN : M (x (m + 1)) = Words.lift tUnit (scalar A c * y 0 * xUnit) (m + 1) := by
    refine (Words.map_lift M tUnit xUnit (m + 1)).trans ?_
    rw [show ⇑M ∘ tUnit = tUnit from funext gt, show M xUnit = _ from gx]
  have h := (theta_word (rels (n := m + 1) (q := q) (e := e) (v := v))).2
  rw [hq] at h
  simp only [θ, T₀, S]
  rw [map_mul, map_inv, hN, hx, show M xUnit = _ from gx, show (x (m + 1) : Aˣ) =
    Words.lift tUnit xUnit (m + 1) from rfl, ← h, Words.lift, y]
  generalize (Words.down tUnit (m + 1) : Aˣ) = D
  generalize (Words.up tUnit (m + 1) : Aˣ) = U
  calc scalar A c * (piUnit * D) * xUnit * (D * (scalar A c * (piUnit * D) * xUnit) * U)⁻¹
      = scalar A c * (piUnit * D * xUnit * U⁻¹ * (piUnit * D * xUnit)⁻¹) * (scalar A c)⁻¹ * D⁻¹ := by
        group
    _ = piUnit * D * xUnit * U⁻¹ * (piUnit * D * xUnit)⁻¹ * D⁻¹ := by
        rw [hc, mul_inv_cancel_right]

/-- The values `τ₊(T_0) = q⁻¹ X_θ T_0⁻¹` and `τ₋(X_θ) = q T_0 X_θ⁻¹ T_(s_θ)⁻¹` at the highest root, where
`X_θ = X_1 X_N⁻¹`, `T_0 = π T_n π⁻¹` and `s_θ = s_1 ⋯ s_(n-1) s_n s_(n-1) ⋯ s_1`. -/
theorem tau_theta (r v : Kˣ) (m : ℕ) :
    let A := Algebra (m + 1) (r ^ 2) v
    let θ : Aˣ := x 0 * (x (m + 1))⁻¹
    let T₀ : Aˣ := piUnit * tUnit m * piUnit⁻¹
    let S : Aˣ := Words.up tUnit m * tUnit m * Words.down tUnit m
    tauPlus r (T₀ : A) = ((scalar A (r ^ 2))⁻¹ * θ * T₀⁻¹ : Aˣ) ∧
      tauMinus r (θ : A) = (scalar A (r ^ 2) * T₀ * θ⁻¹ * S⁻¹ : Aˣ) :=
  ⟨plus_zero (r ^ 2) 1 v r⁻¹ m, minus_theta (r ^ 2) 1 v r m⟩

/-- The matrices `diag(1, -1)` and the exchange of the two coordinates. -/
def quarterX : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The exchange of the two coordinates. -/
def quarterP : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The parameter `r = q^(1/2) = i` of the representation. -/
noncomputable def quarterR : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- `X ↦ diag(1, -1)` and `π ↦` the exchange satisfy the relations at `q = -1`. -/
theorem quarter_rels : Words.Rels 0 (fun _ => 1) quarterX quarterP
    (scalar (Matrix (Fin 2) (Fin 2) ℂ) (1 : ℂˣ))
    (scalar (Matrix (Fin 2) (Fin 2) ℂ) (1 * (quarterR ^ 2)⁻¹)) :=
  Words.Rels.mk
    (e_central := scalar_central _)
    (z_central := scalar_central _)
    (braid := fun _ h => absurd h (by omega))
    (far := fun _ j _ hj => absurd hj j.not_lt_zero)
    (x_far := fun j _ hj => absurd hj j.not_lt_zero)
    (x_braid := fun h => absurd h (by omega))
    (p_shift := fun _ h => absurd h (by omega))
    (p_sq := fun _ h => absurd h (by omega))
    (p_x := fun h => absurd h (by omega))
    (p_last := by
      have h : ((1 * (quarterR ^ 2)⁻¹ : ℂˣ) : ℂ) = -1 := by
        simp [quarterR, sq, Complex.I_mul_I]
      refine Units.ext ?_
      rw [Words.lift_zero]
      simp only [scalar, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe, h, map_neg, map_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [quarterX, quarterP])

/-- The representation in one variable at `q = -1`, `r = i`. -/
noncomputable def quarterRep :
    Algebra 0 (quarterR ^ 2) (1 : ℂˣ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  liftHom (fun _ => 1) quarterX quarterP (fun _ _ => rfl) (fun i h => absurd h i.not_lt_zero)
    quarter_rels

/-- In the representation `τ₊` sends `π` to `-i X π` and `τ₋` sends `X` to `i π X`: the scalars
are `q^(-1/2)` and `q^(1/2)` in this order. -/
theorem tau_quarter_values :
    quarterRep (tauPlus quarterR (piUnit : (Algebra 0 (quarterR ^ 2) (1 : ℂˣ))ˣ)) =
        (-Complex.I) • !![0, 1; -1, 0] ∧
      quarterRep (tauMinus quarterR (xUnit : (Algebra 0 (quarterR ^ 2) (1 : ℂˣ))ˣ)) =
        Complex.I • !![0, -1; 1, 0] := by
  obtain ⟨hx, hp, -⟩ := liftHom_unit (n := 0) (q := quarterR ^ 2) (e := 1) (v := (1 : ℂˣ))
    (fun _ => 1) quarterX quarterP (fun _ _ => rfl) (fun i h => absurd h i.not_lt_zero)
    quarter_rels
  constructor
  · have h : Units.map (quarterRep : _ →* Matrix (Fin 2) (Fin 2) ℂ) (scalar _ quarterR⁻¹ * xUnit *
        piUnit : (Algebra 0 (quarterR ^ 2) (1 : ℂˣ))ˣ) = scalar _ quarterR⁻¹ * quarterX * quarterP := by
      rw [map_mul, map_mul, map_scalar]
      erw [hx, hp]
    refine (congrArg quarterRep (congrArg Units.val (piHom_apply quarterR⁻¹).2.1)).trans
      ((congrArg Units.val h).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quarterX, quarterP, quarterR, scalar, Matrix.algebraMap_eq_diagonal, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.diagonal]
  · have h : Units.map (quarterRep : _ →* Matrix (Fin 2) (Fin 2) ℂ) (scalar _ quarterR * y 0 *
        xUnit : (Algebra 0 (quarterR ^ 2) (1 : ℂˣ))ˣ) =
          scalar _ quarterR * (quarterP * 1) * quarterX := by
      rw [map_mul, map_mul, map_scalar, y, map_mul, Words.map_down]
      erw [hx, hp]
      rfl
    refine (congrArg quarterRep (congrArg Units.val (xHom_apply quarterR).1)).trans
      ((congrArg Units.val h).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quarterX, quarterP, quarterR, scalar, Matrix.algebraMap_eq_diagonal, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.diagonal]

/-- On the weight lattice `X_1 ⋯ X_N = 1` and `π^N = 1`. -/
theorem weight_products (u v : Kˣ) :
    Units.map (toWeight n u v :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v)
        (Words.liftProd tUnit xUnit (n + 1)) = 1 ∧
      Units.map (toWeight n u v :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v) (piUnit ^ (n + 1)) = 1 :=
  toWeight_one n u v

/-- On the weight lattice the products `X_1^(a_1) ⋯ X_N^(a_N)` are equal exactly when the exponents differ
by a multiple of `(1, …, 1)`: they are the `X_b` for the weights `b` in `P = ℤ^N / ℤ (1, …, 1)`, all
different, for every `q` and `t`. -/
theorem weight_monomials (u v : Kˣ) (a b : Fin (n + 1) → ℤ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let X : (Fin (n + 1) → ℤ) → Aˣ := fun a => (List.ofFn fun i => x i ^ a i).prod
    toWeight n u v (X a) = toWeight n u v (X b) ↔ ∃ m : ℤ, ∀ i, b i = a i + m := by
  intro A X
  have hX : ∀ a, (X a : A) = scaledOfLaurent (mon a) := by
    intro a
    have hx : ∀ i : Fin (n + 1), xMonomial (Multiplicative.ofAdd (eps i)) = (x i : Aˣ) := fun i =>
      Units.ext (by
        have h := ofLaurent_mon_eps (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v) i
        simpa [scaledOfLaurent, mon, AddMonoidAlgebra.lift_single] using h)
    have ha : Multiplicative.ofAdd a =
        (List.ofFn fun i => Multiplicative.ofAdd (eps i) ^ a i).prod := by
      rw [List.prod_ofFn]
      refine Multiplicative.toAdd.injective (funext fun j => ?_)
      simp [toAdd_prod, eps, Pi.single_apply]
    have h : X a = xMonomial (Multiplicative.ofAdd a) := by
      rw [ha, map_list_prod, List.map_ofFn]
      exact congrArg (fun f => (List.ofFn f).prod) (funext fun i => by simp [hx])
    rw [h]
    simp [scaledOfLaurent, mon, AddMonoidAlgebra.lift_single]
  rw [hX, hX, toWeight_mon_eq_iff]
  exact exists_congr fun m => funext_iff

/-- On the weight lattice `π` has order `N`: it generates the group `Π ≅ P / Q ≅ ℤ / N`. -/
theorem weight_pi_order (u v : Kˣ) :
    orderOf (Units.map (toWeight n u v :
      ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v) piUnit) = n + 1 := by
  let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
  refine (orderOf_eq_iff n.succ_pos).2 ⟨(map_pow _ _ _).symm.trans (toWeight_one n u v).2,
    fun m hm h0 h => ?_⟩
  have hc : ∀ (k : ℕ) (g : Aˣ), g * scalar A (u ^ 2) ^ k = scalar A (u ^ 2) ^ k * g := fun k g =>
    ((scalar_central (u ^ 2) g).pow_left k).eq.symm
  -- `π^m X_1 = q^(m/N) X_(m+1) π^m`
  have hrel : ∀ k ≤ n, (piUnit ^ k * x 0 : Aˣ) = scalar A (u ^ 2) ^ k * x k * piUnit ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (piUnit * x k : Aˣ) = scalar A (u ^ 2) * x (k + 1) * piUnit := rels.p_lift hk
      calc (piUnit ^ (k + 1) * x 0 : Aˣ)
          = piUnit * scalar A (u ^ 2) ^ k * x k * piUnit ^ k := by
            rw [pow_succ' piUnit, mul_assoc, ih (by omega)]; simp only [mul_assoc]
        _ = scalar A (u ^ 2) ^ k * (piUnit * x k) * piUnit ^ k := by
            rw [hc]; simp only [mul_assoc]
        _ = _ := by rw [h1, pow_succ (scalar A _), pow_succ' piUnit]; simp only [mul_assoc]
  have hx := congrArg (Units.map (toWeight n u v : A →* WeightAlgebra n u v)) (hrel m (by omega))
  rw [map_mul, map_mul, map_pow, h, one_mul, mul_one, map_mul, map_pow, map_scalar, scalar,
    ← map_pow] at hx
  have h1 : ∀ i : Fin (n + 1), weightPolynomialRep n u v (toWeight n u v (x i : Aˣ))
      (Submodule.Quotient.mk 1 : WeightLaurent K n) = Submodule.Quotient.mk (mon (eps i)) :=
    fun i => by
      rw [show weightPolynomialRep n u v (toWeight n u v (x i : Aˣ)) =
        preWeightRep n u v (x i : Aˣ) from RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _,
        ← ofLaurent_mon_eps i]
      show Submodule.Quotient.mk (scaledRep n _ _ v (scaledOfLaurent (mon (eps i))) 1) = _
      rw [polynomialRep_ofLaurent, mul_one]
      rfl
  have h2 := congrArg (fun z => weightLaurentEquiv (weightPolynomialRep n u v (Units.val z)
    (Submodule.Quotient.mk 1 : WeightLaurent K n))) hx
  have h3 : AddMonoidAlgebra.single (weightCoords n (eps 0)) (1 : K) =
      (((u ^ 2) ^ m : Kˣ) : K) • AddMonoidAlgebra.single (weightCoords n (eps ⟨m, hm⟩)) 1 := by
    rw [← weightLaurentEquiv_mon, ← weightLaurentEquiv_mon, ← map_smul, ← h1, ← h1]
    refine h2.trans (congrArg weightLaurentEquiv ?_)
    show weightPolynomialRep n u v (algebraMap K _ (((u ^ 2) ^ m : Kˣ) : K) *
      toWeight n u v (x m : Aˣ)) _ = _
    rw [map_mul, AlgHom.commutes]
    rfl
  have h4 : weightCoords n (eps ⟨m, hm⟩) = weightCoords n (eps 0) := by
    by_contra hne
    have := congrArg (fun f => AddMonoidAlgebra.coeff f (weightCoords n (eps 0))) h3
    simp [hne] at this
  obtain ⟨c, hc⟩ := weightCoords_eq_iff.1 h4
  have e0 := congrFun hc 0
  have em := congrFun hc ⟨m, hm⟩
  simp [eps, Fin.ext_iff, h0.ne, h0.ne'] at e0 em
  omega

/-- The weight algebra acts on the group algebra of the weight lattice, `X_1` by multiplication, `π` by
`X_i ↦ q^(1/N) X_(i+1)`, `X_N ↦ q^(1/N - 1) X_1` and the `T_i` by the Demazure–Lusztig operators.  For
variables `u`, `v` this is faithful: the algebra is that of these operators. -/
theorem weight_faithful {u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hu : (u : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) (n : ℕ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let ρ := weightPolynomialRep n u v
    let c : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n → WeightLaurent _ n :=
      Submodule.Quotient.mk
    Function.Injective ρ ∧ ∀ f,
      ρ (toWeight n u v (xUnit : Aˣ)) (c f) = c (mon (eps 0) * f) ∧
        ρ (toWeight n u v (piUnit : Aˣ)) (c f) = c (scaledShift (u ^ (2 * (n + 1))) (u ^ 2) f) ∧
          ∀ i : Fin n, ρ (toWeight n u v (tUnit i : Aˣ)) (c f) = c (demazureLusztig v i f) := by
  intro A ρ c
  obtain ⟨hx, hp, ht⟩ := polynomialRep_units n (u ^ (2 * (n + 1))) (u ^ 2) v
  have h : ∀ (a : A) f, ρ (toWeight n u v a) (c f) =
      c (scaledRep n (u ^ (2 * (n + 1))) (u ^ 2) v a f) := fun a f =>
    LinearMap.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ a) (c f)
  refine ⟨weightPolynomialRep_injective hu hv n, fun f => ⟨(h _ f).trans (congrArg c ?_),
    (h _ f).trans (congrArg c ?_), fun i => (h _ f).trans (congrArg c ?_)⟩⟩
  · exact LinearMap.congr_fun (congrArg Units.val hx) f
  · exact LinearMap.congr_fun (congrArg Units.val hp) f
  · exact (LinearMap.congr_fun (congrArg Units.val (ht i)) f).trans (heckeUnit_apply v i.2 f)

/-- In two variables on the weight lattice `X_1 T X_1 T = 1` and `π² = 1`. -/
theorem weight_two_variables (u v : Kˣ) :
    toWeight 1 u v ((xUnit * (tUnit 0 * xUnit * tUnit 0) :
        (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) : ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v) =
        1 ∧
      toWeight 1 u v ((piUnit * piUnit :
        (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) : ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v) =
        1 := by
  obtain ⟨h1, h2⟩ := weight_products (n := 1) u v
  refine ⟨?_, ?_⟩
  swap
  · have h := congrArg Units.val h2
    simpa [pow_succ] using h
  have h := congrArg Units.val h1
  simpa [Words.liftProd, Words.lift_zero, Words.lift_succ] using h

/-- The further relations of the weight lattice set two elements to `1`. -/
theorem weightRelation_iff (u v : Kˣ)
    (a b : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    WeightRelation n u v a b ↔
      b = 1 ∧ (a = (Words.liftProd tUnit xUnit (n + 1) :
          (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) ∨
        a = (piUnit ^ (n + 1) : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) := by
  constructor
  · intro h
    cases h with
    | prod_x => exact ⟨rfl, Or.inl rfl⟩
    | pi_pow => exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact .prod_x
    · exact .pi_pow

/-- Cherednik's relation (v) on the weight lattice: `π X_i π⁻¹ = q^(1/N) X_(i+1)` for `i < N` and
`π X_N π⁻¹ = q^(1/N - 1) X_1`. -/
theorem weight_pi_x (u v : Kˣ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let f := Units.map (toWeight n u v : A →* WeightAlgebra n u v)
    (∀ i < n, f piUnit * f (x i) * (f piUnit)⁻¹ =
        scalar (WeightAlgebra n u v) (u ^ 2) * f (x (i + 1))) ∧
      f piUnit * f (x n) * (f piUnit)⁻¹ =
        scalar (WeightAlgebra n u v) (u ^ 2 * (u ^ (2 * (n + 1)))⁻¹) * f (x 0) := by
  intro A f
  have R := rels (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
  have hs : ∀ a, f (scalar (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) a) =
      scalar (WeightAlgebra n u v) a := fun a =>
    map_scalar (toWeight n u v) a
  refine ⟨fun i hi => ?_, ?_⟩ <;> rw [mul_inv_eq_iff_eq_mul]
  · have h := congrArg f (R.p_lift hi)
    simp only [_root_.map_mul, hs] at h
    exact h
  · have h := congrArg f R.p_last
    simp only [_root_.map_mul, hs] at h
    simpa only [x, Words.lift_zero] using h

/-- In two variables on the weight lattice `T_0 = π T_1 π` satisfies relation (iii) with
`X_0 = q X_θ⁻¹`: `T_0 X_(ω_1)⁻¹ T_0 = q⁻¹ X_(ω_1)`. -/
theorem weight_affine_hecke (u v : Kˣ) :
    let A := ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v
    let f := Units.map (toWeight 1 u v : A →* WeightAlgebra 1 u v)
    let T₀ := f piUnit * f (tUnit 0) * f piUnit
    f piUnit * f piUnit = 1 ∧
      T₀ * (f xUnit)⁻¹ * T₀ = scalar (WeightAlgebra 1 u v) (u ^ (2 * (1 + 1)))⁻¹ * f xUnit := by
  intro A f T₀
  obtain ⟨h1, h2⟩ := toWeight_one 1 u v
  let S : Kˣ → (WeightAlgebra 1 u v)ˣ := scalar (WeightAlgebra 1 u v)
  let X := f xUnit
  let P := f piUnit
  let T := f (tUnit 0)
  have hP : P * P = 1 := by simpa [P, f, pow_two] using h2
  have hX : T * X * T = X⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    have h : f (xUnit * (tUnit 0 * xUnit * tUnit 0)) = 1 := by
      simpa [f, Words.liftProd, Words.lift_zero, Words.lift_succ] using h1
    simpa [X, T, _root_.map_mul] using h
  have hPX : P * X * P = S (u ^ 2) * X⁻¹ := by
    have h := congrArg f ((rels (n := 1) (q := u ^ (2 * (1 + 1))) (e := u ^ 2) (v := v)).p_x
      Nat.one_pos)
    have hs : f (scalar (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v) (u ^ 2)) = S (u ^ 2) :=
      map_scalar (toWeight 1 u v) _
    simp only [_root_.map_mul, hs] at h
    calc P * X * P = S (u ^ 2) * (T * X * T) * P * P := congrArg (· * P) h
      _ = S (u ^ 2) * X⁻¹ := by rw [hX, mul_assoc, hP, mul_one]
  have hPX' : P * X⁻¹ * P = S (u ^ 2)⁻¹ * X := by
    have h := congrArg (·⁻¹) hPX
    simp only [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right hP] at h
    rw [mul_assoc, h, show (S (u ^ 2))⁻¹ = S (u ^ 2)⁻¹ from (map_inv (Units.map (algebraMap K (WeightAlgebra 1 u v)).toMonoidHom) _).symm,
      (scalar_central _ X).eq]
  refine ⟨hP, ?_⟩
  calc P * T * P * X⁻¹ * (P * T * P)
      = P * T * (P * X⁻¹ * P) * T * P := by group
    _ = S (u ^ 2)⁻¹ * (P * (T * X * T) * P) := by
        rw [hPX', ← mul_assoc (P * T), ← (scalar_central _ (P * T)).eq]
        simp only [mul_assoc]
        rfl
    _ = S (u ^ (2 * (1 + 1)))⁻¹ * X := by
        rw [hX, hPX', ← mul_assoc, show S = scalar _ from rfl, scalar, scalar, ← _root_.map_mul,
          ← mul_inv, ← pow_add]

/-- A character of the weight algebra in two variables: `T ↦ 1/2`, `X_1 ↦ 2`, `π ↦ -1`. -/
theorem weight_character :
    let u : ℚˣ := Units.mk0 2 (by norm_num)
    let v : ℚˣ := Units.mk0 (1 / 2) (by norm_num)
    ∃ χ : WeightAlgebra 1 u v →ₐ[ℚ] ℚ,
      χ (toWeight 1 u v (xUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ)) = 2 ∧
        χ (toWeight 1 u v (piUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ)) = -1 := by
  intro u' v'
  set u : ℚˣ := Units.mk0 2 (by norm_num) with hu
  set v : ℚˣ := Units.mk0 (1 / 2) (by norm_num) with hv
  let t : ℕ → ℚˣ := fun i => if i < 1 then v else 1
  have R : Words.Rels 1 t u (-1) (scalar ℚ (u ^ 2))
      (scalar ℚ (u ^ 2 * (u ^ (2 * (1 + 1)))⁻¹)) :=
    (Words.Rels.mk
     (e_central := fun _ => Commute.all _ _)
     (z_central := fun _ => Commute.all _ _)
     (braid := fun _ h => absurd h (by omega))
     (far := fun _ j _ hj => Commute.all _ _)
     (x_far := fun j _ hj => Commute.all _ _)
     (x_braid := fun h => Commute.all _ _)
     (p_shift := fun _ h => absurd h (by omega))
     (p_sq := fun m h => by
        obtain rfl : m = 0 := by omega
        exact mul_comm _ _)
     (p_x := fun _ => by ext; simp [t, scalar, hu, hv]; norm_num)
     (p_last := by ext; simp [t, scalar, hu, hv, Words.lift_succ, Words.lift_zero]; norm_num))
  let f : ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v →ₐ[ℚ] ℚ :=
    liftHom t u (-1) (fun i h => if_neg (Nat.not_lt.2 h))
      (fun i h => by simp [t, show i = 0 by omega]) R
  obtain ⟨hx, hp, ht⟩ := liftHom_unit (n := 1) (q := u ^ (2 * (1 + 1))) (e := u ^ 2) (v := v) t u (-1) (fun i h => if_neg (Nat.not_lt.2 h))
    (fun i h => by simp [t, show i = 0 by omega]) R
  have key : Units.map (f : ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v →* ℚ) (Words.liftProd tUnit xUnit (1 + 1)) = 1 := by
    rw [Words.map_liftProd, hx]
    rw [show ⇑(Units.map (f : ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v →* ℚ)) ∘ tUnit = t from
      funext ht]
    ext
    simp [Words.liftProd, Words.lift_succ, Words.lift_zero, t, hu, hv]
  have key' : Units.map (f : ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v →* ℚ) (piUnit ^ (1 + 1)) = 1 := by
    rw [map_pow, hp]; ext; simp
  refine ⟨RingQuot.liftAlgHom ℚ ⟨f, fun a b hab => ?_⟩, ?_, ?_⟩
  · cases hab with
    | prod_x => exact (congrArg Units.val key).trans (map_one f).symm
    | pi_pow => exact (congrArg Units.val key').trans (map_one f).symm
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ _).trans (congrArg Units.val hx)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ _).trans (congrArg Units.val hp)

/-- A map to the field that respects `WeightRelation` in two variables has `χ(π)² = 1` and
`(χ(X_1) χ(T_1))² = 1`, and there is one with `χ(X_1) = 2`, `χ(π) = -1` at `u = 2`, `v = 1/2`. -/
theorem weightRelation_characters :
    (∀ (u v : Kˣ) (χ : ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v →ₐ[K] K),
      (∀ a b, WeightRelation 1 u v a b → χ a = χ b) →
        χ (piUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) ^ 2 = 1 ∧
          (χ (xUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) *
            χ (tUnit 0 : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ)) ^ 2 = 1) ∧
      let u : ℚˣ := Units.mk0 2 (by norm_num)
      let v : ℚˣ := Units.mk0 (1 / 2) (by norm_num)
      ∃ χ : ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v →ₐ[ℚ] ℚ,
        (∀ a b, WeightRelation 1 u v a b → χ a = χ b) ∧
          χ (xUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) = 2 ∧
            χ (piUnit : (ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v)ˣ) = -1 := by
  refine ⟨fun u v χ hχ => ⟨?_, ?_⟩, ?_⟩
  · have h := hχ _ _ .pi_pow
    rw [map_one, Units.val_pow_eq_pow_val, map_pow] at h
    exact h
  · have h := hχ _ _ .prod_x
    simp only [Words.liftProd, Words.lift_zero, Words.lift_succ, one_mul, Units.val_mul,
      _root_.map_mul, map_one] at h
    rw [pow_two, ← h]
    simp only [mul_assoc]
  · obtain ⟨χ, hx, hp⟩ := weight_character
    exact ⟨χ.comp (toWeight 1 _ _), fun a b h => congrArg χ (RingQuot.mkAlgHom_rel ℚ h), hx, hp⟩

/-- The weight automorphisms: `π ↦ u^(-n) X_1 π` and `X_1 ↦ u^n Y_1 X_1`. -/
theorem weightTau_values (u v : Kˣ) :
    weightTauPlus n u v (toWeight n u v (piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
        toWeight n u v ((scalar _ (u ^ n)⁻¹ * xUnit * piUnit :
          (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) ∧
      weightTauMinus n u v (toWeight n u v (xUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
        toWeight n u v ((scalar _ (u ^ n) * y 0 * xUnit :
          (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) := by
  constructor
  · refine (descend_toWeight _ _ _).trans (congrArg (toWeight n u v) ?_)
    exact congrArg Units.val (piHom_apply _).2.1
  · refine (descend_toWeight _ _ _).trans (congrArg (toWeight n u v) ?_)
    exact congrArg Units.val (xHom_apply _).1

/-- On the weight lattice `τ₊` fixes every `X_i` and `T_i`, `τ₋` fixes `π` and every `Y_i` and `T_i`, and
both forms of `σ` agree. -/
theorem weightTau_fixes_and_braid (u v : Kˣ) (i : ℕ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let f : Aˣ → WeightAlgebra n u v := fun a => toWeight n u v a
    let p := weightTauPlus n u v
    let m := weightTauMinus n u v
    (p (f (x i)) = f (x i) ∧ p (f (tUnit i)) = f (tUnit i)) ∧
      (m (f piUnit) = f piUnit ∧ m (f (y i)) = f (y i) ∧ m (f (tUnit i)) = f (tUnit i)) ∧
        p * m⁻¹ * p = m⁻¹ * p * m⁻¹ := by
  intro A f p m
  obtain ⟨-, gp, gt⟩ := xHom_apply (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v) (u ^ n)
  have gy : Units.map ((xHom (u ^ n) : A →ₐ[K] A) : A →* A) (y i) = y i := by
    induction i with
    | zero => exact map_y_zero gp gt
    | succ i ih => rw [y, map_mul, map_mul, map_inv, ih, gt]
  have hm : ∀ a : Aˣ, Units.map ((xHom (u ^ n) : A →ₐ[K] A) : A →* A) a = a → m (f a) = f a :=
    fun a h => (weightTauMinus_toWeight _).trans (congrArg (toWeight n u v) (congrArg Units.val h))
  exact ⟨weightTauPlus_fixes i, ⟨hm _ gp, hm _ gy, hm _ (gt i)⟩, weightTau_braid n u v⟩

/-- Cherednik's formulas at every fundamental weight, on the weight lattice:
`τ₊(Y_(ω_k)) = q^(-(ω_k,ω_k)/2) X_(ω_k) Y_(ω_k)` and `τ₋(X_(ω_k)) = q^((ω_k,ω_k)/2) Y_(ω_k) X_(ω_k)`,
where `(ω_k, ω_k) = k (N - k) / N`. -/
theorem weightTau_fundamental (u v : Kˣ) {k : ℕ} (hk : k ≤ n + 1) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let X : Aˣ := ((List.range k).map x).prod
    let Y : Aˣ := ((List.range k).map y).prod
    weightTauPlus n u v (toWeight n u v Y) =
        toWeight n u v (scalar A (u ^ (k * (n + 1 - k)))⁻¹ * X * Y : Aˣ) ∧
      weightTauMinus n u v (toWeight n u v X) =
        toWeight n u v (scalar A (u ^ (k * (n + 1 - k))) * Y * X : Aˣ) := by
  intro A X Y
  have hu : (u ^ n) ^ k * ((u ^ 2) ^ k.choose 2)⁻¹ = u ^ (k * (n + 1 - k)) := by
    have h2 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    rw [mul_inv_eq_iff_eq_mul, ← pow_mul, ← pow_mul, h2, ← pow_add]
    congr 1
    rcases k with _ | k
    · simp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ hk)
    rw [show k + m + 1 - (k + 1) = m by omega, Nat.add_sub_cancel]
    ring
  constructor
  · refine (descend_toWeight _ _ _).trans (congrArg (toWeight n u v) ?_)
    refine (plus_fundamental _ _ v _ hk).trans ?_
    rw [← hu, mul_inv, inv_inv, inv_pow]
  · refine (descend_toWeight _ _ _).trans (congrArg (toWeight n u v) ?_)
    refine (minus_fundamental _ _ v _ hk).trans ?_
    rw [hu]

/-- The values at the highest root on the weight lattice, with `q = u^(2N)`: `τ₊(T_0) = q⁻¹ X_θ T_0⁻¹` and
`τ₋(X_θ) = q T_0 X_θ⁻¹ T_(s_θ)⁻¹`. -/
theorem weightTau_theta (u v : Kˣ) (m : ℕ) :
    let q : Kˣ := u ^ (2 * (m + 1 + 1))
    let A := ScaledAlgebra (m + 1) q (u ^ 2) v
    let θ : Aˣ := x 0 * (x (m + 1))⁻¹
    let T₀ : Aˣ := piUnit * tUnit m * piUnit⁻¹
    let S : Aˣ := Words.up tUnit m * tUnit m * Words.down tUnit m
    weightTauPlus (m + 1) u v (toWeight (m + 1) u v T₀) =
        toWeight (m + 1) u v ((scalar A q)⁻¹ * θ * T₀⁻¹ : Aˣ) ∧
      weightTauMinus (m + 1) u v (toWeight (m + 1) u v θ) =
        toWeight (m + 1) u v (scalar A q * T₀ * θ⁻¹ * S⁻¹ : Aˣ) :=
  ⟨(weightTauPlus_toWeight _).trans (congrArg (toWeight (m + 1) u v) (plus_zero _ _ v _ m)),
    (weightTauMinus_toWeight _).trans (congrArg (toWeight (m + 1) u v) (minus_theta _ _ v _ m))⟩

/-- On the weight lattice the anti-involution `φ` with `T_i ↦ T_i` and `X_1 ↦ Y_1⁻¹` exchanges `τ₊` and
`τ₋`: `φ τ₊ = τ₋ φ` and `φ τ₋ = τ₊ φ`. -/
theorem weightTau_phi (u v : Kˣ) (i : ℕ) (a : WeightAlgebra n u v) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let φ : WeightAlgebra n u v → WeightAlgebra n u v := fun b => (weightReverseHom n u v b).unop
    φ (toWeight n u v (xUnit : Aˣ)) = toWeight n u v ((y 0)⁻¹ : Aˣ) ∧
      φ (toWeight n u v (tUnit i : Aˣ)) = toWeight n u v (tUnit i : Aˣ) ∧
        φ (weightTauPlus n u v a) = weightTauMinus n u v (φ a) ∧
          φ (weightTauMinus n u v a) = weightTauPlus n u v (φ a) := by
  intro A φ
  obtain ⟨hx, -, ht⟩ :=
    reverseHom_apply (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
  have h0 := weightReverseHom_weightTauWord (u := u) (v := v) (FreeGroup.of 0) a
  have h1 := weightReverseHom_weightTauWord (u := u) (v := v) (FreeGroup.of 1) a
  rw [show swapLetters (FreeGroup.of 0) = FreeGroup.of 1 by simp [swapLetters]] at h0
  rw [show swapLetters (FreeGroup.of 1) = FreeGroup.of 0 by simp [swapLetters]] at h1
  simp only [weightTauWord, FreeGroup.lift_apply_of] at h0 h1
  exact ⟨(weightReverseHom_toWeight _).trans
      (congrArg (fun b : Aᵐᵒᵖˣ => toWeight n u v b.val.unop) hx),
    (weightReverseHom_toWeight _).trans
      (congrArg (fun b : Aᵐᵒᵖˣ => toWeight n u v b.val.unop) (ht i)), h0, h1⟩

/-- The link with the algebra of type `A₁` by generators and relations: on the weight lattice in
two variables the elements `T_1`, `X_1`, `Y_1` satisfy its relations, with `q^(-1/2)` for its
parameter, so they give a map of algebras. -/
theorem rankOne_link (u v : Kˣ) :
    let A := ScaledAlgebra 1 (u ^ (2 * (1 + 1))) (u ^ 2) v
    ∃ φ : RankOne.Cherednik K (u ^ 2)⁻¹ v →ₐ[K] WeightAlgebra 1 u v,
      φ (RankOne.Cherednik.gen _ _ (.X false)) = toWeight 1 u v (xUnit : Aˣ) ∧
        φ (RankOne.Cherednik.gen _ _ (.Y false)) = toWeight 1 u v (y 0 : Aˣ) ∧
          φ (RankOne.Cherednik.gen _ _ .T) = toWeight 1 u v (tUnit 0 : Aˣ) := by
  intro A
  let f := Units.map (toWeight 1 u v : A →* WeightAlgebra 1 u v)
  let X := f xUnit
  let P := f piUnit
  let T := f (tUnit 0)
  let E := f (scalar A (u ^ 2))
  obtain ⟨h1, h2⟩ := toWeight_one 1 u v
  have hX : T * X * T = X⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    have h : f (xUnit * (tUnit 0 * xUnit * tUnit 0)) = 1 := by
      simpa [Words.liftProd, Words.lift_zero, Words.lift_succ] using h1
    simpa [X, T, map_mul] using h
  have hP : P⁻¹ = P := inv_eq_of_mul_eq_one_right (by simpa [P, pow_two] using h2)
  have hY : f (y 0) = P * T := by simp [y, Words.down, P, T, map_mul]
  have hT : T * (P * T)⁻¹ * T = P * T := by rw [mul_inv_rev, hP]; group
  have hE : E = scalar (WeightAlgebra 1 u v) (u ^ 2) := Units.ext ((toWeight 1 u v).commutes _)
  have hPX : P * X = E * (T * X * T) * P := by
    have h := congrArg f ((rels (n := 1) (q := u ^ (2 * (1 + 1))) (e := u ^ 2) (v := v)).p_x
      Nat.one_pos)
    simpa [Words.lift_zero, map_mul, P, X, T, E] using h
  have hc : (P * T)⁻¹ * X⁻¹ * (P * T) * X * (T * T) = E⁻¹ := by
    have h3 : P * X⁻¹ * P = E⁻¹ * X := by
      rw [hX] at hPX
      have h4 : X⁻¹ * P = E⁻¹ * (P * X) := by rw [hPX]; group
      calc P * X⁻¹ * P = P * (E⁻¹ * (P * X)) := by rw [mul_assoc, h4]
        _ = E⁻¹ * (P * P) * X := by
          rw [← mul_assoc P, ← ((hE ▸ scalar_central (u ^ 2) P : Commute E P).inv_left).eq]
          group
        _ = E⁻¹ * X := by
          have hPP : P * P = 1 := by simpa [P, pow_two] using h2
          rw [hPP, mul_one]
    calc (P * T)⁻¹ * X⁻¹ * (P * T) * X * (T * T)
        = T⁻¹ * (P * X⁻¹ * P) * (T * X * T) * T := by rw [mul_inv_rev, hP]; group
      _ = T⁻¹ * (E⁻¹ * X) * X⁻¹ * T := by rw [h3, hX]
      _ = T⁻¹ * E⁻¹ * T := by group
      _ = E⁻¹ := by
        rw [mul_assoc, ((hE ▸ scalar_central (u ^ 2) T : Commute E T).inv_left).eq]
        group
  have hq : ((T : WeightAlgebra 1 u v) - algebraMap K _ (v : K)) *
      ((T : WeightAlgebra 1 u v) + algebraMap K _ (↑v⁻¹ : K)) = 0 := by
    have h := congrArg (toWeight 1 u v)
      (mk_rel (n := 1) (q := u ^ (2 * (1 + 1))) (e := u ^ 2) (v := v) (.quadratic 0 Nat.one_pos))
    simpa [T, f, val_tUnit] using h
  let g : RankOne.Letter → WeightAlgebra 1 u v
    | .T => T
    | .X i => ↑(if i then X⁻¹ else X)
    | .Y i => ↑(if i then (P * T)⁻¹ else P * T)
  have hg : ∀ a, FreeAlgebra.lift K g (RankOne.Cherednik.letter a) = g a :=
    fun a => FreeAlgebra.lift_ι_apply _ _
  refine ⟨RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K g, fun a b hab => ?_⟩, ?_, ?_, ?_⟩
  · induction hab with
    | X_mul_Xinv => simp [g]
    | Xinv_mul_X => simp [g]
    | Y_mul_Yinv => simp [hg, g, -Units.val_mul, -mul_inv_rev]
    | Yinv_mul_Y => simp [hg, g, -Units.val_mul, -mul_inv_rev]
    | quadratic => simpa [hg, g] using hq
    | T_X_T => simpa [hg, g] using congrArg Units.val hX
    | T_Yinv_T => simpa [hg, g] using congrArg Units.val hT
    | commutator =>
      simpa [hg, g, hE, scalar, mul_assoc, inv_pow, ← map_pow] using congrArg Units.val hc
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (hg _)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans ((hg _).trans
      (congrArg Units.val hY).symm)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (hg _)

end DAHA.TypeA.AlgebraSanity
