/-
The double affine Hecke algebra of type A by the generators and relations of Gorsky and Neguț.
-/
import Canon.Lemmas.DAHA.TypeA.Symmetries

/-!
# The generators and relations of Gorsky and Neguț

Cherednik's double affine Hecke algebra in the form of `GL_N` is presented by `T_1, …, T_(N-1)`,
`X_1` and `π`.  Gorsky and Neguț present it by the `T_i` and two commuting families `X_1, …, X_N`
and `Y_1, …, Y_N`.  Both presentations give the same algebra: `Y_1 = T_1 ⋯ T_(N-1) π⁻¹`.

## Main results

* `DAHA.TypeA.exists_gorskyNegut_generators`: the algebra has generators `T_i`, `X_j`, `Y_j` whose
  images in another algebra are exactly the elements that satisfy the relations of Gorsky and Neguț.
* `DAHA.TypeA.Words.Rels.of_up`: the relations of the first presentation follow from those of the
  second.
-/

namespace DAHA.TypeA

namespace Words

variable {G : Type*} [Group G] {n : ℕ} {t : ℕ → G} {x p e z : G}

/-- The elements `X_k` of the inverse letters are the inverses. -/
theorem lift_inv (t : ℕ → G) (x : G) (k : ℕ) :
    lift (fun i => (t i)⁻¹) x⁻¹ k = (lift t x k)⁻¹ := by
  induction k with
  | zero => simp only [lift_zero]
  | succ k ih => simp only [lift_succ, ih, mul_inv_rev, mul_assoc]

/-- The words `X_k` read the same from both ends. -/
theorem lift_op (t : ℕ → G) (x : G) (k : ℕ) :
    lift (fun i => MulOpposite.op (t i)) (MulOpposite.op x) k = MulOpposite.op (lift t x k) := by
  induction k with
  | zero => simp only [lift_zero]
  | succ k ih => simp only [lift_succ, ih, MulOpposite.op_mul, mul_assoc]

/-- The inverse of `t_(k-1)⁻¹ ⋯ t_0⁻¹` is `t_0 ⋯ t_(k-1)`. -/
theorem inv_down_inv (t : ℕ → G) (k : ℕ) : (down (fun i => (t i)⁻¹) k)⁻¹ = up t k := by
  induction k with
  | zero => exact inv_one
  | succ k ih => rw [down, up, mul_inv_rev, ih, inv_inv]

/-- A letter commutes with the product of all `X_k` if it commutes with the `X_k` apart from two
neighbours, which commute. -/
theorem commute_liftProd {i : ℕ} (hi : i < n)
    (h : ∀ k ≤ n, k ≠ i → k ≠ i + 1 → Commute (t i) (lift t x k))
    (hc : Commute (lift t x i) (lift t x (i + 1))) : Commute (t i) (liftProd t x (n + 1)) := by
  have h0 : ∀ k ≤ i, Commute (t i) (liftProd t x k) := fun k hk => by
    induction k with
    | zero => exact Commute.one_right _
    | succ k ih => exact (ih (by omega)).mul_right (h k (by omega) (by omega) (by omega))
  have h1 : ∀ k, i + 2 ≤ k → k ≤ n + 1 → Commute (t i) (liftProd t x k) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [lift_succ] at hc
      rw [liftProd, liftProd, mul_assoc]
      refine (h0 i le_rfl).mul_right ?_
      rw [lift_succ, commute_iff_eq]
      calc t i * (lift t x i * (t i * lift t x i * t i))
          = t i * lift t x i * t i * lift t x i * t i := by simp only [mul_assoc]
        _ = lift t x i * (t i * lift t x i * t i) * t i := by rw [hc.eq]
    | succ k hk ih =>
      exact fun h' => (ih (by omega)).mul_right (h k (by omega) (by omega) (by omega))
  exact h1 (n + 1) (by omega) le_rfl

/-- An element that moves each `X_k` to the next one moves their product. -/
theorem mul_liftProd (h : ∀ i < n, p * lift t x i = lift t x (i + 1) * p) {k : ℕ} (hk : k ≤ n) :
    x * (p * liftProd t x k) = liftProd t x (k + 1) * p := by
  induction k with
  | zero => simp [liftProd, lift_zero]
  | succ k ih =>
    rw [liftProd, ← mul_assoc p, ← mul_assoc x, ih (by omega), mul_assoc, h k hk, ← mul_assoc]
    rfl

/-- The relations hold for the inverses of the letters and of `x`. -/
theorem Rels.inv (R : Rels n t x p e z) : Rels n (fun i => (t i)⁻¹) x⁻¹ p e⁻¹ z⁻¹ := by
  refine ⟨fun g => (R.e_central g).inv_left, fun g => (R.z_central g).inv_left, fun i h => ?_,
    fun i j h hj => (R.far i j h hj).inv_inv, fun j h hj => (R.x_far j h hj).inv_inv, fun h => ?_,
    fun i h => SemiconjBy.inv_right (R.p_shift i h), fun m h => SemiconjBy.inv_right (R.p_sq m h),
    fun h => ?_, ?_⟩
  · simpa only [mul_inv_rev, mul_assoc] using congrArg (·⁻¹) (R.braid i h)
  · simpa only [mul_inv_rev, mul_assoc] using (R.x_braid h).inv_inv
  · have := SemiconjBy.inv_right (show SemiconjBy p x _ from R.p_x h)
    rw [(R.e_central _).mul_inv] at this
    simpa only [mul_inv_rev, mul_assoc] using this.eq
  · have := SemiconjBy.inv_right (show SemiconjBy p (lift t x n) _ from R.p_last)
    rw [(R.z_central _).mul_inv] at this
    rw [lift_inv]
    exact this

/-- The letters commute with the elements `Y_k` built on `t 0 ⋯ t (n - 1) p⁻¹`. -/
theorem Rels.t_lift_up (R : Rels n t x p e z) {i k : ℕ} (hi : i < n) (hk : k ≤ n) (h1 : k ≠ i)
    (h2 : k ≠ i + 1) : Commute (t i) (lift (fun i => (t i)⁻¹) (up t n * p⁻¹) k) := by
  have h := R.inv.reverse.t_lift hi hk h1 h2
  rw [mul_inv_rev, inv_down_inv, lift_op, MulOpposite.commute_op] at h
  exact Commute.inv_left_iff.1 h

/-- The elements `Y_k` built on `t 0 ⋯ t (n - 1) p⁻¹` commute. -/
theorem Rels.lift_up_comm (R : Rels n t x p e z) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Commute (lift (fun i => (t i)⁻¹) (up t n * p⁻¹) i)
      (lift (fun i => (t i)⁻¹) (up t n * p⁻¹) j) := by
  have h := R.inv.reverse.lift_comm hi hj
  rw [mul_inv_rev, inv_down_inv, lift_op, lift_op, MulOpposite.commute_op] at h
  exact h

/-- The product of all `X_k`, moved past `p`. -/
theorem Rels.p_liftProd (R : Rels n t x p 1 z) :
    p * liftProd t x (n + 1) = z * liftProd t x (n + 1) * p := by
  have hx : ∀ k ≤ n + 1, Commute x (liftProd t x k) := fun k hk => by
    induction k with
    | zero => exact Commute.one_right _
    | succ k ih => exact (ih (by omega)).mul_right (R.x_lift (by omega))
  refine mul_left_cancel (a := x) ?_
  calc x * (p * liftProd t x (n + 1)) = x * (p * liftProd t x n) * lift t x n := by
        rw [liftProd]; simp only [mul_assoc]
    _ = liftProd t x (n + 1) * z * (x * p) := by
        rw [mul_liftProd (fun i hi => by rw [R.p_lift hi, one_mul]) le_rfl, mul_assoc, R.p_last]
        simp only [mul_assoc]
    _ = z * (liftProd t x (n + 1) * x) * p := by
        rw [← (R.z_central _).eq]; simp only [mul_assoc]
    _ = z * x * (liftProd t x (n + 1) * p) := by rw [← (hx _ le_rfl).eq]; simp only [mul_assoc]
    _ = x * (z * liftProd t x (n + 1) * p) := by rw [(R.z_central x).eq]; simp only [mul_assoc]

/-- An element that commutes with the letters but the first commutes with
`t 1 ⋯ t (n - 1) = (t 0)⁻¹ t 0 ⋯ t (n - 1)`. -/
theorem commute_tail {g : G} (h : ∀ j, 1 ≤ j → j < n → Commute g (t j)) (hn : 0 < n) :
    Commute g ((t 0)⁻¹ * up t n) := by
  induction n, hn using Nat.le_induction with
  | base => simp [up]
  | succ k hk ih =>
    rw [up, ← mul_assoc]
    exact (ih fun j h1 hj => h j h1 (by omega)).mul_right (h k hk (by omega))

/-- The relation between `X_1` and the element `Y_2` built on `t 0 ⋯ t (n - 1) p⁻¹`. -/
theorem Rels.x_lift_up (R : Rels n t x p 1 z) (hn : 0 < n) :
    x⁻¹ * ((t 0)⁻¹ * (up t n * p⁻¹) * (t 0)⁻¹) =
      (t 0)⁻¹ * (up t n * p⁻¹) * (t 0)⁻¹ * x⁻¹ * (t 0 ^ 2)⁻¹ := by
  have hc := (commute_tail R.x_far hn).inv_left
  have hp : x⁻¹ * p⁻¹ = p⁻¹ * (t 0)⁻¹ * x⁻¹ * (t 0)⁻¹ := by
    rw [← mul_inv_rev, R.p_x hn]; group
  calc x⁻¹ * ((t 0)⁻¹ * (up t n * p⁻¹) * (t 0)⁻¹)
      = x⁻¹ * ((t 0)⁻¹ * up t n) * (p⁻¹ * (t 0)⁻¹) := by simp only [mul_assoc]
    _ = (t 0)⁻¹ * up t n * (x⁻¹ * p⁻¹) * (t 0)⁻¹ := by rw [hc.eq]; simp only [mul_assoc]
    _ = (t 0)⁻¹ * (up t n * p⁻¹) * (t 0)⁻¹ * x⁻¹ * (t 0 ^ 2)⁻¹ := by
      rw [hp, pow_two, mul_inv_rev]; simp only [mul_assoc]

/-- The product of all `X_k`, moved past the element `Y_1 = t 0 ⋯ t (n - 1) p⁻¹`. -/
theorem Rels.up_liftProd (R : Rels n t x p 1 z) :
    z * (up t n * p⁻¹ * liftProd t x (n + 1)) = liftProd t x (n + 1) * (up t n * p⁻¹) := by
  have hU : Commute (liftProd t x (n + 1)) (up t n) := commute_up t _ n fun i hi =>
    (commute_liftProd hi (fun k hk => R.t_lift hi hk) (R.lift_comm hi.le hi)).symm
  have hp : z * (p⁻¹ * liftProd t x (n + 1)) = liftProd t x (n + 1) * p⁻¹ := by
    calc z * (p⁻¹ * liftProd t x (n + 1)) = p⁻¹ * (z * liftProd t x (n + 1) * p) * p⁻¹ := by
          rw [← mul_assoc, (R.z_central p⁻¹).eq]; group
      _ = liftProd t x (n + 1) * p⁻¹ := by rw [← R.p_liftProd]; group
  calc z * (up t n * p⁻¹ * liftProd t x (n + 1))
      = up t n * (z * (p⁻¹ * liftProd t x (n + 1))) := by
        rw [← mul_assoc (up t n), ← (R.z_central _).eq]; simp only [mul_assoc]
    _ = liftProd t x (n + 1) * (up t n * p⁻¹) := by
        rw [hp, ← mul_assoc, ← hU.eq, mul_assoc]

/-- The word `t 0 ⋯ t (k - 1)` moves each letter to the next one. -/
theorem up_mul_letter (braid : ∀ i, i + 1 < n → t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1))
    (far : ∀ i j, i + 1 < j → j < n → Commute (t i) (t j)) {j k : ℕ} (hj : j + 2 ≤ k) (hk : k ≤ n) :
    up t k * t j = t (j + 1) * up t k := by
  induction k, hj using Nat.le_induction with
  | base =>
    have h : Commute (t (j + 1)) (up t j) :=
      commute_up t _ j fun i hi => (far i (j + 1) (by omega) (by omega)).symm
    calc up t (j + 2) * t j = up t j * (t j * t (j + 1) * t j) := by
          simp only [up, mul_assoc]
      _ = up t j * t (j + 1) * t j * t (j + 1) := by rw [braid j (by omega)]; simp only [mul_assoc]
      _ = t (j + 1) * up t (j + 2) := by rw [← h.eq]; simp only [up, mul_assoc]
  | succ k hk' ih =>
    rw [up, mul_assoc, ← (far j k (by omega) (by omega)).eq, ← mul_assoc, ih (by omega), mul_assoc]

/-- The relations from the ones between the letters, the `X_k` and an element `Y_1 = w`. -/
theorem Rels.of_up {w : G} (z_central : ∀ g, Commute z g)
    (braid : ∀ i, i + 1 < n → t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1))
    (far : ∀ i j, i + 1 < j → j < n → Commute (t i) (t j))
    (t_x : ∀ i k, i < n → k ≤ n → k ≠ i → k ≠ i + 1 → Commute (t i) (lift t x k))
    (x_x : ∀ i j, i ≤ n → j ≤ n → Commute (lift t x i) (lift t x j))
    (w_far : ∀ j, 1 ≤ j → j < n → Commute w (t j))
    (w_w : 0 < n → Commute w ((t 0)⁻¹ * w * (t 0)⁻¹))
    (w_prod : z * (w * liftProd t x (n + 1)) = liftProd t x (n + 1) * w)
    (x_w : 0 < n → x⁻¹ * ((t 0)⁻¹ * w * (t 0)⁻¹) =
      (t 0)⁻¹ * w * (t 0)⁻¹ * x⁻¹ * (t 0 ^ 2)⁻¹) :
    Rels n t x (w⁻¹ * up t n) 1 z := by
  have x_far : ∀ j, 1 ≤ j → j < n → Commute x (t j) := fun j h1 hj => by
    simpa only [lift_zero] using (t_x j 0 hj (by omega) (by omega) (by omega)).symm
  have shift : ∀ i, i + 1 < n → up t n * t i = t (i + 1) * up t n := fun i hi =>
    up_mul_letter braid far hi le_rfl
  have p_shift : ∀ i, i + 1 < n → w⁻¹ * up t n * t i = t (i + 1) * (w⁻¹ * up t n) := fun i hi => by
    rw [mul_assoc, shift i hi, ← mul_assoc, (w_far (i + 1) (by omega) hi).inv_left.eq, mul_assoc]
  have p_x : 0 < n → w⁻¹ * up t n * x = t 0 * x * t 0 * (w⁻¹ * up t n) := fun hn => by
    have hc := commute_tail x_far hn
    have hw := x_w hn
    have h : w⁻¹ * t 0 * x = t 0 * x * t 0 * w⁻¹ * t 0 := by
      have := congrArg (fun g => (t 0)⁻¹ * g⁻¹) hw
      simpa only [mul_inv_rev, inv_inv, pow_two, mul_assoc, inv_mul_cancel_left] using this
    calc w⁻¹ * up t n * x = w⁻¹ * t 0 * ((t 0)⁻¹ * up t n * x) := by group
      _ = w⁻¹ * t 0 * x * ((t 0)⁻¹ * up t n) := by rw [← hc.eq]; group
      _ = t 0 * x * t 0 * (w⁻¹ * up t n) := by rw [h]; group
  have p_lift : ∀ i < n, w⁻¹ * up t n * lift t x i = lift t x (i + 1) * (w⁻¹ * up t n) := by
    intro i hi
    induction i with
    | zero => rw [lift_succ, lift_zero, p_x hi]
    | succ i ih =>
      calc w⁻¹ * up t n * lift t x (i + 1)
          = w⁻¹ * up t n * t i * lift t x i * t i := by rw [lift_succ]; simp only [mul_assoc]
        _ = t (i + 1) * (w⁻¹ * up t n * lift t x i) * t i := by
            rw [p_shift i hi]; simp only [mul_assoc]
        _ = t (i + 1) * lift t x (i + 1) * (w⁻¹ * up t n * t i) := by
            rw [ih (by omega)]; simp only [mul_assoc]
        _ = lift t x (i + 1 + 1) * (w⁻¹ * up t n) := by
            rw [p_shift i hi, lift_succ t x (i + 1)]; simp only [mul_assoc]
  refine ⟨fun g => Commute.one_left g, z_central, braid, far, x_far, fun hn => ?_, p_shift,
    fun m h => ?_, fun hn => by rw [one_mul, p_x hn], ?_⟩
  · simpa only [lift_succ, lift_zero] using x_x 0 1 (by omega) hn
  · subst h
    have hw := (commute_tail w_far m.succ_pos).inv_left
    have hww : w⁻¹ * (t 0 * w⁻¹ * t 0) = t 0 * w⁻¹ * t 0 * w⁻¹ := by
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using (w_w m.succ_pos).inv_inv.eq
    have hu : ∀ k ≤ m, (t 0)⁻¹ * up t (k + 1) * up t (m + 1) = up t (m + 1) * up t k := by
      intro k hk
      induction k with
      | zero => simp [up]
      | succ k ih =>
        rw [up, ← mul_assoc (t 0)⁻¹, mul_assoc, ← shift k (by omega), ← mul_assoc, ih (by omega),
          mul_assoc]
        rfl
    calc w⁻¹ * up t (m + 1) * (w⁻¹ * up t (m + 1)) * t m
        = w⁻¹ * t 0 * ((t 0)⁻¹ * up t (m + 1) * w⁻¹) * up t (m + 1) * t m := by group
      _ = w⁻¹ * t 0 * w⁻¹ * ((t 0)⁻¹ * up t (m + 1) * up t (m + 1)) * t m := by
          rw [← hw.eq]; simp only [mul_assoc]
      _ = w⁻¹ * t 0 * w⁻¹ * up t (m + 1) * up t (m + 1) := by
          rw [hu m le_rfl]; simp only [up, mul_assoc]
      _ = w⁻¹ * (t 0 * w⁻¹ * t 0) * ((t 0)⁻¹ * up t (m + 1)) * up t (m + 1) := by group
      _ = t 0 * w⁻¹ * t 0 * (w⁻¹ * ((t 0)⁻¹ * up t (m + 1))) * up t (m + 1) := by
          rw [hww]; simp only [mul_assoc]
      _ = t 0 * (w⁻¹ * up t (m + 1) * (w⁻¹ * up t (m + 1))) := by rw [hw.eq]; group
  · have hx : ∀ k ≤ n + 1, Commute x (liftProd t x k) := fun k hk => by
      induction k with
      | zero => exact Commute.one_right _
      | succ k ih =>
        exact (ih (by omega)).mul_right
          (by simpa only [lift_zero] using x_x 0 k (by omega) (by omega))
    have hU : Commute (liftProd t x (n + 1)) (up t n) := commute_up t _ n fun i hi =>
      (commute_liftProd hi (fun k => t_x i k hi) (x_x i (i + 1) hi.le hi)).symm
    have hP : w⁻¹ * liftProd t x (n + 1) = z * (liftProd t x (n + 1) * w⁻¹) := by
      calc w⁻¹ * liftProd t x (n + 1) = w⁻¹ * (liftProd t x (n + 1) * w) * w⁻¹ := by group
        _ = w⁻¹ * z * (w * liftProd t x (n + 1)) * w⁻¹ := by rw [← w_prod]; simp only [mul_assoc]
        _ = z * (liftProd t x (n + 1) * w⁻¹) := by rw [← (z_central w⁻¹).eq]; group
    refine mul_left_cancel (a := liftProd t x (n + 1)) ?_
    calc liftProd t x (n + 1) * (w⁻¹ * up t n * lift t x n)
        = x * (w⁻¹ * up t n * liftProd t x n) * lift t x n := by
          rw [mul_liftProd p_lift le_rfl]; simp only [mul_assoc]
      _ = x * (w⁻¹ * (up t n * liftProd t x (n + 1))) := by rw [liftProd]; simp only [mul_assoc]
      _ = x * (w⁻¹ * liftProd t x (n + 1)) * up t n := by rw [← hU.eq]; simp only [mul_assoc]
      _ = z * (x * liftProd t x (n + 1)) * w⁻¹ * up t n := by
          rw [hP, ← mul_assoc x, ← (z_central x).eq]; simp only [mul_assoc]
      _ = z * liftProd t x (n + 1) * (x * (w⁻¹ * up t n)) := by
          rw [(hx _ le_rfl).eq]; simp only [mul_assoc]
      _ = liftProd t x (n + 1) * (z * x * (w⁻¹ * up t n)) := by
          rw [(z_central _).eq]; simp only [mul_assoc]

/-- The product of the `X_k` as the product of a list. -/
theorem prod_ofFn_lift (t : ℕ → G) (x : G) (k : ℕ) :
    (List.ofFn fun j : Fin k => lift t x j).prod = liftProd t x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.ofFn_succ', List.prod_concat, liftProd, ← ih]; rfl

/-- A homomorphism moves the elements `Y_k` built on `t 0 ⋯ t (n - 1) p⁻¹` to those of the
images. -/
theorem map_lift_up {H : Type*} [Group H] (f : G →* H) (t : ℕ → G) (p : G) (n k : ℕ) :
    f (lift (fun i => (t i)⁻¹) (up t n * p⁻¹) k) =
      lift (fun i => (f (t i))⁻¹) (up (fun i => f (t i)) n * (f p)⁻¹) k := by
  rw [map_lift, map_mul, map_inv, map_up]
  exact congrArg (lift · _ k) (funext fun i => map_inv f (t i))

/-- Elements that satisfy the recursion of the `X_k` are these. -/
theorem eq_lift {T : Fin n → G} {X : Fin (n + 1) → G} (ht : ∀ i : Fin n, t i = T i)
    (h : ∀ i, T i * X i.castSucc * T i = X i.succ) (j : Fin (n + 1)) : X j = lift t (X 0) j := by
  induction j using Fin.induction with
  | zero => exact (lift_zero _ _).symm
  | succ i ih => rw [← h, ih, ← ht]; exact (lift_succ _ _ _).symm

end Words

variable {K : Type*} [Field K]

/-- **The double affine Hecke algebra by the generators and relations of Gorsky and Neguț.**
The algebra `DAHA.TypeA.Algebra n q v`, with `N = n + 1` and `v = t^(1/2)`, has invertible elements
`T_i`, `X_j` and `Y_j` of the following kind.  For invertible elements `T'_i`, `X'_j`, `Y'_j` of any
algebra there is a homomorphism, exactly one, that takes the former to the latter if and only if
`T'_i`, `X'_j`, `Y'_j` satisfy the relations: `(T_i + t^(-1/2)) (T_i - t^(1/2)) = 0` and the braid
relations; `T_i X_i T_i = X_(i+1)` and `T_i⁻¹ Y_i T_i⁻¹ = Y_(i+1)`; `T_i` commutes with `X_k` and
`Y_k` for `k ≠ i, i + 1`; the `X_j` commute, and so do the `Y_j`;
`Y_1 X_1 ⋯ X_N = q X_1 ⋯ X_N Y_1` and `X_1⁻¹ Y_2 = Y_2 X_1⁻¹ T_1⁻²`.  (The condition `|i - k| > 1`
printed for the third pair leaves out `k = i - 1`.) -/
theorem exists_gorskyNegut_generators.{w} (n : ℕ) (q v : Kˣ) :
    ∃ (T : Fin n → (Algebra n q v)ˣ) (X Y : Fin (n + 1) → (Algebra n q v)ˣ),
      ∀ (B : Type w) [Ring B] [_root_.Algebra K B] (T' : Fin n → Bˣ) (X' Y' : Fin (n + 1) → Bˣ),
        (∃! f : Algebra n q v →ₐ[K] B,
          (∀ i, f (T i) = T' i) ∧ (∀ j, f (X j) = X' j) ∧ ∀ j, f (Y j) = Y' j) ↔
        (∀ i, ((T' i : B) + algebraMap K B ↑v⁻¹) * ((T' i : B) - algebraMap K B v) = 0) ∧
        (∀ i j : Fin n, (j : ℕ) = i + 1 → T' i * T' j * T' i = T' j * T' i * T' j) ∧
        (∀ i j : Fin n, (i : ℕ) + 1 < j → Commute (T' i) (T' j)) ∧
        (∀ i, T' i * X' i.castSucc * T' i = X' i.succ) ∧
        (∀ i, (T' i)⁻¹ * Y' i.castSucc * (T' i)⁻¹ = Y' i.succ) ∧
        (∀ i k, k ≠ i.castSucc → k ≠ i.succ → Commute (T' i) (X' k) ∧ Commute (T' i) (Y' k)) ∧
        (∀ j k, Commute (X' j) (X' k) ∧ Commute (Y' j) (Y' k)) ∧
        (Y' 0 * (List.ofFn X').prod : B) = (q : K) • ((List.ofFn X').prod * Y' 0 : B) ∧
        ∀ i, i.castSucc = 0 → (X' 0)⁻¹ * Y' i.succ = Y' i.succ * (X' 0)⁻¹ * (T' i ^ 2)⁻¹ := by
  have R := rels (n := n) (q := q) (e := 1) (v := v)
  have hq : ∀ (B : Type w) [Ring B] [_root_.Algebra K B] (a : B) (c d : K),
      (a + algebraMap K B c) * (a - algebraMap K B d) =
        (a - algebraMap K B d) * (a + algebraMap K B c) := fun B _ _ a c d =>
    (((Commute.refl a).add_left (Algebra.commute_algebraMap_left c a)).sub_right
      (Algebra.commute_algebraMap_right d _)).eq
  have hz : ∀ (B : Type w) [Ring B] [_root_.Algebra K B] (u : Bˣ),
      (q : K) • ((scalar B (1 * q⁻¹) : B) * u) = u := fun B _ _ u => by
    rw [← smul_mul_assoc, Algebra.smul_def]
    simp [scalar, ← map_mul]
  refine ⟨fun i => tUnit i, fun j => Words.lift tUnit xUnit j,
    fun j => Words.lift (fun i => (tUnit i)⁻¹) (Words.up tUnit n * piUnit⁻¹) j,
    fun B _ _ T' X' Y' => ⟨?_, ?_⟩⟩
  · rintro ⟨f, ⟨hT, hX, hY⟩, -⟩
    let F := Units.map (f : Algebra n q v →* B)
    let t : ℕ → Bˣ := fun i => F (tUnit i)
    have R' : Words.Rels n t (F xUnit) (F piUnit) 1 (scalar B (1 * q⁻¹)) :=
      R.map F (fun g => Commute.one_left g) (scalar_central _) (fun _ => rfl) rfl rfl
        ((map_scalar f 1).trans (Units.ext (map_one (algebraMap K B)))) (map_scalar f _)
    have hT' : ∀ i, T' i = t i := fun i => Units.ext (hT i).symm
    have hX' : ∀ j, X' j = Words.lift t (F xUnit) j := fun j =>
      (Units.ext (hX j).symm : X' j = F _).trans (Words.map_lift F _ _ _)
    have hY' : ∀ j, Y' j = Words.lift (fun i => (t i)⁻¹) (Words.up t n * (F piUnit)⁻¹) j :=
      fun j => (Units.ext (hY j).symm : Y' j = F _).trans (Words.map_lift_up F _ _ _ _)
    refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_, fun i => ?_, fun i => ?_,
      fun i k h1 h2 => ?_, fun j k => ?_, ?_, fun i hi => ?_⟩
    · have := congrArg f (tUnit_quadratic (n := n) (q := q) (e := 1) (v := v) i.2)
      rw [hq, ← hT]
      simpa using this
    · rw [hT', hT', h]; exact R'.braid i (by omega)
    · rw [hT', hT']; exact R'.far i j h j.2
    · rw [hT', hX', hX']; exact (Words.lift_succ _ _ _).symm
    · rw [hT', hY', hY']; exact (Words.lift_succ (fun i => (t i)⁻¹) _ _).symm
    · have h1' : (k : ℕ) ≠ i := fun h => h1 (Fin.ext h)
      have h2' : (k : ℕ) ≠ i + 1 := fun h => h2 (Fin.ext h)
      rw [hT', hX', hY']
      exact ⟨R'.t_lift i.2 (by omega) h1' h2', R'.t_lift_up i.2 (by omega) h1' h2'⟩
    · rw [hX', hX', hY', hY']
      exact ⟨R'.lift_comm (by omega) (by omega), R'.lift_up_comm (by omega) (by omega)⟩
    · have hP : (List.ofFn X').prod = Words.liftProd t (F xUnit) (n + 1) := by
        rw [← Words.prod_ofFn_lift]
        exact congrArg (fun X => (List.ofFn X).prod) (funext hX')
      have h := congrArg Units.val R'.up_liftProd
      rw [hP, (hY' 0).trans (Words.lift_zero _ _), ← Units.val_mul, ← Units.val_mul, ← h]
      exact (hz B _).symm
    · have h0 : (i : ℕ) = 0 := congrArg Fin.val hi
      rw [(hX' 0).trans (Words.lift_zero _ _), hT', hY', Fin.val_succ, h0, Words.lift_succ,
        Words.lift_zero]
      exact R'.x_lift_up (by omega)
  · rintro ⟨quadratic, braid, far, t_x, t_y, far', comm, prod, x_y⟩
    let t : ℕ → Bˣ := fun i => if h : i < n then T' ⟨i, h⟩ else 1
    have ht : ∀ i : Fin n, t i = T' i := fun i => dif_pos i.2
    have hX : ∀ j, X' j = Words.lift t (X' 0) j := Words.eq_lift ht t_x
    have hY : ∀ j, Y' j = Words.lift (fun i => (t i)⁻¹) (Y' 0) j :=
      Words.eq_lift (T := fun i => (T' i)⁻¹) (fun i => congrArg (·⁻¹) (ht i)) t_y
    have R' : Words.Rels n t (X' 0) ((Y' 0)⁻¹ * Words.up t n) 1 (scalar B (1 * q⁻¹)) := by
      refine Words.Rels.of_up (scalar_central _) (fun i h => ?_) (fun i j h hj => ?_)
        (fun i k hi hk h1 h2 => ?_) (fun i j hi hj => ?_) (fun j h1 hj => ?_) (fun hn => ?_) ?_
        fun hn => ?_
      · have := braid ⟨i, by omega⟩ ⟨i + 1, h⟩ rfl
        rwa [← ht, ← ht] at this
      · have := far ⟨i, by omega⟩ ⟨j, hj⟩ h
        rwa [← ht, ← ht] at this
      · have := (far' ⟨i, hi⟩ ⟨k, by omega⟩ (fun h => h1 (congrArg Fin.val h))
          fun h => h2 (congrArg Fin.val h)).1
        rwa [← ht, hX ⟨k, by omega⟩] at this
      · have := (comm ⟨i, by omega⟩ ⟨j, by omega⟩).1
        rwa [hX ⟨i, by omega⟩, hX ⟨j, by omega⟩] at this
      · have := (far' ⟨j, hj⟩ 0 (fun h => by have := congrArg Fin.val h; simp at this; omega)
          fun h => by have := congrArg Fin.val h; simp at this).2
        rw [← ht] at this
        exact this.symm
      · have := (comm 0 (Fin.succ ⟨0, hn⟩)).2
        rw [← t_y, ← ht] at this
        exact this
      · have hP : (List.ofFn X').prod = Words.liftProd t (X' 0) (n + 1) := by
          rw [← Words.prod_ofFn_lift]
          exact congrArg (fun X => (List.ofFn X).prod) (funext hX)
        refine Units.ext ?_
        rw [← hP, Units.val_mul, Units.val_mul, prod, mul_smul_comm]
        exact hz B (_ * _)
      · have := x_y ⟨0, hn⟩ rfl
        rw [← t_y, ← ht] at this
        exact this
    have hT : ∀ i, n ≤ i → t i = 1 := fun i hi => dif_neg hi.not_gt
    have hv : ∀ i < n, ((t i : B) - algebraMap K B v) * ((t i : B) + algebraMap K B ↑v⁻¹) = 0 :=
      fun i hi => by rw [← hq, ht ⟨i, hi⟩]; exact quadratic ⟨i, hi⟩
    have R₁ : Words.Rels n t (X' 0) ((Y' 0)⁻¹ * Words.up t n)
        (scalar B (1 : Kˣ)) (scalar B (1 * q⁻¹)) := by
      rwa [show scalar B (1 : Kˣ) = 1 from Units.ext (map_one (algebraMap K B))]
    obtain ⟨f, hx, hp, hf⟩ : ∃ f : Algebra n q v →ₐ[K] B,
        Units.map (f : Algebra n q v →* B) xUnit = X' 0 ∧
        Units.map (f : Algebra n q v →* B) piUnit = (Y' 0)⁻¹ * Words.up t n ∧
        ∀ i, Units.map (f : Algebra n q v →* B) (tUnit i) = t i :=
      ⟨_, liftHom_unit t (X' 0) _ hT hv R₁⟩
    have hY0 : ∀ p : Bˣ, Words.up t n * p⁻¹ = Y' 0 ↔ p = (Y' 0)⁻¹ * Words.up t n := fun p => by
      rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, eq_comm]
    refine ⟨f, ⟨fun i => ?_, fun j => ?_, fun j => ?_⟩, fun g hg => ?_⟩
    · exact (congrArg Units.val (hf i)).trans (congrArg Units.val (ht i))
    · refine congrArg Units.val ((Words.map_lift (Units.map (f : Algebra n q v →* B)) tUnit xUnit
        j).trans ?_)
      rw [hX j]
      exact congrArg₂ (Words.lift · · j) (funext hf) hx
    · refine congrArg Units.val ((Words.map_lift_up (Units.map (f : Algebra n q v →* B)) tUnit
        piUnit n j).trans ?_)
      simp only [hf]
      rw [(hY0 _).2 hp, hY j]
    · have hgt : ∀ i, Units.map (g : Algebra n q v →* B) (tUnit i) = t i := fun i => by
        by_cases h : i < n
        · exact Units.ext ((hg.1 ⟨i, h⟩).trans (congrArg Units.val (ht ⟨i, h⟩).symm))
        · rw [hT i (not_lt.1 h), tUnit, dif_neg h, map_one]
      refine hom_ext_units ?_ ?_ fun i => (hgt i).trans (hf i).symm
      · rw [hx, ← Words.lift_zero tUnit xUnit]
        exact Units.ext (hg.2.1 0)
      · rw [hp, ← hY0]
        have := (Words.map_lift_up (Units.map (g : Algebra n q v →* B)) tUnit piUnit n 0).symm.trans
          (Units.ext (hg.2.2 0))
        simpa only [hgt, Words.lift_zero] using this

end DAHA.TypeA
