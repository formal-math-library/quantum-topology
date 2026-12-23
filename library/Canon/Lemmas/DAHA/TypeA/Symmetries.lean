/-
Two symmetries of the type A double affine Hecke algebra that keep the evaluation.
-/
import Canon.Lemmas.DAHA.TypeA.Evaluation
import Canon.DAHA.TypeA.JonesPolynomial
import Mathlib.Algebra.Algebra.Opposite

/-!
# The reflection and the anti-involution

For a scalar `c` with `c² e = q` the automorphisms `τ₊` with scalar `c⁻¹` and `τ₋` with scalar `c`
satisfy the braid relation and their words act on the evaluations of the images of `X_1`.

## Main definitions

* `DAHA.TypeA.reflectHom`: `T_i ↦ T_(N-i)`, `X_1 ↦ X_N⁻¹`, `π ↦ π⁻¹`.
* `DAHA.TypeA.reverseHom`: the anti-endomorphism `T_i ↦ T_i`, `X_1 ↦ Y_1⁻¹`.
* `DAHA.TypeA.scalarTauWord`: the automorphism of a word in `τ₊`, `τ₋` for a scalar `c`.

## Main results

* `DAHA.TypeA.scalarTauWord_braid`: the braid relation.
* `DAHA.TypeA.evaluation_word_sigma_sq`: the square of `τ₊ τ₋⁻¹ τ₊` keeps the values at `X_1`.
* `DAHA.TypeA.evaluation_word_swap`: exchanging the letters and composing with `τ₊ τ₋⁻¹ τ₊`
  keeps the values at `X_1`.
-/

noncomputable section

namespace DAHA.TypeA

namespace Words

/-- A homomorphism to a group carries the relations along if the images of the two central
elements are central. -/
theorem Rels.map {G H : Type*} [Group G] [Group H] {n : ℕ} {t : ℕ → G} {x p e z : G}
    (R : Rels n t x p e z) (f : G →* H) {t' : ℕ → H} {x' p' e' z' : H}
    (he : ∀ h, Commute e' h) (hz : ∀ h, Commute z' h) (ht : ∀ i, f (t i) = t' i)
    (hx : f x = x') (hp : f p = p') (hfe : f e = e') (hfz : f z = z') :
    Rels n t' x' p' e' z' := by
  subst hx hp hfe hfz
  obtain rfl : t' = f ∘ t := (funext ht).symm
  refine ⟨he, hz, fun i h => ?_, fun i j h hj => ?_, fun j h hj => ?_, fun h => ?_,
    fun i h => ?_, fun m h => ?_, fun h => ?_, ?_⟩
  · simpa only [Function.comp_apply, map_mul] using congrArg f (R.braid i h)
  · exact (R.far i j h hj).map f
  · exact (R.x_far j h hj).map f
  · simpa only [Function.comp_apply, map_mul] using (R.x_braid h).map f
  · simpa only [Function.comp_apply, map_mul] using congrArg f (R.p_shift i h)
  · simpa only [Function.comp_apply, map_mul] using congrArg f (R.p_sq m h)
  · simpa only [Function.comp_apply, map_mul] using congrArg f (R.p_x h)
  · simpa only [map_mul, map_lift] using congrArg f R.p_last

section Group

variable {G : Type*} [Group G] {n : ℕ} {t : ℕ → G} {x p e z : G}

/-- The word `t 0 ⋯ t (n - 1)` split at `n - k`. -/
theorem up_split (t : ℕ → G) {k : ℕ} (hk : k ≤ n) :
    up t (n - k) * down (fun i => if i < n then t (n - 1 - i) else 1) k = up t n := by
  induction k with
  | zero => simp [down]
  | succ k ih =>
    rw [down, if_pos (by omega), ← mul_assoc, ← ih (by omega),
      show n - k = n - (k + 1) + 1 by omega, up, show n - 1 - k = n - (k + 1) by omega]

/-- The reflection `i ↦ n - 1 - i`, `X_1 ↦ X_N⁻¹`, `π ↦ π⁻¹` respects the relations. -/
theorem Rels.reflect (R : Rels n t x p e z) :
    Rels n (fun i => if i < n then t (n - 1 - i) else 1) (lift t x n)⁻¹ p⁻¹ e z := by
  have hl : ∀ k, k ≤ n → lift (fun i => if i < n then t (n - 1 - i) else 1) (lift t x n)⁻¹ k =
      (lift t x (n - k))⁻¹ := by
    intro k hk
    induction k with
    | zero => rw [lift_zero, Nat.sub_zero]
    | succ k ih =>
      rw [lift_succ, ih (by omega), if_pos (by omega), show n - k = n - (k + 1) + 1 by omega,
        lift_succ t x (n - (k + 1)), show n - 1 - k = n - (k + 1) by omega]
      group
  have he := fun g => (R.e_central g).eq
  refine ⟨R.e_central, R.z_central, fun i h => ?_, fun i j h hj => ?_, fun j h hj => ?_,
    fun h => ?_, fun i h => ?_, fun m h => ?_, fun h => ?_, ?_⟩ <;> beta_reduce
  · rw [if_pos (by omega), if_pos h, show n - 1 - i = n - 1 - (i + 1) + 1 by omega]
    exact (R.braid _ (by omega)).symm
  · rw [if_pos (by omega), if_pos hj]
    exact (R.far _ _ (by omega) (by omega)).symm
  · rw [if_pos hj]
    exact (R.t_lift (by omega) le_rfl (by omega) (by omega)).inv_right.symm
  · have h1 := hl 1 h
    rw [lift_succ, lift_zero] at h1
    rw [h1]
    exact (R.lift_comm le_rfl (Nat.sub_le _ _)).inv_inv
  · rw [if_pos (by omega), if_pos h]
    have := R.p_shift (n - 1 - (i + 1)) (by omega)
    rw [show n - 1 - (i + 1) + 1 = n - 1 - i by omega] at this
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, this]
  · rw [if_pos (by omega), if_pos (by omega), show n - 1 - m = 0 by omega,
      show n - 1 - 0 = m by omega]
    have := R.p_sq m h
    calc p⁻¹ * p⁻¹ * t 0 = p⁻¹ * p⁻¹ * (t 0 * (p * p)) * p⁻¹ * p⁻¹ := by group
      _ = t m * (p⁻¹ * p⁻¹) := by rw [← this]; group
  · have h1 := hl 1 h
    rw [lift_succ, lift_zero] at h1
    rw [h1]
    have := R.p_lift (i := n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at this
    calc p⁻¹ * (lift t x n)⁻¹ = (lift t x n * p)⁻¹ := by group
      _ = (e⁻¹ * (p * lift t x (n - 1)))⁻¹ := by rw [this]; group
      _ = (lift t x (n - 1))⁻¹ * p⁻¹ * e := by group
      _ = e * (lift t x (n - 1))⁻¹ * p⁻¹ := by rw [← he]; group
  · rw [hl n le_rfl, Nat.sub_self, lift_zero]
    calc p⁻¹ * x⁻¹ = (z⁻¹ * (z * x * p))⁻¹ := by group
      _ = (lift t x n)⁻¹ * p⁻¹ * z := by rw [← R.p_last]; group
      _ = z * (lift t x n)⁻¹ * p⁻¹ := by rw [← (R.z_central _).eq]; group

open MulOpposite in
/-- The words in the opposite group are the reversed words. -/
theorem down_op (t : ℕ → G) (k : ℕ) : down (fun i => op (t i)) k = op (up t k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [down, ih, up, op_mul]

open MulOpposite in
/-- The words in the opposite group are the reversed words. -/
theorem up_op (t : ℕ → G) (k : ℕ) : up (fun i => op (t i)) k = op (down t k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up, ih, down, op_mul]

/-- The relation between the square of `x t 0 ⋯ t (n - 1)` and the outer letters. -/
theorem Rels.x_up_sq (R : Rels n t x p e z) {m : ℕ} (h : n = m + 1) :
    x * up t n * (x * up t n) * t m = t 0 * (x * up t n * (x * up t n)) := by
  subst h
  set W := up (fun i => t (i + 1)) m
  have hU : up t (m + 1) = t 0 * W := by
    have : ∀ k, up t (k + 1) = t 0 * up (fun i => t (i + 1)) k := fun k => by
      induction k with
      | zero => simp [up]
      | succ k ih => rw [up, ih, mul_assoc]; rfl
    exact this m
  have hW : Commute x W := commute_up _ _ m fun i hi => R.x_far (i + 1) (by omega) (by omega)
  have hUU : up t (m + 1) * up t (m + 1) = W * up t (m + 1) * t m := by
    have : ∀ k ≤ m, up t (m + 1) * up t k = up (fun i => t (i + 1)) k * up t (m + 1) := by
      intro k hk
      induction k with
      | zero => simp [up]
      | succ k ih =>
        show up t (m + 1) * (up t k * t k) = _
        rw [← mul_assoc, ih (by omega), mul_assoc, R.up_shift (by omega) le_rfl, ← mul_assoc]
        rfl
    calc up t (m + 1) * up t (m + 1) = up t (m + 1) * up t m * t m := by
          simp only [up, mul_assoc]
      _ = W * up t (m + 1) * t m := by rw [this m le_rfl]
  have hx : x * t 0 * (x * t 0) = t 0 * x * (t 0 * x) := by
    calc x * t 0 * (x * t 0) = x * (t 0 * x * t 0) := by group
      _ = t 0 * x * t 0 * x := (R.x_braid m.succ_pos).eq
      _ = t 0 * x * (t 0 * x) := by group
  rw [hU] at hUU ⊢
  calc x * (t 0 * W) * (x * (t 0 * W)) * t m
      = x * t 0 * (W * x) * (t 0 * W * t m) := by group
    _ = x * t 0 * x * (W * (t 0 * W) * t m) := by rw [← hW.eq]; group
    _ = x * t 0 * (x * t 0) * (W * t 0 * W) := by rw [← hUU]; group
    _ = t 0 * x * t 0 * (x * W) * (t 0 * W) := by rw [hx]; group
    _ = t 0 * (x * (t 0 * W) * (x * (t 0 * W))) := by rw [hW.eq]; group

open MulOpposite in
/-- Reversal with `X_1 ↦ Y_1⁻¹` and `π ↦ (T_1 ⋯ T_n)⁻¹ X_1⁻¹` respects the relations. -/
theorem Rels.reverse (R : Rels n t x p e z) :
    Rels n (fun i => op (t i)) (op (p * down t n)⁻¹) (op ((up t n)⁻¹ * x⁻¹)) (op e) (op z) := by
  refine ⟨fun g => op_unop g ▸ (R.e_central g.unop).op,
    fun g => op_unop g ▸ (R.z_central g.unop).op,
    fun i h => ?_, fun i j h hj => (R.far i j h hj).op,
    fun j h hj => (R.y_far h hj).inv_left.op, fun h => ?_, fun i h => ?_, fun m h => ?_,
    fun h => ?_, ?_⟩
  · simp only [← op_mul, op_inj]
    simpa only [mul_assoc] using R.braid i h
  · simp only [← op_mul]
    refine Commute.op ?_
    have hy := R.y_pair h
    generalize p * down t n = w at hy ⊢
    have : Commute w ((t 0)⁻¹ * w * (t 0)⁻¹) := by
      show w * ((t 0)⁻¹ * w * (t 0)⁻¹) = (t 0)⁻¹ * w * (t 0)⁻¹ * w
      calc w * ((t 0)⁻¹ * w * (t 0)⁻¹)
          = (t 0)⁻¹ * (t 0 * (w * (t 0)⁻¹ * w * (t 0)⁻¹)) := by group
        _ = (t 0)⁻¹ * w * (t 0)⁻¹ * w := by rw [← hy.eq]; group
    have := this.inv_inv
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using this
  · simp only [← op_mul, op_inj]
    have hxt := R.x_far (i + 1) (by omega) h
    have hu := R.up_shift (j := i) h le_rfl
    calc t i * ((up t n)⁻¹ * x⁻¹) = (up t n)⁻¹ * (up t n * t i) * (up t n)⁻¹ * x⁻¹ := by group
      _ = (up t n)⁻¹ * (t (i + 1) * x⁻¹) := by rw [hu]; group
      _ = (up t n)⁻¹ * x⁻¹ * t (i + 1) := by rw [← hxt.inv_left.eq]; group
  · simp only [← op_mul, op_inj]
    calc t m * ((up t n)⁻¹ * x⁻¹ * ((up t n)⁻¹ * x⁻¹))
        = (x * up t n * (x * up t n))⁻¹ * (x * up t n * (x * up t n) * t m) *
            (x * up t n * (x * up t n))⁻¹ := by group
      _ = (up t n)⁻¹ * x⁻¹ * ((up t n)⁻¹ * x⁻¹) * t 0 := by rw [R.x_up_sq h]; group
  · simp only [← op_mul, op_inj]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set W := up (fun i => t (i + 1)) m
    have hU : up t (m + 1) = t 0 * W := by
      have : ∀ k, up t (k + 1) = t 0 * up (fun i => t (i + 1)) k := fun k => by
        induction k with
        | zero => simp [up]
        | succ k ih => rw [up, ih, mul_assoc]; rfl
      exact this m
    have hW : Commute (p * down t (m + 1)) W :=
      commute_up _ _ m fun i hi => R.y_far (j := i + 1) (by omega) (by omega)
    have hx := R.x_t_y h
    rw [hU]
    generalize p * down t (m + 1) = w at hW hx ⊢
    calc w⁻¹ * ((t 0 * W)⁻¹ * x⁻¹) = (x * t 0 * (W * w))⁻¹ := by group
      _ = (x * t 0 * w * W)⁻¹ := by rw [← hW.eq]; group
      _ = (t 0 * W)⁻¹ * x⁻¹ * (t 0 * w⁻¹ * t 0) * e := by rw [hx]; group
      _ = (t 0 * W)⁻¹ * x⁻¹ * (t 0 * (w⁻¹ * t 0) * e) := by group
  · rw [lift, down_op, up_op]
    simp only [← op_mul, op_inj]
    calc down t n * ((p * down t n)⁻¹ * up t n) * ((up t n)⁻¹ * x⁻¹)
        = (z⁻¹ * (z * x * p))⁻¹ := by group
      _ = (z⁻¹ * (p * down t n * x * up t n))⁻¹ := by rw [R.y_x_up]
      _ = (up t n)⁻¹ * x⁻¹ * (p * down t n)⁻¹ * z := by group
      _ = (up t n)⁻¹ * x⁻¹ * ((p * down t n)⁻¹ * z) := by group

end Group

end Words

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The quadratic relation of `T_(i+1)`. -/
theorem tUnit_quadratic {i : ℕ} (h : i < n) :
    (((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) - algebraMap K _ (v : K)) *
      (((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) + algebraMap K _ (↑v⁻¹ : K)) = 0 := by
  have := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic i h)
  simpa [val_tUnit] using this

/-- The reflection `T_i ↦ T_(N-i)`, `X_1 ↦ X_N⁻¹`, `π ↦ π⁻¹`. -/
def reflectHom : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v :=
  liftHom (fun i => if i < n then tUnit (n - 1 - i) else 1) (x n)⁻¹ piUnit⁻¹
    (fun _ h => if_neg (Nat.not_lt.2 h))
    (fun i h => by rw [if_pos h]; exact tUnit_quadratic (by omega))
    rels.reflect

/-- The values of `reflectHom` on the generators. -/
theorem reflectHom_apply :
    Units.map ((reflectHom : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
        ScaledAlgebra n q e v →* ScaledAlgebra n q e v) xUnit = (x n)⁻¹ ∧
      Units.map ((reflectHom : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
        ScaledAlgebra n q e v →* ScaledAlgebra n q e v) piUnit = piUnit⁻¹ ∧
      ∀ i, Units.map ((reflectHom : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
        ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (tUnit i) = if i < n then tUnit (n - 1 - i) else 1 :=
  liftHom_unit _ _ _ _ _ _

/-- An invertible element as an invertible element of the opposite ring. -/
def opUnit {A : Type*} [Ring A] : Aˣᵐᵒᵖ →* Aᵐᵒᵖˣ :=
  Units.opEquiv.symm.toMonoidHom

/-- The anti-endomorphism `T_i ↦ T_i`, `X_1 ↦ Y_1⁻¹`, `π ↦ (T_1 ⋯ T_n)⁻¹ X_1⁻¹`. -/
def reverseHom : ScaledAlgebra n q e v →ₐ[K] (ScaledAlgebra n q e v)ᵐᵒᵖ :=
  liftHom (fun i => opUnit (MulOpposite.op (tUnit i))) (opUnit (MulOpposite.op (y 0)⁻¹))
    (opUnit (MulOpposite.op ((Words.up tUnit n)⁻¹ * xUnit⁻¹)))
    (fun i h => by simp [tUnit, Nat.not_lt.2 h])
    (fun i h => MulOpposite.unop_injective (by
      show ((tUnit i : (ScaledAlgebra n q e v)ˣ) + algebraMap K (ScaledAlgebra n q e v) (↑v⁻¹ : K)) *
        (((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) - algebraMap K _ (v : K)) = 0
      refine Eq.trans (Commute.eq ?_) (tUnit_quadratic (q := q) (e := e) (v := v) h)
      exact ((Commute.refl _).sub_right (Algebra.commute_algebraMap_right _ _)).add_left
        (Algebra.commute_algebraMap_left _ _)))
    (rels.reverse.map opUnit (scalar_central e) (scalar_central _) (fun _ => rfl) rfl rfl
      (Units.ext rfl) (Units.ext rfl))

/-- The values of `reverseHom` on the generators. -/
theorem reverseHom_apply :
    Units.map ((reverseHom : ScaledAlgebra n q e v →ₐ[K] (ScaledAlgebra n q e v)ᵐᵒᵖ) :
        ScaledAlgebra n q e v →* (ScaledAlgebra n q e v)ᵐᵒᵖ) xUnit = opUnit (MulOpposite.op (y 0)⁻¹) ∧
      Units.map ((reverseHom : ScaledAlgebra n q e v →ₐ[K] (ScaledAlgebra n q e v)ᵐᵒᵖ) :
        ScaledAlgebra n q e v →* (ScaledAlgebra n q e v)ᵐᵒᵖ) piUnit =
          opUnit (MulOpposite.op ((Words.up tUnit n)⁻¹ * xUnit⁻¹)) ∧
      ∀ i, Units.map ((reverseHom : ScaledAlgebra n q e v →ₐ[K] (ScaledAlgebra n q e v)ᵐᵒᵖ) :
        ScaledAlgebra n q e v →* (ScaledAlgebra n q e v)ᵐᵒᵖ) (tUnit i) = opUnit (MulOpposite.op (tUnit i)) :=
  liftHom_unit _ _ _ _ _ _

/-- The evaluation does not see the reflection. -/
theorem evaluation_reflectHom (hv : (v : K) ^ 2 ≠ 1) (a : ScaledAlgebra n q e v) :
    scaledEvaluation n q e v (reflectHom a) = scaledEvaluation n q e v a := by
  obtain ⟨hx, hp, ht⟩ := reflectHom_apply (n := n) (q := q) (e := e) (v := v)
  refine LinearMap.congr_fun
    (eq_evaluation (scaledEvaluation n q e v ∘ₗ (reflectHom (n := n)).toLinearMap) ?_
      (fun a i hi => ?_) (fun a => ?_) (fun a i hi => ?_) (fun a => ?_)) a
    <;> simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, map_mul]
  · exact evaluation_one
  · rw [show reflectHom (n := n) (tUnit i : (ScaledAlgebra n q e v)ˣ) =
        ((tUnit (n - 1 - i) : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) from
      congrArg Units.val ((ht i).trans (if_pos hi)), evaluation_tUnit_mul hv (by omega)]
  · rw [show reflectHom (n := n) (xUnit : (ScaledAlgebra n q e v)ˣ) =
        ((↑(x n : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) from congrArg Units.val hx,
      evaluation_inv_mul (evaluation_x_mul hv le_rfl), ← zpow_neg]
    congr 3
    ring
  · rw [show reflectHom (n := n) (tUnit i : (ScaledAlgebra n q e v)ˣ) =
        ((tUnit (n - 1 - i) : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) from
      congrArg Units.val ((ht i).trans (if_pos hi)), evaluation_mul_tUnit _ (by omega)]
  · rw [show reflectHom (n := n) (piUnit : (ScaledAlgebra n q e v)ˣ) =
        ((↑(piUnit : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) from congrArg Units.val hp,
      evaluation_mul_inv (s := 1) (fun a => by simp [evaluation_mul_piUnit])]
    simp

/-- The evaluation does not see the anti-involution. -/
theorem evaluation_reverseHom (hv : (v : K) ^ 2 ≠ 1) (a : ScaledAlgebra n q e v) :
    scaledEvaluation n q e v (reverseHom a).unop = scaledEvaluation n q e v a := by
  obtain ⟨hx, hp, ht⟩ := reverseHom_apply (n := n) (q := q) (e := e) (v := v)
  refine LinearMap.congr_fun
    (eq_evaluation (scaledEvaluation n q e v ∘ₗ
      (MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ (reverseHom (n := n)).toLinearMap) ?_
      (fun a i hi => ?_) (fun a => ?_) (fun a i hi => ?_) (fun a => ?_)) a
    <;> simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
      MulOpposite.coe_opLinearEquiv_symm, map_one, map_mul, MulOpposite.unop_one,
      MulOpposite.unop_mul]
  · exact evaluation_one
  · rw [show (reverseHom (n := n) (tUnit i : (ScaledAlgebra n q e v)ˣ)).unop =
        ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) from
      congrArg MulOpposite.unop (congrArg Units.val (ht i)), evaluation_mul_tUnit _ hi]
  · rw [show (reverseHom (n := n) (xUnit : (ScaledAlgebra n q e v)ˣ)).unop =
        ((↑(piUnit * Words.down tUnit n : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) from
      congrArg MulOpposite.unop (congrArg Units.val hx),
      evaluation_mul_inv (s := v ^ n) fun a => by
        rw [Units.val_mul, ← mul_assoc, (evaluation_mul_word le_rfl _).1, evaluation_mul_piUnit]]
    simp
  · rw [show (reverseHom (n := n) (tUnit i : (ScaledAlgebra n q e v)ˣ)).unop =
        ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) from
      congrArg MulOpposite.unop (congrArg Units.val (ht i)), evaluation_tUnit_mul hv hi]
  · rw [show (reverseHom (n := n) (piUnit : (ScaledAlgebra n q e v)ˣ)).unop =
        ((↑(xUnit * Words.up tUnit n : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) from
      (congrArg MulOpposite.unop (congrArg Units.val hp)).trans
        (congrArg Units.val (mul_inv_rev xUnit (Words.up tUnit n)).symm),
      evaluation_inv_mul (s := 1) fun a => by
        rw [Units.val_mul, mul_assoc, evaluation_xUnit_mul, (evaluation_word_mul hv le_rfl _).2,
          ← mul_assoc, ← Units.val_mul]
        simp]
    simp

variable {c : Kˣ}

/-- The automorphism of a word in `τ₊`, `τ₋` with the scalars `c⁻¹` and `c`. -/
def scalarTauWord (n : ℕ) (q e v c : Kˣ) :
    FreeGroup (Fin 2) →* (ScaledAlgebra n q e v ≃ₐ[K] ScaledAlgebra n q e v) :=
  FreeGroup.lift ![plusEquiv c⁻¹, minusEquiv c]

/-- The word of `τ₊ τ₋⁻¹ τ₊`. -/
def sigmaWord : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0

/-- The image of `Y_1` under `τ₊`. -/
theorem piHom_y (c : Kˣ) :
    Units.map ((piHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
      ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (y 0) = scalar _ c * (xUnit * y 0) := by
  rw [y, map_mul, Words.map_down, (piHom_apply c).2.1,
    show (_ ∘ tUnit) = (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ) from funext (piHom_apply c).2.2]
  simp only [mul_assoc]

/-- The inverse of a scalar. -/
theorem scalar_inv {A : Type*} [Ring A] [_root_.Algebra K A] (c : Kˣ) :
    scalar A c⁻¹ = (scalar A c)⁻¹ :=
  map_inv _ c

/-- A scalar moves to the front. -/
theorem mul_scalar_mul {A : Type*} [Ring A] [_root_.Algebra K A] (c : Kˣ) (g h : Aˣ) :
    g * (scalar A c * h) = scalar A c * (g * h) := by
  rw [← mul_assoc, ← (scalar_central c g).eq, mul_assoc]

/-- The image of `X_1` and of `π` under both sides of the braid relation. -/
theorem tau_braid_apply (c : Kˣ) :
    let f : ScaledAlgebra n q e v →* ScaledAlgebra n q e v := (piHom c⁻¹ : ScaledAlgebra n q e v →ₐ[K] _)
    let g : ScaledAlgebra n q e v →* ScaledAlgebra n q e v := (xInvHom c⁻¹ : ScaledAlgebra n q e v →ₐ[K] _)
    let P : (ScaledAlgebra n q e v)ˣ := scalar _ c⁻¹ * (scalar _ c⁻¹ * ((y 0)⁻¹ * (xUnit * piUnit)))
    Units.map f (Units.map g (Units.map f xUnit)) = (y 0)⁻¹ ∧
      Units.map g (Units.map f (Units.map g xUnit)) = (y 0)⁻¹ ∧
      Units.map f (Units.map g (Units.map f piUnit)) = P ∧
      Units.map g (Units.map f (Units.map g piUnit)) = P := by
  intro f g P
  obtain ⟨fx, fp, -⟩ := piHom_apply (n := n) (q := q) (e := e) (v := v) c⁻¹
  obtain ⟨gx, gp, gt⟩ := xInvHom_apply (n := n) (q := q) (e := e) (v := v) c⁻¹
  have fy := piHom_y (n := n) (q := q) (e := e) (v := v) c⁻¹
  have gy := map_y_zero gp gt
  have fs := fun d => map_scalar (piHom c⁻¹ : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) d
  have gs := fun d => map_scalar (xInvHom c⁻¹ : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) d
  have key : Units.map f (Units.map g xUnit) = (y 0)⁻¹ := by
    simp only [f, g, gx, map_mul, map_inv, fs, fy, fx]
    rw [mul_inv_rev, ← ((scalar_central c⁻¹ _).inv_left).eq]
    group
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show Units.map f xUnit = xUnit from fx, key]
  · rw [key, map_inv]
    exact congrArg (·⁻¹) gy
  · simp only [f, g, fp, map_mul, gs, gp, fs] at key ⊢
    rw [key]
    simp only [P, mul_assoc, mul_scalar_mul]
  · simp only [f, g, gp, fp, map_mul, gs, gx]
    simp only [P, mul_assoc]

/-- The braid relation `τ₊ τ₋⁻¹ τ₊ = τ₋⁻¹ τ₊ τ₋⁻¹`. -/
theorem scalarTauWord_braid (n : ℕ) (q e v c : Kˣ) :
    plusEquiv c⁻¹ * (minusEquiv c)⁻¹ * plusEquiv c⁻¹ =
      (minusEquiv c)⁻¹ * plusEquiv c⁻¹ * ((minusEquiv c)⁻¹ : ScaledAlgebra n q e v ≃ₐ[K] _) := by
  obtain ⟨h1, h2, h3, h4⟩ := tau_braid_apply (n := n) (q := q) (e := e) (v := v) c
  have h : ((piHom c⁻¹).comp (xInvHom c⁻¹)).comp (piHom c⁻¹) =
      ((xInvHom c⁻¹).comp (piHom c⁻¹)).comp (xInvHom c⁻¹ : ScaledAlgebra n q e v →ₐ[K] _) := by
    refine hom_ext_units ?_ ?_ fun i => ?_ <;> simp only [map_comp]
    · exact h1.trans h2.symm
    · exact h3.trans h4.symm
    · simp only [(piHom_apply _).2.2, (xInvHom_apply _).2.2]
  exact AlgEquiv.ext fun a => DFunLike.congr_fun h a

/-- A word fixes the `T_i`. -/
theorem scalarTauWord_tUnit (g : FreeGroup (Fin 2)) (i : ℕ) :
    scalarTauWord n q e v c g (tUnit i : (ScaledAlgebra n q e v)ˣ) =
      ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
  induction g using FreeGroup.induction_on with
  | C1 => rfl
  | of j =>
    fin_cases j
    · exact congrArg Units.val ((piHom_apply c⁻¹).2.2 i)
    · exact congrArg Units.val ((xHom_apply c).2.2 i)
  | inv_of j ih =>
    rw [map_inv]
    exact (AlgEquiv.symm_apply_eq _).2 ih.symm
  | mul a b ha hb => rw [map_mul, AlgEquiv.mul_apply, hb, ha]

/-- A word sends the product of `T_k, …, T_1` to itself. -/
theorem scalarTauWord_words (g : FreeGroup (Fin 2)) (k : ℕ) :
    scalarTauWord n q e v c g (Words.down tUnit k : (ScaledAlgebra n q e v)ˣ) =
        ((Words.down tUnit k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) ∧
      scalarTauWord n q e v c g (Words.up tUnit k : (ScaledAlgebra n q e v)ˣ) =
        ((Words.up tUnit k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
  induction k with
  | zero => simp [Words.down, Words.up]
  | succ k ih =>
    simp only [Words.down, Words.up, Units.val_mul, map_mul, ih.1, ih.2, scalarTauWord_tUnit,
      and_self]

/-- The evaluation of the image of `X_(k+1)` is a multiple of that of `X_1`. -/
theorem evaluation_word_x (hv : (v : K) ^ 2 ≠ 1) {k : ℕ} (hk : k ≤ n)
    (g : FreeGroup (Fin 2)) :
    scaledEvaluation n q e v (scalarTauWord n q e v c g (x k : (ScaledAlgebra n q e v)ˣ)) =
      ((v ^ (2 * k) : Kˣ) : K) *
        scaledEvaluation n q e v (scalarTauWord n q e v c g (xUnit : (ScaledAlgebra n q e v)ˣ)) := by
  rw [x, Words.lift, Units.val_mul, Units.val_mul, map_mul (scalarTauWord n q e v c g),
    map_mul (scalarTauWord n q e v c g), (scalarTauWord_words g k).1,
    (scalarTauWord_words g k).2, (evaluation_mul_word hk _).2, (evaluation_word_mul hv hk _).1,
    ← mul_assoc, ← Units.val_mul, ← pow_add, two_mul]

/-- A word commutes with the reflection when `c² e = q`. -/
theorem scalarTauWord_reflectHom (hq : c * c * e = q) (g : FreeGroup (Fin 2))
    (a : ScaledAlgebra n q e v) :
    scalarTauWord n q e v c g (reflectHom a) = reflectHom (scalarTauWord n q e v c g a) := by
  obtain ⟨hx, hp, ht⟩ := reflectHom_apply (n := n) (q := q) (e := e) (v := v)
  have hz : scalar (ScaledAlgebra n q e v) c * scalar _ (e * q⁻¹) = scalar _ c⁻¹ := by
    rw [scalar, scalar, scalar, ← map_mul, ← hq]
    congr 1
    simp [mul_inv_rev, mul_comm]
  have hplus : (piHom c⁻¹).comp reflectHom =
      (reflectHom : ScaledAlgebra n q e v →ₐ[K] _).comp (piHom c⁻¹) := by
    refine hom_ext_units ?_ ?_ fun i => ?_ <;> simp only [map_comp]
    · rw [hx, (piHom_apply _).1, hx, map_inv, x, Words.map_lift, (piHom_apply _).1,
        show (_ ∘ tUnit) = (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ) from funext (piHom_apply c⁻¹).2.2]
    · rw [hp, map_inv, (piHom_apply _).2.1, map_mul, map_mul, map_scalar, hx, hp]
      refine inv_injective ?_
      have h := (rels (n := n) (q := q) (e := e) (v := v)).p_last
      simp only [mul_inv_rev, inv_inv, x, ← scalar_inv] at h ⊢
      rw [← mul_assoc piUnit, h, ← hz,
        ← (scalar_central c (scalar _ (e * q⁻¹) * xUnit * piUnit : (ScaledAlgebra n q e v)ˣ)).eq]
      group
    · rw [ht, (piHom_apply _).2.2, ht]
      split_ifs
      exacts [(piHom_apply _).2.2 _, map_one _]
  have hminus : (xHom c).comp reflectHom =
      (reflectHom : ScaledAlgebra n q e v →ₐ[K] _).comp (xHom c) := by
    refine hom_ext_units ?_ ?_ fun i => ?_ <;> simp only [map_comp]
    · have hd : ∀ m, Units.map ((reflectHom : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
          ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (Words.down tUnit m) =
            Words.down (fun i => if i < n then tUnit (n - 1 - i) else 1) m := fun m => by
        rw [Words.map_down]; exact congrArg (Words.down · m) (funext ht)
      have hU := Words.up_split (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ) (le_refl n)
      rw [Nat.sub_self, Words.up, one_mul] at hU
      rw [hx, map_inv, x, Words.map_lift, (xHom_apply c).1,
        show (_ ∘ tUnit) = (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ) from funext (xHom_apply c).2.2,
        map_mul, map_mul, map_scalar, y, map_mul, hp, hd, hU, hx]
      refine inv_injective ?_
      rw [inv_inv, x, Words.lift, Words.lift]
      have h := (rels (n := n) (q := q) (e := e) (v := v)).y_x_up
      calc Words.down tUnit n * (scalar _ c * (piUnit * Words.down tUnit n) * xUnit) *
            Words.up tUnit n
          = Words.down tUnit n * scalar _ c *
              (piUnit * Words.down tUnit n * xUnit * Words.up tUnit n) := by group
        _ = Words.down tUnit n *
              (scalar _ c * scalar _ (e * q⁻¹) * (xUnit * piUnit)) := by rw [h]; group
        _ = _ := by rw [hz, (scalar_central c⁻¹ _).eq, scalar_inv]; group
    · rw [hp, map_inv, (xHom_apply c).2.1, hp]
    · rw [ht, (xHom_apply _).2.2, ht]
      split_ifs
      exacts [(xHom_apply _).2.2 _, map_one _]
  induction g using FreeGroup.induction_on generalizing a with
  | C1 => rfl
  | of j =>
    fin_cases j
    · exact DFunLike.congr_fun hplus a
    · exact DFunLike.congr_fun hminus a
  | inv_of j ih =>
    rw [map_inv]
    refine (AlgEquiv.symm_apply_eq _).2 ?_
    rw [ih]
    exact congrArg reflectHom (AlgEquiv.apply_symm_apply _ _).symm
  | mul b d hb hd => rw [map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hd, hb]

/-- The letters of a word exchanged. -/
def swapLetters : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.map (Equiv.swap 0 1)

/-- The anti-involution exchanges `τ₊` and `τ₋`. -/
theorem reverseHom_scalarTauWord (g : FreeGroup (Fin 2)) (a : ScaledAlgebra n q e v) :
    (reverseHom (scalarTauWord n q e v c g a)).unop =
      scalarTauWord n q e v c (swapLetters g) (reverseHom a).unop := by
  obtain ⟨hx, hp, ht⟩ := reverseHom_apply (n := n) (q := q) (e := e) (v := v)
  have hop : ∀ (f : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) (w : (ScaledAlgebra n q e v)ˣ),
      Units.map ((AlgHom.op f : (ScaledAlgebra n q e v)ᵐᵒᵖ →ₐ[K] (ScaledAlgebra n q e v)ᵐᵒᵖ) :
        (ScaledAlgebra n q e v)ᵐᵒᵖ →* _) (opUnit (MulOpposite.op w)) =
      opUnit (MulOpposite.op (Units.map (f : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) w)) :=
    fun f w => Units.ext rfl
  have hs : ∀ d : Kˣ, scalar (ScaledAlgebra n q e v)ᵐᵒᵖ d = opUnit (MulOpposite.op (scalar _ d)) :=
    fun d => Units.ext rfl
  have hyφ : Units.map ((reverseHom : ScaledAlgebra n q e v →ₐ[K] _) :
      ScaledAlgebra n q e v →* (ScaledAlgebra n q e v)ᵐᵒᵖ) (y 0) = opUnit (MulOpposite.op xUnit⁻¹) := by
    rw [y, map_mul, Words.map_down, hp,
      show (_ ∘ tUnit) = fun i => opUnit (MulOpposite.op (tUnit i)) from funext ht,
      show (fun i => opUnit (MulOpposite.op (tUnit i))) =
        opUnit ∘ (fun i => MulOpposite.op (tUnit i : (ScaledAlgebra n q e v)ˣ)) from rfl,
      ← Words.map_down, Words.down_op, ← map_mul, ← MulOpposite.op_mul, mul_inv_cancel_left]
  have hplus : reverseHom.comp (piHom c⁻¹) =
      (AlgHom.op (xHom c)).comp (reverseHom : ScaledAlgebra n q e v →ₐ[K] _) := by
    refine hom_ext_units ?_ ?_ fun i => ?_ <;> simp only [map_comp]
    · rw [(piHom_apply _).1, hx, hop, map_inv, map_y_zero (xHom_apply c).2.1 (xHom_apply c).2.2]
    · rw [(piHom_apply _).2.1, map_mul, map_mul, map_scalar, hp, hop, hx, hs, map_mul, map_inv,
        map_inv, Words.map_up, (xHom_apply c).1,
        show (_ ∘ tUnit) = (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ) from funext (xHom_apply c).2.2,
        ← map_mul, ← map_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, scalar_inv]
      simp only [mul_inv_rev, mul_assoc]
    · rw [(piHom_apply _).2.2, ht, hop, (xHom_apply c).2.2]
  have hminus : reverseHom.comp (xHom c) =
      (AlgHom.op (piHom c⁻¹)).comp (reverseHom : ScaledAlgebra n q e v →ₐ[K] _) := by
    refine hom_ext_units ?_ ?_ fun i => ?_ <;> simp only [map_comp]
    · rw [(xHom_apply _).1, hx, hop, map_mul, map_mul, map_scalar, hyφ, hx, hs, map_inv, piHom_y,
        ← map_mul, ← map_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, scalar_inv]
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    · rw [(xHom_apply _).2.1, hp, hop, map_mul, map_inv, map_inv, Words.map_up,
        (piHom_apply c⁻¹).1,
        show (_ ∘ tUnit) = (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ) from funext (piHom_apply c⁻¹).2.2]
    · rw [(xHom_apply _).2.2, ht, hop, (piHom_apply c⁻¹).2.2]
  induction g using FreeGroup.induction_on generalizing a with
  | C1 => rfl
  | of j =>
    fin_cases j
    · exact congrArg MulOpposite.unop (DFunLike.congr_fun hplus a)
    · exact congrArg MulOpposite.unop (DFunLike.congr_fun hminus a)
  | inv_of j ih =>
    rw [map_inv, map_inv, map_inv]
    refine ((AlgEquiv.symm_apply_eq _).2 ?_).symm
    rw [← ih]
    exact congrArg (MulOpposite.unop ∘ reverseHom) (AlgEquiv.apply_symm_apply _ _).symm
  | mul b d hb hd => simp only [map_mul, AlgEquiv.mul_apply, hb, hd]

/-- The image of `X_1` under `τ₊ τ₋⁻¹ τ₊`, and under its square when `c² e = q`. -/
theorem scalarTauWord_sigma (hq : c * c * e = q) :
    scalarTauWord n q e v c sigmaWord (xUnit : (ScaledAlgebra n q e v)ˣ) =
        ((↑(y 0 : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) ∧
      scalarTauWord n q e v c (sigmaWord * sigmaWord) (xUnit : (ScaledAlgebra n q e v)ˣ) =
        ((Words.down tUnit n)⁻¹ * (x n)⁻¹ * Words.down tUnit n :
          (ScaledAlgebra n q e v)ˣ).val := by
  obtain ⟨h1, -, h3, -⟩ := tau_braid_apply (n := n) (q := q) (e := e) (v := v) c
  have hσ : ∀ w : (ScaledAlgebra n q e v)ˣ, scalarTauWord n q e v c sigmaWord (w : ScaledAlgebra n q e v) =
      (Units.map ((piHom c⁻¹ : ScaledAlgebra n q e v →ₐ[K] _) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v)
        (Units.map ((xInvHom c⁻¹ : ScaledAlgebra n q e v →ₐ[K] _) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v)
          (Units.map ((piHom c⁻¹ : ScaledAlgebra n q e v →ₐ[K] _) :
            ScaledAlgebra n q e v →* ScaledAlgebra n q e v) w))).val := fun w => rfl
  refine ⟨(hσ _).trans (congrArg Units.val h1), ?_⟩
  rw [map_mul, AlgEquiv.mul_apply, (hσ _).trans (congrArg Units.val h1), hσ]
  refine congrArg Units.val ?_
  simp only [y, map_inv, map_mul, h3]
  simp only [Words.map_down,
    show ∀ d, (Units.map ((piHom d : ScaledAlgebra n q e v →ₐ[K] _) :
      ScaledAlgebra n q e v →* ScaledAlgebra n q e v)) ∘ tUnit = tUnit from fun d => funext (piHom_apply d).2.2,
    show ∀ d, (Units.map ((xInvHom d : ScaledAlgebra n q e v →ₐ[K] _) :
      ScaledAlgebra n q e v →* ScaledAlgebra n q e v)) ∘ tUnit = tUnit from
        fun d => funext (xInvHom_apply d).2.2]
  simp only [← y.eq_1]
  have h := (rels (n := n) (q := q) (e := e) (v := v)).p_last
  rw [show x n = piUnit⁻¹ * (scalar _ (e * q⁻¹) * xUnit * piUnit) by
    rw [← h, inv_mul_cancel_left]; rfl]
  rw [← hq]
  simp only [scalar, map_mul, map_inv, mul_inv_rev, inv_inv, y, mul_assoc]
  simp
  rw [← mul_assoc piUnit, ← mul_assoc _ _ (piUnit * _), ← map_mul]
  exact (scalar_central (c * c) _).eq.symm

/-- The square of `τ₊ τ₋⁻¹ τ₊` does not change the values at `X_1`. -/
theorem evaluation_word_sigma_sq (hv : (v : K) ^ 2 ≠ 1) (hq : c * c * e = q)
    (g : FreeGroup (Fin 2)) :
    scaledEvaluation n q e v
        (scalarTauWord n q e v c (g * (sigmaWord * sigmaWord)) (xUnit : (ScaledAlgebra n q e v)ˣ)) =
      scaledEvaluation n q e v (scalarTauWord n q e v c g (xUnit : (ScaledAlgebra n q e v)ˣ)) := by
  set F := scalarTauWord n q e v c g
  have hD : F (↑(Words.down tUnit n : (ScaledAlgebra n q e v)ˣ)⁻¹) =
      ((↑(Words.down tUnit n : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) := by
    refine left_inv_eq_right_inv (a := (Words.down tUnit n : (ScaledAlgebra n q e v)ˣ).val) ?_
      (Units.mul_inv _)
    rw [← (scalarTauWord_words (c := c) g n).1, ← map_mul, Units.inv_mul, map_one]
  have hX : ((↑(x n : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) =
      reflectHom (xUnit : (ScaledAlgebra n q e v)ˣ).val :=
    (congrArg Units.val reflectHom_apply.1).symm
  rw [map_mul, AlgEquiv.mul_apply, (scalarTauWord_sigma hq).2, Units.val_mul, Units.val_mul,
    map_mul (scalarTauWord n q e v c g), map_mul (scalarTauWord n q e v c g), hD,
    (scalarTauWord_words g n).1, (evaluation_mul_word le_rfl _).1,
    evaluation_inv_mul (fun a => (evaluation_word_mul hv le_rfl a).1), hX,
    scalarTauWord_reflectHom hq, evaluation_reflectHom hv, ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

/-- Exchanging the letters and composing with `τ₊ τ₋⁻¹ τ₊` does not change the values at
`X_1`. -/
theorem evaluation_word_swap (hv : (v : K) ^ 2 ≠ 1) (hq : c * c * e = q)
    (g : FreeGroup (Fin 2)) :
    scaledEvaluation n q e v
        (scalarTauWord n q e v c (swapLetters g * sigmaWord) (xUnit : (ScaledAlgebra n q e v)ˣ)) =
      scaledEvaluation n q e v (scalarTauWord n q e v c g (xUnit : (ScaledAlgebra n q e v)ˣ)) := by
  rw [← evaluation_reverseHom hv (scalarTauWord n q e v c g _), reverseHom_scalarTauWord,
    map_mul, AlgEquiv.mul_apply, (scalarTauWord_sigma hq).1]
  exact congrArg _ (congrArg _
    (congrArg MulOpposite.unop (congrArg Units.val reverseHom_apply.1)).symm)

end DAHA.TypeA
