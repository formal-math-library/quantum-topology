/-
Images of symmetric polynomials under words in the automorphisms τ₊, τ₋.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.IntertwinerWords
import Canon.Lemmas.DAHA.TypeA.Stable.StableValues
import Canon.Lemmas.DAHA.TypeA.TorusWord

/-!
# Symmetric polynomials in the algebra

The composite of the reflection and the anti-involution exchanges `f(X)` and `f(Y)` for symmetric
`f` and keeps the evaluation.  The square of `τ₊ τ₋⁻¹ τ₊` inverts the variables of `f(X)`, so the
image of `f(X)` under a word depends only on the first column of the matrix of the word.

## Main definitions

* `DAHA.TypeA.Words.longWord`: the product of the words of the longest permutation.
* `DAHA.TypeA.dualHom`: the anti-endomorphism that exchanges `f(X)` and `f(Y)`.

## Main results

* `DAHA.TypeA.evaluation_yLaurent_mul_ofLaurent_comm`: `{A(Y) B(X)}` is symmetric in `A` and `B`.
* `DAHA.TypeA.scalarTauWord_ofLaurent_eq`: words with the same first column agree on `f(X)`.
* `DAHA.TypeA.evaluation_word_pairing_swap`: `{A(Y) ĝ(f(X)) B(X)}` after reversing the column.
-/

noncomputable section

namespace DAHA.TypeA

namespace Words

section Group

variable {G : Type*} [Group G] {n : ℕ} {t : ℕ → G} {x p e z : G}

/-- The product `(t 0) (t 1 t 0) ⋯ (t (m - 1) ⋯ t 0)` of the longest permutation. -/
def longWord (t : ℕ → G) : ℕ → G
  | 0 => 1
  | m + 1 => longWord t m * down t (m + 1)

/-- An element that commutes with the letters commutes with the longest word. -/
theorem commute_longWord (t : ℕ → G) (g : G) (m : ℕ) (h : ∀ i < m, Commute g (t i)) :
    Commute g (longWord t m) := by
  induction m with
  | zero => exact Commute.one_right g
  | succ m ih => exact (ih fun i hi => h i (by omega)).mul_right (commute_down t g _ h)

/-- The longest word reverses the letters. -/
theorem Rels.longWord_mul (R : Rels n t x p e z) {m : ℕ} (hm : m ≤ n) {i : ℕ} (hi : i < m) :
    longWord t m * t i = t (m - 1 - i) * longWord t m := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | succ i =>
      rw [longWord, mul_assoc, R.down_shift hi hm, ← mul_assoc, ih (by omega) (by omega),
        mul_assoc, show m + 1 - 1 - (i + 1) = m - 1 - i by omega]
    | zero =>
      cases m with
      | zero => simp [longWord, down]
      | succ m =>
        have hsq : ∀ k ≤ m + 1, down t (m + 2) * down (fun j => t (j + 1)) k =
            down t k * down t (m + 2) := by
          intro k hk
          induction k with
          | zero => simp [down]
          | succ k ihk =>
            show down t (m + 2) * (t (k + 1) * down (fun j => t (j + 1)) k) = _
            rw [← mul_assoc, R.down_shift (by omega) hm, mul_assoc, ihk (by omega), ← mul_assoc]
            rfl
        have h2 : down t (m + 2) * down t (m + 2) = down t (m + 1) * down t (m + 2) * t 0 := by
          nth_rewrite 2 [down_succ t (m + 1)]
          rw [← mul_assoc, hsq _ le_rfl]
        have hc : Commute (t (m + 1)) (longWord t m) :=
          commute_longWord t _ m fun j hj => (R.far j (m + 1) (by omega) (by omega)).symm
        rw [show m + 1 + 1 - 1 - 0 = m + 1 by omega]
        calc longWord t (m + 2) * t 0
            = longWord t m * (down t (m + 1) * down t (m + 2) * t 0) := by
              simp only [longWord, mul_assoc]
          _ = longWord t m * (t (m + 1) * down t (m + 1) * down t (m + 2)) := by rw [← h2]; rfl
          _ = t (m + 1) * longWord t (m + 2) := by
              rw [← mul_assoc, ← mul_assoc, ← hc.eq]; simp only [longWord, mul_assoc]

end Group

end Words

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The inversion of the variables on a monomial. -/
theorem invertVars_mon (a : Exponent n) : invertVars (mon a : Laurent K n) = mon (-a) := by
  simp [invertVars, mon]

/-- The inversion of the variables is an involution. -/
theorem invertVars_invertVars (f : Laurent K n) : invertVars (invertVars f) = f := by
  refine AlgHom.congr_fun (φ₁ := invertVars.toAlgHom.comp invertVars.toAlgHom)
    (φ₂ := AlgHom.id K (Laurent K n)) (laurent_algHom_ext fun j => ?_) f
  simp [invertVars_mon]

/-- The inversion of the variables keeps symmetry. -/
theorem simpleSwap_invertVars {f : Laurent K n} (hf : ∀ i : Fin n, simpleSwap i f = f)
    (i : Fin n) : simpleSwap i (invertVars f) = invertVars f := by
  have h : (simpleSwap i).toAlgHom.comp invertVars.toAlgHom =
      (invertVars (K := K) (n := n)).toAlgHom.comp (simpleSwap i).toAlgHom :=
    laurent_algHom_ext fun j => by simp [invertVars_mon, simpleSwap_mon]
  exact (AlgHom.congr_fun h f).trans (congrArg invertVars (hf i))

/-- An algebra map sends the inverse of a variable to the inverse of its value. -/
theorem algHom_invertVars_mon_eps {B : Type*} [Ring B] [_root_.Algebra K B]
    (φ : Laurent K n →ₐ[K] B) {u : Bˣ} {j : Fin (n + 1)} (h : φ (mon (eps j)) = u) :
    φ (invertVars (mon (eps j))) = ↑u⁻¹ := by
  refine left_inv_eq_right_inv (a := (u : B)) ?_ (Units.mul_inv _)
  rw [← h, invertVars_mon, ← map_mul, mon_mul, neg_add_cancel, mon_zero, map_one]

/-- The element `Y_(k+1)` as a word. -/
theorem y_eq (k : ℕ) :
    (y k : (ScaledAlgebra n q e v)ˣ) = (Words.up tUnit k)⁻¹ * y 0 * (Words.down tUnit k)⁻¹ := by
  induction k with
  | zero => simp [Words.up, Words.down]
  | succ k ih =>
    rw [show (y (k + 1) : (ScaledAlgebra n q e v)ˣ) = (tUnit k)⁻¹ * y k * (tUnit k)⁻¹ from rfl, ih,
      Words.up, Words.down]
    group

/-- The reflection sends `X_(k+1)` to `X_(N-k)⁻¹`. -/
theorem reflectHom_x {k : ℕ} (hk : k ≤ n) :
    Units.map ((reflectHom : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
      ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (x k) = (x (n - k))⁻¹ := by
  obtain ⟨hx, -, ht⟩ := reflectHom_apply (n := n) (q := q) (e := e) (v := v)
  induction k with
  | zero => rw [x, Words.lift_zero, hx, Nat.sub_zero]
  | succ k ih =>
    rw [x, Words.lift_succ, ← x, map_mul, map_mul, ih (by omega), ht, if_pos (by omega),
      show n - k = n - (k + 1) + 1 by omega, x, Words.lift_succ, ← x,
      show n - 1 - k = n - (k + 1) by omega]
    group

/-- The reflection sends `Y_(k+1)` to `Y_(N-k)⁻¹`. -/
theorem reflectHom_y {k : ℕ} (hk : k ≤ n) :
    Units.map ((reflectHom : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
      ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (y k) = (y (n - k))⁻¹ := by
  obtain ⟨-, hp, ht⟩ := reflectHom_apply (n := n) (q := q) (e := e) (v := v)
  induction k with
  | zero =>
    have hU := Words.up_split (tUnit : ℕ → (ScaledAlgebra n q e v)ˣ) (le_refl n)
    rw [Nat.sub_self, Words.up, one_mul] at hU
    rw [Nat.sub_zero, y_eq n, y, map_mul, Words.map_down, hp,
      show (_ ∘ tUnit) = fun i => if i < n then tUnit (n - 1 - i) else 1 from funext ht, hU]
    group
  | succ k ih =>
    rw [y, map_mul, map_mul, map_inv, ih (by omega), ht, if_pos (by omega),
      show n - k = n - (k + 1) + 1 by omega, y, show n - 1 - k = n - (k + 1) by omega]
    group

/-- The anti-involution sends `Y_(k+1)` to `X_(k+1)⁻¹`. -/
theorem reverseHom_y (k : ℕ) :
    Units.map ((reverseHom : ScaledAlgebra n q e v →ₐ[K] (ScaledAlgebra n q e v)ᵐᵒᵖ) :
      ScaledAlgebra n q e v →* (ScaledAlgebra n q e v)ᵐᵒᵖ) (y k) = opUnit (MulOpposite.op (x k)⁻¹) := by
  obtain ⟨-, hp, ht⟩ := reverseHom_apply (n := n) (q := q) (e := e) (v := v)
  induction k with
  | zero =>
    rw [y, map_mul, Words.map_down, hp,
      show (_ ∘ tUnit) = fun i => opUnit (MulOpposite.op (tUnit i)) from funext ht,
      show (fun i => opUnit (MulOpposite.op (tUnit i))) =
        opUnit ∘ (fun i => MulOpposite.op (tUnit i : (ScaledAlgebra n q e v)ˣ)) from rfl,
      ← Words.map_down, Words.down_op, ← map_mul, ← MulOpposite.op_mul, mul_inv_cancel_left, x,
      Words.lift_zero]
  | succ k ih =>
    rw [y, map_mul, map_mul, map_inv, ih, ht,
      show (x (k + 1) : (ScaledAlgebra n q e v)ˣ) = tUnit k * x k * tUnit k from Words.lift_succ _ _ k,
      ← map_inv,
      ← MulOpposite.op_inv, ← map_mul, ← map_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      mul_inv_rev, mul_inv_rev]

/-- The reflection inverts the variables of a symmetric polynomial in the `X`. -/
theorem reflectHom_ofLaurent {f : Laurent K n} (hf : ∀ i : Fin n, simpleSwap i f = f) :
    reflectHom (scaledOfLaurent f : ScaledAlgebra n q e v) = scaledOfLaurent (invertVars f) := by
  refine algHom_apply_eq_of_symmetric hf Fin.revPerm (χ := scaledOfLaurent.comp invertVars.toAlgHom)
    (χ' := reflectHom.comp scaledOfLaurent) fun j => ?_
  show reflectHom (scaledOfLaurent (mon (eps j))) = scaledOfLaurent (invertVars (mon (eps j.rev)))
  rw [algHom_invertVars_mon_eps _ (ofLaurent_mon_eps j.rev), ofLaurent_mon_eps, Fin.val_rev,
    show n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) by omega]
  exact congrArg Units.val (reflectHom_x (Nat.le_of_lt_succ j.2))

/-- The reflection inverts the variables of a symmetric polynomial in the `Y`. -/
theorem reflectHom_yLaurent {f : Laurent K n} (hf : ∀ i : Fin n, simpleSwap i f = f) :
    reflectHom (yLaurent f : ScaledAlgebra n q e v) = yLaurent (invertVars f) := by
  refine algHom_apply_eq_of_symmetric hf Fin.revPerm (χ := yLaurent.comp invertVars.toAlgHom)
    (χ' := reflectHom.comp yLaurent) fun j => ?_
  show reflectHom (yLaurent (mon (eps j))) = yLaurent (invertVars (mon (eps j.rev)))
  rw [algHom_invertVars_mon_eps _ (yLaurent_mon_eps j.rev), yLaurent_mon_eps, Fin.val_rev,
    show n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) by omega]
  exact congrArg Units.val (reflectHom_y (Nat.le_of_lt_succ j.2))

/-- The anti-involution sends `f(X)` to `f(Y⁻¹)`. -/
theorem reverseHom_ofLaurent (f : Laurent K n) :
    (reverseHom (scaledOfLaurent f : ScaledAlgebra n q e v)).unop = yLaurent (invertVars f) := by
  rw [yLaurent_apply, invertVars_invertVars]

/-- The anti-involution sends `f(Y)` to `f(X⁻¹)`. -/
theorem reverseHom_yLaurent (f : Laurent K n) :
    (reverseHom (yLaurent f : ScaledAlgebra n q e v)).unop = scaledOfLaurent (invertVars f) := by
  let g : Laurent K n →ₐ[K] (ScaledAlgebra n q e v)ᵐᵒᵖ :=
    (scaledOfLaurent.comp invertVars.toAlgHom).toOpposite fun a b => (Commute.all a b).map _
  refine congrArg MulOpposite.unop (AlgHom.congr_fun (φ₁ := reverseHom.comp yLaurent)
    (φ₂ := g) (laurent_algHom_ext fun j => ?_) f)
  show reverseHom (yLaurent (mon (eps j))) = MulOpposite.op (scaledOfLaurent (invertVars (mon (eps j))))
  rw [yLaurent_mon_eps, algHom_invertVars_mon_eps _ (ofLaurent_mon_eps j)]
  exact congrArg Units.val (reverseHom_y (j : ℕ))

/-- The composite of the reflection and the anti-involution, an anti-endomorphism. -/
def dualHom : ScaledAlgebra n q e v →ₐ[K] (ScaledAlgebra n q e v)ᵐᵒᵖ :=
  reverseHom.comp reflectHom

/-- The value of `dualHom`. -/
theorem dualHom_apply (a : ScaledAlgebra n q e v) : dualHom a = reverseHom (reflectHom a) :=
  rfl

/-- The evaluation does not see `dualHom`. -/
theorem evaluation_dualHom (hv : (v : K) ^ 2 ≠ 1) (a : ScaledAlgebra n q e v) :
    scaledEvaluation n q e v (dualHom a).unop = scaledEvaluation n q e v a := by
  rw [dualHom_apply, evaluation_reverseHom hv, evaluation_reflectHom hv]

/-- `dualHom` sends `f(X)` to `f(Y)` for symmetric `f`. -/
theorem dualHom_ofLaurent {f : Laurent K n} (hf : ∀ i : Fin n, simpleSwap i f = f) :
    (dualHom (scaledOfLaurent f : ScaledAlgebra n q e v)).unop = yLaurent f := by
  rw [dualHom_apply, reflectHom_ofLaurent hf, reverseHom_ofLaurent, invertVars_invertVars]

/-- `dualHom` sends `f(Y)` to `f(X)` for symmetric `f`. -/
theorem dualHom_yLaurent {f : Laurent K n} (hf : ∀ i : Fin n, simpleSwap i f = f) :
    (dualHom (yLaurent f : ScaledAlgebra n q e v)).unop = scaledOfLaurent f := by
  rw [dualHom_apply, reflectHom_yLaurent hf, reverseHom_yLaurent, invertVars_invertVars]

/-- The pairing `{A(Y) B(X)}` of symmetric polynomials is symmetric. -/
theorem evaluation_yLaurent_mul_ofLaurent_comm (hv : (v : K) ^ 2 ≠ 1) {A B : Laurent K n}
    (hA : ∀ i : Fin n, simpleSwap i A = A) (hB : ∀ i : Fin n, simpleSwap i B = B) :
    scaledEvaluation n q e v (yLaurent A * scaledOfLaurent B) =
      scaledEvaluation n q e v (yLaurent B * scaledOfLaurent A) := by
  rw [← evaluation_dualHom hv (yLaurent A * scaledOfLaurent B), map_mul, MulOpposite.unop_mul,
    dualHom_ofLaurent hB, dualHom_yLaurent hA]

/-- A symmetric polynomial in the `X` commutes with the `T_i`. -/
theorem commute_tUnit_ofLaurent {f : Laurent K n} (hf : ∀ i : Fin n, simpleSwap i f = f) (i : ℕ) :
    Commute ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) (scaledOfLaurent f) := by
  by_cases hi : i < n
  · have hd : dividedDifference ⟨i, hi⟩ f = 0 := by
      refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero ⟨i, hi⟩)) ?_
      rw [dividedDifference_spec, hf, sub_self, mul_zero]
    have h := tUnit_mul_ofLaurent (q := q) (e := e) (v := v) ⟨i, hi⟩ f
    rw [hd, hf, map_zero, smul_zero, add_zero] at h
    exact h
  · rw [tUnit, dif_neg hi, Units.val_one]
    exact Commute.one_left _

/-- A symmetric polynomial in the `Y` commutes with the `T_i`. -/
theorem commute_tUnit_yLaurent {f : Laurent K n} (hf : ∀ i : Fin n, simpleSwap i f = f) (i : ℕ) :
    Commute ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) (yLaurent f) := by
  by_cases hi : i < n
  · exact commute_tUnit_yLaurent_of_fixed hi (hf ⟨i, hi⟩)
  · simp [tUnit, hi]

variable {c : Kˣ}

/-- The image of `X_(k+1)` under a word. -/
theorem scalarTauWord_x (g : FreeGroup (Fin 2)) (k : ℕ) :
    scalarTauWord n q e v c g (x k : (ScaledAlgebra n q e v)ˣ) =
      ((Words.down tUnit k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) *
        scalarTauWord n q e v c g (xUnit : (ScaledAlgebra n q e v)ˣ) *
        ((Words.up tUnit k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
  rw [x, Words.lift, Units.val_mul, Units.val_mul, map_mul (scalarTauWord n q e v c g),
    map_mul (scalarTauWord n q e v c g), (scalarTauWord_words g k).1, (scalarTauWord_words g k).2]

/-- `τ₊` fixes `f(X)`. -/
theorem scalarTauWord_of_zero_ofLaurent (f : Laurent K n) :
    scalarTauWord n q e v c (FreeGroup.of 0) (scaledOfLaurent f) = scaledOfLaurent f := by
  refine AlgHom.congr_fun (φ₁ := (scalarTauWord n q e v c (FreeGroup.of 0)).toAlgHom.comp scaledOfLaurent)
    (φ₂ := scaledOfLaurent) (laurent_algHom_ext fun j => ?_) f
  show scalarTauWord n q e v c (FreeGroup.of 0) (scaledOfLaurent (mon (eps j))) = _
  rw [ofLaurent_mon_eps, scalarTauWord_x, x, Words.lift, Units.val_mul, Units.val_mul]
  congr 2
  exact congrArg Units.val (piHom_apply c⁻¹).1

/-- `τ₊ τ₋⁻¹ τ₊` sends `f(X)` to `f(Y⁻¹)`. -/
theorem scalarTauWord_sigma_ofLaurent (hq : c * c * e = q) (f : Laurent K n) :
    scalarTauWord n q e v c sigmaWord (scaledOfLaurent f) = yLaurent (invertVars f) := by
  refine AlgHom.congr_fun (φ₁ := (scalarTauWord n q e v c sigmaWord).toAlgHom.comp scaledOfLaurent)
    (φ₂ := yLaurent.comp invertVars.toAlgHom) (laurent_algHom_ext fun j => ?_) f
  show scalarTauWord n q e v c sigmaWord (scaledOfLaurent (mon (eps j))) =
    yLaurent (invertVars (mon (eps j)))
  rw [algHom_invertVars_mon_eps _ (yLaurent_mon_eps j), ofLaurent_mon_eps, scalarTauWord_x,
    (scalarTauWord_sigma hq).1, y_eq (j : ℕ), ← Units.val_mul, ← Units.val_mul]
  congr 1
  group

/-- Conjugation by the longest word carries the image of `X_(k+1)` under the square of
`τ₊ τ₋⁻¹ τ₊` to `X_(N-k)⁻¹`. -/
theorem longWord_conj_sigma_sq {k : ℕ} (hk : k ≤ n) :
    (Words.longWord tUnit n : (ScaledAlgebra n q e v)ˣ) *
        (Words.down tUnit k * ((Words.down tUnit n)⁻¹ * (x n)⁻¹ * Words.down tUnit n) *
          Words.up tUnit k) *
        (Words.longWord tUnit n)⁻¹ = (x (n - k))⁻¹ := by
  set P : (ScaledAlgebra n q e v)ˣ := Words.longWord tUnit n with hP
  have ha : P * ((Words.down tUnit n)⁻¹ * (x n)⁻¹ * Words.down tUnit n) * P⁻¹ = (x n)⁻¹ := by
    cases n with
    | zero => simp [hP, Words.longWord, Words.down]
    | succ m =>
      have hc : Commute (x (m + 1) : (ScaledAlgebra (m + 1) q e v)ˣ)⁻¹ (Words.longWord tUnit m) :=
        Words.commute_longWord _ _ _ fun i hi =>
          (rels.t_lift (i := i) (by omega) le_rfl (by omega) (by omega)).symm.inv_left
      calc _ = Words.longWord tUnit m * (x (m + 1))⁻¹ * (Words.longWord tUnit m)⁻¹ := by
            rw [hP, Words.longWord]; group
        _ = (x (m + 1))⁻¹ := by rw [← hc.eq, mul_inv_cancel_right]
  obtain ⟨hx, -, ht⟩ := reflectHom_apply (n := n) (q := q) (e := e) (v := v)
  have hconj : ⇑(MulAut.conj P) ∘ tUnit =
      fun i => if i < n then (tUnit (n - 1 - i) : (ScaledAlgebra n q e v)ˣ) else 1 := funext fun i => by
    show P * tUnit i * P⁻¹ = _
    split_ifs with hi
    · rw [hP, (rels (q := q) (e := e) (v := v)).longWord_mul le_rfl hi, mul_inv_cancel_right]
    · rw [show (tUnit i : (ScaledAlgebra n q e v)ˣ) = 1 from dif_neg hi, mul_one, mul_inv_cancel]
  show MulAut.conj P (Words.lift tUnit _ k) = _
  rw [Words.map_lift, hconj, MulAut.conj_apply, ha, ← reflectHom_x hk, x, x, Words.map_lift, hx,
    show (⇑(Units.map _) ∘ tUnit) = _ from funext ht]
  rfl

/-- The square of `τ₊ τ₋⁻¹ τ₊` inverts the variables of a symmetric polynomial in the `X`. -/
theorem scalarTauWord_sigma_sq_ofLaurent (hq : c * c * e = q) {f : Laurent K n}
    (hf : ∀ i : Fin n, simpleSwap i f = f) :
    scalarTauWord n q e v c (sigmaWord * sigmaWord) (scaledOfLaurent f) = scaledOfLaurent (invertVars f) := by
  set P : (ScaledAlgebra n q e v)ˣ := Words.longWord tUnit n with hP
  have hrev : conj (K := K) P (scalarTauWord n q e v c (sigmaWord * sigmaWord) (scaledOfLaurent f)) =
      scaledOfLaurent (invertVars f) := by
    refine algHom_apply_eq_of_symmetric hf Fin.revPerm (χ := scaledOfLaurent.comp invertVars.toAlgHom)
      (χ' := (conj (K := K) P).comp
        ((scalarTauWord n q e v c (sigmaWord * sigmaWord)).toAlgHom.comp scaledOfLaurent)) fun j => ?_
    show (P : ScaledAlgebra n q e v) *
        scalarTauWord n q e v c (sigmaWord * sigmaWord) (scaledOfLaurent (mon (eps j))) *
          (↑P⁻¹ : ScaledAlgebra n q e v) = scaledOfLaurent (invertVars (mon (eps j.rev)))
    rw [algHom_invertVars_mon_eps _ (ofLaurent_mon_eps j.rev), ofLaurent_mon_eps, scalarTauWord_x,
      (scalarTauWord_sigma hq).2, Fin.val_rev,
      show n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) by omega]
    simp only [← Units.val_mul]
    exact congrArg Units.val (longWord_conj_sigma_sq (Nat.le_of_lt_succ j.2))
  have hd : ∀ m, Commute ((Words.down tUnit m : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
      (scaledOfLaurent (invertVars f)) := fun m => by
    induction m with
    | zero => simp [Words.down]
    | succ m ih =>
      rw [Words.down, Units.val_mul]
      exact (commute_tUnit_ofLaurent (simpleSwap_invertVars hf) m).mul_left ih
  have hw : ∀ m, Commute ((Words.longWord tUnit m : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
      (scaledOfLaurent (invertVars f)) := fun m => by
    induction m with
    | zero => simp [Words.longWord]
    | succ m ih =>
      rw [Words.longWord, Units.val_mul]
      exact ih.mul_left (hd (m + 1))
  have hc : Commute (P : ScaledAlgebra n q e v) (scaledOfLaurent (invertVars f)) := hw n
  have h := congrArg ((↑P⁻¹ : ScaledAlgebra n q e v) * · * (P : ScaledAlgebra n q e v)) hrev
  simp only [conj, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_assoc,
    Units.inv_mul, mul_one, Units.inv_mul_cancel_left] at h
  rw [h, ← hc.eq, Units.inv_mul_cancel_left]

/-- The matrix of `τ₊ τ₋⁻¹ τ₊`. -/
theorem coe_modularImage_sigmaWord : (modularImage sigmaWord).1 = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaWord, modularImage, coe_upperLetter, coe_lowerLetter, Matrix.mul_apply,
      Matrix.adjugate_fin_two, Fin.sum_univ_two]

/-- The first column under right multiplication by `τ₊` and by the square of `τ₊ τ₋⁻¹ τ₊`. -/
theorem modularImage_mul_column (g : FreeGroup (Fin 2)) (i : Fin 2) :
    (modularImage (g * FreeGroup.of 0)).1 i 0 = (modularImage g).1 i 0 ∧
      (modularImage (g * (sigmaWord * sigmaWord))).1 i 0 = -(modularImage g).1 i 0 := by
  rw [map_mul, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    coe_modularImage_sigmaWord]
  simp [modularImage, coe_upperLetter, Matrix.mul_apply, Fin.sum_univ_two]

/-- Words with the same first column agree on symmetric polynomials in the `X`. -/
theorem scalarTauWord_ofLaurent_eq (hq : c * c * e = q) {f : Laurent K n}
    (hf : ∀ i : Fin n, simpleSwap i f = f) {g h : FreeGroup (Fin 2)}
    (h0 : (modularImage g).1 0 0 = (modularImage h).1 0 0)
    (h1 : (modularImage g).1 1 0 = (modularImage h).1 1 0) :
    scalarTauWord n q e v c g (scaledOfLaurent f) = scalarTauWord n q e v c h (scaledOfLaurent f) := by
  let negCol : FreeGroup (Fin 2) → Prop := fun w =>
    (modularImage w).1 0 0 < 0 ∨ (modularImage w).1 0 0 = 0 ∧ (modularImage w).1 1 0 < 0
  have : DecidablePred negCol := fun w => inferInstanceAs (Decidable (_ ∨ _ ∧ _))
  let V : Laurent K n → FreeGroup (Fin 2) → ScaledAlgebra n q e v := fun F w =>
    scalarTauWord n q e v c w (scaledOfLaurent (if negCol w then invertVars F else F))
  have key : ∀ F : Laurent K n, (∀ i : Fin n, simpleSwap i F = F) → V F g = V F h := by
    intro F hF
    refine eq_of_modularImage_column ((scalarTauWord n q e v c).prod modularImage) ?_ (V F)
      (fun a b hab => ?_) (fun w => ?_) (fun w => ?_) (by rw [h0, h1]; ring)
    · refine Prod.ext ?_ ?_
      · simpa [scalarTauWord] using scalarTauWord_braid n q e v c
      · ext i l
        fin_cases i <;> fin_cases l <;>
          simp [modularImage, coe_upperLetter, coe_lowerLetter, Matrix.mul_apply,
            Matrix.adjugate_fin_two, Fin.sum_univ_two]
    · have ha : scalarTauWord n q e v c a = scalarTauWord n q e v c b := congrArg Prod.fst hab
      have hb : modularImage a = modularImage b := congrArg Prod.snd hab
      simp only [V, negCol, ha, hb]
    · simp only [V, negCol, (modularImage_mul_column w _).1]
      rw [map_mul, AlgEquiv.mul_apply, scalarTauWord_of_zero_ofLaurent]
    · show V F (w * (sigmaWord * sigmaWord)) = V F w
      simp only [V, negCol, (modularImage_mul_column w _).2]
      rw [map_mul, AlgEquiv.mul_apply]
      have hdet : (modularImage w).1 0 0 ≠ 0 ∨ (modularImage w).1 1 0 ≠ 0 := by
        by_contra hw
        push Not at hw
        have := (modularImage w).2
        rw [Matrix.det_fin_two, hw.1, hw.2, zero_mul, mul_zero, sub_zero] at this
        exact zero_ne_one this
      split_ifs with hn' hn hn
      · exfalso; omega
      · rw [scalarTauWord_sigma_sq_ofLaurent hq (simpleSwap_invertVars hF), invertVars_invertVars]
      · rw [scalarTauWord_sigma_sq_ofLaurent hq hF]
      · exfalso; omega
  have hneg : negCol h ↔ negCol g := by simp only [negCol, h0, h1]
  by_cases hn : negCol g
  · simpa [V, hn, hneg.2 hn, invertVars_invertVars] using key _ (simpleSwap_invertVars hf)
  · simpa [V, hn, show ¬ negCol h from fun h' => hn (hneg.1 h')] using key _ hf

/-- `dualHom` carries a word to the word with the letters exchanged. -/
theorem dualHom_scalarTauWord (hq : c * c * e = q) (g : FreeGroup (Fin 2))
    (a : ScaledAlgebra n q e v) :
    (dualHom (scalarTauWord n q e v c g a)).unop =
      scalarTauWord n q e v c (swapLetters g) (dualHom a).unop := by
  rw [dualHom_apply, ← scalarTauWord_reflectHom hq, reverseHom_scalarTauWord, dualHom_apply]

/-- Reversing the first column exchanges the outer polynomials of `{A(Y) ĝ(f(X)) B(X)}`. -/
theorem evaluation_word_pairing_swap (hv : (v : K) ^ 2 ≠ 1) (hq : c * c * e = q)
    {A B f : Laurent K n} (hA : ∀ i : Fin n, simpleSwap i A = A)
    (hB : ∀ i : Fin n, simpleSwap i B = B) (hf : ∀ i : Fin n, simpleSwap i f = f)
    {g h : FreeGroup (Fin 2)} (h0 : (modularImage h).1 0 0 = (modularImage g).1 1 0)
    (h1 : (modularImage h).1 1 0 = (modularImage g).1 0 0) :
    scaledEvaluation n q e v (yLaurent A * scalarTauWord n q e v c g (scaledOfLaurent f) * scaledOfLaurent B) =
      scaledEvaluation n q e v (yLaurent B * scalarTauWord n q e v c h (scaledOfLaurent f) * scaledOfLaurent A) := by
  set w := swapLetters g * sigmaWord * (sigmaWord * sigmaWord) with hw
  have hw0 : (modularImage w).1 0 0 = (modularImage h).1 0 0 ∧
      (modularImage w).1 1 0 = (modularImage h).1 1 0 := by
    rw [hw, (modularImage_mul_column _ _).2, (modularImage_mul_column _ _).2,
      (modularImage_swapLetters_mul g).1, (modularImage_swapLetters_mul g).2, neg_neg, neg_neg,
      h0, h1]
    exact ⟨rfl, rfl⟩
  have key : (dualHom (scalarTauWord n q e v c g (scaledOfLaurent f))).unop =
      scalarTauWord n q e v c h (scaledOfLaurent f) := by
    rw [← scalarTauWord_ofLaurent_eq hq hf hw0.1 hw0.2, dualHom_scalarTauWord hq,
      dualHom_ofLaurent hf, hw, map_mul, AlgEquiv.mul_apply,
      scalarTauWord_sigma_sq_ofLaurent hq hf, map_mul, AlgEquiv.mul_apply,
      scalarTauWord_sigma_ofLaurent hq, invertVars_invertVars]
  rw [← evaluation_dualHom hv (yLaurent A * _ * scaledOfLaurent B), map_mul, map_mul,
    MulOpposite.unop_mul, MulOpposite.unop_mul, dualHom_ofLaurent hB, dualHom_yLaurent hA, key,
    mul_assoc]

end DAHA.TypeA
