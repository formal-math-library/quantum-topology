import Canon.Lemmas.BMW.MarkovModel.Star
import Canon.Lemmas.BMW.MarkovModel.Systems

/-!
# Positivity of the trace of a `*`-model with a positive walk graph

If the parameters lie on the unit circle, the loop value and `q - q⁻¹` are not zero, and the
parameters admit a positive walk graph, then the walk idempotents of a `*`-model are self-adjoint
and the equivalences between them can be taken to be adjoint to one another up to positive
numbers. So the trace is positive on every level.

## Main results

* `BMW.StarMarkovModel.exists_isSelfAdjoint_systems`: self-adjoint systems.
* `BMW.StarMarkovModel.tr_star_mul_self_nonneg`: positivity.
-/

open Polynomial

namespace BMW

namespace WalkGraph

variable {r q : ℂˣ} {Γ : WalkGraph r q}

/-- In a positive walk graph the conjugate of an eigenvalue of a step is its inverse. -/
theorem IsPositive.star_val (hΓ : Γ.IsPositive) {a b : Γ.V} (h : b ∈ Γ.nbr a) :
    star (Γ.val a b) = (Γ.val a b)⁻¹ :=
  (Complex.inv_eq_conj (hΓ.norm_val h)).symm

/-- In a positive walk graph the weight of a vertex reached at `n` over the power of the loop value
to `n` is positive. -/
theorem IsPositive.exists_div_pow (hΓ : Γ.IsPositive) (hx : loop r q ≠ 0)
    (hr : star (r : ℂ) = (r : ℂ)⁻¹) (hq : star (q : ℂ) = (q : ℂ)⁻¹) {n : ℕ} {a : Γ.V}
    (h : Γ.Reach n a) : ∃ w : ℝ, 0 < w ∧ Γ.D a / loop r q ^ n = w := by
  obtain ⟨w, hw, hD⟩ := hΓ.exists_pos a
  obtain ⟨x, hx'⟩ := Complex.conj_eq_iff_real.1 (star_loop hr hq)
  change loop r q = _ at hx'
  have hx0 : x ≠ 0 := fun h0 => hx (by rw [hx', h0, Complex.ofReal_zero])
  obtain ⟨j, rfl⟩ : ∃ j, n = Γ.deg a + 2 * j := ⟨(n - Γ.deg a) / 2, by
    obtain ⟨h1, h2⟩ := h; omega⟩
  refine ⟨w / (x ^ 2) ^ j, div_pos hw (pow_pos (pow_two_pos_of_ne_zero hx0) j), ?_⟩
  rw [hD, pow_add, mul_div_mul_left _ _ (pow_ne_zero _ hx), pow_mul, hx']
  push_cast
  rfl

/-- In a positive walk graph the loop value times the quotient of the weights of two neighbours
is positive. -/
theorem IsPositive.exists_loop_mul_div (hΓ : Γ.IsPositive) (hx : loop r q ≠ 0)
    (hr : star (r : ℂ) = (r : ℂ)⁻¹) (hq : star (q : ℂ) = (q : ℂ)⁻¹) {a b : Γ.V}
    (h : b ∈ Γ.nbr a) : ∃ w : ℝ, 0 < w ∧ loop r q * Γ.D a / Γ.D b = w := by
  obtain ⟨v, hv, hv'⟩ := hΓ.exists_div_pow hx hr hq (n := Γ.deg a) (a := a) ⟨le_rfl, rfl⟩
  obtain ⟨u, hu, hu'⟩ := hΓ.exists_div_pow hx hr hq (n := Γ.deg a + 1) (a := b)
    (by rcases Γ.deg_nbr h with h' | h' <;> exact ⟨by omega, by omega⟩)
  refine ⟨v / u, div_pos hv hu, ?_⟩
  have := Γ.D_ne_zero b
  have := pow_ne_zero (Γ.deg a) hx
  rw [Complex.ofReal_div, ← hv', ← hu', pow_succ]
  field_simp

end WalkGraph

namespace StarMarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
  {M : StarMarkovModel r q B} {Γ : WalkGraph r q}

/-- A system of a `*`-model is self-adjoint when its idempotents are and the equivalence of two
of them can be chosen with a positive multiple of the adjoint as its inverse. -/
structure IsSelfAdjointSystem {n : ℕ} (S : M.System Γ n) : Prop where
  /-- The idempotents are self-adjoint. -/
  star_P : ∀ {m a} (t : Γ.Walk m a), m ≤ n → star (S.P t) = S.P t
  /-- Two walks with one end point are joined by an element with positive square. -/
  exists_star_mul : ∀ {m a} (t s : Γ.Walk m a), m ≤ n → ∃ V ∈ M.level m, ∃ c : ℝ, 0 < c ∧
    star V * V = (c : ℂ) • S.P s ∧ S.P t * V = V ∧ V * S.P s = V

/-- In a self-adjoint system the inverse of any equivalence is a positive multiple of the
adjoint. -/
theorem IsSelfAdjointSystem.exists_star_eq_smul (hx : loop r q ≠ 0) {n : ℕ} {S : M.System Γ n}
    (hS : IsSelfAdjointSystem S) {m : ℕ} {a : Γ.V} {t s : Γ.Walk m a} (hm : m ≤ n) {U U' : B}
    (hU : U ∈ M.level m) (hU' : U' ∈ M.level m) (hUU' : U * U' = S.P t) (hU'U : U' * U = S.P s)
    (htU : S.P t * U = U) (hUs : U * S.P s = U) (hsU' : S.P s * U' = U')
    (hU't : U' * S.P t = U') : ∃ c : ℝ, 0 < c ∧ star U = (c : ℂ) • U' := by
  obtain ⟨V, hV, c, hc, hVV, htV, hVs⟩ := hS.exists_star_mul t s hm
  obtain ⟨l, hl⟩ := S.exists_eq_smul_corner hm hU' hU'U htU hU't hV
  rw [htV, hVs] at hl
  obtain ⟨k, hk⟩ := S.exists_eq_smul_P s hm _ (mul_mem (M.star_mem_level hU) hU)
  have hsU : S.P s * star U = star U := by
    conv_rhs => rw [← hUs, star_mul, hS.star_P s hm]
  rw [← mul_assoc, hsU, mul_assoc, hUs] at hk
  have hlk : star l * l * k = c := by
    refine smul_left_injective ℂ (S.P_ne_zero hx s hm) ?_
    simp only
    rw [mul_smul, ← hk, ← hVV, hl, star_smul, smul_mul_smul_comm]
  have hl0 : l ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul, eq_comm, Complex.ofReal_eq_zero] at hlk
    exact hc.ne' hlk
  refine ⟨c / ‖l‖ ^ 2, div_pos hc (by positivity), ?_⟩
  have hk' : ((c / ‖l‖ ^ 2 : ℝ) : ℂ) = k := by
    rw [Complex.star_def, Complex.conj_mul'] at hlk
    push_cast
    rw [← hlk, mul_div_cancel_left₀ _ (pow_ne_zero 2 (by simpa using hl0))]
  calc star U = star U * S.P t := by
        conv_lhs => rw [← htU, star_mul, hS.star_P t hm]
    _ = _ := by rw [← hUU', ← mul_assoc, hk, smul_mul_assoc, hsU', hk']

/-- A self-adjoint system gives a positive trace: the value at `star c * c` is a real number, not
negative, and zero only for `c = 0`. -/
theorem IsSelfAdjointSystem.tr_star_mul_self (hx : loop r q ≠ 0)
    (hr : star (r : ℂ) = (r : ℂ)⁻¹) (hq : star (q : ℂ) = (q : ℂ)⁻¹) (hΓ : Γ.IsPositive) {n : ℕ}
    {S : M.System Γ n} (hS : IsSelfAdjointSystem S) {m : ℕ} (hm : m ≤ n) {c : B}
    (hc : c ∈ M.level m) :
    ∃ w : ℝ, 0 ≤ w ∧ M.tr (star c * c) = w ∧ (w = 0 → c = 0) := by
  have hterm : ∀ t s : Σ a, Γ.Walk m a, ∃ w : ℝ, 0 ≤ w ∧
      M.tr (star (S.P t.2 * c * S.P s.2) * (S.P t.2 * c * S.P s.2)) = w ∧
      (w = 0 → S.P t.2 * c * S.P s.2 = 0) := by
    rintro ⟨a, t⟩ ⟨b, s⟩
    rcases eq_or_ne a b with rfl | hab
    · obtain ⟨U, hU, U', hU', hUU, hU'U, htU, hUs, hsU', hU't⟩ := S.corner_eq t s hm
      obtain ⟨k, hk, hk'⟩ := hS.exists_star_eq_smul hx hm hU hU' hUU hU'U htU hUs hsU' hU't
      obtain ⟨l, hl⟩ := S.exists_eq_smul_corner hm hU' hU'U htU hU't hc
      obtain ⟨w, hw, hw'⟩ := hΓ.exists_div_pow hx hr hq s.reach
      refine ⟨‖l‖ ^ 2 * (k * w), by positivity, ?_, fun h => ?_⟩
      · rw [hl, star_smul, smul_mul_smul_comm, hk', smul_mul_assoc, hU'U, map_smul, map_smul,
          S.tr_P s hm, hw', smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      · rcases mul_eq_zero.mp h with h | h
        · rw [hl, norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h), zero_smul]
        · exact absurd h (mul_pos hk hw).ne'
    · refine ⟨0, le_rfl, ?_, fun _ => S.corner_ne t s hm hab c hc⟩
      rw [S.corner_ne t s hm hab c hc, mul_zero, map_zero, Complex.ofReal_zero]
  choose w hw hweq hzero using hterm
  refine ⟨∑ t ∈ Γ.walks m, ∑ s ∈ Γ.walks m, w t s,
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun s _ => hw t s, ?_, fun h => ?_⟩
  · calc M.tr (star c * c)
        = ∑ t ∈ Γ.walks m, ∑ s ∈ Γ.walks m, M.tr (star c * S.P t.2 * (c * S.P s.2)) := by
          simp only [← map_sum, ← Finset.mul_sum, ← Finset.sum_mul, S.sum_P m hm, mul_one]
      _ = ∑ t ∈ Γ.walks m, ∑ s ∈ Γ.walks m, (w t s : ℂ) :=
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by
            rw [← hweq, star_mul, star_mul, hS.star_P _ hm, hS.star_P _ hm]
            calc M.tr (star c * S.P t.2 * (c * S.P s.2))
                = M.tr (star c * (S.P t.2 * S.P t.2) * c * (S.P s.2 * S.P s.2)) := by
                  rw [S.mul_self _ hm, S.mul_self _ hm]; simp only [mul_assoc]
              _ = M.tr (S.P s.2 * (star c * (S.P t.2 * S.P t.2) * c * S.P s.2)) := by
                  rw [← mul_assoc _ (S.P s.2) (S.P s.2), M.tr_mul_comm]
              _ = _ := by simp only [mul_assoc]
      _ = _ := by push_cast; rfl
  · rw [S.eq_sum hm c]
    refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun s hs => hzero t s ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ => Finset.sum_nonneg fun s _ => hw t s] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hw t s).mp (h t ht) s hs

section Step

variable {m : ℕ} {S : M.System Γ (m + 1)}

/-- Over a self-adjoint system the two elements of a frame at a walk and a vertex are adjoint to
each other up to a positive number. -/
theorem exists_star_Y (hx : loop r q ≠ 0) (hr : star (r : ℂ) = (r : ℂ)⁻¹)
    (hq : star (q : ℂ) = (q : ℂ)⁻¹) (hΓ : Γ.IsPositive) (hS : IsSelfAdjointSystem S)
    (F : M.IdealFrame S) {a ν : Γ.V} (t : Γ.Walk (m + 1) a)
    (h : ν ∈ MarkovModel.lowNbr Γ m a) :
    ∃ c : ℝ, 0 < c ∧ star (F.Y t ν) = (c : ℂ) • F.Y' t ν ∧
      star (F.Y' t ν) = ((c⁻¹ : ℝ) : ℂ) • F.Y t ν := by
  obtain ⟨h1, h2⟩ := MarkovModel.mem_lowNbr.mp h
  obtain ⟨w, U, U', hU, hU', hUU, hU'U, htU, hUw, hwU', hU't, hY, hY'⟩ := F.exists_pair t ν h1 h2
  obtain ⟨k, hk, hk'⟩ := hS.exists_star_eq_smul hx le_rfl hU hU' hUU hU'U htU hUw hwU' hU't
  obtain ⟨x, hx', hxeq⟩ := hΓ.exists_loop_mul_div hx hr hq h1
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx'.ne'
  have e1 : star (F.Y t ν) = ((k * x : ℝ) : ℂ) • F.Y' t ν := by
    rw [hY, star_mul, M.star_E, hk', mul_smul_comm, hY', smul_smul]
    congr 1
    push_cast
    rw [← hxeq]
    have := Γ.D_ne_zero a
    have := Γ.D_ne_zero ν
    field_simp
  refine ⟨k * x, mul_pos hk hx', e1, ?_⟩
  have e2 := congrArg star e1
  rw [star_star, star_smul, Complex.star_def, Complex.conj_ofReal] at e2
  rw [e2, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (mul_pos hk hx').ne',
    Complex.ofReal_one, one_smul]

variable (hx : loop r q ≠ 0) (hr : star (r : ℂ) = (r : ℂ)⁻¹) (hq : star (q : ℂ) = (q : ℂ)⁻¹)
  (hΓ : Γ.IsPositive) (hS : IsSelfAdjointSystem S) (F : M.IdealFrame S)
include hx hr hq hΓ hS

/-- The range idempotents over a self-adjoint system are self-adjoint. -/
theorem star_range {a ν : Γ.V} (t : Γ.Walk (m + 1) a) (h : ν ∈ MarkovModel.lowNbr Γ m a) :
    star (F.range t ν) = F.range t ν := by
  obtain ⟨c, hc, e1, e2⟩ := exists_star_Y hx hr hq hΓ hS F t h
  rw [MarkovModel.IdealFrame.range, star_mul, e1, e2, smul_mul_smul_comm, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]

/-- The unit of the ideal over a self-adjoint system is self-adjoint. -/
theorem star_unit : star F.unit = F.unit := by
  simp only [MarkovModel.IdealFrame.unit, star_sum]
  exact Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun ν hν => star_range hx hr hq hΓ hS F t.2 hν

/-- The Hecke part over a self-adjoint system is self-adjoint. -/
theorem star_hecke : star F.hecke = F.hecke := by
  rw [MarkovModel.IdealFrame.hecke, star_sub, star_one, star_unit hx hr hq hΓ hS F]

open Classical in
/-- The spectral idempotents over a self-adjoint system are self-adjoint. -/
theorem star_upper (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) {b : Γ.V}
    (hb : b ∈ MarkovModel.upNbr Γ m a) : star (F.upper t b) = F.upper t b := by
  have hv := Γ.val_ne_zero (MarkovModel.mem_upNbr.mp hb).1
  set p := F.upper t b with hp
  set v := Γ.val a b
  have h1 : star p * (M.L (m + 1) : B) = v • star p := by
    have e := congrArg star (F.L_mul_upper hx hη t hb)
    rw [star_mul, M.star_L, star_smul, hΓ.star_val (MarkovModel.mem_upNbr.mp hb).1,
      Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, ← hp,
      ← inv_smul_eq_iff₀ (inv_ne_zero hv), inv_inv] at e
    exact e.symm
  have h2 : ∀ h : ℂ[X], star p * aeval (M.L (m + 1) : B) h = h.eval v • star p := by
    intro h
    induction h using Polynomial.induction_on' with
    | add g g' hg hg' => rw [map_add, mul_add, hg, hg', eval_add, add_smul]
    | monomial k c =>
      induction k with
      | zero =>
        rw [monomial_zero_left, aeval_C, eval_C, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
          mul_one]
      | succ k ih =>
        rw [← monomial_mul_X, map_mul, aeval_X, ← mul_assoc, ih, smul_mul_assoc, h1, smul_smul,
          eval_mul, eval_X]
  have h3 : star p * (F.hecke * S.P t) = star p := by
    have e : F.hecke * (S.P t * p) = p := by
      rw [hp, F.P_mul_upper hx hη, F.hecke_mul_upper hx]
    have hP' := M.mem_level_of_le (Nat.le_succ _) (S.mem t le_rfl)
    have e' := congrArg star e
    rw [← mul_assoc, (F.commute_hecke hx hP').eq, star_mul, star_mul, star_hecke hx hr hq hΓ hS F,
      hS.star_P t le_rfl] at e'
    exact e'
  have h4 : star p * p = star p := by
    conv_lhs => arg 2; rw [hp, MarkovModel.IdealFrame.upper, F.spectral_apply]
    rw [← mul_assoc, h2, smul_mul_assoc, h3,
      Lagrange.eval_basis_self (MarkovModel.val_injOn_upNbr t) hb, one_smul]
  have h5 := congrArg star h4
  rw [star_mul, star_star, h4] at h5
  exact h5

/-- Between the spectral idempotents of two walks with one end point there is an element with
positive square. -/
theorem exists_star_mul_upper_same (hη : eta q ≠ 0) {a b : Γ.V} (t t' : Γ.Walk (m + 1) a)
    (hb : b ∈ MarkovModel.upNbr Γ m a) :
    ∃ V ∈ M.level (m + 2), ∃ c : ℝ, 0 < c ∧ star V * V = (c : ℂ) • F.upper t' b ∧
      F.upper t b * V = V ∧ V * F.upper t' b = V := by
  obtain ⟨U, hU, U', hU', hUU, hU'U, htU, hUt, htU', hU't⟩ := S.corner_eq t t' le_rfl
  obtain ⟨k, hk, hk'⟩ := hS.exists_star_eq_smul hx le_rfl hU hU' hUU hU'U htU hUt htU' hU't
  have hcomm : F.upper t b * U = U * F.upper t' b := by
    have e := F.upper_mul_corner hx hη t t' hU b
    rwa [htU, hUt] at e
  have hself := F.upper_mul_self hx hη t hb
  refine ⟨F.upper t b * U,
    mul_mem (F.upper_mem hx t b) (M.mem_level_of_le (Nat.le_succ _) hU), k, hk, ?_, ?_, ?_⟩
  · rw [star_mul, star_upper hx hr hq hΓ hS F hη t hb, mul_assoc, ← mul_assoc (F.upper t b),
      hself, hcomm, ← mul_assoc, hk', smul_mul_assoc, hU'U, smul_mul_assoc, F.P_mul_upper hx hη]
  · rw [← mul_assoc, hself]
  · rw [hcomm, mul_assoc, F.upper_mul_self hx hη t' hb]

/-- The crossing between two exchanged walks has positive square. -/
theorem exists_star_mul_upper_swap (hη : eta q ≠ 0) {ν a a' b : Γ.V} (s : Γ.Walk m ν)
    (h : a ∈ Γ.nbr ν) (h' : a' ∈ Γ.nbr ν) (hb : b ∈ MarkovModel.upNbr Γ m a)
    (hb' : b ∈ MarkovModel.upNbr Γ m a') (haa : a ≠ a') (hu : Γ.val ν a' = Γ.val a b)
    (hv : Γ.val a' b = Γ.val ν a) (hβ : crossWeight q (Γ.val ν a) (Γ.val a b) ≠ 0) :
    ∃ V ∈ M.level (m + 2), ∃ c : ℝ, 0 < c ∧
      star V * V = (c : ℂ) • F.upper (.cons s a' h') b ∧
      F.upper (.cons s a h) b * V = V ∧ V * F.upper (.cons s a' h') b = V := by
  set p := F.upper (.cons s a h) b with hp
  set p' := F.upper (.cons s a' h') b with hp'
  have hpp : p * p = p := F.upper_mul_self hx hη _ hb
  have hpp' : p' * p' = p' := F.upper_mul_self hx hη _ hb'
  obtain ⟨b1, b2, b3⟩ := MarkovModel.deg_step s h hb
  obtain ⟨β, hβ0, hβeq⟩ := hΓ.crossWeight_nonneg h b1 b2 b3
  have hβpos : 0 < β := hβ0.lt_of_ne fun e => hβ (by rw [hβeq, ← e, Complex.ofReal_zero])
  refine ⟨p * M.G m * p', mul_mem (mul_mem (F.upper_mem hx _ _) (M.G_mem (by omega)))
    (F.upper_mem hx _ _), β, hβpos, ?_, by rw [← mul_assoc, ← mul_assoc, hpp],
    by rw [mul_assoc, hpp']⟩
  have hstar : star (p * (M.G m : B) * p') = p' * M.G m * p := by
    have h0 : p' * p = 0 := F.upper_mul_upper_ne hx hη _ _ hb (Or.inl haa.symm)
    have hE : p' * M.E m = 0 := by
      rw [hp', ← F.upper_mul_hecke hx, mul_assoc, F.hecke_mul_E, mul_zero]
    rw [star_mul, star_mul, M.star_G, hp, hp', star_upper hx hr hq hΓ hS F hη _ hb,
      star_upper hx hr hq hΓ hS F hη _ hb', ← hp, ← hp', M.G_inv_eq, ← mul_assoc, mul_add,
      mul_sub, mul_smul_comm, mul_smul_comm, hE, smul_zero, add_zero, mul_one, sub_mul,
      smul_mul_assoc, h0, smul_zero, sub_zero]
  rw [hstar, hp, hp', F.upper_G_upper_mul hx hη s h' h hb' hb haa.symm hv.symm hu.symm, hu, hv,
    crossWeight_comm, hβeq]

/-- The new idempotents over a self-adjoint system form a self-adjoint system. -/
theorem isSelfAdjointSystem_succ (hη : eta q ≠ 0) {S' : M.System Γ (m + 2)}
    (hS' : ∀ k a (t : Γ.Walk k a), S'.P t = F.nextP t) : IsSelfAdjointSystem S' := by
  have hle : ∀ {k}, k ≤ m + 2 → k ≤ m + 1 ∨ k = m + 1 + 1 := fun h => by omega
  refine ⟨fun {k b} t hk => ?_, fun {k b} t t' hk => ?_⟩
  · rw [hS']
    rcases hle hk with hk' | rfl
    · rw [F.nextP_of_le t hk']
      exact hS.star_P t hk'
    cases t with
    | @cons _ a t _ h =>
    rw [F.nextP_cons]
    by_cases hb : Γ.Reach m b
    · rw [F.next_low t hb, star_range hx hr hq hΓ hS F t (MarkovModel.mem_lowNbr.mpr ⟨h, hb⟩)]
    · rw [F.next_up t hb, star_upper hx hr hq hΓ hS F hη t (MarkovModel.mem_upNbr.mpr ⟨h, hb⟩)]
  rw [hS', hS']
  rcases hle hk with hk' | rfl
  · rw [F.nextP_of_le t hk', F.nextP_of_le t' hk']
    exact hS.exists_star_mul t t' hk'
  cases t with
  | @cons _ a t _ h =>
  cases t' with
  | @cons _ a' t' _ h' =>
  rw [F.nextP_cons, F.nextP_cons]
  by_cases hb : Γ.Reach m b
  · rw [F.next_low t hb, F.next_low t' hb]
    have hν := MarkovModel.mem_lowNbr.mpr ⟨h, hb⟩
    have hν' := MarkovModel.mem_lowNbr.mpr ⟨h', hb⟩
    obtain ⟨c, hc, e1, e2⟩ := exists_star_Y hx hr hq hΓ hS F t hν
    obtain ⟨c', hc', e1', e2'⟩ := exists_star_Y hx hr hq hΓ hS F t' hν'
    refine ⟨F.Y t b * F.Y' t' b,
      mul_mem (M.sandwich_le m (F.Y_mem t b)) (M.sandwich_le m (F.Y'_mem t' b)), c'⁻¹ * c,
      mul_pos (inv_pos.2 hc') hc, ?_, ?_, ?_⟩
    · rw [star_mul, e2', e1, smul_mul_smul_comm, ← Complex.ofReal_mul, smul_mul_assoc,
        mul_assoc, ← mul_assoc (F.Y' t b), F.Y'_mul_Y t b h hb, ← mul_assoc, F.Y_mul_proj]
      rfl
    · rw [← mul_assoc, F.range_mul_Y t hν]
    · rw [mul_assoc, F.Y'_mul_range t' hν']
  · rw [F.next_up t hb, F.next_up t' hb]
    have hu := MarkovModel.mem_upNbr.mpr ⟨h, hb⟩
    have hu' := MarkovModel.mem_upNbr.mpr ⟨h', hb⟩
    rcases eq_or_ne a a' with rfl | haa
    · exact exists_star_mul_upper_same hx hr hq hΓ hS F hη t t' hu
    obtain ⟨b1, b2, b3⟩ := MarkovModel.deg_of_mem_upNbr t hu
    obtain ⟨c1, c2, c3⟩ := MarkovModel.deg_of_mem_upNbr t' hu'
    obtain ⟨ν, n1, n2, n3, n4, n5, n6⟩ := Γ.diamond b1 c1 (by omega) (by omega) haa
    obtain ⟨s⟩ : Nonempty (Γ.Walk m ν) := Γ.exists_walk hx ⟨by omega, by omega⟩
    obtain ⟨A, hA, ca, hca, A1, A2, A3⟩ :=
      exists_star_mul_upper_same hx hr hq hΓ hS F hη t (.cons s a n1) hu
    obtain ⟨K, hK, ck, hck, K1, K2, K3⟩ :=
      exists_star_mul_upper_swap hx hr hq hΓ hS F hη s n1 n2 hu hu' haa n4 n5.symm n6
    obtain ⟨C, hC, cc, hcc, C1, C2, C3⟩ :=
      exists_star_mul_upper_same hx hr hq hΓ hS F hη (.cons s a' n2) t' hu'
    refine ⟨A * K * C, mul_mem (mul_mem hA hK) hC, ca * ck * cc,
      mul_pos (mul_pos hca hck) hcc, ?_, by rw [← mul_assoc, ← mul_assoc, A2],
      by rw [mul_assoc, C3]⟩
    calc star (A * K * C) * (A * K * C)
        = star C * (star K * (star A * A) * K) * C := by simp only [star_mul, mul_assoc]
      _ = (ca : ℂ) • (star C * (star K * K) * C) := by
          rw [A1, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
            mul_assoc (star K), K2]
      _ = ((ca * ck : ℝ) : ℂ) • (star C * C) := by
          rw [K1, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, C2, Complex.ofReal_mul]
      _ = _ := by rw [C1, smul_smul]; push_cast; rfl

end Step

variable (M) in
/-- **Self-adjoint systems of all lengths.** -/
theorem exists_isSelfAdjoint_systems (Γ : WalkGraph r q) (hΓ : Γ.IsPositive)
    (hx : loop r q ≠ 0) (hη : eta q ≠ 0)
    (hr : star (r : ℂ) = (r : ℂ)⁻¹) (hq : star (q : ℂ) = (q : ℂ)⁻¹) (n : ℕ) :
    ∃ S : M.System Γ n, IsSelfAdjointSystem S := by
  obtain ⟨S, -, hnext⟩ := M.exists_systems Γ hx hη
  have hone : ∀ k, k ≤ 1 → IsSelfAdjointSystem (S k) := by
    intro k hk
    have hP : ∀ {m a} (t : Γ.Walk m a), m ≤ k → (S k).P t = 1 := by
      intro m a t hm
      have hsum := (S k).sum_P m hm
      rw [Finset.sum_eq_single_of_mem _ (Γ.mem_walks t) fun w _ hw =>
        absurd (WalkGraph.Walk.eq_of_le_one w.2 t (hm.trans hk)) hw] at hsum
      exact hsum
    refine ⟨fun t hm => by rw [hP t hm, star_one], fun t s hm => ⟨1, one_mem _, 1, one_pos, ?_⟩⟩
    rw [hP t hm, hP s hm, star_one, mul_one, Complex.ofReal_one, one_smul]
    exact ⟨rfl, rfl, rfl⟩
  suffices ∀ n, IsSelfAdjointSystem (S n) from ⟨S n, this n⟩
  rintro (_ | n)
  · exact hone 0 (Nat.zero_le 1)
  induction n with
  | zero => exact hone 1 le_rfl
  | succ n ih =>
    obtain ⟨F, hF⟩ := hnext n
    exact isSelfAdjointSystem_succ hx hr hq hΓ ih F hη hF

variable (M) in
/-- The value of the trace at `star c * c` is real and not negative. -/
theorem tr_star_mul_self_nonneg (Γ : WalkGraph r q) (hΓ : Γ.IsPositive) (hx : loop r q ≠ 0)
    (hη : eta q ≠ 0) (hr : star (r : ℂ) = (r : ℂ)⁻¹) (hq : star (q : ℂ) = (q : ℂ)⁻¹) {n : ℕ}
    {c : B} (hc : c ∈ M.level n) :
    0 ≤ (M.tr (star c * c)).re ∧ (M.tr (star c * c)).im = 0 := by
  obtain ⟨S, hS⟩ := M.exists_isSelfAdjoint_systems Γ hΓ hx hη hr hq n
  obtain ⟨w, hw, hw', -⟩ := hS.tr_star_mul_self hx hr hq hΓ le_rfl hc
  rw [hw', Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hw, rfl⟩

end StarMarkovModel

end BMW
