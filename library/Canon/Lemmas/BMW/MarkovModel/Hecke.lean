import Canon.Lemmas.BMW.MarkovModel.IdealUnit
import Mathlib.LinearAlgebra.Lagrange

/-!
# The spectral idempotents of the last Jucys–Murphy element in the Hecke part

Given a system up to `m + 1` and a frame of the ideal of the basic construction, let `z` be the
complement of the unit of the ideal. For a walk `t` of length `m + 1` with end point `a`, the
element `L (m + 1)` acts on `z * P t` semisimply, with eigenvalues `val a b` for the neighbours `b`
of `a` that are not reached at `m`; its spectral idempotent for `b` has the trace
`D b / x ^ (m + 2)`.

## Main definitions

* `BMW.MarkovModel.IdealFrame.spectral`: the value of a polynomial in `L (m + 1)` on `z * P t`.
* `BMW.MarkovModel.IdealFrame.upper`: the spectral idempotent of a neighbour not reached at `m`.

## Main results

* `BMW.MarkovModel.IdealFrame.spectral_congr`: only the values at the eigenvalues count.
* `BMW.MarkovModel.IdealFrame.tr_upper`: the trace of a spectral idempotent.
-/

open Filter Polynomial

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  {M : MarkovModel r q B} {Γ : WalkGraph r q}

/-- A neighbour not reached at `m` of the end point of a walk of length `m + 1` has degree
`m + 2`, and that end point degree `m + 1`. -/
theorem deg_of_mem_upNbr {m : ℕ} {a b : Γ.V} (t : Γ.Walk (m + 1) a) (hb : b ∈ upNbr Γ m a) :
    b ∈ Γ.nbr a ∧ Γ.deg b = m + 2 ∧ Γ.deg a = m + 1 := by
  obtain ⟨h1, h2⟩ := mem_upNbr.mp hb
  rcases t.reach.deg_cases h1 with h | ⟨h, h'⟩
  exacts [absurd h h2, ⟨h1, h, h'⟩]

/-- Different neighbours not reached at `m` give different eigenvalues. -/
theorem val_injOn_upNbr {m : ℕ} {a : Γ.V} (t : Γ.Walk (m + 1) a) :
    Set.InjOn (Γ.val a) (upNbr Γ m a : Set Γ.V) := by
  intro b hb c hc h
  obtain ⟨b1, b2, b3⟩ := deg_of_mem_upNbr t hb
  obtain ⟨c1, c2, -⟩ := deg_of_mem_upNbr t hc
  exact Γ.val_injOn b1 c1 (by omega) (by omega) h

variable {m : ℕ} {S : M.System Γ (m + 1)} (F : M.IdealFrame S)

namespace IdealFrame

/-- Polynomials in `L (m + 1)` commute with the level of `m + 1` strands. -/
theorem commute_aeval_L (hη : eta q ≠ 0) {c : B} (hc : c ∈ M.level (m + 1)) (h : ℂ[X]) :
    Commute (aeval (M.L (m + 1) : B) h) c :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aeval_mem_subalgebra (Algebra.self_mem_adjoin_singleton ℂ _) h) (M.commute_L hη hc).symm
    |>.symm

/-- The value of a polynomial in `L (m + 1)` on the part of a walk in the Hecke part. -/
noncomputable def spectral {a : Γ.V} (t : Γ.Walk (m + 1) a) : ℂ[X] →ₗ[ℂ] B :=
  LinearMap.mulRight ℂ (F.hecke * S.P t) ∘ₗ (aeval (M.L (m + 1) : B)).toLinearMap

/-- The value of a polynomial at a walk, unfolded. -/
theorem spectral_apply {a : Γ.V} (t : Γ.Walk (m + 1) a) (h : ℂ[X]) :
    F.spectral t h = aeval (M.L (m + 1) : B) h * (F.hecke * S.P t) :=
  rfl

/-- The value at `1`. -/
theorem spectral_one {a : Γ.V} (t : Γ.Walk (m + 1) a) : F.spectral t 1 = F.hecke * S.P t := by
  rw [F.spectral_apply, map_one, one_mul]

/-- A product of polynomials. -/
theorem spectral_mul_aeval {a : Γ.V} (t : Γ.Walk (m + 1) a) (g h : ℂ[X]) :
    aeval (M.L (m + 1) : B) g * F.spectral t h = F.spectral t (g * h) := by
  rw [F.spectral_apply, F.spectral_apply, map_mul, mul_assoc]

/-- The values belong to the level of `m + 2` strands. -/
theorem spectral_mem (hx : loop r q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) (h : ℂ[X]) :
    F.spectral t h ∈ M.level (m + 2) :=
  mul_mem (aeval_mem_subalgebra (M.L_mem (m + 1)).1 h)
    (mul_mem (F.hecke_mem hx) (M.mem_level_of_le (Nat.le_succ _) (S.mem t le_rfl)))

/-- The Hecke part commutes with polynomials in `L (m + 1)`. -/
theorem commute_hecke_aeval_L (hx : loop r q ≠ 0) (h : ℂ[X]) :
    Commute F.hecke (aeval (M.L (m + 1) : B) h) :=
  F.commute_hecke hx (aeval_mem_subalgebra (M.L_mem (m + 1)).1 h)

/-- The Hecke part fixes the values. -/
theorem hecke_mul_spectral (hx : loop r q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) (h : ℂ[X]) :
    F.hecke * F.spectral t h = F.spectral t h := by
  rw [F.spectral_apply, ← mul_assoc, (F.commute_hecke_aeval_L hx h).eq, mul_assoc,
    ← mul_assoc F.hecke, F.hecke_mul_self hx]

/-- The values lie under the idempotent of their walk. -/
theorem spectral_mul_P {a : Γ.V} (t : Γ.Walk (m + 1) a) (h : ℂ[X]) :
    F.spectral t h * S.P t = F.spectral t h := by
  rw [F.spectral_apply, mul_assoc, mul_assoc, S.mul_self t le_rfl]

/-- The same on the other side. -/
theorem P_mul_spectral (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    (h : ℂ[X]) : S.P t * F.spectral t h = F.spectral t h := by
  have hP := S.mem t le_rfl
  rw [F.spectral_apply, ← mul_assoc, ← (commute_aeval_L hη hP h).eq, mul_assoc,
    ← mul_assoc (S.P t), ← (F.commute_hecke hx (M.mem_level_of_le (Nat.le_succ _) hP)).eq,
    mul_assoc F.hecke, S.mul_self t le_rfl]

/-- What leads from one walk to another exchanges their values. -/
theorem spectral_mul_corner (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a a' : Γ.V}
    {t : Γ.Walk (m + 1) a} {t' : Γ.Walk (m + 1) a'} {c : B} (hc : c ∈ M.level (m + 1))
    (h1 : S.P t * c = c) (h2 : c * S.P t' = c) (h : ℂ[X]) :
    F.spectral t h * c = c * F.spectral t' h := by
  calc F.spectral t h * c = aeval (M.L (m + 1) : B) h * (F.hecke * c) := by
        rw [F.spectral_apply, mul_assoc, mul_assoc, h1]
    _ = aeval (M.L (m + 1) : B) h * c * (F.hecke * S.P t') := by
        rw [(F.commute_hecke hx (M.mem_level_of_le (Nat.le_succ _) hc)).eq,
          mul_assoc _ c (F.hecke * S.P t'), ← mul_assoc c,
          ← (F.commute_hecke hx (M.mem_level_of_le (Nat.le_succ _) hc)).eq, mul_assoc F.hecke c,
          h2, (F.commute_hecke hx (M.mem_level_of_le (Nat.le_succ _) hc)).eq]
    _ = c * F.spectral t' h := by
        rw [(commute_aeval_L hη hc h).eq, F.spectral_apply, mul_assoc]

/-- The values of one walk multiply as the polynomials. -/
theorem spectral_mul (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    (g h : ℂ[X]) : F.spectral t g * F.spectral t h = F.spectral t (g * h) := by
  rw [F.spectral_apply t g, mul_assoc, mul_assoc F.hecke, F.P_mul_spectral hx hη,
    F.hecke_mul_spectral hx, F.spectral_mul_aeval]

/-- The values of different walks multiply to zero. -/
theorem spectral_mul_ne (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a a' : Γ.V}
    (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a')
    (h : (⟨a, t⟩ : Σ a, Γ.Walk (m + 1) a) ≠ ⟨a', t'⟩) (g g' : ℂ[X]) :
    F.spectral t g * F.spectral t' g' = 0 := by
  rw [← F.spectral_mul_P t g, ← F.P_mul_spectral hx hη t' g', mul_assoc, ← mul_assoc (S.P t),
    S.orth t t' le_rfl h, zero_mul, mul_zero]

/-! ### The crossing on one walk -/

/-- The two exchange relations on one walk. -/
theorem hecke_G_corner (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a : Γ.V} (s : Γ.Walk m ν)
    (h : a ∈ Γ.nbr ν) :
    F.hecke * (S.P (.cons s a h) * M.G m * S.P (.cons s a h)) *
        ((M.L (m + 1) : B) - Γ.val ν a • 1) =
      eta q • ((M.L (m + 1) : B) * (F.hecke * S.P (.cons s a h))) := by
  set P := S.P (.cons s a h)
  have hP : P ∈ M.level (m + 1) := S.mem _ le_rfl
  have hP' : P ∈ M.level (m + 2) := M.mem_level_of_le (Nat.le_succ _) hP
  have e : F.hecke * (P * ((M.L m : B) * M.G m) * P) =
      F.hecke * (P * ((M.G m : B) * M.L (m + 1) - eta q • (M.L (m + 1) : B)) * P) := by
    calc F.hecke * (P * ((M.L m : B) * M.G m) * P)
        = P * (F.hecke * ((M.L m : B) * M.G m)) * P := by
          rw [← mul_assoc, ← mul_assoc, (F.commute_hecke hx hP').eq, mul_assoc P]
      _ = P * (F.hecke * ((M.G m : B) * M.L (m + 1) - eta q • (M.L (m + 1) : B))) * P := by
          rw [F.hecke_mul_L_mul_G hx hη]
      _ = _ := by rw [← mul_assoc, ← (F.commute_hecke hx hP').eq]; simp only [mul_assoc]
  have hL : (M.L (m + 1) : B) * P = P * M.L (m + 1) := (M.commute_L hη hP).eq
  have e1 : P * ((M.L m : B) * M.G m) * P = Γ.val ν a • (P * M.G m * P) := by
    rw [← mul_assoc P, S.cons_mul_L s a h (Nat.lt_succ_self m), smul_mul_assoc, smul_mul_assoc]
  have e2 : P * ((M.G m : B) * M.L (m + 1) - eta q • (M.L (m + 1) : B)) * P =
      P * M.G m * P * M.L (m + 1) - eta q • ((M.L (m + 1) : B) * P) := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← hL, mul_assoc _ P P,
      S.mul_self _ le_rfl, ← mul_assoc P (M.G m : B), mul_assoc _ _ P, hL, ← mul_assoc]
  rw [e1, e2, mul_smul_comm, mul_sub, mul_smul_comm, ← mul_assoc F.hecke (P * M.G m * P),
    ← mul_assoc F.hecke (M.L (m + 1) : B) P, (F.commute_hecke hx (M.L_mem (m + 1)).1).eq,
    mul_assoc (M.L (m + 1) : B)] at e
  rw [mul_sub, mul_smul_comm, mul_one, e]
  abel

/-- `L (m + 1)` minus the eigenvalue of the last step is invertible on the part of the walk in the
Hecke part. -/
theorem exists_spectral_sub_mul (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a : Γ.V}
    (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) :
    ∃ g : ℂ[X], F.spectral (.cons s a h) ((X - C (Γ.val ν a)) * g) =
      F.hecke * S.P (.cons s a h) := by
  set t := Γ.val ν a
  set w : Γ.Walk (m + 1) a := .cons s a h
  have hinj : ∀ g : ℂ[X], F.spectral w ((X - C t) * g) = 0 → F.spectral w g = 0 := by
    intro g hg
    have e := congrArg (fun c => F.hecke * (S.P w * M.G m * S.P w) * c) hg
    simp only [mul_zero] at e
    rw [← F.spectral_mul_aeval, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      ← mul_assoc, F.hecke_G_corner hx hη, smul_mul_assoc,
      mul_assoc (M.L (m + 1) : B), mul_assoc F.hecke, F.P_mul_spectral hx hη,
      F.hecke_mul_spectral hx, smul_eq_zero, or_iff_right hη] at e
    exact (Units.mul_right_eq_zero _).mp e
  obtain ⟨p, hp, hp0⟩ := exists_monic_aeval_eq_zero (M.finite (m + 2)) (M.L_mem (m + 1)).1
  obtain ⟨p₁, hp₁, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero t
  have hzero : F.spectral w p₁ = 0 := by
    have hall : ∀ k, F.spectral w ((X - C t) ^ k * p₁) = 0 → F.spectral w p₁ = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => exact fun hk => ih (hinj _ (by rwa [← mul_assoc, ← pow_succ']))
    refine hall (p.rootMultiplicity t) ?_
    rw [← hp₁, F.spectral_apply, hp0, zero_mul]
  have hne : p₁.eval t ≠ 0 := fun h0 => hdvd (dvd_iff_isRoot.mpr h0)
  obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (a := t) (p := p₁)
  refine ⟨C (-(p₁.eval t)⁻¹) * g, ?_⟩
  have e : (X - C t) * (C (-(p₁.eval t)⁻¹) * g) =
      1 + C (-(p₁.eval t)⁻¹) * p₁ := by
    rw [mul_left_comm, ← hg, mul_sub, ← C_mul,
      show -(p₁.eval t)⁻¹ * p₁.eval t = -1 by field_simp]
    simp only [map_neg, map_one]
    ring
  rw [e, map_add, F.spectral_one, ← smul_eq_C_mul, map_smul, hzero, smul_zero, add_zero]

/-- On one walk the crossing is a polynomial in `L (m + 1)`. -/
theorem exists_spectral_eq_G (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a : Γ.V}
    (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) :
    ∃ g : ℂ[X], F.hecke * (S.P (.cons s a h) * M.G m * S.P (.cons s a h)) =
      F.spectral (.cons s a h) g := by
  obtain ⟨g, hg⟩ := F.exists_spectral_sub_mul hx hη s h
  set w : Γ.Walk (m + 1) a := .cons s a h
  refine ⟨eta q • (X * g), ?_⟩
  calc F.hecke * (S.P w * M.G m * S.P w)
      = F.hecke * (S.P w * M.G m * S.P w) * (F.hecke * S.P w) := by
        rw [← mul_assoc (F.hecke * _), mul_assoc F.hecke _ F.hecke, ← (F.commute_hecke hx
          (mul_mem (mul_mem (M.mem_level_of_le (Nat.le_succ _) (S.mem w le_rfl))
          (M.G_mem (by omega))) (M.mem_level_of_le (Nat.le_succ _) (S.mem w le_rfl)))).eq,
          ← mul_assoc F.hecke F.hecke, F.hecke_mul_self hx, mul_assoc F.hecke,
          mul_assoc _ (S.P w) (S.P w), S.mul_self w le_rfl]
    _ = F.spectral w (eta q • (X * g)) := by
        rw [← hg, ← F.spectral_mul_aeval, map_sub, aeval_X, aeval_C,
          Algebra.algebraMap_eq_smul_one, ← mul_assoc, F.hecke_G_corner hx hη, smul_mul_assoc,
          map_smul, ← F.spectral_mul_aeval, aeval_X, mul_assoc (M.L (m + 1) : B),
          mul_assoc F.hecke, F.P_mul_spectral hx hη, F.hecke_mul_spectral hx]

/-! ### The moments -/

/-- The trace of a polynomial in `L (m + 1)` on the part of a walk in the Hecke part. -/
theorem tr_spectral (hx : loop r q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) (h : ℂ[X]) :
    M.tr (F.spectral t h) =
      ∑ b ∈ upNbr Γ m a, Γ.D b / loop r q ^ (m + 2) * h.eval (Γ.val a b) := by
  refine apply_aeval_eq_sum_of_resolvent (M.finite (m + 2)) (M.L_mem (m + 1)).1
    (M.tr ∘ₗ LinearMap.mulRight ℂ (F.hecke * S.P t)) (upNbr Γ m a) _ _ ?_ h
  have hne : ∀ᶠ u : ℂ in cofinite, ∀ c ∈ Γ.nbr a, u - Γ.val a c ≠ 0 :=
    (((Γ.nbr a).finite_toSet.image (Γ.val a)).eventually_cofinite_notMem).mono fun u hu c hc h0 =>
      hu ⟨c, hc, (sub_eq_zero.mp h0).symm⟩
  filter_upwards [S.cond_gen t le_rfl, hne] with u hgen hne R hRm hR hR'
  have hD := Γ.D_ne_zero a
  have hall : M.tr (R * S.P t) =
      ∑ c ∈ Γ.nbr a, Γ.D c / loop r q ^ (m + 2) / (u - Γ.val a c) := by
    have e := M.tr_mul_cond R (S.mem t le_rfl)
    rw [M.tr_mul_comm, hgen R hRm hR hR', map_smul, smul_eq_mul, S.tr_P t le_rfl,
      M.tr_mul_comm (S.P t) R] at e
    refine mul_left_cancel₀ hx (e.symm.trans ?_)
    rw [WalkGraph.gen, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have := hne c hc
    field_simp
    ring
  have hlow : M.tr (R * (F.unit * S.P t)) =
      ∑ c ∈ lowNbr Γ m a, Γ.D c / loop r q ^ (m + 2) / (u - Γ.val a c) := by
    rw [F.unit_mul_P, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨h1, h2⟩ := mem_lowNbr.mp hc
    have e : R * F.Y t c = (u - Γ.val a c)⁻¹ • F.Y t c := by
      rw [eq_inv_smul_iff₀ (hne c h1), ← mul_smul_comm]
      calc R * ((u - Γ.val a c) • F.Y t c) = R * ((u • 1 - (M.L (m + 1) : B)) * F.Y t c) := by
            rw [sub_mul, smul_mul_assoc, one_mul, F.L_mul_Y t c h1 h2, ← sub_smul]
        _ = F.Y t c := by rw [← mul_assoc, hR, one_mul]
    rw [IdealFrame.range, ← mul_assoc, e, smul_mul_assoc, map_smul, smul_eq_mul, ← IdealFrame.range,
      F.tr_range t hc, inv_mul_eq_div]
  show M.tr (R * (F.hecke * S.P t)) = _
  rw [IdealFrame.hecke, sub_mul, one_mul, mul_sub, map_sub, hall, hlow, sub_eq_iff_eq_add',
    sum_lowNbr_add_sum_upNbr]

/-- **Only the values at the eigenvalues count.** -/
theorem spectral_eq_zero (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    {h : ℂ[X]} (hh : ∀ b ∈ upNbr Γ m a, h.eval (Γ.val a b) = 0) : F.spectral t h = 0 := by
  refine M.nondegenerate (m + 2) _ (F.spectral_mem hx t h) fun c hc => ?_
  have hP := S.mem t le_rfl
  have hzero : ∀ {a' : Γ.V} (t' : Γ.Walk (m + 1) a') (g : ℂ[X]), a' = a →
      M.tr (F.spectral t' (h * g)) = 0 := by
    rintro a' t' g rfl
    rw [F.tr_spectral hx]
    exact Finset.sum_eq_zero fun b hb => by rw [eval_mul, hh b hb, zero_mul, mul_zero]
  refine M.level_induction_last (p := fun c => M.tr (c * F.spectral t h) = 0) ?_ ?_ ?_ ?_ ?_ hc
  · intro u hu v hv
    have huv := mul_mem hu hv
    obtain ⟨l, hl⟩ := S.exists_eq_smul_P t le_rfl _ huv
    rw [← F.spectral_mul_P t h, ← mul_assoc, M.tr_mul_comm, ← mul_assoc,
      ← F.P_mul_spectral hx hη t h, ← mul_assoc, hl, smul_mul_assoc, map_smul,
      F.P_mul_spectral hx hη, ← mul_one h, hzero t 1 rfl, smul_zero]
  · intro u hu v hv
    have hd : v * S.P t * u ∈ M.level (m + 1) := mul_mem (mul_mem hv hP) hu
    have hcomm : ∀ d ∈ M.level (m + 1),
        Commute (aeval (M.L (m + 1) : B) h * F.hecke) d := fun d hd =>
      (commute_aeval_L hη hd h).mul_left (F.commute_hecke hx (M.mem_level_of_le (Nat.le_succ _) hd))
    set H := aeval (M.L (m + 1) : B) h * F.hecke
    have e : M.tr (u * M.G m * v * F.spectral t h) = M.tr ((M.G m : B) * (v * S.P t * u) * H) := by
      rw [F.spectral_apply, ← mul_assoc _ F.hecke, (hcomm _ hP).eq, mul_assoc, mul_assoc,
        M.tr_mul_comm, mul_assoc, mul_assoc, mul_assoc, (hcomm u hu).eq]
      simp only [mul_assoc]
    rw [e, S.eq_sum le_rfl (v * S.P t * u), Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun w' _ => ?_
    obtain ⟨b, w⟩ := w
    obtain ⟨b', w'⟩ := w'
    simp only
    rcases eq_or_ne b a with rfl | hba
    swap
    · rw [← mul_assoc (S.P w), ← mul_assoc (S.P w), S.corner_ne w t le_rfl hba v hv]
      simp
    rcases eq_or_ne b b' with rfl | hbb
    swap
    · rw [S.corner_ne w w' le_rfl hbb _ hd]
      simp
    have hw := S.mem w le_rfl
    have hw' := S.mem w' le_rfl
    have e2 : M.tr ((M.G m : B) * (S.P w * (v * S.P t * u) * S.P w') * H) =
        M.tr (H * (S.P w' * M.G m * S.P w) * (v * S.P t * u)) := by
      rw [mul_assoc _ _ H, mul_assoc (S.P w * _), ← (hcomm _ hw').eq, ← mul_assoc,
        M.tr_mul_comm]
      simp only [mul_assoc]
    cases w with
    | @cons _ ν s _ h₁ =>
    cases w' with
    | @cons _ ν' s' _ h₁' =>
    have hm : m < m + 1 := Nat.lt_succ_self m
    by_cases hss : (⟨ν', s'⟩ : Σ a, Γ.Walk m a) = ⟨ν, s⟩
    swap
    · have e3 : S.P (.cons s' b h₁') * (M.G m : B) * S.P (.cons s b h₁) = 0 := by
        rw [← S.cons_mul s' b h₁' hm, ← S.mul_cons s b h₁ hm, mul_assoc _ (S.P s'),
          (M.commute_G_of_mem le_rfl (S.mem s' hm.le)).eq]
        simp only [mul_assoc]
        rw [← mul_assoc (S.P s') (S.P s), S.orth s' s hm.le hss]
        simp
      rw [e2, e3]
      simp
    cases hss
    obtain ⟨l, hl⟩ := S.exists_eq_smul_P (.cons s b h₁) le_rfl _ hd
    obtain ⟨g, hg⟩ := F.exists_spectral_eq_G hx hη s h₁
    set P := S.P (.cons s b h₁)
    have e4 : M.tr ((M.G m : B) * P * H) = M.tr (F.spectral (.cons s b h₁) (h * g)) := by
      conv_lhs => rw [show P = P * P from (S.mul_self _ le_rfl).symm]
      rw [← mul_assoc (M.G m : B), mul_assoc _ _ H, M.tr_mul_comm, ← (hcomm _ hw).eq,
        mul_assoc H, ← mul_assoc P, ← F.spectral_mul_aeval, ← hg, mul_assoc _ F.hecke]
    rw [hl, mul_smul_comm, smul_mul_assoc, map_smul, e4, hzero _ g rfl, smul_zero]
  · intro u hu v hv
    have hmem := M.mul_E_mul_mem_sandwich hu hv
    rw [← F.hecke_mul_spectral hx, ← mul_assoc,
      ← (F.commute_hecke hx (M.sandwich_le m hmem)).eq, F.hecke_mul_of_mem hmem, zero_mul, map_zero]
  · exact fun c d hc hd => by rw [add_mul, map_add, hc, hd, add_zero]
  · exact fun l c hc => by rw [smul_mul_assoc, map_smul, hc, smul_zero]

/-- Polynomials with the same values at the eigenvalues give the same element. -/
theorem spectral_congr (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    {g h : ℂ[X]} (hgh : ∀ b ∈ upNbr Γ m a, g.eval (Γ.val a b) = h.eval (Γ.val a b)) :
    F.spectral t g = F.spectral t h :=
  sub_eq_zero.mp ((map_sub _ _ _).symm.trans
    (F.spectral_eq_zero hx hη t fun b hb => by rw [eval_sub, hgh b hb, sub_self]))

/-! ### The spectral idempotents -/

open Classical in
/-- The spectral idempotent of a neighbour not reached at `m`. -/
noncomputable def upper {a : Γ.V} (t : Γ.Walk (m + 1) a) (b : Γ.V) : B :=
  F.spectral t (Lagrange.basis (upNbr Γ m a) (Γ.val a) b)

open Classical in
/-- A polynomial acts on a spectral idempotent by its value at the eigenvalue. -/
theorem spectral_mul_upper (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V}
    (t : Γ.Walk (m + 1) a) {b : Γ.V} (hb : b ∈ upNbr Γ m a) (h : ℂ[X]) :
    aeval (M.L (m + 1) : B) h * F.upper t b = h.eval (Γ.val a b) • F.upper t b := by
  rw [upper, F.spectral_mul_aeval, ← map_smul]
  refine F.spectral_congr hx hη t fun c hc => ?_
  rcases eq_or_ne c b with rfl | hcb
  · rw [eval_mul, eval_smul, smul_eq_mul]
  · rw [eval_mul, eval_smul, Lagrange.eval_basis_of_ne hcb.symm hc, mul_zero, smul_zero]

open Classical in
/-- The spectral idempotents of one walk add up to its part in the Hecke part. -/
theorem sum_upper (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) :
    ∑ b ∈ upNbr Γ m a, F.upper t b = F.hecke * S.P t := by
  simp only [upper]
  rw [← map_sum, ← F.spectral_one]
  refine F.spectral_congr hx hη t fun c hc => ?_
  rw [eval_finsetSum, eval_one, Finset.sum_eq_single c]
  · exact Lagrange.eval_basis_self (val_injOn_upNbr t) hc
  · exact fun b _ hbc => Lagrange.eval_basis_of_ne hbc hc
  · exact fun h => absurd hc h

open Classical in
/-- The spectral idempotents of one walk are orthogonal idempotents. -/
theorem upper_mul_upper (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    {b c : Γ.V} (hc : c ∈ upNbr Γ m a) :
    F.upper t b * F.upper t c = if b = c then F.upper t b else 0 := by
  simp only [upper]
  rw [F.spectral_mul hx hη, ← F.spectral_mul_aeval]
  refine (F.spectral_mul_upper hx hη t hc _).trans ?_
  rcases eq_or_ne b c with rfl | hbc
  · rw [if_pos rfl, Lagrange.eval_basis_self (val_injOn_upNbr t) hc, one_smul]
    rfl
  · rw [if_neg hbc, Lagrange.eval_basis_of_ne hbc hc, zero_smul]

/-- The spectral idempotents are idempotent. -/
theorem upper_mul_self (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    {b : Γ.V} (hb : b ∈ upNbr Γ m a) : F.upper t b * F.upper t b = F.upper t b :=
  (F.upper_mul_upper hx hη t hb).trans (by classical exact if_pos rfl)

/-- The Jucys–Murphy element of the step acts by its eigenvalue. -/
theorem L_mul_upper (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    {b : Γ.V} (hb : b ∈ upNbr Γ m a) :
    (M.L (m + 1) : B) * F.upper t b = Γ.val a b • F.upper t b := by
  simpa using F.spectral_mul_upper hx hη t hb X

open Classical in
/-- The trace of a spectral idempotent. -/
theorem tr_upper (hx : loop r q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) {b : Γ.V}
    (hb : b ∈ upNbr Γ m a) :
    M.tr (F.upper t b) = Γ.D b / loop r q ^ (m + 2) := by
  rw [upper, F.tr_spectral hx, Finset.sum_eq_single b]
  · rw [Lagrange.eval_basis_self (val_injOn_upNbr t) hb, mul_one]
  · exact fun c hc hcb => by rw [Lagrange.eval_basis_of_ne hcb.symm hc, mul_zero]
  · exact fun h => absurd hb h

/-- A spectral idempotent lies under the idempotent of its walk. -/
theorem P_mul_upper (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    (b : Γ.V) : S.P t * F.upper t b = F.upper t b :=
  F.P_mul_spectral hx hη t _

/-- The same on the other side. -/
theorem upper_mul_P {a : Γ.V} (t : Γ.Walk (m + 1) a) (b : Γ.V) :
    F.upper t b * S.P t = F.upper t b :=
  F.spectral_mul_P t _

/-- The Hecke part fixes the spectral idempotents. -/
theorem hecke_mul_upper (hx : loop r q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) (b : Γ.V) :
    F.hecke * F.upper t b = F.upper t b :=
  F.hecke_mul_spectral hx t _

/-- The spectral idempotents belong to the level of `m + 2` strands. -/
theorem upper_mem (hx : loop r q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) (b : Γ.V) :
    F.upper t b ∈ M.level (m + 2) :=
  F.spectral_mem hx t _

end IdealFrame

end MarkovModel

end BMW
