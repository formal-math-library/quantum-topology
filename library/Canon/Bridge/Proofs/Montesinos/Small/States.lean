/-
The bracket pair of a rational tangle at one plus a nilpotent, modulo eight.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Phase
import Mathlib.Data.ZMod.Basic

/-!
# The pair of a rational tangle at `1 + ε` modulo eight

Let a rational tangle have the fraction `p/q` and the phase `j` at the eighth root of unity.  At
`1 + ε` the constant terms of its two coefficients are determined by the parities of `p`, `q` and
`j`, and the derivatives modulo eight by `p`, `q` modulo four and `j` modulo eight.  Hence the
combination `a - 2 b` is `γ (1 + 3 τ ε)` modulo `4 γ`, where `τ = -j` when `4` does not divide
`q` and `τ = 2 - j` when it does.  Compared with the phase this tells a row from its mirror
image.

## Main results

* `Canon.RowBracket.four_dvd_sub_of_related_mirror`
* `Canon.RowBracket.not_related_mirror_of_not_four_dvd`
* `Canon.RowBracket.not_related_mirror_of_four_dvd`
-/

noncomputable section

namespace Canon

namespace RowBracket

open UnorientedVirtualTangleDiagram Complex
open TrivSqZeroExt (fst snd)

/-! ### Mirror images -/

/-- The mirror image of a row. -/
def negRow (ls : List (List ℤ)) : List (List ℤ) := ls.map fun l => l.map fun a => -a

/-- The continued fraction of the opposite number has the opposite entries. -/
theorem continuedFraction_neg (x : ℚ) :
    Diagram.continuedFraction (-x) = (Diagram.continuedFraction x).map fun a => -a := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Diagram.continuedFraction, h.le, not_le.2 h, List.map_map, Function.comp_def]
  · simp [Diagram.continuedFraction, Diagram.partialQuotients]
  · simp [Diagram.continuedFraction, h.le, not_le.2 h, List.map_map, Function.comp_def]

variable {R : Type*} [CommRing R] (A : Rˣ)

theorem bandPair_inv (z : ℤ) : bandPair A⁻¹ z = bandPair A (-z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [bandPair]
  have hb : decide (0 < -z) = !decide (0 < z) := by
    by_cases h : 0 < z <;> simp [h] <;> omega
  have hc : ∀ b, crossingPair A⁻¹ b = crossingPair A (!b) := fun b => by
    cases b <;> simp [crossingPair]
  have hl : loop A⁻¹ = loop A := by simp only [loop, inv_inv]; ring
  simp only [bandPair, Int.natAbs_neg, hb, hc, hl]

theorem rationalPair_inv (l : List ℤ) :
    rationalPair A⁻¹ l = rationalPair A (l.map fun a => -a) := by
  suffices h : ∀ b, rationalPairAux A⁻¹ b l = rationalPairAux A b (l.map fun a => -a) from h true
  have hl : loop A⁻¹ = loop A := by simp only [loop, inv_inv]; ring
  induction l with
  | nil => intro b; cases b <;> rfl
  | cons z l ih =>
    intro b
    cases b <;> simp only [rationalPairAux, List.map_cons, ih, bandPair_inv, hl]

/-- The value at `A⁻¹` is that of the mirror image at `A`. -/
theorem value_inv (ls : List (List ℤ)) : value A⁻¹ ls = value A (negRow ls) := by
  have hl : loop A⁻¹ = loop A := by simp only [loop, inv_inv]; ring
  have h : rowPair A⁻¹ ls = rowPair A (negRow ls) := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [rowPair, negRow, List.map_cons, List.foldr_cons, hl, rationalPair_inv] at ih ⊢
      rw [ih]
  rw [value, value, h, hl]

/-- The change of the sign of `ε`. -/
def negEps : DualNumber ℤ →+* DualNumber ℤ :=
  (TrivSqZeroExt.map (-(LinearMap.id (R := ℤ) (M := ℤ)))).toRingHom

theorem negEps_oneAdd : Units.map negEps.toMonoidHom (oneAdd ℤ) = (oneAdd ℤ)⁻¹ := by
  ext <;> simp [negEps, oneAdd]

/-- A row related to its mirror image has `τ + J ≡ 2` modulo four, `J` its phase, when its value
at `1 + ε` is `γ (1 + 3 τ ε)` modulo `4 γ`. -/
theorem four_dvd_sub_of_related_mirror {ls : List (List ℤ)} (h : Related ls (negRow ls)) {τ : ℤ}
    (hγ : fst (value (oneAdd ℤ) ls) ≠ 0)
    (hτ : 4 * fst (value (oneAdd ℤ) ls) ∣
      snd (value (oneAdd ℤ) ls) - 3 * τ * fst (value (oneAdd ℤ) ls))
    (hN : (rowFraction ls).1 ≠ 0) : (4 : ℤ) ∣ τ + rowPhase ls - 2 := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨u, -, hu⟩ := exists_neg_oneAdd_pow_three_zpow (S := ℤ) k
  have h := hk (oneAdd ℤ)
  rw [← value_inv, ← negEps_oneAdd, ← map_value, hu] at h
  have hf := congrArg fst h
  have hs := congrArg snd h
  simp [negEps, -Int.cast_mul] at hf hs
  obtain ⟨m, hm⟩ := hτ
  have hu1 : u = 1 := mul_right_cancel₀ hγ (by linear_combination -hf)
  subst hu1
  have h3 : 3 * k + 6 * τ + 8 * m = 0 := mul_right_cancel₀ hγ (by linear_combination -hs - 2 * hm)
  obtain ⟨i, hi⟩ : (8 : ℤ) ∣ k + 2 * τ := by omega
  have hz := hk zeta
  rw [← value_inv] at hz
  have hconj : Units.map (starRingEnd ℂ).toMonoidHom zeta = zeta⁻¹ := by
    refine Units.ext ?_
    have h1 := norm_zetaPow 1
    rw [zetaPow, zpow_one] at h1
    rw [Units.coe_map, Units.val_inv_eq_inv_val, inv_def, normSq_eq_norm_sq, h1]
    simp
  rw [← hconj, ← map_value, value_zeta, neg_zeta_pow_three, inv_zpow',
    show ((zeta ^ (-k) : ℂˣ) : ℂ) = zetaPow (-k) from rfl] at hz
  have hc : starRingEnd ℂ (zetaPow (rowPhase ls)) = zetaPow (-rowPhase ls) := by
    rw [zetaPow, zetaPow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀,
      show starRingEnd ℂ (zeta : ℂ) = ((zeta⁻¹ : ℂˣ) : ℂ) from congrArg Units.val hconj,
      Units.val_inv_eq_inv_val, inv_zpow']
  rw [map_mul, map_mul, conj_I, map_intCast, hc] at hz
  have key : zetaPow (-k) * zetaPow (rowPhase ls) = -zetaPow (-rowPhase ls) :=
    mul_right_cancel₀ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 hN))
      (by linear_combination -hz)
  have h8 : ∀ n : ℤ, zetaPow (n * 8) = 1 := fun n => by
    have h : zeta ^ (8 : ℤ) = 1 := Units.ext (by
      show zetaPow (4 + 4) = 1
      rw [zetaPow_add, zetaPow_four]; norm_num)
    rw [zetaPow, mul_comm, zpow_mul, h, one_zpow, Units.val_one]
  have e1 : zetaPow (2 * (τ + rowPhase ls)) = -1 := by
    rw [show 2 * (τ + rowPhase ls) = -k + rowPhase ls + rowPhase ls + i * 8 by omega, zetaPow_add,
      h8, mul_one, zetaPow_add, zetaPow_add, key, neg_mul, ← zetaPow_add, neg_add_cancel,
      zetaPow_zero]
  obtain ⟨n, r, hr, hn⟩ : ∃ n r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) ∧
      τ + rowPhase ls = 4 * n + r :=
    ⟨(τ + rowPhase ls) / 4, (τ + rowPhase ls) % 4, by omega, by omega⟩
  rw [hn, show 2 * (4 * n + r) = n * 8 + 2 * r by ring, zetaPow_add, h8, one_mul] at e1
  rcases hr with rfl | rfl | rfl | rfl
  · rw [show 2 * (0 : ℤ) = 0 from rfl, zetaPow_zero] at e1
    norm_num at e1
  · rw [show 2 * (1 : ℤ) = 2 from rfl, zetaPow_two] at e1
    simpa using congrArg re e1
  · exact ⟨n, by omega⟩
  · rw [show 2 * (3 : ℤ) = 4 + 2 from rfl, zetaPow_add, zetaPow_four, zetaPow_two] at e1
    simpa using congrArg re e1

/-! ### States -/

theorem fst_two : fst (2 : DualNumber ℤ) = 2 := by
  rw [show (2 : DualNumber ℤ) = ((2 : ℕ) : DualNumber ℤ) by norm_num, TrivSqZeroExt.fst_natCast]
  rfl

theorem snd_two : snd (2 : DualNumber ℤ) = 0 := by
  rw [show (2 : DualNumber ℤ) = ((2 : ℕ) : DualNumber ℤ) by norm_num, TrivSqZeroExt.snd_natCast]

/-- The constant terms of the pair of a tangle in the classes of `p`, `q` and `j`. -/
def constantState (p q : ZMod 4) (j : ZMod 8) : ℤ × ℤ :=
  let s : ℤ := if j.val % 2 = 0 then 1 else -1
  (if q.val % 2 = 0 then 0 else if p.val % 2 = 0 then s else -s,
    if p.val % 2 = 0 then 0 else if q.val % 2 = 0 then s else -s)

/-- The derivatives of the pair of a tangle modulo eight in the classes of `p`, `q` and `j`. -/
def derivativeState (p q : ZMod 4) (j : ZMod 8) : ZMod 8 × ZMod 8 :=
  let ab := constantState p q j
  (if q.val % 2 = 0 then (if q = 2 then 4 else 0)
    else -3 * j * ab.1 + 2 * ((q.val : ZMod 8) - 1) + (if p.val % 2 = 0 then 0 else 4),
    if p.val % 2 = 0 then (if p = 2 then 4 else 0)
    else -3 * j * ab.2 + 2 * ab.2 + 2 * ((p.val : ZMod 8) - 1) +
      (if q.val % 2 = 0 then 0 else 4))

/-- The constant terms of a product of pairs at `1 + ε`. -/
def constantMul (v w : ℤ × ℤ) : ℤ × ℤ :=
  (v.1 * w.1, v.1 * w.2 + v.2 * w.1 - 2 * (v.2 * w.2))

/-- The derivatives of a product of pairs at `1 + ε` modulo eight. -/
def derivativeMul (v : ℤ × ℤ) (v' : ZMod 8 × ZMod 8) (w : ℤ × ℤ) (w' : ZMod 8 × ZMod 8) :
    ZMod 8 × ZMod 8 :=
  (v.1 * w'.1 + v'.1 * w.1, v.1 * w'.2 + v'.1 * w.2 + (v.2 * w'.1 + v'.2 * w.1) -
    2 * (v.2 * w'.2 + v'.2 * w.2))

/-- The constant terms of a band. -/
def constantBand (z : ZMod 8) : ℤ × ℤ := (1, if z.val % 2 = 0 then 0 else 1)

/-- The derivatives of a band. -/
def derivativeBand (z : ZMod 8) : ZMod 8 × ZMod 8 := (-z, if z.val % 2 = 0 then -2 * z else z)

/-- The class modulo four. -/
def mod4 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by norm_num) (ZMod 4)

theorem step_horizontal : ∀ (p q : ZMod 4) (j z : ZMod 8), (p.val % 2 = 1 ∨ q.val % 2 = 1) →
    constantMul (constantState p q j) (constantBand z) =
        constantState (p + mod4 z * q) q (j - z) ∧
      derivativeMul (constantState p q j) (derivativeState p q j) (constantBand z)
          (derivativeBand z) = derivativeState (p + mod4 z * q) q (j - z) ∧
      ((p + mod4 z * q).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

theorem step_vertical : ∀ (p q : ZMod 4) (j z : ZMod 8), (p.val % 2 = 1 ∨ q.val % 2 = 1) →
    (constantMul (constantState p q j).swap (constantBand (-z))).swap =
        constantState p (q + mod4 z * p) (j + z) ∧
      (derivativeMul (constantState p q j).swap (derivativeState p q j).swap (constantBand (-z))
          (derivativeBand (-z))).swap = derivativeState p (q + mod4 z * p) (j + z) ∧
      (p.val % 2 = 1 ∨ (q + mod4 z * p).val % 2 = 1) := by
  decide +kernel

theorem combination_state : ∀ (p q : ZMod 4) (j : ZMod 8), (p.val % 2 = 1 ∨ q.val % 2 = 1) →
    let c := (constantState p q j).1 - 2 * (constantState p q j).2
    let x := (derivativeState p q j).1 - 2 * (derivativeState p q j).2 -
      3 * ((if q = 0 then 2 else 0) - j) * (c : ZMod 8)
    (c.natAbs = 1 ∧ 2 * x = 0) ∨ (c.natAbs = 2 ∧ x = 0) := by
  decide +kernel

/-- The pair has the state of the classes of `p`, `q` and `j`. -/
def HasState (v : DualNumber ℤ × DualNumber ℤ) (p q : ℤ) (j : ℤ) : Prop :=
  (fst v.1, fst v.2) = constantState p q j ∧
    (((snd v.1 : ℤ) : ZMod 8), ((snd v.2 : ℤ) : ZMod 8)) = derivativeState p q j ∧
    ((p : ZMod 4).val % 2 = 1 ∨ (q : ZMod 4).val % 2 = 1)

theorem constant_combMul (v w : DualNumber ℤ × DualNumber ℤ) :
    (fst (combMul (loop (oneAdd ℤ)) v w).1, fst (combMul (loop (oneAdd ℤ)) v w).2) =
      constantMul (fst v.1, fst v.2) (fst w.1, fst w.2) ∧
    (((snd (combMul (loop (oneAdd ℤ)) v w).1 : ℤ) : ZMod 8),
        ((snd (combMul (loop (oneAdd ℤ)) v w).2 : ℤ) : ZMod 8)) =
      derivativeMul (fst v.1, fst v.2) (((snd v.1 : ℤ) : ZMod 8), ((snd v.2 : ℤ) : ZMod 8))
        (fst w.1, fst w.2) (((snd w.1 : ℤ) : ZMod 8), ((snd w.2 : ℤ) : ZMod 8)) := by
  simp only [loop_oneAdd, combMul, constantMul, derivativeMul, Prod.mk.injEq]
  refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩ <;> simp [fst_two, snd_two] <;>
    ring

theorem state_bandPair (z : ℤ) :
    (fst (bandPair (oneAdd ℤ) z).1, fst (bandPair (oneAdd ℤ) z).2) = constantBand z ∧
      (((snd (bandPair (oneAdd ℤ) z).1 : ℤ) : ZMod 8),
        ((snd (bandPair (oneAdd ℤ) z).2 : ℤ) : ZMod 8)) =
        derivativeBand z := by
  have cp : ∀ b : Bool, (fst (crossingPair (oneAdd ℤ) b).1, fst (crossingPair (oneAdd ℤ) b).2) =
      constantBand (if b then 1 else -1) ∧
      (((snd (crossingPair (oneAdd ℤ) b).1 : ℤ) : ZMod 8),
        ((snd (crossingPair (oneAdd ℤ) b).2 : ℤ) : ZMod 8)) =
        derivativeBand (if b then 1 else -1) := fun b => by
    cases b <;> simp [crossingPair, coe_oneAdd, coe_oneAdd_inv] <;> decide
  have step : ∀ x y : ZMod 8, y = 1 ∨ y = -1 →
      constantMul (constantBand x) (constantBand y) = constantBand (x + y) ∧
        derivativeMul (constantBand x) (derivativeBand x) (constantBand y) (derivativeBand y) =
          derivativeBand (x + y) := by
    decide +kernel
  have key : ∀ (b : Bool) (k : ℕ),
      let v := (fun v => combMul (loop (oneAdd ℤ)) v (crossingPair (oneAdd ℤ) b))^[k] (1, 0)
      (fst v.1, fst v.2) = constantBand ((if b then 1 else -1) * k) ∧
        (((snd v.1 : ℤ) : ZMod 8), ((snd v.2 : ℤ) : ZMod 8)) =
          derivativeBand ((if b then 1 else -1) * k) := by
    intro b k
    induction k with
    | zero => simp [constantBand, derivativeBand]
    | succ k ih =>
      simp only [Function.iterate_succ_apply', Nat.cast_succ, mul_add, mul_one]
      obtain ⟨h₁, h₂⟩ := constant_combMul
        ((fun v => combMul (loop (oneAdd ℤ)) v (crossingPair (oneAdd ℤ) b))^[k] (1, 0))
        (crossingPair (oneAdd ℤ) b)
      rw [h₁, h₂, ih.1, ih.2, (cp b).1, (cp b).2]
      exact step _ _ (by cases b <;> simp)
  have hz : (if decide (0 < z) then 1 else -1 : ZMod 8) * (z.natAbs : ZMod 8) = (z : ZMod 8) := by
    have h : (if decide (0 < z) then (1 : ℤ) else -1) * z.natAbs = z := by
      by_cases h : 0 < z <;> simp only [h, decide_true, decide_false, if_true, if_false,
        Bool.false_eq_true] <;> omega
    conv_rhs => rw [← h, Int.cast_mul, Int.cast_natCast,
      apply_ite (Int.cast : ℤ → ZMod 8), Int.cast_one, Int.cast_neg, Int.cast_one]
  have h := key (decide (0 < z)) z.natAbs
  simp only [hz] at h
  exact h

/-- The state of a rational tangle. -/
theorem state_rationalPair (l : List ℤ) :
    HasState (rationalPair (oneAdd ℤ) l) (Diagram.fraction l).1 (Diagram.fraction l).2
      (phase true l) := by
  suffices h : HasState (rationalPairAux (oneAdd ℤ) true l) (Diagram.fraction l).1
      (Diagram.fraction l).2 (phase true l) ∧
    HasState (rationalPairAux (oneAdd ℤ) false l) (Diagram.fraction l).2 (Diagram.fraction l).1
      (phase false l) from h.1
  induction l with
  | nil => simp [HasState, rationalPairAux, Diagram.fraction, phase]; decide
  | cons a l ih =>
    obtain ⟨ht, hf⟩ := ih
    have hm : (mod4 (a : ZMod 8)) = (a : ZMod 4) := map_intCast _ _
    constructor
    · obtain ⟨h₁, h₂, hp⟩ := hf
      obtain ⟨c₁, c₂⟩ := constant_combMul (rationalPairAux (oneAdd ℤ) false l)
        (bandPair (oneAdd ℤ) a)
      obtain ⟨s₁, s₂, s₃⟩ := step_horizontal _ _ (phase false l : ZMod 8) (a : ZMod 8) hp
      simp only [HasState, rationalPairAux, c₁, c₂, h₁, h₂, (state_bandPair a).1,
        (state_bandPair a).2, s₁, s₂, hm, Diagram.fraction, phase]
      rw [hm] at s₃
      push_cast
      rw [add_comm ((a : ZMod 4) * _)]
      exact ⟨rfl, rfl, s₃⟩
    · obtain ⟨h₁, h₂, hp⟩ := ht
      obtain ⟨c₁, c₂⟩ := constant_combMul (rationalPairAux (oneAdd ℤ) true l).swap
        (bandPair (oneAdd ℤ) (-a))
      obtain ⟨s₁, s₂, s₃⟩ := step_vertical _ _ (phase true l : ZMod 8) (a : ZMod 8) hp
      have e : ∀ {α β : Type} (v : α × α) (f : α → β), (f v.2, f v.1) = (f v.1, f v.2).swap :=
        fun _ _ => rfl
      simp only [HasState, rationalPairAux, Prod.fst_swap, Prod.snd_swap]
      rw [e _ fst, c₁, e _ fun x => ((snd x : ℤ) : ZMod 8), c₂]
      simp only [Prod.fst_swap, Prod.snd_swap, (state_bandPair (-a)).1, (state_bandPair (-a)).2]
      rw [e _ fst, e _ fun x => ((snd x : ℤ) : ZMod 8), h₁, h₂, Int.cast_neg, s₁, s₂, hm]
      rw [hm] at s₃
      simp only [Diagram.fraction, phase]
      push_cast
      rw [add_comm ((a : ZMod 4) * _)]
      exact ⟨rfl, rfl, s₃⟩

/-- The combination `a - 2 b` of a rational tangle is `γ (1 + 3 τ ε)` modulo `4 γ`. -/
theorem dual_combination (l : List ℤ) :
    let v := rationalPair (oneAdd ℤ) l
    let γ := fst v.1 - 2 * fst v.2
    γ ≠ 0 ∧ 4 * γ ∣ snd v.1 - 2 * snd v.2 -
      3 * ((if 4 ∣ (Diagram.fraction l).2 then 2 else 0) - phase true l) * γ := by
  obtain ⟨h₁, h₂, hp⟩ := state_rationalPair l
  intro v γ
  obtain ⟨a1, a2⟩ := Prod.ext_iff.1 h₁
  obtain ⟨d1, d2⟩ := Prod.ext_iff.1 h₂
  simp only at a1 a2 d1 d2
  have hq : ((4 : ℤ) ∣ (Diagram.fraction l).2) ↔ ((Diagram.fraction l).2 : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).symm
  have := combination_state _ _ (phase true l : ZMod 8) hp
  simp only [← a1, ← a2, ← d1, ← d2, ← hq] at this
  set x : ℤ := snd v.1 - 2 * snd v.2 -
    3 * ((if 4 ∣ (Diagram.fraction l).2 then 2 else 0) - phase true l) * γ with hx
  have hc : (x : ZMod 8) = ((snd v.1 : ℤ) : ZMod 8) - 2 * ((snd v.2 : ℤ) : ZMod 8) -
      3 * ((if 4 ∣ (Diagram.fraction l).2 then 2 else 0) - (phase true l : ZMod 8)) *
        (γ : ZMod 8) := by
    rw [hx]
    split_ifs <;> push_cast <;> rfl
  rcases this with ⟨hn, h⟩ | ⟨hn, h⟩
  · refine ⟨fun h0 => by simp [γ, v] at h0; omega, ?_⟩
    rw [← hc] at h
    have : (8 : ℤ) ∣ 2 * x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 (by push_cast; exact h)
    obtain h' | h' := Int.natAbs_eq_iff.1 hn <;> rw [show γ = _ from h'] <;> norm_num <;> omega
  · refine ⟨fun h0 => by simp [γ, v] at h0; omega, ?_⟩
    rw [← hc] at h
    have : (8 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 h
    obtain h' | h' := Int.natAbs_eq_iff.1 hn <;> rw [show γ = _ from h'] <;> norm_num <;> omega

/-! ### Two halves and a tangle -/

/-- The row of a tangle, a half, a negative half and a trivial band is not related to its mirror
image unless four divides the denominator. -/
theorem not_related_mirror_of_not_four_dvd {l : List ℤ} (hp : (Diagram.fraction l).1 ≠ 0)
    (hq : ¬(4 : ℤ) ∣ (Diagram.fraction l).2) :
    ¬Related [l, [0, 2], [0, -2], [0]] (negRow [l, [0, 2], [0, -2], [0]]) := by
  intro h
  obtain ⟨hγ, hd⟩ := dual_combination l
  have hv : value (oneAdd ℤ) [l, [0, 2], [0, -2], [0]] =
      -2 * ((rationalPair (oneAdd ℤ) l).1 - 2 * (rationalPair (oneAdd ℤ) l).2) := by
    have h2 : rowPair (oneAdd ℤ) [[0, 2], [0, -2], [0]] = (0, -2) := by
      refine Prod.ext ?_ ?_ <;> refine TrivSqZeroExt.ext ?_ ?_ <;>
        simp [rowPair, rationalPair, rationalPairAux, bandPair, combMul, crossingPair,
          loop_oneAdd, coe_oneAdd, coe_oneAdd_inv, fst_two, snd_two]
    show loop _ * (combMul _ _ (rowPair (oneAdd ℤ) [[0, 2], [0, -2], [0]])).1 +
      (combMul _ _ (rowPair (oneAdd ℤ) [[0, 2], [0, -2], [0]])).2 = _
    rw [h2, combMul, loop_oneAdd]
    ring
  simp only [if_neg hq] at hd
  have := four_dvd_sub_of_related_mirror h (τ := -phase true l)
    (by rw [hv]; simpa [fst_two] using hγ)
    (by
      rw [hv]
      simp [fst_two, snd_two]
      obtain ⟨m, hm⟩ := hd
      exact ⟨-m, by linear_combination -2 * hm⟩)
    (by simpa [rowFraction, Diagram.fraction] using hp)
  simp [rowPhase, phase] at this

/-- The row of a tangle and the tangle `∞` is not related to its mirror image when four divides
the denominator. -/
theorem not_related_mirror_of_four_dvd {l : List ℤ} (hq0 : (Diagram.fraction l).2 ≠ 0)
    (hq : (4 : ℤ) ∣ (Diagram.fraction l).2) : ¬Related [l, []] (negRow [l, []]) := by
  intro h
  obtain ⟨hγ, hd⟩ := dual_combination l
  have hv : value (oneAdd ℤ) [l, []] =
      (rationalPair (oneAdd ℤ) l).1 - 2 * (rationalPair (oneAdd ℤ) l).2 := by
    simp only [value, rowPair, List.foldr_cons, List.foldr_nil, combMul, loop_oneAdd]
    simp [rationalPair, rationalPairAux]
    ring
  simp only [if_pos hq] at hd
  have := four_dvd_sub_of_related_mirror h (τ := 2 - phase true l)
    (by rw [hv]; simpa [fst_two] using hγ)
    (by rw [hv]; simpa [fst_two, snd_two] using hd)
    (by simpa [rowFraction, Diagram.fraction] using hq0)
  simp [rowPhase, phase] at this
  omega

end RowBracket

end Canon
