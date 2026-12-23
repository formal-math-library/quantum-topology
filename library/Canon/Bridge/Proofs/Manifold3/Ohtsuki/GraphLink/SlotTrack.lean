import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.Placing
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.TrackDeforms
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Bands
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.BlockClosure

/-!
# Three strands moving in a slot of time, the others pushed aside

Three strands at increasing positions run a motion carried to their positions by an increasing map
of the line, while the other strands step aside to the height `3`. Such a track deforms to the
track of a conjugate of a word on the first three strands: the three strands are brought to the
first three positions below the others, run the word there, and are taken back the same way.

## Main definitions

* `Canon.StrandSystem.IsTripleMotion`: the motions of the three strands.
* `Canon.StrandSystem.tripleTrack`: the track.

## Main results

* `Canon.StrandSystem.exists_word_deforms_tripleTrack`: the word.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.StrandSystem

open BraidWord (track)
open BraidGroup (toPerm ofWord)

variable {N : ℕ} {t : Fin 3 → Fin N} {F : Fin 3 → ℝ → ℝ × ℝ}

/-! ### Ramps -/

/-- A step up in the tenth of a unit of time after `k` tenths. -/
def rampUp (k : ℕ) (τ : ℝ) : ℝ := smoothTransition (10 * τ - k)

/-- A step down in the tenth of a unit of time that ends `k` tenths before the end. -/
def rampDown (k : ℕ) (τ : ℝ) : ℝ := smoothTransition (10 * (1 - τ) - k)

/-- The plateau between the two steps. -/
def plateau (k : ℕ) (τ : ℝ) : ℝ := rampUp k τ * rampDown k τ

/-- The rising ramp `k` vanishes up to the time `k/10`. -/
theorem rampUp_eq_zero {k : ℕ} {τ : ℝ} (h : 10 * τ ≤ k) : rampUp k τ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The rising ramp `k` is one from the time `(k + 1)/10`. -/
theorem rampUp_eq_one {k : ℕ} {τ : ℝ} (h : (k : ℝ) + 1 ≤ 10 * τ) : rampUp k τ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The falling ramp `k` vanishes from the time `(10 - k)/10`. -/
theorem rampDown_eq_zero {k : ℕ} {τ : ℝ} (h : 10 - (k : ℝ) ≤ 10 * τ) : rampDown k τ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The falling ramp `k` is one up to the time `(9 - k)/10`. -/
theorem rampDown_eq_one {k : ℕ} {τ : ℝ} (h : 10 * τ ≤ 9 - k) : rampDown k τ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- A plateau takes values in `[0, 1]`. -/
theorem plateau_mem (k : ℕ) (τ : ℝ) : plateau k τ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- The plateau `k` is one between the times `(k + 1)/10` and `(9 - k)/10`. -/
theorem plateau_eq_one {k : ℕ} {τ : ℝ} (h : (k : ℝ) + 1 ≤ 10 * τ) (h' : 10 * τ ≤ 9 - k) :
    plateau k τ = 1 := by rw [plateau, rampUp_eq_one h, rampDown_eq_one h', one_mul]

/-- The plateau `k` vanishes outside the times between `k/10` and `(10 - k)/10`. -/
theorem plateau_eq_zero {k : ℕ} {τ : ℝ} (h : 10 * τ ≤ k ∨ 10 - (k : ℝ) ≤ 10 * τ) :
    plateau k τ = 0 := by
  rcases h with h | h
  · rw [plateau, rampUp_eq_zero h, zero_mul]
  · rw [plateau, rampDown_eq_zero h, mul_zero]

/-- Where the next plateau is nonzero the plateau is one. -/
theorem plateau_succ_ne_zero {k : ℕ} {τ : ℝ} (h : plateau (k + 1) τ ≠ 0) : plateau k τ = 1 := by
  have h' := mt plateau_eq_zero h
  simp only [not_or, not_le, Nat.cast_add, Nat.cast_one] at h'
  exact plateau_eq_one h'.1.le (by linarith [h'.2])

/-- A plateau is smooth. -/
theorem contDiff_plateau (k : ℕ) : ContDiff ℝ ∞ (plateau k) := by
  unfold plateau rampUp rampDown
  fun_prop

/-! ### The track of the slot -/

/-- The motions of three points that keep below the height `3` and rest near the ends of the
unit of time. -/
structure IsTripleMotion (F : Fin 3 → ℝ → ℝ × ℝ) : Prop where
  contDiff : ∀ q, ContDiff ℝ ∞ (F q)
  rest : ∀ q τ, τ ≤ 1 / 10 ∨ 9 / 10 ≤ τ → F q τ = base q
  injective : ∀ τ, Injective fun q => F q τ
  snd_lt : ∀ q τ, (F q τ).2 < 3

open Classical in
/-- The strands at the positions `t` run the motion `F` carried to their positions, the others
step aside to the height `3`. -/
def tripleMotion (t : Fin 3 → Fin N) (F : Fin 3 → ℝ → ℝ × ℝ) (p : Fin N) (τ : ℝ) : ℝ × ℝ :=
  if h : ∃ q, t q = p then (spread t (F h.choose τ).1, (F h.choose τ).2)
  else ((p : ℝ) + 1, 3 * plateau 0 τ)

/-- The three strands run the motion spread to their positions. -/
theorem tripleMotion_apply (ht : Injective t) (q : Fin 3) (τ : ℝ) :
    tripleMotion t F (t q) τ = (spread t (F q τ).1, (F q τ).2) := by
  have h : ∃ q', t q' = t q := ⟨q, rfl⟩
  rw [tripleMotion, dif_pos h, ht h.choose_spec]

/-- Another strand keeps its position and steps aside to the height `3`. -/
theorem tripleMotion_of_ne {p : Fin N} (hp : ∀ q, t q ≠ p) (τ : ℝ) :
    tripleMotion t F p τ = ((p : ℝ) + 1, 3 * plateau 0 τ) :=
  dif_neg fun ⟨q, h⟩ => hp q h

variable {π : Equiv.Perm (Fin N)}

/-- The stages between the track of the slot, at `(0, 0)`, and its first form, at `(1, 1)`, the
strand `j` starting at the position `π j`. -/
def slotFamily (t : Fin 3 → Fin N) (π : Equiv.Perm (Fin N)) (F : Fin 3 → ℝ → ℝ × ℝ) (a c : ℝ)
    (j : Fin N) (τ : ℝ) : ℝ × ℝ :=
  if h : (j : ℕ) < 3 then
    ((1 - a * plateau 1 τ) * spread t (squashPoint a (F ⟨j, h⟩ τ)).1 +
      a * plateau 1 τ * (squashPoint a (F ⟨j, h⟩ τ)).1, (F ⟨j, h⟩ τ).2)
  else ((1 - a * plateau 1 τ) * ((π j : ℝ) + 1) + a * plateau 1 τ * ((j : ℝ) + 1),
    3 * (plateau 0 τ - c * plateau 2 τ))

/-- The permutation takes the first three positions to `t` and keeps the order of the others. -/
def IsPlacing (t : Fin 3 → Fin N) (π : Equiv.Perm (Fin N)) : Prop :=
  (∀ (j : Fin N) (h : (j : ℕ) < 3), π j = t ⟨j, h⟩) ∧
    ∀ i j : Fin N, 3 ≤ (i : ℕ) → i < j → π i < π j

/-- Three increasing positions have a placing permutation. -/
theorem exists_isPlacing (ht : StrictMono t) :
    ∃ π : Equiv.Perm (Fin N), IsPlacing t π := by
  obtain ⟨e, he, he'⟩ := exists_placing ht (three_le_of_injective ht.injective)
  exact ⟨e, fun j h => (congrArg e (Fin.ext rfl)).trans (he ⟨j, h⟩), he'⟩

namespace IsPlacing

variable (hπ : IsPlacing t π)
include hπ

/-- The later positions of a placing avoid the three chosen ones. -/
theorem ne_of_three_le (hN : 3 ≤ N) {j : Fin N} (hj : 3 ≤ (j : ℕ)) (q : Fin 3) : t q ≠ π j := by
  intro e
  have := congrArg Fin.val (π.injective ((hπ.1 (q.castLE hN) q.isLt).trans e))
  simp at this
  omega

/-- At the start the stages are the track of the slot. -/
theorem slotFamily_zero (ht : Injective t) (j : Fin N) (τ : ℝ) :
    slotFamily t π F 0 0 j τ = tripleMotion t F (π j) τ := by
  by_cases h : (j : ℕ) < 3
  · rw [slotFamily, dif_pos h, hπ.1 j h, tripleMotion_apply ht]
    simp [squashPoint_zero]
  · rw [slotFamily, dif_neg h,
      tripleMotion_of_ne (hπ.ne_of_three_le (three_le_of_injective ht) (not_lt.1 h))]
    simp

/-- Outside the unit of time everything rests. -/
theorem slotFamily_rest (hF : IsTripleMotion F) (a c : ℝ) (j : Fin N) {τ : ℝ}
    (h : τ ≤ 0 ∨ 1 ≤ τ) : slotFamily t π F a c j τ = base (π j) := by
  have hP : ∀ k : ℕ, plateau k τ = 0 := fun k => plateau_eq_zero (h.imp
    (fun h => by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    (fun h => by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  unfold slotFamily
  split_ifs with hj
  · rw [hF.rest _ _ (h.imp (fun h => by linarith) (fun h => by linarith)), squashPoint_base,
      hP, hπ.1 j hj, show (base (⟨j, hj⟩ : Fin 3)).1 = ((⟨j, hj⟩ : Fin 3) : ℝ) + 1 from rfl,
      spread_base]
    simp [base]
  · simp [hP, base]

/-- The stages are motions of distinct points. -/
theorem slotFamily_injective (ht : StrictMono t) (hF : IsTripleMotion F) {a c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1)
    (hc : c ≠ 0 → a = 1 ∧ ∀ q τ, τ ≤ 1 / 5 ∨ 4 / 5 ≤ τ → F q τ = base q) (τ : ℝ) :
    Injective fun j => slotFamily t π F a c j τ := by
  obtain ⟨hb₀, hb₁⟩ : 0 ≤ a * plateau 1 τ ∧ a * plateau 1 τ ≤ 1 :=
    ⟨mul_nonneg ha.1 (plateau_mem 1 τ).1,
      mul_le_one₀ ha.2 (plateau_mem 1 τ).1 (plateau_mem 1 τ).2⟩
  set b := a * plateau 1 τ with hb
  have hψ : StrictMono fun x : ℝ => (1 - b) * spread t x + b * x := fun x y hxy => by
    rcases hb₁.eq_or_lt with e | e
    · simpa [e] using hxy
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (strictMono_spread ht hxy)
        (sub_pos.2 e)) (mul_le_mul_of_nonneg_left hxy.le hb₀)
  have mono : ∀ i j : Fin N, 3 ≤ (i : ℕ) → i < j →
      (1 - b) * ((π i : ℝ) + 1) + b * ((i : ℝ) + 1) <
        (1 - b) * ((π j : ℝ) + 1) + b * ((j : ℝ) + 1) := fun i j hi hij => by
    have h₁ : ((π i : ℕ) : ℝ) < (π j : ℕ) := by exact_mod_cast hπ.2 i j hi hij
    have h₂ : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    rcases hb₁.eq_or_lt with e | e
    · rw [e]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h₁ (sub_pos.2 e), mul_le_mul_of_nonneg_left h₂.le hb₀]
  -- a chosen strand never meets one of the others
  have apart : ∀ i j : Fin N, (i : ℕ) < 3 → 3 ≤ (j : ℕ) →
      slotFamily t π F a c i τ ≠ slotFamily t π F a c j τ := by
    intro i j hi hj e
    rw [slotFamily, dif_pos hi, slotFamily, dif_neg (not_lt.2 hj), Prod.mk.injEq, ← hb] at e
    obtain ⟨ex, ey⟩ := e
    by_cases hrest : F ⟨i, hi⟩ τ = base (⟨i, hi⟩ : Fin 3)
    · have ey' : plateau 0 τ - c * plateau 2 τ = 0 := by
        rw [hrest] at ey
        simpa [base] using ey
      rw [hrest, squashPoint_base,
        show (base (⟨i, hi⟩ : Fin 3)).1 = ((⟨i, hi⟩ : Fin 3) : ℝ) + 1 from rfl, spread_base,
        ← hπ.1 i hi] at ex
      by_cases hb0 : b = 0
      · simp [hb0] at ex
        have := π.injective (Fin.ext ex)
        omega
      · have h0 : plateau 0 τ = 1 :=
          plateau_succ_ne_zero fun e => hb0 (by rw [hb, e, mul_zero])
        have hc0 : c ≠ 0 := fun e => by simp [e, h0] at ey'
        have h1 : plateau 1 τ = 1 :=
          plateau_succ_ne_zero fun e => by simp [e, h0] at ey'
        have hb1 : b = 1 := by rw [hb, (hc hc0).1, h1, one_mul]
        simp [hb1] at ex
        omega
    · have hτ : 1 / 10 < τ ∧ τ < 9 / 10 :=
        ⟨not_le.1 fun h => hrest (hF.rest _ _ (Or.inl h)),
          not_le.1 fun h => hrest (hF.rest _ _ (Or.inr h))⟩
      have h0 : plateau 0 τ = 1 :=
        plateau_eq_one (by push_cast; linarith [hτ.1]) (by push_cast; linarith [hτ.2])
      by_cases hc0 : c = 0
      · rw [hc0, h0] at ey
        linarith [hF.snd_lt ⟨i, hi⟩ τ]
      · obtain ⟨ha1, hrest'⟩ := hc hc0
        have hτ' : 1 / 5 < τ ∧ τ < 4 / 5 :=
          ⟨not_le.1 fun h => hrest (hrest' _ _ (Or.inl h)),
            not_le.1 fun h => hrest (hrest' _ _ (Or.inr h))⟩
        have h1 : plateau 1 τ = 1 :=
          plateau_eq_one (by push_cast; linarith [hτ'.1]) (by push_cast; linarith [hτ'.2])
        rw [show b = 1 by rw [hb, ha1, h1, one_mul], ha1] at ex
        have h4 := (squashPoint_one_mem (F ⟨i, hi⟩ τ)).2
        have hj' : (3 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
        linarith
  intro i j e
  by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (j : ℕ) < 3
  · simp only [slotFamily, dif_pos hi, dif_pos hj, Prod.mk.injEq, ← hb] at e
    have h := squashPoint_injective ha
      (Prod.ext (hψ.injective e.1) (by simpa [squashPoint] using e.2))
    exact Fin.ext (congrArg Fin.val (hF.injective τ h) :)
  · exact absurd e (apart i j hi (not_lt.1 hj))
  · exact absurd e.symm (apart j i hj (not_lt.1 hi))
  · simp only [slotFamily, dif_neg hi, dif_neg hj, Prod.mk.injEq, ← hb] at e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e.1 (mono i j (not_lt.1 hi) h).ne
    · exact h
    · exact absurd e.1 (mono j i (not_lt.1 hj) h).ne'

end IsPlacing

/-- A strand of the moving ones has smooth coordinates, and so has one of the others. -/
theorem contDiff_tripleMotion (ht : Injective t) (hF : ∀ q, ContDiff ℝ ∞ (F q)) (p : Fin N) :
    ContDiff ℝ ∞ (tripleMotion t F p) := by
  by_cases h : ∃ q, t q = p
  · obtain ⟨q, rfl⟩ := h
    rw [show tripleMotion t F (t q) = fun τ => (spread t (F q τ).1, (F q τ).2) from
      funext fun τ => tripleMotion_apply ht q τ]
    exact ((contDiff_spread t).comp (hF q).fst).prodMk (hF q).snd
  · rw [show tripleMotion t F p = fun τ => ((p : ℝ) + 1, 3 * plateau 0 τ) from
      funext fun τ => tripleMotion_of_ne (fun q e => h ⟨q, e⟩) τ]
    exact contDiff_const.prodMk (contDiff_const.mul (contDiff_plateau 0))

/-- Outside the unit of time the strands rest at their positions. -/
theorem tripleMotion_rest (ht : StrictMono t) (hF : IsTripleMotion F) (p : Fin N) {τ : ℝ}
    (h : τ ≤ 0 ∨ 1 ≤ τ) : tripleMotion t F p τ = base p := by
  obtain ⟨π, hπ⟩ := exists_isPlacing ht
  obtain ⟨j, rfl⟩ := π.surjective p
  rw [← hπ.slotFamily_zero ht.injective, hπ.slotFamily_rest hF 0 0 j h]

/-- The strands keep apart. -/
theorem tripleMotion_injective (ht : StrictMono t) (hF : IsTripleMotion F) (τ : ℝ) :
    Injective fun p => tripleMotion t F p τ := by
  obtain ⟨π, hπ⟩ := exists_isPlacing ht
  have h :=
    (hπ.slotFamily_injective ht hF (a := 0) (c := 0) (by simp) (fun h => absurd rfl h) τ).comp
    π.symm.injective
  exact fun p p' e => h (show slotFamily t π F 0 0 (π.symm p) τ =
    slotFamily t π F 0 0 (π.symm p') τ by
      simpa [hπ.slotFamily_zero ht.injective] using e)

/-- **The track of a slot.** -/
def tripleTrack (ht : StrictMono t) (hF : IsTripleMotion F) : Track N where
  perm := 1
  len := 1
  point := tripleMotion t F
  len_nonneg := zero_le_one
  contDiff := contDiff_tripleMotion ht.injective hF.contDiff
  injective := tripleMotion_injective ht hF
  before p _ h := tripleMotion_rest ht hF p (.inl h)
  after p _ h := by simpa using tripleMotion_rest ht hF p (.inr h)

end Canon.StrandSystem

end
