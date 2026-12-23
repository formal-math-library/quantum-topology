/-
Words that turn the same way at every step have no crossing classes.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.PeriodicClasses
import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve

/-!
# Turning words

A reduced word either turns the same way at every step, and then its product is conjugate to a
power of the loop round the puncture, or its product has an axis.  The two sides at the ends of an
arc of a turning word are next to one another, so such an arc separates no two other sides, and the
free ends at the start and at the end of a run lie to different sides.  So the pairing of a turning
word with any word only has its periodic part.

## Main definitions

* `BorderedFloer.CurvePairing.IsTurning`: words with one turn at every step.

## Main statements

* `BorderedFloer.CurvePairing.isTurning_or_nonempty_axis`: the dichotomy.
* `BorderedFloer.CurvePairing.finrank_morphismHomology_of_isTurning`: the pairing with a turning
  word.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurvePosition CurveUniqueness PuncturedTorus

variable {k k' : ℕ} {r r' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

/-- All steps turn to one side. -/
def IsTurning {k : ℕ} (w : Fin (k + 1) → ZMod 4) : Prop :=
  ∃ ε : ZMod 4, (ε = 1 ∨ ε = -1) ∧ ∀ i, w (i + 1) = w i + ε

/-- The word that runs `m + 1` times round one square, starting with the direction `b`. -/
def squareLoop (b ε : ZMod 4) (m : ℕ) (i : Fin (4 * m + 3 + 1)) : ZMod 4 :=
  b + ε * (i : ℕ)

/-- The letters of the loops round a square, for all times. -/
theorem squareLoop_stepIdx (b ε : ZMod 4) (m : ℕ) (n : ℤ) :
    squareLoop b ε m (stepIdx (4 * m + 3) n) = b + ε * (n : ZMod 4) := by
  have h0 := eq_stepIdx_add (4 * m + 3) n
  generalize n / (((4 * m + 3 : ℕ) : ℤ) + 1) = q at h0
  have h := congrArg (fun z : ℤ => (z : ZMod 4)) h0
  have h4 : (4 : ZMod 4) = 0 := by decide
  push_cast at h
  rw [squareLoop, h]
  linear_combination (-ε * (q : ZMod 4) * (m + 1)) * h4

/-- A loop round a square turns at every step. -/
theorem squareLoop_add_one (b ε : ZMod 4) (m : ℕ) (i : Fin (4 * m + 3 + 1)) :
    squareLoop b ε m (i + 1) = squareLoop b ε m i + ε := by
  rw [← stepIdx_val i, ← stepIdx_add_one, squareLoop_stepIdx, squareLoop_stepIdx]
  push_cast
  ring

/-- The loops round a square are reduced. -/
theorem isReducedWord_squareLoop {b ε : ZMod 4} (hε : ε = 1 ∨ ε = -1) (m : ℕ) :
    IsReducedWord (squareLoop b ε m) := by
  intro i
  rw [squareLoop_add_one]
  rcases hε with rfl | rfl <;>
    · generalize squareLoop b _ m i = d
      revert d
      decide

/-- The product of the loops round a square is a power of one of them. -/
theorem periodWord_squareLoop (b ε : ZMod 4) (m : ℕ) :
    periodWord (squareLoop b ε m) =
      FreeGroup.mk [dirLetter b, dirLetter (b + ε), dirLetter (b + 2 * ε),
        dirLetter (b + 3 * ε)] ^ (m + 1) := by
  have h0 : vertex (squareLoop b ε m) 0 = 1 := by
    simp [vertex, ← FreeGroup.one_eq_mk]
  have h4 : (4 : ZMod 4) = 0 := by decide
  have key : ∀ q : ℕ, vertex (squareLoop b ε m) (4 * (q : ℤ)) =
      FreeGroup.mk [dirLetter b, dirLetter (b + ε), dirLetter (b + 2 * ε),
        dirLetter (b + 3 * ε)] ^ q := by
    intro q
    induction q with
    | zero => simpa using h0
    | succ q ih =>
      have hseg := inv_vertex_mul_vertex (w := squareLoop b ε m) (4 * (q : ℤ)) 4
      rw [inv_mul_eq_iff_eq_mul, ih] at hseg
      rw [show (4 : ℤ) * (q + 1 : ℕ) = 4 * q + (4 : ℕ) by push_cast; ring, hseg, pow_succ]
      congr 2
      simp only [segment, squareLoop_stepIdx, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
        Fin.val_succ]
      push_cast
      simp only [h4, zero_mul, zero_add]
      simp [mul_comm ε]
  have h := vertex_add_period (w := squareLoop b ε m) 0
  rw [h0, mul_one, zero_add] at h
  rw [← h, ← key]
  congr 1

/-- A word conjugate to loops round a square turns at every step. -/
theorem isTurning_of_isConj_squareLoop (hw : IsReducedWord w) {b ε : ZMod 4}
    (hε : ε = 1 ∨ ε = -1) (m : ℕ) (h : IsConj (periodWord w) (periodWord (squareLoop b ε m))) :
    IsTurning w := by
  obtain ⟨e, s, hs⟩ := exists_rotation_of_isFreelyHomotopic (isReducedWord_squareLoop hε m) hw
    ((isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_wordCurve (squareLoop b ε m))
      (isClosedCurve_wordCurve w)).2 (by
      rw [holonomy_wordCurve, holonomy_wordCurve, ConjClasses.mk_eq_mk_iff_isConj]
      exact h.symm))
  subst e
  refine ⟨ε, hε, fun i => ?_⟩
  have h1 := hs (i + 1)
  have h2 := hs i
  simp only [Fin.cast_refl, id_eq] at h1 h2
  rw [h1, h2, add_right_comm, squareLoop_add_one]

/-- The product of the letters of a reduced word is not trivial. -/
theorem periodWord_ne_one (hw : IsReducedWord w) : periodWord w ≠ 1 := by
  intro h
  have e := vertex_add_period (w := w) 0
  rw [h, one_mul, zero_add] at e
  have := vertex_injective hw e
  omega

/-- A reduced word turns at every step or has an axis. -/
theorem isTurning_or_nonempty_axis (hw : IsReducedWord w) :
    IsTurning w ∨ Nonempty (Axis (periodWord w)) := by
  have hne := periodWord_ne_one hw
  obtain ⟨N, hN0, hN, hfix⟩ := exists_integral_fix hne
  rcases lt_trichotomy (form N N) 0 with h | h | h
  · exact Or.inr (nonempty_axis_of_spacelike hne hN hfix h)
  · left
    obtain ⟨N, hN, hfix, hnull, hpos⟩ : ∃ N, IsIntegral N ∧ boost (periodWord w) N = N ∧
        form N N = 0 ∧ 0 < N.1 := by
      rcases lt_trichotomy N.1 0 with h1 | h1 | h1
      · obtain ⟨a, b, c, hc⟩ := hN
        exact ⟨-N, ⟨-a, -b, -c, by simp [hc]⟩, by rw [map_neg, hfix],
          by rw [← h]; simp [form], by simpa using h1⟩
      · refine absurd (Prod.ext h1 (Prod.ext ?_ ?_)) hN0 <;>
        · simp only [form, h1] at h
          exact mul_self_eq_zero.1
            (by nlinarith [mul_self_nonneg N.2.1, mul_self_nonneg N.2.2])
      · exact ⟨N, hN, hfix, h, h1⟩
    obtain ⟨g, r, hr, hNg⟩ := exists_boost_corner hN hpos hnull
    obtain ⟨n, hn⟩ := eq_zpow_of_fix_corner (g⁻¹ * periodWord w * g) (by
      rw [boost_mul_apply, boost_mul_apply]
      refine smul_right_injective Space hr.ne' ?_
      simp only
      rw [← map_smul, ← map_smul, ← hNg, hfix, hNg, map_smul, boost_inv_boost])
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [zpow_zero] at hn
      exact hne (by simpa [mul_assoc] using congrArg (fun x => g * x * g⁻¹) hn)
    have hconj : IsConj (periodWord w) (commutator₀ ^ n) :=
      isConj_iff.2 ⟨g⁻¹, by rw [inv_inv, hn]⟩
    rcases n with m | m
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn0 : m ≠ 0)
      refine isTurning_of_isConj_squareLoop hw (b := 3) (Or.inr rfl) m ?_
      rw [periodWord_squareLoop]
      rw [Int.ofNat_eq_natCast, zpow_natCast] at hconj
      exact hconj
    · refine isTurning_of_isConj_squareLoop hw (b := 2) (Or.inl rfl) m ?_
      rw [periodWord_squareLoop]
      rw [zpow_negSucc, ← inv_pow] at hconj
      exact hconj
  · exfalso
    rcases lt_trichotomy N.1 0 with h1 | h1 | h1
    · refine not_timelike_of_fix hne (v := -N) (by rw [map_neg, hfix]) ⟨by simpa using h1, ?_⟩
      have : form (-N) (-N) = form N N := by simp [form]
      linarith
    · simp only [form, h1] at h
      nlinarith
    · exact not_timelike_of_fix hne hfix ⟨h1, h⟩

variable (hw : IsReducedWord w) (hw' : IsReducedWord w') (Φ : GL (Fin r) (ZMod 2))
  (Φ' : GL (Fin r') (ZMod 2))

/-- The arcs of a turning word join neighbouring sides, with one turn. -/
theorem side_across_of_isTurning (h : IsTurning w) :
    ∃ δ : Fin 4, (δ = 1 ∨ δ = 3) ∧ ∀ z : Fin (k + 1) × Bool,
      (wordSystem w hw Φ).side ((wordSystem w hw Φ).across z) =
        if z.2 then (wordSystem w hw Φ).side z + δ else (wordSystem w hw Φ).side z - δ := by
  obtain ⟨ε, hε, hstep⟩ := h
  have key : ∀ d e : ZMod 4, e = 1 ∨ e = -1 →
      outSide (d + e) = inSide d + (if e = 1 then 3 else 1) := by decide
  refine ⟨if ε = 1 then 3 else 1, by split_ifs <;> simp, ?_⟩
  rintro ⟨i, _ | _⟩
  · rw [across_wordSystem_false]
    show inSide (w (i - 1)) = outSide (w i) - _
    rw [eq_sub_iff_add_eq, ← key _ _ hε, ← hstep, sub_add_cancel]
  · rw [across_wordSystem_true]
    show outSide (w (i + 1)) = inSide (w i) + _
    rw [hstep, key _ _ hε]

/-- The ends of an arc of a turning word are on neighbouring sides. -/
theorem side_endpoint_of_isTurning (h : IsTurning w) (p : Fin (k + 1)) :
    (wordSystem w hw Φ).side ((wordSystem w hw Φ).endpoint (p, true)) -
        (wordSystem w hw Φ).side ((wordSystem w hw Φ).endpoint (p, false)) ∈
      ({1, 3} : Finset (Fin 4)) := by
  obtain ⟨δ, hδ, hacross⟩ := side_across_of_isTurning hw Φ h
  have e := hacross ((wordSystem w hw Φ).endpoint (p, false))
  rw [ArcSystem.across, Equiv.symm_apply_apply, Bool.not_false] at e
  rw [e]
  rcases hδ with rfl | rfl <;> split_ifs <;>
    · generalize (wordSystem w hw Φ).side ((wordSystem w hw Φ).endpoint (p, false)) = s
      revert s
      decide

/-- A turning word has no pairs of crossing arcs with another word. -/
theorem isEmpty_crossingPair (h : IsTurning w ∨ IsTurning w') :
    IsEmpty ((wordSystem w hw Φ).CrossingPair (wordSystem w' hw' Φ')) := by
  set B := wordSystem w hw Φ
  set B' := wordSystem w' hw' Φ'
  refine ⟨fun P => ?_⟩
  obtain ⟨⟨p, q⟩, hP, hne⟩ := P
  have hcl := (B.hasClass_iff_alternate B' hne).1 hP
  have key : ∀ a e c d : Fin 4, (e - a ∈ ({1, 3} : Finset (Fin 4)) ∨
      d - c ∈ ({1, 3} : Finset (Fin 4))) → c ≠ d → a ≠ c → a ≠ d → e ≠ c → e ≠ d →
      ¬ (c - a < e - a ↔ ¬ d - a < e - a) := by decide
  exact key _ _ _ _
    (h.imp (fun h => side_endpoint_of_isTurning hw Φ h p)
      fun h => side_endpoint_of_isTurning hw' Φ' h q)
    (B'.side_lt q).ne (hne (false, false)) (hne (false, true)) (hne (true, false))
    (hne (true, true)) hcl

/-- The classes at the two ends of a run differ when one of the words turns. -/
theorem isEmpty_linkedStart (h : IsTurning w ∨ IsTurning w') :
    IsEmpty ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).LinkedStart := by
  set B := wordSystem w hw Φ
  set B' := wordSystem w' hw' Φ'
  set R := B.runSystem B'
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨i, j, b⟩, hm, hs, hlink⟩ := x
  have hc : ¬ R.IsCyclic (i, j, b) := R.not_isCyclic_of_start hs
  obtain ⟨h₁, h₂⟩ := R.ahead_spec hm hc
  set T := R.ahead (i, j, b)
  have hm₁ := h₁ T le_rfl
  rw [Function.iterate_succ_apply'] at h₂
  obtain ⟨i', j', hlast⟩ : ∃ i' j', R.step^[T] (i, j, b) = (i', j', b) := by
    have := iterate_shift_stepIdx hw hw' Φ Φ' (i : ℕ) (j : ℕ) b T
    rw [stepIdx_val, stepIdx_val] at this
    exact ⟨_, _, this⟩
  rw [hlast] at hm₁ h₂
  rw [RunSystem.last, hlast, B.zeroStart_runSystem_iff B' hm hs,
    B.zeroEnd_runSystem_iff B' hm₁ h₂, (B.matched_iff_behind B' _).1 hm,
    show B.side (i', true) = B'.side (j', b) from hm₁] at hlink
  have hu : B.side (B.across (i, false)) ≠ B'.side (B'.across (j, !b)) := fun e =>
    hs ((B.matched_shift_symm_iff B' (i, j, b)).2 e)
  have hu' : B.side (B.across (i', true)) ≠ B'.side (B'.across (j', b)) := fun e =>
    h₂ ((B.matched_shift_iff B' (i', j', b)).2 e)
  have hv : ∀ z, B'.side z ≠ B'.side (B'.across z) := fun z e => by
    obtain ⟨⟨p, x⟩, rfl⟩ := B'.endpoint.surjective z
    have := B'.side_lt p
    cases x <;> simp [ArcSystem.across] at e <;> omega
  have hw₀ : ∀ z, B.side z ≠ B.side (B.across z) := fun z e => by
    obtain ⟨⟨p, x⟩, rfl⟩ := B.endpoint.surjective z
    have := B.side_lt p
    cases x <;> simp [ArcSystem.across] at e <;> omega
  have hu₀ := hw₀ (i, false)
  have hu₁ := hw₀ (i', true)
  rw [(B.matched_iff_behind B' _).1 hm] at hu₀
  rw [show B.side (i', true) = B'.side (j', b) from hm₁] at hu₁
  have hv₀ := hv (j, !b)
  have hv₁ := hv (j', b)
  have negδ : ∀ δ : Fin 4, δ = 1 ∨ δ = 3 → -δ = 1 ∨ -δ = 3 := by decide
  rcases h with h | h
  · obtain ⟨δ, hδ, hacross⟩ := side_across_of_isTurning hw Φ h
    have e₀ : B.side (B.across (i, false)) = B'.side (j, !b) + -δ :=
      (hacross (i, false)).trans (((B.matched_iff_behind B' _).1 hm) ▸ sub_eq_add_neg _ _)
    have e₁ : B.side (B.across (i', true)) = B'.side (j', b) + δ :=
      (hacross (i', true)).trans (by rw [← show B.side (i', true) = B'.side (j', b) from hm₁]; rfl)
    rw [e₀] at hlink hu
    rw [e₁] at hlink hu'
    have key : ∀ s v δ : Fin 4, δ = 1 ∨ δ = 3 → s + δ ≠ v → s ≠ v →
        (v - s < s + δ - s ↔ δ = 3) := by decide
    rw [key _ _ (-δ) (negδ δ hδ) hu hv₀, key _ _ δ hδ hu' hv₁] at hlink
    revert hlink
    rcases hδ with rfl | rfl <;> decide
  · obtain ⟨δ, hδ, hacross⟩ := side_across_of_isTurning hw' Φ' h
    have key : ∀ s u δ : Fin 4, δ = 1 ∨ δ = 3 → u ≠ s + δ → s ≠ u →
        (s + δ - s < u - s ↔ δ = 1) := by decide
    cases b
    · have e₀ : B'.side (B'.across (j, true)) = B'.side (j, true) + δ := hacross (j, true)
      have e₁ : B'.side (B'.across (j', false)) = B'.side (j', false) + -δ :=
        (hacross (j', false)).trans (sub_eq_add_neg _ _)
      simp only [Bool.not_false] at hlink hu hu₀
      rw [e₀] at hlink hu
      rw [e₁] at hlink hu'
      rw [key _ _ δ hδ hu hu₀, key _ _ (-δ) (negδ δ hδ) hu' hu₁] at hlink
      revert hlink
      rcases hδ with rfl | rfl <;> decide
    · have e₀ : B'.side (B'.across (j, false)) = B'.side (j, false) + -δ :=
        (hacross (j, false)).trans (sub_eq_add_neg _ _)
      have e₁ : B'.side (B'.across (j', true)) = B'.side (j', true) + δ := hacross (j', true)
      simp only [Bool.not_true] at hlink hu hu₀
      rw [e₀] at hlink hu
      rw [e₁] at hlink hu'
      rw [key _ _ (-δ) (negδ δ hδ) hu hu₀, key _ _ δ hδ hu' hu₁] at hlink
      revert hlink
      rcases hδ with rfl | rfl <;> decide

include hw hw' in
/-- The pairing with a turning word is its periodic part. -/
theorem finrank_morphismHomology_of_isTurning (h : IsTurning w ∨ IsTurning w')
    (N : TypeD (Fin (k + 1) × Fin r)) (hidem : ∀ x, N.idem x = ((w x.1).val : ZMod 2) + 1)
    (hδ : N.δ = wordArrows w Φ)
    (N' : TypeD (Fin (k' + 1) × Fin r')) (hidem' : ∀ x, N'.idem x = ((w' x.1).val : ZMod 2) + 1)
    (hδ' : N'.δ = wordArrows w' Φ') :
    Module.finrank (ZMod 2) (homology (morphismDiff N N')) =
      2 * ∑ᶠ q : {q : PeriodQuotient w w' //
            ∃ g, periodClass w w' g = q ∧ HasCommonPeriod w w' g},
        Module.finrank (ZMod 2) (periodicFixed w w' Φ Φ' q.1.out) := by
  have := isEmpty_crossingPair hw hw' Φ Φ' h
  have := isEmpty_linkedStart hw hw' Φ Φ' h
  rw [finrank_morphismHomology_words hw Φ hw' Φ' N hidem hδ N' hidem' hδ',
    finsum_fixed_eq Φ Φ' hw hw', Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  simp

end BorderedFloer.CurvePairing
