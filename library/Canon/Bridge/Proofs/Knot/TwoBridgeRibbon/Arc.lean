import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.Zigzag
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.DrawnLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases

/-!
# The arc of a symmetric union and its turned knot

A braid word of six strands with caps on the pairs of neighbours above it and, below it, two
minima on the pairs `2, 3` and `4, 5` and two free ends at the places `0` and `1` is drawn as one
smooth arc over the plane of height `0`, as soon as an order of the strands makes these pieces one
path.  The turn of its mirror double is by an angle that grows from `0` to half a turn in the middle
of each minimum.

## Main definitions

* `Canon.TwoBridgeRibbon.IsPathOrder`: the order of the strands along the path.
* `Canon.TwoBridgeRibbon.place`: the place across the height of the arc at a time.
* `Canon.TwoBridgeRibbon.turning`: the angle of the turn.

## Main results

* `Canon.TwoBridgeRibbon.arc_meet`: it is over one place twice only in the letters.
* `Canon.TwoBridgeRibbon.arc_injective`: the arc does not meet itself.
* `Canon.TwoBridgeRibbon.window_separated`: in a minimum it is alone over its place.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff Manifold

namespace Canon.TwoBridgeRibbon

open BraidWord BraidGroup SurgeryDiagram

variable {w : BraidWord 6} {j : Fin 6 → Fin 6} {t : ℝ}

/-- The place at the bottom of the strand from a place at the top. -/
def foot₀ (w : BraidWord 6) (p : Fin 6) : Fin 6 := Layer.bottom (Layer.ofWord w) p

/-- The strands of the word, taken in the order `j` from one free end to the other, make one path:
each two in a row are joined at their upper ends by a maximum, or at their lower ends by one of
the two minima. -/
structure IsPathOrder (w : BraidWord 6) (j : Fin 6 → Fin 6) : Prop where
  /-- Each strand is run through once. -/
  bijective : Function.Bijective j
  /-- The path begins at the end at the place `0`. -/
  first : (foot₀ w (j 0) : ℕ) = 0
  /-- The path finishes at the end at the place `1`. -/
  last : (foot₀ w (j 5) : ℕ) = 1
  /-- The first maximum. -/
  max₀ : (j 0 : ℕ) / 2 = (j 1 : ℕ) / 2
  /-- The first minimum. -/
  min₁ : (foot₀ w (j 1) : ℕ) / 2 = (foot₀ w (j 2) : ℕ) / 2
  /-- The second maximum. -/
  max₂ : (j 2 : ℕ) / 2 = (j 3 : ℕ) / 2
  /-- The second minimum. -/
  min₃ : (foot₀ w (j 3) : ℕ) / 2 = (foot₀ w (j 4) : ℕ) / 2
  /-- The third maximum. -/
  max₄ : (j 4 : ℕ) / 2 = (j 5 : ℕ) / 2

/-- The letters of the word, as a time. -/
def depthLength (w : BraidWord 6) : ℝ := w.length

/-- The time along the braid at a time along the arc. -/
def braidTime (w : BraidWord 6) (t : ℝ) : ℝ := 2 + depthLength w - height (depthLength w) t

/-- The step of a turn. -/
def turnStep (w : BraidWord 6) (i : ℕ) (t : ℝ) : ℝ :=
  smoothTransition (t - turnTime (depthLength w) i)

/-- The place and the lift of a strand at a time along the arc. -/
def strandAt (w : BraidWord 6) (p : Fin 6) (t : ℝ) : ℝ × ℝ :=
  (drawnX w p (braidTime w t), drawnZ stepWindow w p (braidTime w t))

/-- The place across the height and the lift of the arc. -/
def place (w : BraidWord 6) (j : Fin 6 → Fin 6) (t : ℝ) : ℝ × ℝ :=
  strandAt w (j 0) t + turnStep w 0 t • (strandAt w (j 1) t - strandAt w (j 0) t) +
    turnStep w 1 t • (strandAt w (j 2) t - strandAt w (j 1) t) +
    turnStep w 2 t • (strandAt w (j 3) t - strandAt w (j 2) t) +
    turnStep w 3 t • (strandAt w (j 4) t - strandAt w (j 3) t) +
    turnStep w 4 t • (strandAt w (j 5) t - strandAt w (j 4) t)

/-- One or minus one. -/
def handed (b : Bool) : ℝ := if b then 1 else -1

/-- The angle by which the arc is turned: half a turn in the middle of each minimum, with the
hands `b₁` and `b₃`. -/
def turning (w : BraidWord 6) (b₁ b₃ : Bool) (t : ℝ) : ℝ :=
  π * (handed b₁ * smoothTransition (2 * (t - turnTime (depthLength w) 1) - 1 / 2) +
    handed b₃ * smoothTransition (2 * (t - turnTime (depthLength w) 3) - 1 / 2))

/-- The length of the braid is not negative. -/
theorem depthLength_nonneg (w : BraidWord 6) : 0 ≤ depthLength w := Nat.cast_nonneg _

/-- The window profile is a lift. -/
theorem isLift_stepWindow : IsLift stepWindow where
  contDiff := contDiff_stepWindow
  nonneg _ := smoothTransition.nonneg _
  pos_half := smoothTransition.pos_of_pos (by norm_num)
  eq_zero u hu := stepWindow_eq_zero (by rcases hu with h | h <;> [left; right] <;> linarith)

/-- Above the braid a strand is at its upper place. -/
theorem strandAt_of_braidTime_nonpos {p : Fin 6} (h : braidTime w t ≤ 0) :
    strandAt w p t = ((p : ℝ) + 1, 0) := by
  simp [strandAt, drawnX_above w p h, drawnZ_above isLift_stepWindow w p h]

/-- Below the braid a strand is at its lower place. -/
theorem strandAt_of_le_braidTime {p : Fin 6} (h : depthLength w ≤ braidTime w t) :
    strandAt w p t = ((foot₀ w p : ℝ) + 1, 0) := by
  simp [strandAt, foot₀, drawnX_below w p h, drawnZ_below isLift_stepWindow w p h]

/-- The strands stay apart. -/
theorem strandAt_injective {p q : Fin 6} {t' : ℝ} (ht : height (depthLength w) t =
    height (depthLength w) t') (h : strandAt w p t = strandAt w q t') : p = q := by
  refine drawn_injective isLift_stepWindow w (braidTime w t) ?_
  simpa [strandAt, braidTime, ht] using h

/-- On a run the arc follows its strand. -/
theorem place_run (w : BraidWord 6) (j : Fin 6 → Fin 6) (i : Fin 6)
    (ht : t ∈ Icc (runStart (depthLength w) i) (runEnd (depthLength w) i)) :
    place w j t = strandAt w (j i) t := by
  have hD := depthLength_nonneg w
  obtain ⟨h₀, h₁⟩ := ht
  fin_cases i <;>
    simp [runStart, runEnd, turnTime, totalTime] at h₀ h₁ <;>
    simp only [place, turnStep, turnTime] <;> norm_num <;>
    simp (disch := (refine le_of_not_gt fun hh => ?_; linarith)) only
      [smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le] <;> simp

/-- In a turn the arc goes from one strand to the next. -/
theorem place_turn (w : BraidWord 6) (j : Fin 6 → Fin 6) (i : Fin 5)
    (ht : t - turnTime (depthLength w) i ∈ Icc 0 1) :
    place w j t = strandAt w (j i.castSucc) t + turnStep w i t •
      (strandAt w (j i.succ) t - strandAt w (j i.castSucc) t) := by
  have hD := depthLength_nonneg w
  obtain ⟨h₀, h₁⟩ := ht
  fin_cases i <;>
    simp [turnTime] at h₀ h₁ <;>
    simp only [place, turnStep, turnTime] <;> norm_num <;>
    simp (disch := (refine le_of_not_gt fun hh => ?_; linarith)) only
      [smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le] <;> simp

/-- The half of the place of a turn: a pair of upper places for a maximum, of lower for a
minimum. -/
def turnPair (w : BraidWord 6) (j : Fin 6 → Fin 6) (i : Fin 5) : ℕ :=
  if Even (i : ℕ) then (j i.castSucc : ℕ) / 2 else (foot₀ w (j i.castSucc) : ℕ) / 2

/-- The reach of a turn is positive inside it. -/
theorem turnReach_pos {v : ℝ} (h₀ : 0 < v) (h₁ : v < 1) : 0 < turnReach v := by
  have hT := smoothTransition.pos_of_pos h₀
  have hT' := smoothTransition.le_one v
  rw [turnReach, bend]
  nlinarith [mul_nonneg h₀.le (sub_nonneg.2 hT'), mul_pos (sub_pos.2 h₁) hT]

/-- The place in a turn, with its pair: one step along the line, without lift. -/
theorem exists_place_turn (ho : IsPathOrder w j) (i : Fin 5) :
    ∃ σ : Bool, ∀ t, t - turnTime (depthLength w) i ∈ Icc (0 : ℝ) 1 →
      place w j t = ((2 * turnPair w j i + 1 : ℝ) + if σ then turnStep w i t
        else 1 - turnStep w i t, 0) := by
  have hD := depthLength_nonneg w
  set a : Fin 6 := if Even (i : ℕ) then j i.castSucc else foot₀ w (j i.castSucc) with ha
  set b : Fin 6 := if Even (i : ℕ) then j i.succ else foot₀ w (j i.succ) with hb
  have hne : (a : ℕ) ≠ b := fun h => by
    have hinj : Function.Injective fun q => if Even (i : ℕ) then j q else foot₀ w (j q) := by
      split_ifs
      exacts [ho.bijective.1, (Layer.bottom (Layer.ofWord w)).injective.comp ho.bijective.1]
    exact i.castSucc_lt_succ.ne (hinj (Fin.ext h))
  have hhalf : (a : ℕ) / 2 = b / 2 := by
    fin_cases i <;> simp [ha, hb, parity_simps] <;>
      [exact ho.max₀; exact ho.min₁; exact ho.max₂; exact ho.min₃; exact ho.max₄]
  have hpair : turnPair w j i = (a : ℕ) / 2 := by
    simp only [turnPair, ha]
    split_ifs <;> rfl
  refine ⟨decide ((a : ℕ) < b), fun t ht => ?_⟩
  have hend : strandAt w (j i.castSucc) t = ((a : ℝ) + 1, 0) ∧
      strandAt w (j i.succ) t = ((b : ℝ) + 1, 0) := by
    have hh := height_turn hD (i := i) (by omega) ht
    have hr := turnReach_nonneg ht.1 ht.2
    by_cases he : Even (i : ℕ)
    · rw [if_pos he] at hh
      have h : braidTime w t ≤ 0 := by rw [braidTime, hh]; linarith
      simp [ha, hb, he, strandAt_of_braidTime_nonpos h]
    · rw [if_neg he] at hh
      have h : depthLength w ≤ braidTime w t := by rw [braidTime, hh]; linarith
      simp [ha, hb, he, strandAt_of_le_braidTime h]
  rw [place_turn w j i ht, hend.1, hend.2, hpair]
  rcases (show (a : ℕ) < b ∨ (b : ℕ) < a by omega) with h | h
  · have ea : (a : ℕ) = 2 * ((a : ℕ) / 2) := by omega
    have eb : (b : ℕ) = 2 * ((a : ℕ) / 2) + 1 := by omega
    have ea' : (a : ℝ) = 2 * (((a : ℕ) / 2 : ℕ) : ℝ) := by exact_mod_cast ea
    have eb' : (b : ℝ) = 2 * (((a : ℕ) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast eb
    simp [h, ea', eb']
  · have ea : (a : ℕ) = 2 * ((a : ℕ) / 2) + 1 := by omega
    have eb : (b : ℕ) = 2 * ((a : ℕ) / 2) := by omega
    have ea' : (a : ℝ) = 2 * (((a : ℕ) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast ea
    have eb' : (b : ℝ) = 2 * (((a : ℕ) / 2 : ℕ) : ℝ) := by exact_mod_cast eb
    simp [h.not_gt, ea', eb']
    ring

/-- Inside a turn the place is strictly between the two places of its pair. -/
theorem place_turn_mem (ho : IsPathOrder w j) {i : Fin 5}
    (ht : t - turnTime (depthLength w) i ∈ Ioo 0 1) :
    (place w j t).2 = 0 ∧
      (place w j t).1 ∈ Ioo (2 * turnPair w j i + 1 : ℝ) (2 * turnPair w j i + 2) := by
  obtain ⟨σ, hσ⟩ := exists_place_turn ho i
  rw [hσ t (Ioo_subset_Icc_self ht)]
  have h₀ : 0 < turnStep w i t := smoothTransition.pos_of_pos ht.1
  have h₁ : turnStep w i t < 1 := smoothTransition.lt_one_of_lt_one ht.2
  refine ⟨rfl, ?_⟩
  cases σ <;> simp <;> constructor <;> linarith

/-- A pair belongs to one turn of its kind. -/
theorem turn_eq_of_turnPair_eq (ho : IsPathOrder w j) {i i' : Fin 5}
    (hp : Even (i : ℕ) ↔ Even (i' : ℕ)) (h : turnPair w j i = turnPair w j i') : i = i' := by
  by_contra hne
  set f : Fin 6 → Fin 6 := fun q => if Even (i : ℕ) then j q else foot₀ w (j q) with hf
  have hinj : Function.Injective f := by
    rw [hf]
    split_ifs
    exacts [ho.bijective.1, (Layer.bottom (Layer.ofWord w)).injective.comp ho.bijective.1]
  have hval : ∀ k : Fin 5, (Even (i : ℕ) ↔ Even (k : ℕ)) →
      (f k.castSucc : ℕ) / 2 = turnPair w j k ∧ (f k.succ : ℕ) / 2 = turnPair w j k := by
    intro k hk
    simp only [hf, turnPair, hk]
    fin_cases k <;> simp [parity_simps] <;>
      [exact ho.max₀.symm; exact ho.min₁.symm; exact ho.max₂.symm; exact ho.min₃.symm;
        exact ho.max₄.symm]
  obtain ⟨a₁, a₂⟩ := hval i Iff.rfl
  obtain ⟨b₁, b₂⟩ := hval i' hp
  have hd : ∀ a b : Fin 6, a ≠ b → (f a : ℕ) ≠ f b := fun a b hab e => hab (hinj (Fin.ext e))
  have n₁ := hd _ _ i.castSucc_lt_succ.ne
  have n₂ : i.castSucc ≠ i'.castSucc := fun e => hne (Fin.castSucc_injective _ e)
  have n₃ : i.succ ≠ i'.castSucc := fun e => by
    have := congrArg Fin.val e
    simp at this
    rw [← this] at hp
    rw [Nat.even_add_one] at hp
    tauto
  have := hd _ _ n₂
  have := hd _ _ n₃
  omega

/-- A point of a run below or above the braid is at a whole number. -/
theorem place_run_int {i : Fin 6}
    (ht : t ∈ Icc (runStart (depthLength w) i) (runEnd (depthLength w) i))
    (h : braidTime w t ≤ 0 ∨ depthLength w ≤ braidTime w t) :
    ∃ n : ℕ, place w j t = ((n : ℝ) + 1, 0) := by
  rw [place_run w j i ht]
  rcases h with h | h
  · exact ⟨_, strandAt_of_braidTime_nonpos h⟩
  · exact ⟨_, strandAt_of_le_braidTime h⟩

/-- Each time of the arc is on a run or inside a turn. -/
theorem exists_run_or_turn' (ht : t ∈ Icc 0 (totalTime (depthLength w))) :
    (∃ i : Fin 6, t ∈ Icc (runStart (depthLength w) i) (runEnd (depthLength w) i)) ∨
      ∃ i : Fin 5, t - turnTime (depthLength w) i ∈ Ioo 0 1 := by
  rcases exists_run_or_turn ht with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
  · exact .inl ⟨⟨i, by omega⟩, h⟩
  · exact .inr ⟨⟨i, by omega⟩, h⟩

/-- The height is strictly monotone on each run. -/
theorem height_injOn_run {D : ℝ} (hD : 0 ≤ D) {i : ℕ} (hi : i ≤ 5) :
    InjOn (height D) (Icc (runStart D i) (runEnd D i)) := by
  have hd : ∀ x, deriv (fun x => runSign i * height D x) x = runSign i * height' D x := fun x =>
    ((hasDerivAt_height hD x).const_mul _).deriv
  have hm : StrictMonoOn (fun x => runSign i * height D x) (Icc (runStart D i) (runEnd D i)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul contDiff_height.continuous).continuousOn
      fun x hx => by rw [hd]; exact height'_run hD hi (interior_subset hx)
  exact fun x hx y hy h => hm.injOn hx hy (by simp [h])

/-- Inside a turn the time along the braid is beyond the braid, on the side of the turn. -/
theorem low_or_high {i : Fin 5} (ht : t - turnTime (depthLength w) i ∈ Ioo 0 1) :
    if Even (i : ℕ) then braidTime w t < 0 else depthLength w < braidTime w t := by
  have hh := height_turn (depthLength_nonneg w) (i := i) (by omega) (Ioo_subset_Icc_self ht)
  have hr := turnReach_pos ht.1 ht.2
  split_ifs with he
  · rw [if_pos he] at hh; rw [braidTime, hh]; linarith
  · rw [if_neg he] at hh; rw [braidTime, hh]; linarith

/-- Two strands are over one place only in the middle of a letter, and they are its two
strands. -/
theorem drawnX_meet {p q : Fin 6} {u : ℝ} (hne : p ≠ q) (hx : drawnX w p u = drawnX w q u) :
    ∃ k : Fin w.length, u = (k : ℝ) + 1 / 2 ∧
      ∀ r ∈ [p, q], placeBefore w k r = BraidGroup.left (w.get k).1 ∨
        placeBefore w k r = BraidGroup.right (w.get k).1 := by
  rcases le_or_gt u 0 with hu | hu
  · rw [drawnX_above w p hu, drawnX_above w q hu] at hx
    exact absurd (Fin.val_injective (by exact_mod_cast add_right_cancel hx)) hne
  rcases le_or_gt (w.length : ℝ) u with hl | hl
  · rw [drawnX_below w p hl, drawnX_below w q hl] at hx
    exact absurd ((Layer.bottom (Layer.ofWord w)).injective
      (Fin.val_injective (by exact_mod_cast add_right_cancel hx))) hne
  set k : Fin w.length := ⟨⌊u⌋₊, (Nat.floor_lt hu.le).2 hl⟩
  have hmem : u ∈ Icc (k : ℝ) ((k : ℕ) + 1) := ⟨Nat.floor_le hu.le, (Nat.lt_floor_add_one u).le⟩
  rw [drawnX_layer w k p hmem, drawnX_layer w k q hmem] at hx
  obtain ⟨ha, hpq⟩ := eq_letter_of_meet ((placeBefore w k).injective.ne hne) (diagStep_mem _) hx
  refine ⟨k, by linarith [diagStep_eq_half_iff.1 ha], fun r hr => ?_⟩
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hpq.imp And.left And.left
  obtain rfl := List.mem_singleton.1 hr
  exact hpq.symm.imp And.right And.right

/-- The arc is twice over one place at one height only in the middle of a letter, on two runs. -/
theorem arc_meet (ho : IsPathOrder w j) {t' : ℝ}
    (ht : t ∈ Icc 0 (totalTime (depthLength w))) (ht' : t' ∈ Icc 0 (totalTime (depthLength w)))
    (hh : height (depthLength w) t = height (depthLength w) t')
    (hp : (place w j t).1 = (place w j t').1) : t = t' ∨
      ∃ (i i' : Fin 6) (k : Fin w.length),
        t ∈ Icc (runStart (depthLength w) i) (runEnd (depthLength w) i) ∧
        t' ∈ Icc (runStart (depthLength w) i') (runEnd (depthLength w) i') ∧
        i ≠ i' ∧ braidTime w t = (k : ℝ) + 1 / 2 ∧
        (placeBefore w k (j i) = BraidGroup.left (w.get k).1 ∨
          placeBefore w k (j i) = BraidGroup.right (w.get k).1) := by
  have hD := depthLength_nonneg w
  have mixed : ∀ {s s' : ℝ}, height (depthLength w) s = height (depthLength w) s' →
      (place w j s).1 = (place w j s').1 →
      (∃ i : Fin 6, s ∈ Icc (runStart (depthLength w) i) (runEnd (depthLength w) i)) →
      (∃ i : Fin 5, s' - turnTime (depthLength w) i ∈ Ioo 0 1) → False := by
    rintro s s' hh hp ⟨i, hi⟩ ⟨k, hk⟩
    have hb : braidTime w s = braidTime w s' := by rw [braidTime, braidTime, hh]
    have hl := low_or_high hk
    obtain ⟨n, hn⟩ := place_run_int (j := j) hi (by
      rw [hb]
      split_ifs at hl
      exacts [.inl hl.le, .inr hl.le])
    obtain ⟨-, h₁, h₂⟩ := place_turn_mem ho hk
    rw [← hp, hn] at h₁ h₂
    simp only at h₁ h₂
    have : 2 * turnPair w j k < n := by exact_mod_cast (by linarith : (2 * turnPair w j k : ℝ) < n)
    have : n < 2 * turnPair w j k + 1 := by
      exact_mod_cast (by linarith : (n : ℝ) < 2 * turnPair w j k + 1)
    omega
  rcases exists_run_or_turn' ht with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases exists_run_or_turn' ht' with ⟨k, hk⟩ | ⟨k, hk⟩
  · by_cases hik : i = k
    · subst hik
      exact .inl (height_injOn_run hD (by omega) hi hk hh)
    have hx : drawnX w (j i) (braidTime w t) = drawnX w (j k) (braidTime w t) := by
      have he := hp
      rw [place_run w j i hi, place_run w j k hk] at he
      simpa [strandAt, braidTime, hh] using he
    obtain ⟨l, hl, hlr⟩ := drawnX_meet (ho.bijective.1.ne hik) hx
    exact .inr ⟨i, k, l, hi, hk, hik, hl, hlr _ (by simp)⟩
  · exact (mixed hh hp ⟨i, hi⟩ ⟨k, hk⟩).elim
  · exact (mixed hh.symm hp.symm ⟨k, hk⟩ ⟨i, hi⟩).elim
  · refine .inl ?_
    have e₁ := low_or_high hi
    have e₂ := low_or_high hk
    have hb : braidTime w t = braidTime w t' := by rw [braidTime, braidTime, hh]
    rw [hb] at e₁
    have hpar : Even (i : ℕ) ↔ Even (k : ℕ) := by
      constructor <;> intro h <;> by_contra h' <;> simp [h, h'] at e₁ e₂ <;> linarith
    obtain ⟨-, a₁, a₂⟩ := place_turn_mem ho hi
    obtain ⟨-, b₁, b₂⟩ := place_turn_mem ho hk
    rw [hp] at a₁ a₂
    have h₁ : 2 * turnPair w j i < 2 * turnPair w j k + 1 := by
      exact_mod_cast (by linarith : (2 * turnPair w j i : ℝ) < 2 * turnPair w j k + 1)
    have h₂ : 2 * turnPair w j k < 2 * turnPair w j i + 1 := by
      exact_mod_cast (by linarith : (2 * turnPair w j k : ℝ) < 2 * turnPair w j i + 1)
    obtain rfl : i = k := turn_eq_of_turnPair_eq ho hpar (by omega)
    obtain ⟨σ, hσ⟩ := exists_place_turn ho i
    rw [hσ t (Ioo_subset_Icc_self hi), hσ t' (Ioo_subset_Icc_self hk)] at hp
    have hT : turnStep w i t = turnStep w i t' := by cases σ <;> simpa using hp
    linarith [smoothTransition_strictMonoOn.injOn (Ioo_subset_Icc_self hi)
      (Ioo_subset_Icc_self hk) hT]

/-- The arc does not meet itself. -/
theorem arc_injective (ho : IsPathOrder w j) {t' : ℝ}
    (ht : t ∈ Icc 0 (totalTime (depthLength w))) (ht' : t' ∈ Icc 0 (totalTime (depthLength w)))
    (hh : height (depthLength w) t = height (depthLength w) t')
    (hp : place w j t = place w j t') : t = t' := by
  obtain h | ⟨i, i', -, hi, hi', hne, -⟩ := arc_meet ho ht ht' hh (congrArg Prod.fst hp)
  · exact h
  rw [place_run w j i hi, place_run w j i' hi'] at hp
  exact absurd (ho.bijective.1 (strandAt_injective hh hp)) hne

/-- Where the turn is not by a multiple of `π` the time is in the middle half of a minimum. -/
theorem exists_window {b₁ b₃ : Bool} (h : sin (turning w b₁ b₃ t) ≠ 0) :
    ∃ i : Fin 5, ¬ Even (i : ℕ) ∧ t - turnTime (depthLength w) i ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  by_contra hno
  push Not at hno
  have key : ∀ i : Fin 5, ¬ Even (i : ℕ) → ∃ n : ℤ,
      smoothTransition (2 * (t - turnTime (depthLength w) i) - 1 / 2) = n := fun i hi => by
    rcases le_or_gt (t - turnTime (depthLength w) i) (1 / 4) with h1 | h1
    · exact ⟨0, by rw [smoothTransition.zero_of_nonpos (by linarith)]; simp⟩
    · have := hno i hi
      simp only [mem_Ioo, not_and, not_lt] at this
      exact ⟨1, by rw [smoothTransition.one_of_one_le (by linarith [this h1])]; simp⟩
  obtain ⟨m, hm⟩ := key 1 (by decide)
  obtain ⟨n, hn⟩ := key 3 (by decide)
  simp only [show ((1 : Fin 5) : ℕ) = 1 from rfl, show ((3 : Fin 5) : ℕ) = 3 from rfl] at hm hn
  have hand : ∀ b : Bool, ∃ k : ℤ, handed b = k := fun b => by
    cases b
    exacts [⟨-1, by simp [handed]⟩, ⟨1, by simp [handed]⟩]
  obtain ⟨k₁, e₁⟩ := hand b₁
  obtain ⟨k₃, e₃⟩ := hand b₃
  refine h ?_
  rw [turning, hm, hn, e₁, e₃, mul_comm]
  exact_mod_cast sin_int_mul_pi (k₁ * m + k₃ * n)

/-- A time whose height is below the bottom level is near an end or inside a minimum. -/
theorem low_cases (ht : t ∈ Icc 0 (totalTime (depthLength w)))
    (hh : height (depthLength w) t < 2) :
    (∃ n : ℕ, place w j t = ((n : ℝ) + 1, 0)) ∨
      ∃ i : Fin 5, ¬ Even (i : ℕ) ∧ t - turnTime (depthLength w) i ∈ Ioo 0 1 := by
  have hD := depthLength_nonneg w
  rcases exists_run_or_turn' ht with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact .inl (place_run_int hi (.inr (by rw [braidTime]; linarith)))
  · refine .inr ⟨i, fun he => ?_, hi⟩
    have := low_or_high hi
    rw [if_pos he, braidTime] at this
    linarith

/-- In the middle half of a minimum the arc is alone over its place. -/
theorem window_separated (ho : IsPathOrder w j) {i : Fin 5} (hi : ¬ Even (i : ℕ))
    (ht : t - turnTime (depthLength w) i ∈ Ioo 0 1) {t' : ℝ}
    (ht' : t' ∈ Icc 0 (totalTime (depthLength w))) (hx : (place w j t).1 = (place w j t').1)
    (hh : height (depthLength w) t' ≤ height (depthLength w) t) : t = t' := by
  have hD := depthLength_nonneg w
  have hlow : height (depthLength w) t < 2 := by
    have := low_or_high ht
    rw [if_neg hi, braidTime] at this
    linarith
  obtain ⟨-, a₁, a₂⟩ := place_turn_mem ho ht
  rcases low_cases (j := j) ht' (hh.trans_lt hlow) with ⟨n, hn⟩ | ⟨k, hk, hk'⟩
  · rw [hx, hn] at a₁ a₂
    simp only at a₁ a₂
    have : 2 * turnPair w j i < n := by exact_mod_cast (by linarith : (2 * turnPair w j i : ℝ) < n)
    have : n < 2 * turnPair w j i + 1 := by
      exact_mod_cast (by linarith : (n : ℝ) < 2 * turnPair w j i + 1)
    omega
  · obtain ⟨-, b₁, b₂⟩ := place_turn_mem ho hk'
    rw [← hx] at b₁ b₂
    have h₁ : 2 * turnPair w j i < 2 * turnPair w j k + 1 := by
      exact_mod_cast (by linarith : (2 * turnPair w j i : ℝ) < 2 * turnPair w j k + 1)
    have h₂ : 2 * turnPair w j k < 2 * turnPair w j i + 1 := by
      exact_mod_cast (by linarith : (2 * turnPair w j k : ℝ) < 2 * turnPair w j i + 1)
    obtain rfl : i = k := turn_eq_of_turnPair_eq ho (by simp [hi, hk]) (by omega)
    obtain ⟨σ, hσ⟩ := exists_place_turn ho i
    rw [hσ t (Ioo_subset_Icc_self ht), hσ t' (Ioo_subset_Icc_self hk')] at hx
    have hT : turnStep w i t = turnStep w i t' := by cases σ <;> simpa using hx
    linarith [smoothTransition_strictMonoOn.injOn (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self hk') hT]

/-- The place along the arc is smooth in the time. -/
theorem contDiff_place : ContDiff ℝ ∞ (place w j) := by
  have hb : ContDiff ℝ ∞ (braidTime w) := contDiff_const.sub contDiff_height
  have hs : ∀ p, ContDiff ℝ ∞ (strandAt w p) := fun p =>
    ((contDiff_drawnX w p).comp hb).prodMk ((contDiff_drawnZ isLift_stepWindow w p).comp hb)
  have hT : ∀ i, ContDiff ℝ ∞ (turnStep w i) := fun i =>
    smoothTransition.contDiff.comp (by fun_prop)
  exact (((((hs _).add ((hT 0).smul ((hs _).sub (hs _)))).add
    ((hT 1).smul ((hs _).sub (hs _)))).add ((hT 2).smul ((hs _).sub (hs _)))).add
    ((hT 3).smul ((hs _).sub (hs _)))).add ((hT 4).smul ((hs _).sub (hs _)))

/-- The angle of the turn is smooth in the time. -/
theorem contDiff_turning (b₁ b₃ : Bool) : ContDiff ℝ ∞ (turning w b₁ b₃) :=
  contDiff_const.mul ((contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).add
    (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))))

/-- Near an end the height is the sine. -/
theorem height_near_zero (hD : 0 ≤ t) (h : t ≤ 1 / 2) :
    height (depthLength w) t = timeRate (depthLength w) * sin (t / timeRate (depthLength w)) := by
  have := depthLength_nonneg w
  rw [height_run (i := 0) this (by omega) ⟨hD, by simp [runEnd, turnTime]; linarith⟩]
  simp [runLine, foot_of_le_half h]

/-- Near the other end the height is the sine. -/
theorem height_near_totalTime (hD : t ≤ totalTime (depthLength w))
    (h : totalTime (depthLength w) - 1 / 2 ≤ t) :
    height (depthLength w) t = timeRate (depthLength w) * sin (t / timeRate (depthLength w)) := by
  have h0 := depthLength_nonneg w
  rw [height_run (i := 5) h0 le_rfl ⟨by simp [runStart, turnTime, totalTime] at h ⊢; linarith,
    by simpa [runEnd] using hD⟩]
  simp only [runLine, foot_of_le_half (show totalTime (depthLength w) - t ≤ 1 / 2 by linarith),
    if_true, show ¬(5 : ℕ) = 0 by omega, if_false]
  rw [sub_div, show totalTime (depthLength w) / timeRate (depthLength w) = π by
    have : totalTime (depthLength w) ≠ 0 := by unfold totalTime; positivity
    rw [timeRate]
    field_simp, sin_pi_sub]
  ring

/-- Near an end the place is that of the end. -/
theorem place_near_ends (ho : IsPathOrder w j) :
    (∀ t ∈ Icc (0 : ℝ) 1, place w j t = (1, 0)) ∧
      ∀ t ∈ Icc (totalTime (depthLength w) - 1) (totalTime (depthLength w)),
        place w j t = (2, 0) := by
  have hD := depthLength_nonneg w
  constructor
  · intro t ht
    have hr : t ∈ Icc (runStart (depthLength w) ((0 : Fin 6) : ℕ))
        (runEnd (depthLength w) ((0 : Fin 6) : ℕ)) :=
      ⟨ht.1, by simp [runEnd, turnTime]; linarith [ht.2]⟩
    have hle : height (depthLength w) t ≤ 2 := by
      rw [height_run (i := 0) hD (by omega) hr]
      simp only [runLine, foot, if_true, show ¬(0 : ℕ) = 5 by omega, if_false]
      have hT := smoothTransition.nonneg (2 * t - 1)
      have hT' := smoothTransition.le_one (2 * t - 1)
      have hc := timeRate_pos hD
      have hsin : timeRate (depthLength w) * sin (t / timeRate (depthLength w)) ≤ t := by
        have := mul_le_mul_of_nonneg_left (sin_le (div_nonneg ht.1 hc.le)) hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      nlinarith [ht.2, mul_nonneg (sub_nonneg.2 hT') (sub_nonneg.2 hsin)]
    rw [place_run w j 0 hr, strandAt_of_le_braidTime (by rw [braidTime]; linarith)]
    simp [ho.first]
  · intro t ht
    have hr : t ∈ Icc (runStart (depthLength w) ((5 : Fin 6) : ℕ))
        (runEnd (depthLength w) ((5 : Fin 6) : ℕ)) :=
      ⟨by simp [runStart, turnTime, totalTime] at ht ⊢; linarith [ht.1],
        by simpa [runEnd] using ht.2⟩
    have hle : height (depthLength w) t ≤ 2 := by
      rw [height_run (i := 5) hD le_rfl hr]
      simp only [runLine, foot, if_true, show ¬(5 : ℕ) = 0 by omega, if_false]
      set s := totalTime (depthLength w) - t with hs
      have hs0 : 0 ≤ s := by linarith [ht.2]
      have hT' := smoothTransition.le_one (2 * s - 1)
      have hc := timeRate_pos hD
      have hsin : timeRate (depthLength w) * sin (s / timeRate (depthLength w)) ≤ s := by
        have := mul_le_mul_of_nonneg_left (sin_le (div_nonneg hs0 hc.le)) hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      nlinarith [ht.1, mul_nonneg (sub_nonneg.2 hT') (sub_nonneg.2 hsin)]
    rw [place_run w j 5 hr, strandAt_of_le_braidTime (by rw [braidTime]; linarith)]
    rw [show ((foot₀ w (j 5) : ℕ) : ℝ) = 1 by exact_mod_cast ho.last]
    norm_num

end Canon.TwoBridgeRibbon

end
