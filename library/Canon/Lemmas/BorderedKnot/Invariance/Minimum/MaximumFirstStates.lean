/-
The states where a maximum to the right passes a leftmost minimum.
-/
import Canon.Lemmas.BorderedKnot.Duality.Words
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.LegWalk

/-!
# A maximum beside a leftmost minimum: states

The states between a maximum at `d + 2` and the leftmost minimum below it are fixed by the state
above both and the state below both.  When inputs are put out by the minimum and then spread by
the maximum at `d`, each state on the way can be lifted below the maximum at `d + 2` with one
count, and each input spread between these lifts survives.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MaximumFirst.exists_middle`: the state in the middle.
* `BorderedKnot.MaximumFirst.hasLift_of_mem`: the states on the way lift.
* `BorderedKnot.MaximumFirst.not_vanishes_push`: the spread inputs survive.
-/

namespace BorderedKnot.MaximumFirst

open SliceState SlicePure MinimumLowering MinimumQuotient MinimumVertex LegWalk DAOperations
open Duality (composable_append_iff)

attribute [local instance] Classical.propDecidable

variable {n j d : ℕ} {S : Finset ℕ}

/-- The states on the left of the maximum agree with those below it. -/
theorem mem_above (g : MaxGen (n + 2) (j + 1) (d + 2)) {a : ℕ} (ha : a ≤ d) :
    a ∈ (aboveMaximum g.1 g.2).1 ↔ a ∈ g.1.1 :=
  (maxPair_aboveMaximum g.1 g.2).low a (by omega)

/-- The least weights at the legs do not see the maximum. -/
theorem legGap_above (g : MaxGen (n + 2) (j + 1) (d + 2)) (hd : 1 ≤ d) (t : ℕ) :
    legGap (aboveMaximum g.1 g.2).1 t = legGap g.1.1 t := by
  simp [legGap, SliceState.ind, mem_above g (a := 0) (by omega), mem_above g (a := 1) hd]

/-- The state above both is preferred. -/
theorem preferred_above (g : MaxGen (n + 2) (j + 1) (d + 2)) (hd : 1 ≤ d)
    (hp : IsPreferred (n + 2 + 2) 1 g.1.1) :
    IsPreferred (n + 2) 1 (aboveMaximum g.1 g.2).1 := by
  refine ⟨⟨le_rfl, by omega⟩, fun h => hp.2.1 ((mem_above g hd).1 h), ?_⟩
  rcases hp.2.2 with h | h
  · exact Or.inl ((mem_above g (Nat.zero_le d)).2 h)
  refine Or.inr ?_
  rcases Nat.eq_or_lt_of_le hd with rfl | hd'
  · exact (maxPair_aboveMaximum g.1 g.2).mid.2 (Or.inl h)
  · exact (mem_above g hd').2 h

/-- The state below both is allowed below a maximum at `d`. -/
theorem allowed_below (g : MaxGen (n + 2) (j + 1) (d + 2)) (hd : 1 ≤ d)
    (hp : IsPreferred (n + 2 + 2) 1 g.1.1) :
    IsAllowedBelowMax n d (belowMinimum g.1 hp).1 := by
  obtain ⟨h1, h0, -⟩ := isLowering_belowMinimum (⟨g.1, hp⟩ : MinGen (n + 2 + 2) (j + 1 + 1))
  have hc := g.2.1.2
  refine ⟨⟨hd, by omega⟩, (h1 d hd).2 g.2.2.1, fun h => g.2.2.2 ⟨?_, (h1 (d + 1) (by omega)).1 h.2⟩⟩
  rcases Nat.eq_or_lt_of_le hd with rfl | hd'
  · exact (h0.1 h.1).2
  · have := (h1 (d - 1) (by omega)).1 h.1
    rwa [show d - 1 + 2 = d + 2 - 1 by omega] at this

/-- The count below both at `d`. -/
theorem countFrom_below (g : MaxGen (n + 2) (j + 1) (d + 2)) (hd : 1 ≤ d)
    (hp : IsPreferred (n + 2 + 2) 1 g.1.1) :
    countFrom (belowMinimum g.1 hp).1 d = countFrom g.1.1 (d + 2) :=
  (isLowering_belowMinimum (⟨g.1, hp⟩ : MinGen (n + 2 + 2) (j + 1 + 1))).countFrom_eq hd

/-- The state between the two lower pieces is the one below the state above both. -/
theorem aboveMaximum_below (g : MaxGen (n + 2) (j + 1) (d + 2)) (hd : 1 ≤ d)
    (hp : IsPreferred (n + 2 + 2) 1 g.1.1) :
    aboveMaximum (m := n) (k := j) (belowMinimum g.1 hp) (allowed_below g hd hp) =
      belowMinimum (aboveMaximum g.1 g.2) (preferred_above g hd hp) := by
  obtain ⟨z1, z0, -⟩ := isLowering_belowMinimum (⟨g.1, hp⟩ : MinGen (n + 2 + 2) (j + 1 + 1))
  obtain ⟨x1, x0, -⟩ := isLowering_belowMinimum
    (⟨aboveMaximum g.1 g.2, preferred_above g hd hp⟩ : MinGen (n + 2) (j + 1))
  have hg := maxPair_aboveMaximum g.1 g.2
  have hz := maxPair_aboveMaximum (m := n) (k := j) (belowMinimum g.1 hp) (allowed_below g hd hp)
  refine Subtype.ext (Finset.ext fun a => ?_)
  rcases lt_trichotomy (a + 1) d with ha | ha | ha
  · rw [hz.low a ha]
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [z0, x0, hg.low 0 (by omega), hg.low 2 (by omega)]
    · rw [z1 a ha0, x1 a ha0, hg.low (a + 2) (by omega)]
  · obtain rfl : a = d - 1 := by omega
    rw [hz.mid, z1 (d + 1) (by omega)]
    rcases Nat.eq_or_lt_of_le hd with rfl | hd'
    · have h02 := hp.2.2
      have hone := g.2.2.2
      have hm : 2 ∈ (aboveMaximum g.1 g.2).1 ↔ 2 ∈ g.1.1 ∨ 4 ∈ g.1.1 := hg.mid
      rw [show (1 : ℕ) - 1 = 0 from rfl, z0, x0, hg.low 0 (by omega), hm]
      simp only [show (1 : ℕ) + 1 + 2 = 4 from rfl, show 1 + 2 - 1 = 2 from rfl,
        show (1 : ℕ) + 1 = 2 from rfl] at h02 hone ⊢
      tauto
    · have hm := hg.mid
      rw [show d + 2 - 1 = d - 1 + 2 by omega, show d + 2 + 1 = d + 1 + 2 by omega] at hm
      rw [z1 (d - 1) (by omega), x1 (d - 1) (by omega), hm]
  · rw [hz.high a (by omega), z1 (a + 2) (by omega)]
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · omega
    · rw [x1 a ha0, hg.high (a + 2) (by omega)]

/-- A state below both and a state above both have one state in the middle. -/
theorem exists_middle (hd : 1 ≤ d) (z : MaxGen n j d) (x : MinGen (n + 2) (j + 1))
    (h : aboveMaximum z.1 z.2 = belowMinimum x.1 x.2) :
    ∃ (g : MaxGen (n + 2) (j + 1) (d + 2)) (hp : IsPreferred (n + 2 + 2) 1 g.1.1),
      belowMinimum g.1 hp = z.1 ∧ aboveMaximum g.1 g.2 = x.1 := by
  have hc := z.2.1.2
  have hlow := isLowering_belowMinimum x
  obtain ⟨r1, r2⟩ := count_mem_range z
  rw [h, hlow.countFrom_eq hd] at r1
  rw [h] at r2
  obtain ⟨p1, p2, -, -⟩ := (preferred_of_gen x).countFrom_low
  have hup : countFrom z.1.1 d ≤ countFrom x.1.1 (d + 1) + 1 ∧
      (d = 1 → countFrom z.1.1 d ≤ (j + 1 : ℕ)) := by
    rcases Nat.eq_or_lt_of_le hd with rfl | hd'
    · rw [show (1 : ℕ) - 1 = 0 from rfl, countFrom_zero, (belowMinimum x.1 x.2).card] at r2
      rw [x.1.card] at p1
      have : ind x.1.1 0 ≤ 1 := by unfold SliceState.ind; split <;> norm_num
      simp only [show (1 : ℕ) + 1 = 2 from rfl] at *
      exact ⟨by omega, fun _ => by omega⟩
    · rw [hlow.countFrom_eq (show 1 ≤ d - 1 by omega), show d - 1 + 2 = d + 1 by omega] at r2
      exact ⟨r2, fun h => by omega⟩
  obtain ⟨g, hgx, hgn⟩ := exists_maxGen x.1 (c := d + 2) (by omega) (by omega)
    (n := countFrom z.1.1 d) r1 (by simpa using hup.1)
  have hg := maxPair_aboveMaximum g.1 g.2
  rw [hgx] at hg
  have hp : IsPreferred (n + 2 + 2) 1 g.1.1 := by
    refine ⟨⟨le_rfl, by omega⟩, fun h1 => x.2.2.1 ((hg.low 1 (by omega)).2 h1), ?_⟩
    by_cases h0 : 0 ∈ x.1.1
    · exact Or.inl ((hg.low 0 (by omega)).1 h0)
    have h2 := x.2.2.2.resolve_left h0
    refine Or.inr ?_
    rcases Nat.eq_or_lt_of_le hd with rfl | hd'
    · refine ((hg.mid).1 h2).resolve_right fun h4 => ?_
      have e1 := hg.countFrom_c
      have e2 := hup.2 rfl
      have e3 : countFrom g.1.1 2 = countFrom g.1.1 (2 + 1) + ind g.1.1 2 :=
        countFrom_eq_succ_add_ind _ 2
      have e4 := hg.countFrom_low (show 2 < 1 + 2 by omega)
      rw [show ind g.1.1 2 = 0 from if_neg fun h2' => g.2.2.2 ⟨h2', h4⟩] at e3
      rw [x.1.card, show ind x.1.1 0 = 0 from if_neg h0] at p1
      simp only [show (2 : ℕ) + 1 = 3 from rfl] at *
      omega
    · exact (hg.low 2 (by omega)).1 h2
  refine ⟨g, hp, ?_, hgx⟩
  have e := maxGen_ext (y := ⟨belowMinimum g.1 hp, allowed_below g hd hp⟩) (z := z)
    (by rw [aboveMaximum_below g hd hp, h]; exact Subtype.ext (by simp only [hgx]))
    (by rw [← hgn]; exact countFrom_below g hd hp)
  exact congrArg Subtype.val e

/-- A state lifts below the maximum at `d + 2` with the count `N`. -/
def HasLift (d : ℕ) (N : ℤ) (s : IdemState (n + 2) (j + 1)) : Prop :=
  ∃ g : MaxGen (n + 2) (j + 1) (d + 2), aboveMaximum g.1 g.2 = s ∧ countFrom g.1.1 (d + 2) = N

/-- The lift of a state with the count `N`. -/
noncomputable def liftAt (d : ℕ) (N : ℤ) (s : IdemState (n + 2) (j + 1)) : Finset ℕ :=
  if h : HasLift d N s then h.choose.1.1 else ∅

/-- The lift is the one generator. -/
theorem liftAt_eq {N : ℤ} {s : IdemState (n + 2) (j + 1)} (g : MaxGen (n + 2) (j + 1) (d + 2))
    (h1 : aboveMaximum g.1 g.2 = s) (h2 : countFrom g.1.1 (d + 2) = N) :
    liftAt d N s = g.1.1 := by
  have h : HasLift d N s := ⟨g, h1, h2⟩
  obtain ⟨e1, e2⟩ := h.choose_spec
  rw [liftAt, dif_pos h, maxGen_ext (e1.trans h1.symm) (e2.trans h2.symm)]

/-- What holds at the start of each input and at the end holds at the end of each input. -/
theorem forall_right {m k : ℕ} {T : Finset ℕ} {P : IdemState m k → Prop} :
    ∀ (as : List (PureElement m k T)) (x y : IdemState m k), Composable x as y →
      (∀ a ∈ as, P a.left) → P y → ∀ a ∈ as, P a.right
  | [], _, _, _, _, _ => by simp
  | [a], _, _, ⟨_, hc⟩, _, hy => by
    simpa [show a.right = _ from hc] using hy
  | a :: b :: as, _, y, ⟨_, hc⟩, ha, hy => List.forall_mem_cons.2
    ⟨hc.1 ▸ ha b (by simp),
      forall_right (b :: as) a.right y hc (fun c hc => ha c (List.mem_cons_of_mem _ hc)) hy⟩

/-- The least weight from the lift of a lowering to a preferred state. -/
theorem isPure_start {l : ℕ} {x x' : Finset ℕ} (hlow : IsLowering x x')
    (hle : ∀ a ∈ x, a ≤ l) (hle' : ∀ a ∈ liftState x', a ≤ l) :
    IsPure l ⟨liftState x', x, legged x fun _ => 0, ∅⟩ := by
  have hcard : (liftState x').card = x.card := (card_liftState x').trans hlow.2.2
  refine isPure_legged zero_notMem_liftState hle' hle hcard fun t h1 h2 => ?_
  rcases t with _ | _ | _ | t
  · simp [countFrom_zero, hcard]
  · omega
  · omega
  · rw [show t + 1 + 1 + 1 = t + 1 + 2 by omega, countFrom_liftState,
      hlow.countFrom_eq (by omega)]
    simp

/-- A lift is bounded. -/
theorem liftState_le {l : ℕ} {x' : Finset ℕ} (h : ∀ a ∈ x', a ≤ l) :
    ∀ a ∈ liftState x', a ≤ l + 2 := fun a ha => by
  rcases mem_liftState.1 ha with rfl | ⟨h2, ha⟩
  · omega
  · have := h _ ha
    omega

/-- The intervals from the third on, two places back, with the interval `0` added when they are
one too few. -/
theorem exists_middle_state (s : IdemState (n + 2) (j + 1))
    (h01 : ¬ (0 ∈ s.1 ∧ 1 ∈ s.1)) (h3 : countFrom s.1 3 ≤ (j : ℤ)) :
    ∃ s' : Finset ℕ, (∀ a ∈ s', a ≤ n) ∧ s'.card = j ∧
      ∀ t, 1 ≤ t → countFrom s' t = countFrom s.1 (t + 2) := by
  set B := (s.1.filter (3 ≤ ·)).image (· - 2) with hB
  have hmem : ∀ a, a ∈ B ↔ 1 ≤ a ∧ a + 2 ∈ s.1 := fun a => by
    simp only [hB, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨b, ⟨hb, h⟩, e⟩ => ⟨by omega, by rwa [show a + 2 = b by omega]⟩,
      fun ⟨h1, h⟩ => ⟨a + 2, ⟨h, by omega⟩, by omega⟩⟩
  have hcount : ∀ s' : Finset ℕ, (∀ a, 1 ≤ a → (a ∈ s' ↔ a + 2 ∈ s.1)) → ∀ t, 1 ≤ t →
      countFrom s' t = countFrom s.1 (t + 2) := fun s' h t ht => by
    unfold countFrom
    norm_cast
    refine Finset.card_bij' (fun a _ => a + 2) (fun a _ => a - 2) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨(h a (by omega)).1 ha.1, by omega⟩
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨(h (a - 2) (by omega)).2 (by rw [show a - 2 + 2 = a by omega]; exact ha.1), by omega⟩
    · intro a _; omega
    · intro a ha
      simp only [Finset.mem_filter] at ha
      omega
  have hle : ∀ a ∈ B, a ≤ n := fun a ha => by
    have := s.le _ ((hmem a).1 ha).2
    omega
  have hcard : (B.card : ℤ) = countFrom s.1 3 := by
    rw [← show countFrom B 1 = countFrom s.1 3 from
      hcount B (fun a ha => (hmem a).trans (and_iff_right ha)) 1 le_rfl]
    unfold countFrom
    rw [Finset.filter_true_of_mem fun a ha => ((hmem a).1 ha).1]
  have h0 := countFrom_eq_succ_add_ind s.1 0
  have h1 := countFrom_eq_succ_add_ind s.1 1
  have h2 := countFrom_eq_succ_add_ind s.1 2
  rw [countFrom_zero, s.card] at h0
  have hs : ind s.1 0 + ind s.1 1 ≤ 1 := by
    unfold SliceState.ind; split_ifs <;> simp_all
  have hs2 : ind s.1 2 ≤ 1 := by unfold SliceState.ind; split_ifs <;> norm_num
  simp only [show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl,
    show (2 : ℕ) + 1 = 3 from rfl] at h0 h1 h2
  by_cases hB' : B.card = j
  · exact ⟨B, hle, hB', hcount B fun a ha => (hmem a).trans (and_iff_right ha)⟩
  refine ⟨insert 0 B, ?_, ?_, hcount _ fun a ha => ?_⟩
  · simpa using hle
  · rw [Finset.card_insert_of_notMem fun h => by simpa using ((hmem 0).1 h).1]
    omega
  · rw [Finset.mem_insert, hmem]
    exact ⟨fun h => (h.resolve_left (by omega)).2, fun h => Or.inr ⟨ha, h⟩⟩

variable {r : Bool} {x y : MinGen (n + 2) (j + 1)} {z z' : MaxGen n j d}
  {as : List (PureElement (n + 2) (j + 1) S)}

/-- Vanishing below the minimum makes the spread weight vanish. -/
theorem vanishes_spread (hd : 1 ≤ d) (hz : aboveMaximum z.1 z.2 = belowMinimum x.1 x.2)
    (hz' : aboveMaximum z'.1 z'.2 = belowMinimum y.1 y.2)
    (he : countFrom z.1.1 d = countFrom z'.1.1 d) {W : ℕ → ℕ}
    (hv : Vanishes n (belowMinimum x.1 x.2).1 (belowMinimum y.1 y.2).1 W) :
    Vanishes (n + 2) z.1.1 z'.1.1 (spreadAt d W) := by
  rw [← hz, ← hz'] at hv
  exact (maxPair_aboveMaximum z.1 z.2).vanishes hd z.2.1.2 (maxPair_aboveMaximum z'.1 z'.2) he hv

/-- When the inputs are put out and spread, each state at which one starts lifts below the maximum
at `d + 2` with the count below. -/
theorem hasLift_of_mem (hd : 1 ≤ d) (hz : aboveMaximum z.1 z.2 = belowMinimum x.1 x.2)
    (hz' : aboveMaximum z'.1 z'.2 = belowMinimum y.1 y.2)
    (he : countFrom z.1.1 d = countFrom z'.1.1 d) (hc : Composable x.1 as y.1)
    (hs : Spells r (ofState r x.1.1) as)
    (hO : ¬ Vanishes (n + 2) z.1.1 z'.1.1 (spreadAt d (outWeight as)))
    {a : PureElement (n + 2) (j + 1) S} (ha : a ∈ as) :
    HasLift d (countFrom z.1.1 d) a.left := by
  set x' := belowMinimum x.1 x.2
  set y' := belowMinimum y.1 y.2
  have hlx := isLowering_belowMinimum x
  have hly := isLowering_belowMinimum y
  have hfree := free_of_spells x hs hc
  obtain ⟨v₀, v₁, rfl⟩ := List.append_of_mem ha
  obtain ⟨s, hcu, hcv⟩ := composable_append_iff.1 hc
  obtain rfl : a.left = s := hcv.1
  obtain ⟨hfa, hboth⟩ := hfree a ha
  have hL : 0 ∉ liftState x'.1 ∧ 1 ∈ liftState x'.1 := zero_notMem_liftState
  have hpure : ∀ b ∈ v₀ ++ a :: v₁, IsPure (n + 2) ⟨b.left.1, b.right.1, b.weight, ∅⟩ ∧
      Free b.left.1 b.weight := fun b hb =>
    ⟨⟨b.left.le, b.right.le, b.isPure.card_eq, b.min_le⟩, (hfree b hb).1⟩
  have hW₀ := (vanishes_walk hL (fun s => s.1) id v₀ x.1 a.left (fun _ => 0) hcu
    (fun b hb => hpure b (List.mem_append_left _ hb))
    (isPure_start hlx x.1.le (liftState_le x'.le))).1
  have hout : ¬ Vanishes n x'.1 y'.1 (outWeight (v₀ ++ a :: v₁)) := fun hv =>
    hO (vanishes_spread hd hz hz' he hv)
  have hclose : Close (liftState x'.1) a.left.1 := by
    by_contra hfar
    obtain ⟨hp, hv⟩ := vanishes_walk hL (fun s => s.1) id (a :: v₁) a.left y.1 _ hcv
      (fun b hb => hpure b (List.mem_append_right _ hb)) hW₀
    refine hout (vanishes_below (n := n + 2) (by omega) (preferred_of_gen y) hly hp
      (fun t ht => ?_) (hv (Or.inl (Or.inl hfar))))
    simp only [outWeight, if_neg (show ¬ t = 0 by omega), List.map_append, List.sum_append, id]
    simp
  have h3 : countFrom a.left.1 3 ≤ (j : ℤ) := by
    have := (hclose 2).2
    rw [(countFrom_liftState_low x'.1).2.1, x'.card] at this
    exact this
  obtain ⟨s', hs'le, hs'card, hs'count⟩ := exists_middle_state a.left hboth h3
  set P : ℕ → ℕ := fun t => if t = 0 then 0 else (v₀.map fun b => b.weight (t + 2)).sum
  set Q : ℕ → ℕ := fun t => if t = 0 then 0 else ((a :: v₁).map fun b => b.weight (t + 2)).sum
  have hPQ : (fun t => P t + Q t) = outWeight (v₀ ++ a :: v₁) := funext fun t => by
    by_cases ht : t = 0 <;> simp [P, Q, outWeight, ht]
  have hxcard : x'.1.card = s'.card := x'.card.trans hs'card.symm
  have hycard : s'.card = y'.1.card := hs'card.trans y'.card.symm
  have hP : ∀ t, |countFrom x'.1 t - countFrom s' t| ≤ P t := fun t => by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [countFrom_zero, hxcard]
    · rw [hlx.countFrom_eq ht, hs'count t ht]
      simpa [P, ht.ne'] using (sum_of_composable v₀ x.1 a.left hcu).1 (t + 2)
  have hQ : ∀ t, |countFrom s' t - countFrom y'.1 t| ≤ Q t := fun t => by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [countFrom_zero, hycard]
    · rw [hly.countFrom_eq ht, hs'count t ht]
      simpa [Q, ht.ne'] using (sum_of_composable (a :: v₁) a.left y.1 hcv).1 (t + 2)
  have hzp := maxPair_aboveMaximum z.1 z.2
  have hzp' := maxPair_aboveMaximum z'.1 z'.2
  rw [hz] at hzp
  rw [hz'] at hzp'
  have hc1 : Close x'.1 s' := by_contra fun h => hout <| hPQ ▸
    Vanishes.add_right x'.le hs'le hxcard hP hQ (Or.inl h)
  have hc2 : Close s' y'.1 := by_contra fun h => hout <| hPQ ▸
    Vanishes.add_left hs'le y'.le hycard hP hQ (Or.inl h)
  have hrange : countFrom s' d + 1 ≤ countFrom z.1.1 d ∧
      countFrom z.1.1 d ≤ countFrom s' (d - 1) + 1 := by_contra fun h => hO <| hPQ ▸
    hzp.vanishes_detour hd z.2.1.2 hzp' he hc1 hc2 x'.le hs'le hxcard hP hQ h
  obtain ⟨hr1, hr2⟩ := hrange
  rw [hs'count d hd] at hr1
  have hr2' : countFrom z.1.1 d ≤ countFrom a.left.1 (d + 1) + 1 := by
    rcases Nat.eq_or_lt_of_le hd with rfl | hd'
    · rw [show (1 : ℕ) - 1 = 0 from rfl, countFrom_zero, hs'card] at hr2
      have h0 := countFrom_eq_succ_add_ind a.left.1 0
      have h1 := countFrom_eq_succ_add_ind a.left.1 1
      rw [countFrom_zero, a.left.card] at h0
      have hs : ind a.left.1 0 + ind a.left.1 1 ≤ 1 := by
        unfold SliceState.ind; split_ifs <;> simp_all
      simp only [show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl] at *
      omega
    · rwa [hs'count (d - 1) (by omega), show d - 1 + 2 = d + 1 by omega] at hr2
  have := z.2.1.2
  exact exists_maxGen a.left (c := d + 2) (by omega) (by omega) hr1 (by simpa using hr2')

/-- When the inputs are put out and spread, the inputs spread between the lifts survive. -/
theorem not_vanishes_push (hd : 1 ≤ d) {g g' : MaxGen (n + 2) (j + 1) (d + 2)}
    (hg : IsPreferred (n + 2 + 2) 1 g.1.1) (hg' : IsPreferred (n + 2 + 2) 1 g'.1.1)
    (he : countFrom g.1.1 (d + 2) = countFrom g'.1.1 (d + 2))
    (hc : Composable (aboveMaximum g.1 g.2) as (aboveMaximum g'.1 g'.2))
    (hs : Spells r (ofState r (aboveMaximum g.1 g.2).1) as)
    (hO : ¬ Vanishes (n + 2) (belowMinimum g.1 hg).1 (belowMinimum g'.1 hg').1
      (spreadAt d (outWeight as))) :
    ∀ a ∈ as, ∀ b b' : MaxGen (n + 2) (j + 1) (d + 2), aboveMaximum b.1 b.2 = a.left →
      aboveMaximum b'.1 b'.2 = a.right → countFrom b.1.1 (d + 2) = countFrom g.1.1 (d + 2) →
        countFrom b'.1.1 (d + 2) = countFrom g.1.1 (d + 2) →
          ¬ Vanishes (n + 2 + 2) b.1.1 b'.1.1 (spreadAt (d + 2) a.weight) := by
  intro a ha b b' hb hb' hn hn' hv
  have hdn := g.2.1.2
  set N := countFrom g.1.1 (d + 2) with hN
  let x : MinGen (n + 2) (j + 1) := ⟨aboveMaximum g.1 g.2, preferred_above g hd hg⟩
  have hNd : countFrom (belowMinimum g.1 hg).1 d = N := countFrom_below g hd hg
  have hleft : ∀ c ∈ as, HasLift d N c.left := fun c hc' => by
    have := hasLift_of_mem (z := ⟨belowMinimum g.1 hg, allowed_below g hd hg⟩)
      (z' := ⟨belowMinimum g'.1 hg', allowed_below g' hd hg'⟩) (x := x)
      (y := ⟨aboveMaximum g'.1 g'.2, preferred_above g' hd hg'⟩) hd (aboveMaximum_below g hd hg)
      (aboveMaximum_below g' hd hg')
      (hNd.trans (he.trans (countFrom_below g' hd hg').symm)) hc hs hO hc'
    rwa [hNd] at this
  have hright := forall_right as _ _ hc hleft ⟨g', rfl, he.symm⟩
  have hfree := free_of_spells x hs hc
  have hpure : ∀ c ∈ as, IsPure (n + 2 + 2) ⟨liftAt d N c.left, liftAt d N c.right,
      spreadAt (d + 2) c.weight, ∅⟩ ∧ Free (liftAt d N c.left) (spreadAt (d + 2) c.weight) := by
    intro c hc'
    obtain ⟨p, hp1, hp2⟩ := hleft c hc'
    obtain ⟨q, hq1, hq2⟩ := hright c hc'
    rw [liftAt_eq p hp1 hp2, liftAt_eq q hq1 hq2]
    refine ⟨IsPure.spreadMax (p := ⟨c.left.1, c.right.1, c.weight, ∅⟩) (by omega) (by omega)
      ⟨c.left.le, c.right.le, c.isPure.card_eq, c.min_le⟩
      (hp1 ▸ maxPair_aboveMaximum p.1 p.2) (hq1 ▸ maxPair_aboveMaximum q.1 q.2)
      (hp2.trans hq2.symm) ∅, ?_⟩
    have hfc := (hfree c hc').1
    rw [← hp1] at hfc
    simp only [Free, legGap_above p hd] at hfc
    simpa [Free, spreadAt, show 1 < d + 2 by omega, show 2 < d + 2 by omega] using hfc
  have hl := isLowering_belowMinimum (⟨g.1, hg⟩ : MinGen (n + 2 + 2) (j + 1 + 1))
  have hl' := isLowering_belowMinimum (⟨g'.1, hg'⟩ : MinGen (n + 2 + 2) (j + 1 + 1))
  have hstart := isPure_start hl
    g.1.le (liftState_le (belowMinimum g.1 hg).le)
  rw [show g.1.1 = liftAt d N (aboveMaximum g.1 g.2) from (liftAt_eq g rfl hN.symm).symm] at hstart
  obtain ⟨hp, hwalk⟩ := vanishes_walk zero_notMem_liftState (liftAt d N) (spreadAt (d + 2)) as _ _
    (fun _ => 0) hc hpure hstart
  have hvend := hwalk (Or.inr ⟨a, ha, by rw [liftAt_eq b hb hn, liftAt_eq b' hb' hn']; exact hv⟩)
  rw [liftAt_eq g' rfl he.symm] at hp hvend
  refine hO (vanishes_below (n := n + 2 + 2) (by omega)
    (preferred_of_gen (⟨g'.1, hg'⟩ : MinGen (n + 2 + 2) (j + 1 + 1))) hl' hp (fun t ht => ?_) hvend)
  simp only [zero_add, spreadAt]
  by_cases h1 : t < d
  · simp [h1, show t + 2 < d + 2 by omega, outWeight, show t ≠ 0 by omega]
  by_cases h2 : t ≤ d + 1
  · simp [h1, h2, show ¬ t + 2 < d + 2 by omega, show t + 2 ≤ d + 2 + 1 by omega]
  · simp [h1, h2, show ¬ t + 2 < d + 2 by omega, show ¬ t + 2 ≤ d + 2 + 1 by omega, outWeight,
      show t - 2 ≠ 0 by omega, show t - 2 + 2 = t by omega]

end BorderedKnot.MaximumFirst
