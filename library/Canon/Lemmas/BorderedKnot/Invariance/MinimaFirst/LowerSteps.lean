/-
Steps of the inner of two leftmost minima away from its legs.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstLetters

/-!
# Steps of a leftmost minimum away from its legs

A leftmost minimum reads an element with nothing at the legs as a loop and puts out the same
element two places to the left.  So a list of such elements is read one at a time, in one way
only, and a product over the minimum feeds it to the upper factor with its labels at the legs of
that one moved two places.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.outerLabel`: the label of an element at the points `3` and `4`.

## Main results

* `BorderedKnot.MinimaFirst.loopStep_data`: a step that reads such an element.
* `BorderedKnot.MinimaFirst.loopSteps_unique`: there is one sequence of them for a list.
* `BorderedKnot.MinimaFirst.loopSteps_outputs`: what it puts out.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations MinimumQuotient MinimumVertex

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- The label of an element read at the points `3` and `4` as at the legs of a leftmost minimum
with the given orientation. -/
def outerLabel (r : Bool) (a : PureElement m k S) : ℕ × ℕ × Bool :=
  (a.weight (dn r + 2), a.weight (up r + 2), decide (up r + 2 ∈ a.gens))

/-- The label of an element at the legs of a leftmost minimum. -/
def legLabel (r : Bool) (a : PureElement m k S) : ℕ × ℕ × Bool :=
  (a.weight (dn r), a.weight (up r), decide (up r ∈ a.gens))

/-- A step of a leftmost minimum that reads elements with nothing at the legs. -/
theorem loopStep_data {x z : MinGen m k} {as : List (PureElement m k S)}
    {b : PureElement (m - 2) (k - 1) (minimumPoints 1 S)} (hclear : ∀ a ∈ as, ClearLegs a)
    (h : coeff ((firstMinimum m k (minimumPoints 1 S) S).op x as z) b ≠ 0) :
    ∃ a, as = [a] ∧ a.left = x.1 ∧ z.1 = a.right ∧ b.left = belowMinimum x.1 x.2 ∧
      b.right = belowMinimum z.1 z.2 ∧ b.weight = outWeight [a] ∧ b.gens = outGens [a] := by
  obtain ⟨a, l, rfl, hfit, hz, ⟨w, ⟨hloop, -⟩ | hp⟩, e1, e2, e3, e4⟩ := firstMinimum_coeff h
  · obtain ⟨c, hc, -⟩ := hloop
    obtain ⟨rfl, rfl⟩ := List.cons.inj hc
    exact ⟨a, rfl, hfit.1.1, hz, e1, e2, e3, e4⟩
  · exact absurd (hclear a (List.mem_cons_self ..))
      (not_clearLegs_of_isPath hp a (List.mem_cons_self ..))

/-- What such a step puts out at the legs of the minimum below. -/
theorem legLabel_out (r : Bool) {a : PureElement m k S}
    {b : PureElement (m - 2) (k - 1) (minimumPoints 1 S)} (hw : b.weight = outWeight [a])
    (hg : b.gens = outGens [a]) : legLabel r b = outerLabel r a := by
  have h1 : 1 ≤ dn r ∧ 1 ≤ up r := by cases r <;> simp [up, dn]
  simp [legLabel, outerLabel, hw, hg, outWeight, mem_outGens, show dn r ≠ 0 by omega,
    show up r ≠ 0 by omega, h1.2]

/-- Only one sequence of steps reads a given list of elements with nothing at the legs. -/
theorem loopSteps_unique :
    ∀ (l l' : List (firstMinimum m k (minimumPoints 1 S) S).Step) (x y y' : MinGen m k),
      (∀ a ∈ (l.map fun s => s.1).flatten, ClearLegs a) →
      (l.map fun s => s.1).flatten = (l'.map fun s => s.1).flatten →
      (firstMinimum m k (minimumPoints 1 S) S).pathCoeff x l y ≠ 0 →
      (firstMinimum m k (minimumPoints 1 S) S).pathCoeff x l' y' ≠ 0 → l = l'
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], (u, b, z) :: _, x, _, _, _, hfl, _, hl' => by
    have hu : u = [] := (List.append_eq_nil_iff.1 hfl.symm).1
    subst hu
    have := left_ne_zero_of_mul hl'
    rw [firstMinimum_op_nil] at this
    exact absurd rfl this
  | (u, b, z) :: _, [], x, _, _, _, hfl, hl, _ => by
    have hu : u = [] := (List.append_eq_nil_iff.1 hfl).1
    subst hu
    have := left_ne_zero_of_mul hl
    rw [firstMinimum_op_nil] at this
    exact absurd rfl this
  | (u, b, z) :: l, (u', b', z') :: l', x, y, y', hclear, hfl, hl, hl' => by
    simp only [pathCoeff] at hl hl'
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hl
    obtain ⟨hb', hr'⟩ := mul_ne_zero_iff.1 hl'
    simp only [List.map_cons, List.flatten_cons] at hclear hfl
    obtain ⟨a, rfl, -, e, f1, f2, f3, f4⟩ :=
      loopStep_data (fun c hc => hclear c (List.mem_append_left _ hc)) hb
    obtain ⟨a', rfl, -, e', g1, g2, g3, g4⟩ :=
      loopStep_data (fun c hc => hclear c (hfl ▸ List.mem_append_left _ hc)) hb'
    simp only [List.singleton_append, List.cons.injEq] at hfl
    obtain ⟨rfl, hfl⟩ := hfl
    obtain rfl : z = z' := Subtype.ext (e.trans e'.symm)
    obtain rfl : b = b' := PureElement.toPure_injective (by
      simp only [PureElement.toPure, f1, f2, f3, f4, g1, g2, g3, g4])
    exact congrArg _ (loopSteps_unique l l' z y y'
      (fun c hc => hclear c (List.mem_append_right _ hc)) hfl hr hr')

/-- The outputs of steps that read elements with nothing at the legs: composable below, with the
labels at the legs below those of the elements at `3` and `4`. -/
theorem loopSteps_outputs (r : Bool) :
    ∀ (l : List (firstMinimum m k (minimumPoints 1 S) S).Step) (x y : MinGen m k),
      (∀ a ∈ (l.map fun s => s.1).flatten, ClearLegs a) →
      (firstMinimum m k (minimumPoints 1 S) S).pathCoeff x l y ≠ 0 →
      Composable (belowMinimum x.1 x.2) ((firstMinimum m k (minimumPoints 1 S) S).outputsOf l)
          (belowMinimum y.1 y.2) ∧
        ((firstMinimum m k (minimumPoints 1 S) S).outputsOf l).map (legLabel r) =
          (l.map fun s => s.1).flatten.map (outerLabel r) ∧
        ∀ b ∈ (firstMinimum m k (minimumPoints 1 S) S).outputsOf l,
          ∃ a ∈ (l.map fun s => s.1).flatten, ∀ t, 1 ≤ t →
            b.weight t = a.weight (t + 2) ∧ (t ∈ b.gens → t + 2 ∈ a.gens)
  | [], x, y, _, h => by
    obtain rfl : x = y := by
      by_contra hne
      exact h (if_neg hne)
    exact ⟨rfl, rfl, by simp [outputsOf]⟩
  | (u, b, z) :: l, x, y, hclear, h => by
    simp only [pathCoeff] at h
    obtain ⟨hb, hl⟩ := mul_ne_zero_iff.1 h
    simp only [List.map_cons, List.flatten_cons] at hclear ⊢
    obtain ⟨a, rfl, -, -, f1, f2, f3, f4⟩ :=
      loopStep_data (fun c hc => hclear c (List.mem_append_left _ hc)) hb
    obtain ⟨hc, hlab, hdata⟩ := loopSteps_outputs r l z y
      (fun c hc => hclear c (List.mem_append_right _ hc)) hl
    refine ⟨?_, ?_, ?_⟩
    · change b.left = _ ∧ Composable b.right _ _
      rw [f1, f2]
      exact ⟨rfl, hc⟩
    · simp only [outputsOf, List.map_cons, List.singleton_append, legLabel_out r f3 f4] at hlab ⊢
      rw [hlab]
    · intro c hc'
      simp only [outputsOf, List.map_cons, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · refine ⟨a, List.mem_append_left _ (List.mem_singleton.2 rfl), fun t ht => ?_⟩
        simp [f3, f4, outWeight, mem_outGens, show t ≠ 0 by omega, ht]
      · obtain ⟨a', ha', e⟩ := hdata c hc'
        exact ⟨a', List.mem_append_right _ ha', e⟩

/-- A weight at one point beside which an interval of both states is occupied, or which is less
than two, does not vanish. -/
theorem not_vanishes_of_point {n t : ℕ} {x y : Finset ℕ} {W : ℕ → ℕ}
    (hxy : ∀ s, s ≠ t → countFrom x s = countFrom y s) (hW : ∀ s, s ≠ t → W s = 0)
    (h2 : W t < 2 ∨ t - 1 ∈ x ∩ y ∨ t ∈ x ∩ y) : ¬ Vanishes n x y W := by
  rintro (hc | ⟨i, j, hij, -, hi, hj, hrun⟩)
  · refine hc fun a => ?_
    have e1 := countFrom_eq_succ_add_ind x a
    have e2 := countFrom_eq_succ_add_ind y a
    have b1 := ind_le_one x a
    have b2 := ind_le_one y a
    rcases eq_or_ne a t with rfl | ha
    · have := hxy (a + 1) (by omega)
      omega
    · have := hxy a ha
      omega
  · obtain rfl : j = t := by_contra fun h => by
      have := (hrun j hij le_rfl).2
      rw [hW j h] at this
      omega
    obtain rfl : i + 1 = j := by_contra fun h => by
      have := (hrun (i + 1) (by omega) (by omega)).2
      rw [hW (i + 1) h] at this
      omega
    rcases h2 with h2 | h2 | h2
    · have := (hrun (i + 1) (by omega) le_rfl).2
      omega
    · exact hi (by simpa using h2)
    · exact hj h2

/-- An element with weight at one point away from the legs, between generators of a leftmost
minimum, is read by it as a loop. -/
theorem exists_loopStep {t : ℕ} (ht : 1 ≤ t) (a : PureElement m k S)
    (x z : MinGen m k) (hx : a.left = x.1) (hz : a.right = z.1) (hclear : ClearLegs a)
    (hoff : ∀ s, s ≠ t + 2 → a.weight s = 0)
    (h2 : a.weight (t + 2) < 2 ∨
      t - 1 ∈ (belowMinimum x.1 x.2).1 ∩ (belowMinimum z.1 z.2).1 ∨
      t ∈ (belowMinimum x.1 x.2).1 ∩ (belowMinimum z.1 z.2).1) :
    ∃ b, coeff ((firstMinimum m k (minimumPoints 1 S) S).op x [a] z) b ≠ 0 := by
  have hc : Composable x.1 [a] z.1 := ⟨hx, hz⟩
  obtain ⟨o1, o2, o3, o4⟩ := out_data (S₂ := minimumPoints 1 S) hc rfl
  have hW : ∀ s, s ≠ t → outWeight [a] s = 0 := fun s hs => by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp [outWeight]
    · simp [outWeight, show s ≠ 0 by omega, hoff (s + 2) (by omega)]
  have hcount : ∀ s, s ≠ t →
      countFrom (belowMinimum x.1 x.2).1 s = countFrom (belowMinimum z.1 z.2).1 s := fun s hs => by
    have := o1 s
    rw [hW s hs, Nat.cast_zero, abs_nonpos_iff] at this
    omega
  have h2' : outWeight [a] t < 2 ∨
      t - 1 ∈ (belowMinimum x.1 x.2).1 ∩ (belowMinimum z.1 z.2).1 ∨
      t ∈ (belowMinimum x.1 x.2).1 ∩ (belowMinimum z.1 z.2).1 := by
    simpa [outWeight, show t ≠ 0 by omega] using h2
  obtain ⟨b, hb⟩ : ∃ b, PureElement.ofData (S := minimumPoints 1 S) (belowMinimum x.1 x.2)
      (belowMinimum z.1 z.2) (outWeight [a]) (outGens [a]) = some b :=
    ⟨_, dif_pos ⟨o1, o2, o3, o4, not_vanishes_of_point hcount hW h2'⟩⟩
  refine ⟨b, ?_⟩
  have hloop : Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) x.1.1) [a] := by
    obtain ⟨c1, c2, g1, g2⟩ := hclear
    refine ⟨_, .inl ⟨⟨a, rfl, rfl, c1, c2, ?_⟩, (values_ofState _ _).2⟩⟩
    split_ifs <;> assumption
  have hfit : Fits ∅ x.1 a [] := ⟨⟨hx, rfl⟩, List.pairwise_singleton .., by simp⟩
  rw [firstMinimum_op_cons, if_pos ⟨hfit, hz.symm, hloop⟩, hb, ofOption, coeff_eq,
    toFinsupp_basisElem, Finsupp.single_eq_same]
  exact one_ne_zero

/-- A step in front of a sequence of steps. -/
theorem exists_loopSteps_cons {x z y : MinGen m k} {a : PureElement m k S}
    {w : List (PureElement m k S)}
    (ha : ∃ b, coeff ((firstMinimum m k (minimumPoints 1 S) S).op x [a] z) b ≠ 0)
    (hw : ∃ l, (l.map fun s => s.1).flatten = w ∧
      (firstMinimum m k (minimumPoints 1 S) S).pathCoeff z l y ≠ 0) :
    ∃ l, (l.map fun s => s.1).flatten = a :: w ∧
      (firstMinimum m k (minimumPoints 1 S) S).pathCoeff x l y ≠ 0 := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨l, rfl, hl⟩ := hw
  exact ⟨([a], b, z) :: l, rfl, mul_ne_zero hb hl⟩

end BorderedKnot.MinimaFirst
