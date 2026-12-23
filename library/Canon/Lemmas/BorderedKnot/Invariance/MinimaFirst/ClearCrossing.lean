/-
A crossing on inputs without weight up to its second point.
-/
import Canon.Lemmas.BorderedKnot.MinimumMoves

/-!
# A crossing to the left of all the weights

A positive crossing reads inputs whose weights vanish at every point up to its second one one at
a time, keeping the corner, and puts out the same data at the states below: only without input
can a side corner go south, and south is then kept.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.IsLowFree`: no weight up to a point.

## Main results

* `BorderedKnot.MinimaFirst.crossing_op_lowFree`: one such input.
* `BorderedKnot.MinimaFirst.crossing_lowFree_steps`: steps that read such inputs.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k i n : ℕ} {S : Finset ℕ}

/-- No weight and no exterior generator at a point up to `n`. -/
def IsLowFree (n : ℕ) (a : PureElement m k S) : Prop :=
  ∀ t ≤ n, a.totalWeight t = 0

/-- No exterior generator up to the bound. -/
theorem IsLowFree.notMem {a : PureElement m k S} (h : IsLowFree n a) {t : ℕ} (ht : t ≤ n) :
    t ∉ a.gens := fun e => by
  have := h t ht
  simp [PureElement.totalWeight, e] at this

/-- No monomial weight up to the bound. -/
theorem IsLowFree.weight_eq {a : PureElement m k S} (h : IsLowFree n a) {t : ℕ} (ht : t ≤ n) :
    a.weight t = 0 := by
  have := h t ht
  simp only [PureElement.totalWeight] at this
  omega

/-- Smaller bounds follow. -/
theorem IsLowFree.mono {a : PureElement m k S} (h : IsLowFree n a) {n' : ℕ} (hn : n' ≤ n) :
    IsLowFree n' a :=
  fun t ht => h t (ht.trans hn)

/-- The counts at the ends of a composable list without weight up to a bound. -/
theorem count_eq_of_lowFree : ∀ {as : List (PureElement m k S)} {x y : IdemState m k},
    Composable x as y → (∀ a ∈ as, IsLowFree n a) → ∀ t ≤ n, countFrom x.1 t = countFrom y.1 t
  | [], x, y, h, _, t, _ => by rw [show x = y from h]
  | a :: as, x, y, h, hlow, t, ht => by
    have h1 := a.min_le t
    rw [(hlow a (List.mem_cons_self ..)).weight_eq ht, Nat.cast_zero, abs_nonpos_iff] at h1
    rw [← h.1, ← count_eq_of_lowFree h.2 (fun b hb => hlow b (List.mem_cons_of_mem _ hb)) t ht]
    omega

/-- Membership below the bound is kept. -/
theorem mem_iff_of_lowFree {as : List (PureElement m k S)} {x y : IdemState m k}
    (h : Composable x as y) (hlow : ∀ a ∈ as, IsLowFree n a) {t : ℕ} (ht : t < n) :
    t ∈ x.1 ↔ t ∈ y.1 := by
  have h1 := count_eq_of_lowFree h hlow t ht.le
  have h2 := count_eq_of_lowFree h hlow (t + 1) ht
  have := countFrom_eq_succ_add_ind x.1 t
  have := countFrom_eq_succ_add_ind y.1 t
  constructor <;> intro h3 <;> by_contra h4 <;> simp [ind, h3, h4] at * <;> omega

/-- One input without weight up to the second point is put out with the same data, and the corner
is kept. -/
theorem crossing_op_lowFree (hn : i + 1 ≤ n) {X Y : CrossingState m k i} {a : PureElement m k S}
    (ha : IsLowFree n a) (hc : a.left = X.upper ∧ a.right = Y.upper) :
    (positiveCrossing m k S i).op X [a] Y =
      if Y.corner = X.corner then
        ofOption (PureElement.ofData X.lower Y.lower a.weight a.gens) else 0 := by
  have hp := ha.weight_eq (t := i) (by omega)
  have hq := ha.weight_eq hn
  have hgi := ha.notMem (t := i) (by omega)
  have hgj := ha.notMem hn
  have hmem : i ∈ X.upper.1 ↔ i ∈ Y.upper.1 :=
    mem_iff_of_lowFree (as := [a]) ⟨hc.1, hc.2⟩ (List.forall_mem_singleton.2 ha) (by omega)
  have hout : X.corner = Y.corner →
      crossingOutput (S := S) i X Y a.totalWeight a.gens ∅ =
        ofOption (PureElement.ofData X.lower Y.lower a.weight a.gens) := fun e => by
    have himage : (a.gens \ ∅).image (Equiv.swap i (i + 1)) = a.gens := by
      ext t
      rw [Finset.sdiff_empty, Finset.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rwa [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hgi hs)
          (by rintro rfl; exact hgj hs)]
      · exact fun ht => ⟨t, ht, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hgi ht)
          (by rintro rfl; exact hgj ht)⟩
    unfold crossingOutput
    rw [himage]
    refine pureOf_eq _ _ _ a.weight _ fun t => ?_
    rw [e, sub_self, sub_self]
    simp only [Int.zero_ediv, ite_self, add_zero]
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp_all [PureElement.totalWeight]
  have hXf : X.corner.Fits i X.upper.1 := X.2.2
  have hYf : Y.corner.Fits i Y.upper.1 := Y.2.2
  simp only [positiveCrossing]
  rw [if_pos (show Composable X.upper [a] Y.upper from hc)]
  unfold crossingOne
  revert hXf hYf hout
  rcases hXc : X.corner <;> rcases hYc : Y.corner <;> intro hout hXf hYf <;>
    simp_all [crossingMoves, Corner.Fits]

/-- A step that reads such inputs goes south without input or keeps the corner and reads one. -/
theorem crossing_lowFree_step (hn : i + 1 ≤ n) {X Z : CrossingState m k i}
    {u : List (PureElement m k S)} (hu : ∀ a ∈ u, IsLowFree n a)
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (hb : coeff ((positiveCrossing m k S i).op X u Z) b ≠ 0) :
    ((X.corner = .west ∨ X.corner = .east) ∧ Z.corner = .south) ∨
      ∃ a, u = [a] ∧ a.left = X.upper ∧ a.right = Z.upper ∧ Z.corner = X.corner ∧
        b.weight = a.weight ∧ b.gens = a.gens ∧ b.left = X.lower ∧ b.right = Z.lower := by
  obtain ⟨hc, -, -, -, d, -, ⟨-, -, hh⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hl, -, hs, -⟩⟩ :=
    positiveCrossing_coeff_cases hb
  · exact Or.inl hh
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    have hc' : a.left = X.upper ∧ a.right = Z.upper := hc
    rw [crossing_op_lowFree hn (hu a (List.mem_singleton_self a)) hc'] at hb
    split_ifs at hb with he
    · obtain ⟨e1, e2, e3, e4⟩ := PureElement.eq_of_ofData (eq_some_of_coeff_ne_zero hb)
      exact Or.inr ⟨a, rfl, hc'.1, hc'.2, he, e3, e4, e1, e2⟩
    · exact absurd rfl hb
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    have hc' : a.left = X.upper ∧ a.right = Z.upper := hc
    rw [crossing_op_lowFree hn (hu a (List.mem_singleton_self a)) hc'] at hb
    split_ifs at hb with he
    · obtain ⟨e1, e2, e3, e4⟩ := PureElement.eq_of_ofData (eq_some_of_coeff_ne_zero hb)
      exact Or.inr ⟨a, rfl, hc'.1, hc'.2, he, e3, e4, e1, e2⟩
    · exact absurd rfl hb
  · obtain ⟨a, a', rfl⟩ := List.length_eq_two.1 hl
    refine absurd ?_ hb
    simp only [positiveCrossing]
    rw [if_pos hc]
    unfold crossingTwo
    rw [if_neg fun hh => hh.2.2.2.1 (compare_eq_iff_eq.2 (by
      rw [(hu a (by simp)).weight_eq (t := i) (by omega), (hu a (by simp)).weight_eq hn]))]
    rfl

/-- South is kept on such inputs. -/
theorem crossing_lowFree_south (hn : i + 1 ≤ n) :
    ∀ (l : List (positiveCrossing m k S i).Step) (X Y : CrossingState m k i),
      X.corner = .south → (∀ a ∈ (l.map fun s => s.1).flatten, IsLowFree n a) →
      (positiveCrossing m k S i).pathCoeff X l Y ≠ 0 → Y.corner = .south
  | [], X, Y, hX, _, h => (eq_of_nil h) ▸ hX
  | (u, b, Z) :: l, X, Y, hX, hlow, h => by
    simp only [pathCoeff] at h
    obtain ⟨hb, hl⟩ := mul_ne_zero_iff.1 h
    simp only [List.map_cons, List.flatten_cons] at hlow
    refine crossing_lowFree_south hn l Z Y ?_ (fun a ha => hlow a (List.mem_append_right _ ha)) hl
    rcases crossing_lowFree_step hn (fun a ha => hlow a (List.mem_append_left _ ha)) hb with
      ⟨-, hZ⟩ | ⟨a, -, -, -, hZ, -⟩
    exacts [hZ, hZ.trans hX]
where
  eq_of_nil {X Y : CrossingState m k i} (h : (positiveCrossing m k S i).pathCoeff X [] Y ≠ 0) :
      X = Y := by
    by_contra hne
    exact h (if_neg hne)

/-- Steps between equal corners read such inputs one at a time and keep the corner. -/
theorem crossing_lowFree_steps (hn : i + 1 ≤ n) :
    ∀ (l : List (positiveCrossing m k S i).Step) (X Y : CrossingState m k i),
      X.corner = Y.corner → (∀ a ∈ (l.map fun s => s.1).flatten, IsLowFree n a) →
      (positiveCrossing m k S i).pathCoeff X l Y ≠ 0 →
      ((positiveCrossing m k S i).outputsOf l).length = (l.map fun s => s.1).flatten.length ∧
        (∀ b ∈ (positiveCrossing m k S i).outputsOf l, IsLowFree n b) ∧
        ∀ a, (l.map fun s => s.1).flatten = [a] → ∃ b, l = [([a], b, Y)] ∧
          coeff ((positiveCrossing m k S i).op X [a] Y) b ≠ 0
  | [], X, Y, _, _, _ => ⟨rfl, by simp [outputsOf], fun a ha => by simp at ha⟩
  | (u, b, Z) :: l, X, Y, hXY, hlow, h => by
    simp only [pathCoeff] at h
    obtain ⟨hb, hl⟩ := mul_ne_zero_iff.1 h
    simp only [List.map_cons, List.flatten_cons] at hlow ⊢
    rcases crossing_lowFree_step hn (fun a ha => hlow a (List.mem_append_left _ ha)) hb with
      ⟨hX, hZ⟩ | ⟨a, rfl, -, -, hZ, hW, hJ, -, -⟩
    · have := crossing_lowFree_south hn l Z Y hZ
        (fun a ha => hlow a (List.mem_append_right _ ha)) hl
      rw [← hXY] at this
      rcases hX with e | e <;> rw [e] at this <;> cases this
    obtain ⟨hlen, hout, -⟩ := crossing_lowFree_steps hn l Z Y (hZ.trans hXY)
      (fun c hc => hlow c (List.mem_append_right _ hc)) hl
    refine ⟨?_, ?_, fun c hc => ?_⟩
    · simpa [outputsOf, Nat.add_comm] using hlen
    · intro c hc
      simp only [outputsOf, List.map_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · intro t ht
        have := hlow a (List.mem_append_left _ (List.mem_singleton_self a)) t ht
        simpa [PureElement.totalWeight, hW, hJ] using this
      · exact hout c hc
    · simp only [List.singleton_append, List.cons.injEq] at hc
      obtain ⟨rfl, hnil⟩ := hc
      have hlen0 : l = [] := List.length_eq_zero_iff.1 (by
        rw [hnil] at hlen
        simpa [outputsOf] using hlen)
      subst hlen0
      obtain rfl := crossing_lowFree_south.eq_of_nil hl
      exact ⟨b, rfl, hb⟩

end BorderedKnot.MinimaFirst
