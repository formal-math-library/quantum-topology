/-
The pairing of the points below a row from the one above it.
-/
import Canon.BorderedKnot.Minimum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Pairings of the points of a line through a row

A type D structure is adapted to a pairing of the points of its line.  Below a crossing, a
maximum or a minimum the points are paired by following the arcs of the piece and the pairs above.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.crossingPairing`, `BorderedKnot.maximumPairing`, `BorderedKnot.minimumPairing`:
  the pairings below the three kinds of rows.
* `BorderedKnot.crossingPairing_isOrientedMatching`, `maximumPairing_isOrientedMatching`,
  `minimumPairing_isOrientedMatching`: they are oriented matchings.
-/

namespace BorderedKnot

open DAOperations

variable {m : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}

/-- The position, on the side of an extremum at `c` without ends, of the point `t` of the other
side that is not one of the two ends. -/
def dropEnds (c t : ℕ) : ℕ :=
  if t < c then t else t - 2

/-- The pairing below a crossing. -/
def crossingPairing (i : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  Equiv.swap i (i + 1) (f (Equiv.swap i (i + 1) t))

/-- The pairing below a maximum at `c`: its two ends form a new pair. -/
def maximumPairing (c : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t = c then c + 1 else if t = c + 1 then c else shiftUp c (f (dropEnds c t))

/-- The pairing below a minimum at `c`: a point paired above with an end of the minimum goes on to
the point paired with the other end. -/
def minimumPairing (c : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  dropEnds c
    (if f (shiftUp c t) = c then f (c + 1)
    else if f (shiftUp c t) = c + 1 then f c else f (shiftUp c t))

/-- A point moved up is neither of the two ends. -/
theorem shiftUp_ne (c t : ℕ) : shiftUp c t ≠ c ∧ shiftUp c t ≠ c + 1 := by
  unfold shiftUp
  split_ifs <;> omega

/-- A point moved up and dropped is itself. -/
theorem dropEnds_shiftUp (c t : ℕ) : dropEnds c (shiftUp c t) = t := by
  unfold dropEnds shiftUp
  split_ifs <;> omega

/-- A point other than the ends, dropped and moved up, is itself. -/
theorem shiftUp_dropEnds {c s : ℕ} (h : s ≠ c) (h' : s ≠ c + 1) :
    shiftUp c (dropEnds c s) = s := by
  unfold dropEnds shiftUp
  split_ifs <;> omega

/-- Moving up keeps the points of the slice. -/
theorem shiftUp_mem_Icc {c t : ℕ} (ht : t ∈ Finset.Icc 1 m) :
    shiftUp c t ∈ Finset.Icc 1 (m + 2) := by
  rw [Finset.mem_Icc] at ht ⊢
  unfold shiftUp
  split_ifs <;> omega

/-- Dropping keeps the points of the slice other than the ends. -/
theorem dropEnds_mem_Icc {c s : ℕ} (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    (hs : s ∈ Finset.Icc 1 (m + 2)) (h : s ≠ c) (h' : s ≠ c + 1) :
    dropEnds c s ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc] at hs ⊢
  unfold dropEnds
  split_ifs <;> omega

/-- A sum over a line with the two ends of an extremum is the sum over the other line and the
two values at the ends. -/
theorem sum_shiftUp {M : Type*} [AddCommMonoid M] {c : ℕ} (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    (g : ℕ → M) : ∑ s ∈ Finset.Icc 1 (m + 2), g s =
      (∑ t ∈ Finset.Icc 1 m, g (shiftUp c t)) + (g c + g (c + 1)) := by
  have h : Finset.Icc 1 (m + 2) =
      (Finset.Icc 1 m).image (shiftUp c) ∪ {c, c + 1} := by
    ext s
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hs
      by_cases h : s = c ∨ s = c + 1
      · exact Or.inr h
      · simp only [not_or] at h
        exact Or.inl ⟨_, dropEnds_mem_Icc hc hcm hs h.1 h.2, shiftUp_dropEnds h.1 h.2⟩
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
      · exact shiftUp_mem_Icc ht
      · exact Finset.mem_Icc.2 ⟨hc, by omega⟩
      · exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hd : Disjoint ((Finset.Icc 1 m).image (shiftUp c)) {c, c + 1} :=
    Finset.disjoint_left.2 fun s hs hs' => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hs
      simp [shiftUp_ne c t] at hs'
  rw [h, Finset.sum_union hd, Finset.sum_pair (by omega : c ≠ c + 1),
    Finset.sum_image fun a _ b _ e => by
      simpa [dropEnds_shiftUp] using congrArg (dropEnds c) e]

/-- What it says that a pairing is an oriented matching of the points of one line. -/
theorem pairing_spec (hA : IsOrientedMatching m S 0 ∅ (Sum.map f id)) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 m) :
    f t ∈ Finset.Icc 1 m ∧ f (f t) = t ∧ f t ≠ t ∧ (f t ∈ S ↔ t ∉ S) := by
  obtain ⟨h1, h2, h3, h4⟩ := hA (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)
  simp only [Sum.map_inl, IsUpward, Sum.elim_inl, Sum.isLeft_inl, ne_eq, not_true_eq_false,
    iff_false] at h1 h2 h3 h4
  refine ⟨Finset.inl_mem_disjSum.1 h1, Sum.inl_injective h2, fun e => h3 (by rw [e]), ?_⟩
  by_cases h : t ∈ S <;> simp_all

/-- A fixed-point-free involution that joins upward to downward points is an oriented matching of
one line. -/
theorem pairing_isOrientedMatching
    (h : ∀ t ∈ Finset.Icc 1 m, f t ∈ Finset.Icc 1 m ∧ f (f t) = t ∧ f t ≠ t ∧ (f t ∈ S ↔ t ∉ S)) :
    IsOrientedMatching m S 0 ∅ (Sum.map f id) := by
  rintro (t | t) hp
  · obtain ⟨h1, h2, h3, h4⟩ := h t (Finset.inl_mem_disjSum.1 hp)
    refine ⟨Finset.inl_mem_disjSum.2 h1, congrArg Sum.inl h2, fun e => h3 (Sum.inl_injective e),
      ?_⟩
    by_cases ht : t ∈ S <;> simp_all [IsUpward]
  · simp [boundaryPoints] at hp

variable {S₂ : Finset ℕ} {i c : ℕ}

/-- A sum over a line is unchanged by the exchange of two of its points. -/
theorem sum_swap_Icc {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    (h : ∀ {t}, t ∈ Finset.Icc 1 m → Equiv.swap i (i + 1) t ∈ Finset.Icc 1 m) :
    ∑ t ∈ Finset.Icc 1 m, g (Equiv.swap i (i + 1) t) = ∑ t ∈ Finset.Icc 1 m, g t :=
  Finset.sum_nbij' (Equiv.swap i (i + 1)) (Equiv.swap i (i + 1)) (fun _ => h) (fun _ => h)
    (fun t _ => Equiv.swap_apply_self _ _ t) (fun t _ => Equiv.swap_apply_self _ _ t)
    fun _ _ => rfl

/-- The pairing below a crossing, seen above it. -/
theorem swap_crossingPairing (i : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    Equiv.swap i (i + 1) (crossingPairing i f t) = f (Equiv.swap i (i + 1) t) :=
  Equiv.swap_apply_self _ _ _

/-- The pairing below a crossing is an oriented matching. -/
theorem crossingPairing_isOrientedMatching
    (hX : IsOrientedMatching m S₂ m S (crossingArcs i))
    (hA : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    IsOrientedMatching m S₂ 0 ∅ (Sum.map (crossingPairing i f) id) := by
  refine pairing_isOrientedMatching fun t ht => ?_
  obtain ⟨hs, -, -, ho⟩ := hX (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)
  simp only [crossingArcs, Sum.elim_inl, IsUpward, Sum.elim_inr, Sum.isLeft_inl,
    Sum.isLeft_inr, ne_eq, Bool.true_eq_false, not_false_eq_true, iff_true] at hs ho
  obtain ⟨h1, h2, h3, h4⟩ := pairing_spec hA (Finset.inr_mem_disjSum.1 hs)
  obtain ⟨hs', -, -, ho'⟩ := hX (Sum.inr (f (Equiv.swap i (i + 1) t)))
    (Finset.inr_mem_disjSum.2 h1)
  simp only [crossingArcs, Sum.elim_inl, IsUpward, Sum.elim_inr, Sum.isLeft_inl,
    Sum.isLeft_inr, ne_eq, Bool.false_eq_true, not_false_eq_true, iff_true] at hs' ho'
  refine ⟨Finset.inl_mem_disjSum.1 hs', ?_, fun e => h3 ?_, ?_⟩
  · simp [crossingPairing, Equiv.swap_apply_self, h2]
  · have := congrArg (Equiv.swap i (i + 1)) e
    rwa [swap_crossingPairing] at this
  · rw [crossingPairing, ← ho', h4, ho]

/-- The pairing below a maximum on a point other than its ends. -/
theorem maximumPairing_shiftUp (c : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    maximumPairing c f (shiftUp c t) = shiftUp c (f t) := by
  rw [maximumPairing, if_neg (shiftUp_ne c t).1, if_neg (shiftUp_ne c t).2, dropEnds_shiftUp]

/-- The pairing below a maximum is an oriented matching. -/
theorem maximumPairing_isOrientedMatching (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    (hX : IsOrientedMatching (m + 2) S₂ m S (maximumArcs c))
    (hA : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    IsOrientedMatching (m + 2) S₂ 0 ∅ (Sum.map (maximumPairing c f) id) := by
  refine pairing_isOrientedMatching fun t ht => ?_
  have hcc : c ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.2 ⟨hc, by omega⟩
  obtain ⟨hc1, -, -, ho⟩ := hX (Sum.inl c) (Finset.inl_mem_disjSum.2 hcc)
  simp only [maximumArcs, Sum.elim_inl, if_true, IsUpward, Sum.isLeft_inl, ne_eq,
    not_true_eq_false, iff_false] at hc1 ho
  by_cases h1 : t = c
  · subst h1
    simp only [maximumPairing, if_true, Nat.succ_ne_self, if_false]
    refine ⟨Finset.inl_mem_disjSum.1 hc1, trivial, by omega, ?_⟩
    by_cases h : t ∈ S₂ <;> simp_all
  by_cases h2 : t = c + 1
  · subst h2
    simp only [maximumPairing, if_true, Nat.succ_ne_self, if_false]
    refine ⟨hcc, trivial, by omega, ?_⟩
    by_cases h : c ∈ S₂ <;> simp_all
  obtain ⟨h3, h4, h5, h6⟩ := pairing_spec hA (dropEnds_mem_Icc hc hcm ht h1 h2)
  have hflag : ∀ s ∈ Finset.Icc 1 m, (shiftUp c s ∈ S₂ ↔ s ∈ S) := fun s hs => by
    obtain ⟨-, -, -, h⟩ := hX (Sum.inr s) (Finset.inr_mem_disjSum.2 hs)
    simp only [maximumArcs, Sum.elim_inl, IsUpward, Sum.elim_inr, Sum.isLeft_inl,
      Sum.isLeft_inr, ne_eq, Bool.false_eq_true, not_false_eq_true, iff_true] at h
    exact h.symm
  have e := shiftUp_dropEnds h1 h2
  rw [← e, maximumPairing_shiftUp]
  refine ⟨shiftUp_mem_Icc h3, by rw [maximumPairing_shiftUp, h4], fun he => h5 ?_, ?_⟩
  · simpa [dropEnds_shiftUp] using congrArg (dropEnds c) he
  · rw [hflag _ h3, hflag _ (dropEnds_mem_Icc hc hcm ht h1 h2), h6]

/-- The pair below a minimum: either a pair above moved down, or the two points paired with the
ends of the minimum. -/
theorem minimumPairing_cases (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    (hA : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (hf : f c ≠ c + 1) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 (m - 2)) :
    shiftUp c t ∈ Finset.Icc 1 m ∧ minimumPairing c f t ∈ Finset.Icc 1 (m - 2) ∧
      ((f (shiftUp c t) ≠ c ∧ f (shiftUp c t) ≠ c + 1 ∧
          shiftUp c (minimumPairing c f t) = f (shiftUp c t)) ∨
        ∃ e e', ((e = c ∧ e' = c + 1) ∨ (e = c + 1 ∧ e' = c)) ∧ f (shiftUp c t) = e ∧
          f (shiftUp c (minimumPairing c f t)) = e' ∧ f e' = shiftUp c (minimumPairing c f t)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [Nat.add_sub_cancel] at ht ⊢
  have hs := shiftUp_mem_Icc (c := c) ht
  have hc0 : c ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.2 ⟨hc, by omega⟩
  have hc1 : c + 1 ∈ Finset.Icc 1 (n + 2) := Finset.mem_Icc.2 ⟨by omega, hcm⟩
  obtain ⟨g1, g2, g3, -⟩ := pairing_spec hA hs
  obtain ⟨a1, a2, a3, -⟩ := pairing_spec hA hc0
  obtain ⟨b1, b2, b3, -⟩ := pairing_spec hA hc1
  have hf' : f (c + 1) ≠ c := fun e => hf ((congrArg f e).symm.trans b2)
  refine ⟨hs, ?_⟩
  unfold minimumPairing
  by_cases h1 : f (shiftUp c t) = c
  · rw [if_pos h1]
    refine ⟨dropEnds_mem_Icc hc (by omega) b1 hf' b3,
      Or.inr ⟨c, c + 1, Or.inl ⟨rfl, rfl⟩, h1, ?_⟩⟩
    rw [shiftUp_dropEnds hf' b3]
    exact ⟨b2, rfl⟩
  by_cases h2 : f (shiftUp c t) = c + 1
  · rw [if_neg h1, if_pos h2]
    refine ⟨dropEnds_mem_Icc hc (by omega) a1 a3 hf,
      Or.inr ⟨c + 1, c, Or.inr ⟨rfl, rfl⟩, h2, ?_⟩⟩
    rw [shiftUp_dropEnds a3 hf]
    exact ⟨a2, rfl⟩
  rw [if_neg h1, if_neg h2]
  exact ⟨dropEnds_mem_Icc hc (by omega) g1 h1 h2, Or.inl ⟨h1, h2, shiftUp_dropEnds h1 h2⟩⟩

/-- The upward points at the ends of a minimum and below it. -/
theorem minimum_upward (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    (hX : IsOrientedMatching (m - 2) S₂ m S (minimumArcs c)) :
    (c ∈ S ↔ c + 1 ∉ S) ∧ ∀ t ∈ Finset.Icc 1 (m - 2), (t ∈ S₂ ↔ shiftUp c t ∈ S) := by
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨-, -, -, h⟩ := hX (Sum.inr c) (Finset.inr_mem_disjSum.2
      (Finset.mem_Icc.2 ⟨hc, by omega⟩))
    simp only [minimumArcs, Sum.elim_inr, if_true, IsUpward, Sum.isLeft_inr, ne_eq,
      not_true_eq_false, iff_false] at h
    by_cases hS : c ∈ S <;> simp_all
  · obtain ⟨-, -, -, h⟩ := hX (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)
    simpa [minimumArcs, IsUpward] using h

/-- The pairing below a minimum is an oriented matching. -/
theorem minimumPairing_isOrientedMatching (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    (hX : IsOrientedMatching (m - 2) S₂ m S (minimumArcs c))
    (hA : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (hf : f c ≠ c + 1) :
    IsOrientedMatching (m - 2) S₂ 0 ∅ (Sum.map (minimumPairing c f) id) := by
  obtain ⟨hcS, hS⟩ := minimum_upward hc hcm hX
  refine pairing_isOrientedMatching fun t ht => ?_
  obtain ⟨hs, ht', hcase⟩ := minimumPairing_cases hc hcm hA hf ht
  obtain ⟨-, ht'', hcase'⟩ := minimumPairing_cases hc hcm hA hf ht'
  obtain ⟨g1, g2, g3, g4⟩ := pairing_spec hA hs
  have hback : ∀ {a b}, shiftUp c a = shiftUp c b → a = b := fun {a b} e => by
    simpa [dropEnds_shiftUp] using congrArg (dropEnds c) e
  refine ⟨ht', ?_⟩
  rw [hS t ht, hS _ ht']
  rcases hcase with ⟨n1, n2, he⟩ | ⟨e, e', hee, hte, hte', hs'⟩
  · rw [he]
    refine ⟨?_, fun h => g3 ?_, g4⟩
    · rcases hcase' with ⟨-, -, he'⟩ | ⟨e, e', hee, hte, -⟩
      · rw [he, g2] at he'
        exact hback he'
      · rw [he, g2] at hte
        rcases hee with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd hte (shiftUp_ne _ t).1
        · exact absurd hte (shiftUp_ne _ t).2
    · rw [← he, h]
  · have he : e ∈ Finset.Icc 1 m ∧ e' ∈ Finset.Icc 1 m ∧ e ≠ e' := by
      simp only [Finset.mem_Icc]
      rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    refine ⟨?_, fun h => he.2.2 ?_, ?_⟩
    · rcases hcase' with ⟨n1, n2, -⟩ | ⟨d, d', hdd, hd, -, hd'⟩
      · rw [hte'] at n1 n2
        omega
      · rw [hte'] at hd
        refine hback (hd'.symm.trans ?_)
        have : d' = e := by omega
        rw [this, ← hte, g2]
    · rw [← hte, ← h, hte']
    · have h1 := (pairing_spec hA he.2.1).2.2.2
      rw [hs'] at h1
      rw [h1]
      rw [hte] at g4
      rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hS' : e ∈ S <;> simp_all
      · by_cases hS' : e' ∈ S <;> simp_all

end BorderedKnot
