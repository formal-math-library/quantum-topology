/-
A maximum and the leftmost minimum cancel.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Directions
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.Step
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstUpward
import Canon.Lemmas.BorderedKnot.Invariance.Windows

/-!
# A maximum and the leftmost minimum cancel

The window of a maximum at `2` and a minimum at `1` is the zigzag, which is equivalent to the
straight bimodule.  So the move that removes the two pieces keeps products up to equivalence.

## Main results

* `BorderedKnot.isInvariantMove_zigFirst`: the move.
-/

namespace BorderedKnot

open SliceAlgebra Diagram DAOperations MinimumQuotient

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} {u : Bool}

/-- A window may be read with other names for the generators. -/
theorem IsWindow.relabelled {m₂ k₂ : ℕ} {S₂ : Finset ℕ} {w : List Piece}
    {T T' : DAOperations m₂ k₂ S₂ m k S} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hw : IsWindow w f T W)
    (h : T.IsRelabelledTo T') : IsWindow w f T' W := by
  obtain ⟨e, he⟩ := h
  refine ⟨hw.carries.of_adapted (he.isDABimodule hw.carries.bimodule)
    (he.isGradedBy hw.carries.adapted), fun X cX d hl ht hX hXf =>
    let ⟨hw₁, hw₂⟩ := hw.acts X cX d hl ht hX hXf
    ⟨hw₁.trans (Relation.EqvGen.rel _ _ (Or.inr (IsRelabelledTo.box_outer ⟨e, he⟩ X))), hw₂⟩⟩

/-- The product of a leftmost minimum and a maximum, with the upward points below named anew. -/
theorem retarget_box_firstMinimum {n l m₁ k₁ : ℕ} {T S₁ S₂ : Finset ℕ}
    (A : DAOperations n l T m₁ k₁ S₁) (h : minimumPoints 1 T = S₂) :
    ((reducedMinimumOver n l (minimumPoints 1 T) 1 T).box A).retarget h =
      (firstMinimum n l S₂ T).box A := by
  subst h
  rfl

/-- Below the two pieces the pairing is the one above them. -/
theorem pairingBelow_zigFirst (hm : 1 ≤ m) (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id))
    {t : ℕ} (ht : t ∈ Finset.Icc 1 m) : minimumPairing 1 (maximumPairing 2 f) t = f t := by
  obtain ⟨a1, -, a3, -⟩ := pairing_spec hf (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)
  obtain ⟨b1, b2, -, -⟩ := pairing_spec hf ht
  rw [Finset.mem_Icc] at a1 b1 ht
  have s1 : shiftUp 2 1 = 1 := rfl
  have s2 : ∀ a, 2 ≤ a → shiftUp 2 a = a + 2 := fun a ha => by
    unfold shiftUp; split_ifs <;> omega
  have g1 : maximumPairing 2 f 1 = shiftUp 2 (f 1) := maximumPairing_shiftUp 2 f 1
  have e1 : shiftUp 1 t = t + 2 := by unfold shiftUp; split_ifs <;> omega
  have d : ∀ a, 1 ≤ a → dropEnds 1 (a + 2) = a := fun a ha => by
    unfold dropEnds; split_ifs <;> omega
  rw [minimumPairing, e1]
  rcases Nat.eq_or_lt_of_le ht.1 with rfl | ht2
  · have g3 : maximumPairing 2 f 3 = 2 := by simp [maximumPairing]
    rw [show (1 : ℕ) + 2 = 3 from rfl, g3, if_neg (by omega), if_pos rfl, g1,
      s2 _ (by omega), d _ a1.1]
  · have gt : maximumPairing 2 f (t + 2) = shiftUp 2 (f t) := by
      rw [← s2 t ht2]; exact maximumPairing_shiftUp 2 f t
    rw [gt]
    rcases Nat.eq_or_lt_of_le b1.1 with e | e
    · rw [← e, s1, if_pos rfl, show maximumPairing 2 f (1 + 1) = 1 + 2 by simp [maximumPairing],
        d 1 le_rfl]
    · rw [s2 _ e, if_neg (by omega), if_neg (by omega), d _ b1.1]

/-- The zigzag is the window of its two pieces. -/
theorem isWindow_zigFirst (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) :
    IsWindow [Piece.cap 2 u, Piece.cup 1] f (zigzagFirst m k S u) Sum.swap := by
  have hmax := isWindow_max (k := k) u hS (c := 2) (by omega) (by omega) hf
  have hg : IsOrientedMatching (m + 2) (maximumPoints 2 u S) 0 ∅
      (Sum.map (maximumPairing 2 f) id) := hmax.carries.matching
  have hsub := maximumPoints_two_subset (u := u) hS hm
  have hleg := maximumPoints_two_legs (S := S) hu
  have hne : maximumPairing 2 f 1 ≠ 1 + 1 := by
    obtain ⟨a1, -⟩ := pairing_spec hf (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)
    simp only [Finset.mem_Icc] at a1
    simp only [maximumPairing, dropEnds, shiftUp]
    split_ifs <;> omega
  have hmin := isWindow_min (k := k + 1) (c := 1) (Piece.cup 1).2.2 hsub le_rfl
    (by omega) hleg hg hne
  have hP := minimumPoints_maximumPoints_two hS hu
  have hpair := fun t ht => pairingBelow_zigFirst (S := S) (f := f) (t := t) hm hf ht
  have hset : Settled (reducedMinimumOver (m + 2) (k + 1) (minimumPoints 1 (maximumPoints 2 u S)) 1
      (maximumPoints 2 u S)) (maximum m k S 2 u) := by
    have h := settled_zigzagFirst (k := k) hS hm hu
    have key : ∀ {S₂ : Finset ℕ}, minimumPoints 1 (maximumPoints 2 u S) = S₂ →
        Settled (firstMinimum (m + 2) (k + 1) S₂ (maximumPoints 2 u S)) (maximum m k S 2 u) →
          Settled (reducedMinimumOver (m + 2) (k + 1) (minimumPoints 1 (maximumPoints 2 u S)) 1
            (maximumPoints 2 u S)) (maximum m k S 2 u) := by
      rintro _ rfl h
      exact h
    exact key hP h
  have hC : ((reducedMinimumOver (m + 2) (k + 1) (minimumPoints 1 (maximumPoints 2 u S)) 1
      (maximumPoints 2 u S)).box (maximum m k S 2 u)).Carries Sum.swap f
        (pairingBelow ([Piece.cap 2 u] ++ [Piece.cup 1]) f) := by
    have key : ∀ {S₂ : Finset ℕ} (e : minimumPoints 1 (maximumPoints 2 u S) = S₂),
        (((reducedMinimumOver (m + 2) (k + 1) (minimumPoints 1 (maximumPoints 2 u S)) 1
          (maximumPoints 2 u S)).box (maximum m k S 2 u)).retarget e).Carries Sum.swap f
            (pairingBelow ([Piece.cap 2 u] ++ [Piece.cup 1]) f) →
        ((reducedMinimumOver (m + 2) (k + 1) (minimumPoints 1 (maximumPoints 2 u S)) 1
          (maximumPoints 2 u S)).box (maximum m k S 2 u)).Carries Sum.swap f
            (pairingBelow ([Piece.cap 2 u] ++ [Piece.cup 1]) f) := by
      rintro _ rfl h
      exact h
    refine key hP ?_
    rw [retarget_box_firstMinimum _ hP]
    refine ⟨zigzagFirst_isDABimodule hS hm hu, zigzagFirst_isGradedBy hS hm hu, hm, ?_,
      fun t ht => ?_, fun _ _ => ⟨_, Chain.out _⟩⟩
    · refine pairing_isOrientedMatching fun t ht => ?_
      obtain ⟨h1, h2, h3, h4⟩ := pairing_spec hf ht
      show minimumPairing 1 (maximumPairing 2 f) t ∈ _ ∧ _
      rw [show pairingBelow ([Piece.cap 2 u] ++ [Piece.cup 1]) f =
        minimumPairing 1 (maximumPairing 2 f) from rfl, hpair t ht, hpair _ h1]
      exact ⟨h1, h2, h3, h4⟩
    · show Chain Sum.swap f (Sum.inr t) (minimumPairing 1 (maximumPairing 2 f) t)
      rw [hpair t ht]
      exact Chain.turn _ _ (Chain.out _)
  have hwin := hmax.append hmin hset hC
  have := hwin.cast hP
  rw [retarget_box_firstMinimum _ hP] at this
  exact this

/-- A maximum and the leftmost minimum cancel. -/
theorem isInvariantMove_zigFirst (u : Bool) :
    IsInvariantMove [Piece.cap 2 u, Piece.cup 1] [] := by
  refine isInvariantMove_of_windows fun l n k f _ hx hy hf _ _ => ?_
  obtain rfl : l = n := Option.some.inj hy
  rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
  obtain ⟨l₁, h₁, h₂⟩ := hx
  rw [lineAfter_cons, Option.bind_eq_some_iff] at h₂
  obtain ⟨l₂, h₂, -⟩ := h₂
  have hS := upwardPoints_subset l
  obtain ⟨-, -, hcl, -⟩ := Piece.nextLine_spec h₁
  have hm : 1 ≤ l.length := by simp [Elementary.ends] at hcl; omega
  have hleg := (minimumPoints_of_nextLine h₂).2
  rw [← maximumPoints_of_nextLine h₁] at hleg
  have hu : u = true ↔ 1 ∉ upwardPoints l := by
    have h : ∀ a, shiftUp 2 a ≠ 2 := fun a => by unfold shiftUp; split_ifs <;> omega
    have h1 : ∀ a, shiftUp 2 a = 1 ↔ a = 1 := fun a => by unfold shiftUp; split_ifs <;> omega
    simp only [maximumPoints, Finset.mem_insert, Finset.mem_image, h1, h, exists_eq_right]
      at hleg
    cases u <;> simp_all
  have hnil := isWindow_nil (k := k) hm hf
  refine ⟨fun t ht => (pairingBelow_zigFirst hm hf ht).symm, k, ?_⟩
  cases u with
  | true =>
    have h1 : 1 ∉ upwardPoints l := hu.1 rfl
    exact ⟨_, _, _, _, isWindow_zigFirst hS hm hu hf, hnil,
      Duality.isEquivalentAlong_of_relabelled (zigzagFirst_isDABimodule hS hm hu)
        straight_isDABimodule (zigzagFirst_isGradedBy hS hm hu)
        (zigzagFirst_isRelabelledTo_straight hS hm h1)⟩
  | false =>
    have h1 : 1 ∈ upwardPoints l := by simpa using hu
    obtain ⟨P, hP, hE⟩ := exists_zigzagFirst_equivalent_straight (k := k) hS hm h1
    exact ⟨_, _, _, _, (isWindow_zigFirst hS hm hu hf).relabelled hP, hnil, hE⟩

end BorderedKnot
