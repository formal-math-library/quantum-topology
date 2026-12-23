/-
A crossing passes under the leftmost minimum away from it, given equal operations.
-/
import Canon.Lemmas.BorderedKnot.Duality.Relabel
import Canon.Lemmas.BorderedKnot.Invariance.Directions
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.Gradings
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstZigMove

/-!
# The windows of a crossing and the leftmost minimum away from it

Both products are windows of their two pieces along the same arcs.  When their operations agree on
the letters with partners they are equivalent along these arcs, so the move that carries the
crossing past the minimum keeps products up to equivalence.

## Main results

* `BorderedKnot.isEquivalentAlong_minPast`: equal operations give equivalent products.
* `BorderedKnot.isInvariantMove_crossingFirst_of`: equivalent products give the move.
-/

namespace BorderedKnot

open SliceAlgebra Diagram DAOperations MinimumQuotient Duality

attribute [local instance] Classical.propDecidable

variable {m k d : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}

/-- Products that have the same short operations on letters with partners are equivalent. -/
theorem isEquivalentAlong_minPast (hd : 1 ≤ d) (hdm : d + 3 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) {n : ℕ}
    (hnP : ∀ x as y, (minimumBelowCrossing m k S d).op x as y ≠ 0 → wordMap as ≠ 0 →
      as.length ≤ n)
    (hnQ : ∀ x as y, (crossingBelowMinimum m k S d).op x as y ≠ 0 → wordMap as ≠ 0 →
      as.length ≤ n)
    (hop : ∀ x w y, wordMap w ≠ 0 → (minimumBelowCrossing m k S d).op x w y =
      (crossingBelowMinimum m k S d).op (minPastEquiv hd hdm x) w (minPastEquiv hd hdm y)) :
    (minimumBelowCrossing m k S d).IsEquivalentAlong (passArcs d)
      (crossingBelowMinimum m k S d) := by
  refine isEquivalentAlong_of_wordMap_ne_zero (minimumBelowCrossing_isDABimodule hd hdm hS h12)
    (crossingBelowMinimum_isDABimodule hdm hS h12) (passArcs_isOrientedMatching hd hdm h12)
    (fun x p hp => passGrading_arc hd x.1.2.corner hp)
    (fun x p hp => passGrading_arc hd x.1.1.corner hp)
    (fun x => ?_) (fun x => ?_) (hasDegree_minimumBelowCrossing hd hdm hS h12)
    (hasDegree_crossingBelowMinimum hd hdm hS h12) hnP hnQ (minPastEquiv hd hdm)
    (fun x => (minPast_minPastEquiv hd hdm x).lower hd)
    (fun x => (minPast_minPastEquiv hd hdm x).above.symm) (fun x => ?_)
    (fun x p _ => congrArg (passGrading S d · p) (minPast_minPastEquiv hd hdm x).corner) hop
  · exact (zero_add _).trans (alexander_eq_sum_passGrading hd hdm x.1.2.corner)
  · exact (add_zero _).trans ((corner_passGradings hd x.1.1.corner).2.trans
      (alexander_eq_sum_passGrading hd hdm x.1.1.corner))
  · exact (add_zero _).trans (((congrArg
      (fun q : Corner => q.maslov ((minimumPoints 1 S).image (Equiv.swap d (d + 1))) d)
      (minPast_minPastEquiv hd hdm x).corner).trans (corner_passGradings hd _).1).trans
        (zero_add _).symm)

/-- The product with the crossing below is graded by the arcs. -/
theorem crossingBelowMinimum_isGradedBy (hd : 1 ≤ d) (hdm : d + 3 ≤ m)
    (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S) :
    (crossingBelowMinimum m k S d).IsGradedBy (passArcs d) :=
  (laws_of_hasDegree (X := crossingBelowMinimum m k S d)
    (gr := fun x => passGrading S d x.1.1.corner) (passArcs_isOrientedMatching hd hdm h12)
    (fun x _ hp => passGrading_arc hd x.1.1.corner hp)
    (fun x => (add_zero _).trans ((corner_passGradings hd x.1.1.corner).2.trans
      (alexander_eq_sum_passGrading hd hdm x.1.1.corner)))
    (hasDegree_crossingBelowMinimum hd hdm hS h12)).2.2

/-- Below the crossing and the minimum the pairing is the same in either order. -/
theorem pairingBelow_crossingFirst (hd : 1 ≤ d) (hdm : d + 3 ≤ m)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (hne : f 1 ≠ 2)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (m - 2)) :
    crossingPairing d (minimumPairing 1 f) t =
      minimumPairing 1 (crossingPairing (d + 2) f) t := by
  rw [Finset.mem_Icc] at ht
  have e : ∀ a, 1 ≤ a → shiftUp 1 a = a + 2 := fun a ha => by
    unfold shiftUp; split_ifs <;> omega
  have hshift : ∀ a, 1 ≤ a →
      Equiv.swap (d + 2) (d + 2 + 1) (a + 2) = Equiv.swap d (d + 1) a + 2 := fun a ha => by
    simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have hfix : ∀ a, a ≤ 2 → Equiv.swap (d + 2) (d + 2 + 1) a = a := fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hlow : ∀ a, Equiv.swap (d + 2) (d + 2 + 1) a ≤ 2 ↔ a ≤ 2 := fun a => by
    simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have hdrop : ∀ a, 3 ≤ a → Equiv.swap d (d + 1) (dropEnds 1 a) =
      dropEnds 1 (Equiv.swap (d + 2) (d + 2 + 1) a) := fun a ha => by
    obtain ⟨b, hb, rfl⟩ : ∃ b, 1 ≤ b ∧ b + 2 = a := ⟨a - 2, by omega, by omega⟩
    rw [hshift b hb]
    simp [dropEnds]
  have hs : 1 ≤ Equiv.swap d (d + 1) t ∧ Equiv.swap d (d + 1) t + 2 ≤ m := by
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  simp only [minimumPairing, crossingPairing, e _ ht.1, e _ hs.1, hshift t ht.1, hfix 1 (by omega),
    hfix (1 + 1) le_rfl]
  set b := f (Equiv.swap d (d + 1) t + 2) with hb
  have hbig : ∀ a, 1 ≤ a → a ≤ m → a ≠ 1 → a ≠ 2 → 3 ≤ a := fun a h1 _ h3 h4 => by omega
  obtain ⟨b1, -⟩ := pairing_spec hf (Finset.mem_Icc.2 ⟨by omega, hs.2⟩)
  obtain ⟨a1, -, a3, -⟩ := pairing_spec hf (Finset.mem_Icc.2 ⟨le_rfl, (by omega : 1 ≤ m)⟩)
  obtain ⟨c1, c2, c3, -⟩ := pairing_spec hf
    (Finset.mem_Icc.2 ⟨(by omega : 1 ≤ 2), (by omega : 2 ≤ m)⟩)
  rw [Finset.mem_Icc] at a1 b1 c1
  rw [← hb] at b1
  have hf2 : f 2 ≠ 1 := fun h => hne (by rw [← h]; exact c2)
  rcases (show b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with h | h | h
  · rw [h, hfix 1 (by omega)]
    simp only [if_true]
    exact hdrop _ (hbig _ c1.1 c1.2 hf2 c3)
  · rw [h, hfix 2 le_rfl]
    simp only [show ¬ (2 : ℕ) = 1 by omega, if_false, if_true]
    exact hdrop _ (hbig _ a1.1 a1.2 a3 hne)
  · have h1 := hlow b
    simp only [show b ≠ 1 by omega, show b ≠ 1 + 1 by omega,
      show Equiv.swap (d + 2) (d + 2 + 1) b ≠ 1 by omega,
      show Equiv.swap (d + 2) (d + 2 + 1) b ≠ 1 + 1 by omega, if_false]
    exact hdrop _ h

/-- Equivalent products carry a crossing past the leftmost minimum. -/
theorem isInvariantMove_crossingFirst_of
    (h : ∀ (m k : ℕ) (S : Finset ℕ), 2 * k = m → d + 3 ≤ m → S ⊆ Finset.Icc 1 m →
      (1 ∈ S ↔ 2 ∉ S) →
        (minimumBelowCrossing m k S d).IsEquivalentAlong (passArcs d)
          (crossingBelowMinimum m k S d)) :
    IsInvariantMove [Piece.crossing true (d + 2), Piece.cup 1]
      [Piece.cup 1, Piece.crossing true d] := by
  refine isInvariantMove_of_windows fun l n k f hk hx hy hf _ hcy => ?_
  rw [lineAfter_cons, Option.bind_eq_some_iff] at hx hy
  obtain ⟨l₁, h₁, h₁'⟩ := hx
  obtain ⟨l₂, h₂, h₂'⟩ := hy
  rw [lineAfter_cons, Option.bind_eq_some_iff] at h₁' h₂'
  obtain ⟨l₃, h₃, h₃'⟩ := h₁'
  obtain ⟨l₄, h₄, h₄'⟩ := h₂'
  obtain rfl : l₃ = n := Option.some.inj h₃'
  obtain rfl : l₄ = l₃ := Option.some.inj h₄'
  have hS := upwardPoints_subset l
  obtain ⟨-, hd2, hcl, hlen₁, -, -⟩ := Piece.nextLine_spec h₁
  obtain ⟨-, hd, -, -, -, -⟩ := Piece.nextLine_spec h₄
  obtain ⟨-, -, -, hlen₃, -, -⟩ := Piece.nextLine_spec h₃
  simp only [Piece.crossing, if_true, Elementary.ends] at hd2 hcl hlen₁ hd hlen₃
  have hdm : d + 3 ≤ l.length := by omega
  obtain ⟨hmin₂, hleg₂⟩ := minimumPoints_of_nextLine h₂
  have h12 : 1 ∈ upwardPoints l ↔ 2 ∉ upwardPoints l := hleg₂
  have hne : f 1 ≠ 2 := hcy.1 rfl
  have hn : l₄.length = l.length - 2 := by
    simp at hlen₃
    omega
  have hup : (minimumPoints 1 (upwardPoints l)).image (Equiv.swap d (d + 1)) =
      upwardPoints l₄ := by
    rw [hmin₂]
    exact image_swap_of_nextLine rfl h₄
  have hcr := isWindow_crossing (k := k) true (c := d + 2) (by omega) (by omega) hf
  have hr : RunsThrough l.length l.length (crossingArcs (d + 2)) :=
    ⟨fun t _ => ⟨_, rfl⟩, fun t _ => ⟨_, rfl⟩⟩
  have hT : (upwardPoints l).image (Equiv.swap (d + 2) (d + 2 + 1)) = upwardPoints l₁ :=
    image_swap_of_nextLine rfl h₁
  have hTS : (upwardPoints l).image (Equiv.swap (d + 2) (d + 2 + 1)) ⊆
      Finset.Icc 1 l.length := by
    rw [hT]
    exact (upwardPoints_subset l₁).trans (Finset.Icc_subset_Icc le_rfl (by omega))
  have hfix : ∀ a, a ≤ 2 → Equiv.swap (d + 2) (d + 2 + 1) a = a := fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hne' : crossingPairing (d + 2) f 1 ≠ 1 + 1 := by
    rw [crossingPairing, hfix 1 (by omega)]
    exact fun e => hne ((Equiv.injective _) (e.trans (hfix 2 le_rfl).symm))
  have hP := (hcr.minimum hr hf (Piece.cup 1).2.2 hTS le_rfl (by omega) (legs_crossed hd h12)
    hne').cast (minimumPoints_one_image_swap hd (upwardPoints l))
  have hP' : IsWindow [Piece.crossing true (d + 2), Piece.cup 1] f
      (minimumBelowCrossing l.length k (upwardPoints l) d) (passArcs d) := by
    rw [retarget_box_firstMinimum] at hP
    exact hP
  have hpair : ∀ t ∈ Finset.Icc 1 (l.length - 2),
      crossingPairing d (minimumPairing 1 f) t =
        minimumPairing 1 (crossingPairing (d + 2) f) t :=
    fun t ht => pairingBelow_crossingFirst hd hdm hf hne ht
  have hmin := isWindow_min (k := k) (c := 1) (Piece.cup 1).2.2 hS le_rfl (by omega) h12 hf hne
  have hset : Settled (positiveCrossing (l.length - 2) (k - 1)
      (minimumPoints 1 (upwardPoints l)) d)
        (reducedMinimumOver l.length k (minimumPoints 1 (upwardPoints l)) 1 (upwardPoints l)) :=
    settled_of_length 2 fun X as Y h => CrossingLocal.op_long X Y as h
  have hQB := crossingBelowMinimum_isDABimodule (k := k) hdm hS h12
  have hQ : (crossingBelowMinimum l.length k (upwardPoints l) d).Carries (passArcs d) f
      (crossingPairing d (minimumPairing 1 f)) := by
    refine ⟨hQB, crossingBelowMinimum_isGradedBy hd hdm hS h12, by omega,
      crossingPairing_isOrientedMatching (crossing_isOrientedMatching hd (by omega))
        hmin.carries.matching, fun t ht => ?_, hP'.carries.leave⟩
    rw [hpair t ht]
    exact hP'.carries.out t ht
  have hQ' : IsWindow [Piece.cup 1, Piece.crossing true d] f
      (crossingBelowMinimum l.length k (upwardPoints l) d) (passArcs d) :=
    hmin.append (isWindow_crossing true hd (by omega) hmin.carries.matching) hset hQ
  have key : ∀ (M : ℕ) (T : Finset ℕ) (P Q : DAOperations M (k - 1) T l.length k (upwardPoints l)),
      IsWindow [Piece.crossing true (d + 2), Piece.cup 1] f P (passArcs d) →
      IsWindow [Piece.cup 1, Piece.crossing true d] f Q (passArcs d) →
      P.IsEquivalentAlong (passArcs d) Q → M = l₄.length → T = upwardPoints l₄ →
      (∀ t ∈ Finset.Icc 1 l₄.length, pairingBelow [Piece.cup 1, Piece.crossing true d] f t =
        pairingBelow [Piece.crossing true (d + 2), Piece.cup 1] f t) →
        (∀ t ∈ Finset.Icc 1 l₄.length, pairingBelow [Piece.cup 1, Piece.crossing true d] f t =
          pairingBelow [Piece.crossing true (d + 2), Piece.cup 1] f t) ∧
        ∃ (k₂ : ℕ) (P Q : DAOperations l₄.length k₂ (upwardPoints l₄) l.length k (upwardPoints l))
          (W W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ), IsWindow [Piece.crossing true (d + 2), Piece.cup 1] f P W ∧
            IsWindow [Piece.cup 1, Piece.crossing true d] f Q W' ∧ P.IsEquivalentAlong W Q := by
    rintro M T P Q hP hQ hE rfl rfl hp
    exact ⟨hp, _, P, Q, _, _, hP, hQ, hE⟩
  exact key _ _ _ _ hP' hQ' (h _ k _ hk hdm hS h12) hn.symm hup
    fun t ht => hpair t (hn ▸ ht)

end BorderedKnot
