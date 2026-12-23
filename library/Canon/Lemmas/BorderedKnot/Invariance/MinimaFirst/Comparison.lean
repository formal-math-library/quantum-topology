/-
The values of two minima in either order on the dual basis.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.FirstPairs
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Lengths
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Upper
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Windows

/-!
# Two minima in either order on the dual basis

Without weight at the four legs both products move a single input four places.  Otherwise a value
needs weight one or two at one pair of legs only and degree one, and then it is the idempotent in
both orders.  So the two orders have equal values at corresponding generators and are equivalent.

## Main results

* `BorderedKnot.MinimaFirst.kappa_minima_eq`: the values are equal.
* `BorderedKnot.isInvariantMove_twoMinima`: the move.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations Duality PureElement Diagram

attribute [local instance] Classical.propDecidable

namespace MinimaFirst

variable {m k : ℕ} {S : Finset ℕ}

/-- Both orders move the inputs without weight at the four legs alike. -/
theorem op_minima_eq (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S)
    (h34 : 3 ∈ S ↔ 4 ∉ S) (p q : (upperMinima m k S).Gen) {w : List (PureElement m k S)}
    (hw : ∀ t, t ≤ 4 → inputWeight w t = 0) :
    (upperMinima m k S).op p w q =
      (lowerMinima m k S).op (minimaEquiv m k S p) w (minimaEquiv m k S q) := by
  have h1 := box_op_clear (m := m) (k := k) (S := S) (T := minimumPoints 1 (minimumPoints 1 S))
    (c := 3) (Or.inr rfl) hm h12 h34 hS (minimum_readsLow 3 (by omega) (by omega) S hS h34)
    (p := p) (q := q) (as := w) hw
  have h2 := box_op_clear (m := m) (k := k) (S := S) (T := minimumPoints 1 (minimumPoints 1 S))
    (c := 1) (Or.inl rfl) hm h12 h34 hS (minimum_readsLow 1 le_rfl (by omega) S hS h12)
    (p := minimaEquiv m k S p) (q := minimaEquiv m k S q) (as := w) hw
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [← minimaEquiv_left p, ← minimaEquiv_left q]
  refine if_congr (exists_congr fun a => and_congr_right fun _ => ?_) rfl rfl
  exact and_congr (iff_of_eq (congrArg (a.left = ·) (minimaEquiv_right p).symm))
    (iff_of_eq (congrArg (a.right = ·) (minimaEquiv_right q).symm))

/-- The two orders have the same values on the dual basis. -/
theorem kappa_minima_eq (h6 : 6 ≤ m) (hk : 2 * k = m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S)
    (p q : (upperMinima m k S).Gen) (ξ : DualBasis m k S)
    (hs : ξ.start = (upperMinima m k S).right p) (ht : ξ.stop = (upperMinima m k S).right q) :
    kappa (DualBasis.retraction m k S) (upperMinima m k S).op p ξ q =
      kappa (DualBasis.retraction m k S) (lowerMinima m k S).op (minimaEquiv m k S p) ξ
        (minimaEquiv m k S q) := by
  have hs' := hs.trans (minimaEquiv_right p).symm
  have ht' := ht.trans (minimaEquiv_right q).symm
  by_cases hlow : ∀ t, t ≤ 4 → ξ.elem.totalWeight t = 0
  · -- word by word
    change Finsupp.linearCombination (ZMod 2) (fun w => (upperMinima m k S).op p w q)
        (DualBasis.incl ξ) = Finsupp.linearCombination (ZMod 2) (fun w =>
      (lowerMinima m k S).op (minimaEquiv m k S p) w (minimaEquiv m k S q)) (DualBasis.incl ξ)
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun w hw => congrArg (DualBasis.incl ξ w • ·) ?_
    have hi := Finsupp.mem_support_iff.1 hw
    rw [DualBasis.incl_apply] at hi
    split_ifs at hi with hword
    · exact op_minima_eq (by omega) hS h12 h34 p q fun t ht =>
        (data_of_coeff_wordMap hi t).trans (hlow t ht)
    · exact absurd rfl hi
  have hP := isMinimaPair_upper (k := k) (by omega) hS h12 h34 fun p q ξ hξ hp hq =>
    kappa_upperMinima h6 hk hS h12 h34 hp hq hξ.maslov (Or.inl rfl) hξ.left_leg hξ.right_leg
      hξ.other
  have hQ := isMinimaPair_lower (k := k) (by omega) hS h12 h34
  by_cases hd : ∃ d, (d = 1 ∨ d = 3) ∧ ξ.elem.totalWeight d = ξ.elem.totalWeight (d + 1) ∧
      (ξ.elem.totalWeight d = 1 ∨ ξ.elem.totalWeight d = 2) ∧
      (∀ t, t ≠ d → t ≠ d + 1 → ξ.elem.totalWeight t = 0) ∧ ξ.elem.maslov = -1
  · obtain ⟨d, rfl | rfl, he, hn, h0, hdeg⟩ := hd
    · have hξ : IsFirstEntry (ξ.elem.totalWeight 1) ξ := ⟨hdeg, rfl, he.symm, h0⟩
      rw [hP.kappa_firstEntry h6 hk hn hξ hs ht, hQ.kappa_firstEntry h6 hk hn hξ hs' ht',
        minimaEquiv_left]
    · rw [kappa_upperMinima h6 hk hS h12 h34 hs ht hdeg hn rfl he.symm h0,
        kappa_lowerMinima (by omega) h34 hs' ht' hdeg hn rfl he.symm h0, minimaEquiv_left]
  · have zero : ∀ {X : DAOperations (m - 2 - 2) (k - 1 - 1) (minimumPoints 1 (minimumPoints 1 S))
        m k S}, IsMinimaPair X → ∀ (x y : X.Gen), ξ.start = X.right x →
          kappa (DualBasis.retraction m k S) X.op x ξ y = 0 := fun hX x y hx => by
      by_contra hne
      rcases (hX.of_ne_zero (by omega) hx hne).2 with ⟨h, -⟩ | h
      exacts [hlow h, hd h]
    rw [zero hP p q hs, zero hQ _ _ hs']

end MinimaFirst

/-- Exchanging the two orders of two minima at the first four points keeps products up to
equivalence. -/
theorem isInvariantMove_twoMinima :
    IsInvariantMove [Piece.cup 3, Piece.cup 1] [Piece.cup 1, Piece.cup 1] :=
  isInvariantMove_minimaFirst
    (fun _ _ S hS h12 h34 h6 _ => ⟨fun _ _ _ h hw => length_le_twoMinima (Or.inr rfl) (by omega)
      hS h12 h34 (minimumPoints_minimumPoints_three S) h hw,
      fun _ _ _ h hw => length_le_twoMinima (c := 1) (Or.inl rfl) (by omega) hS h12 h34 rfl h hw⟩)
    fun _ _ _ hS h12 h34 h6 hk p q ξ hs ht =>
      MinimaFirst.kappa_minima_eq h6 hk hS h12 h34 p q ξ hs ht

end BorderedKnot
