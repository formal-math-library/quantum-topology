/-
The minimum at the third point above a leftmost one, at the legs of the former.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.FirstPairs

/-!
# A minimum at the third point above a leftmost one, at its legs

On an element of degree one with equal weights at the points `3` and `4` and none elsewhere the
minimum at `3` takes the value idempotent, and the leftmost minimum below it reads one idempotent
by its loop.  So the product takes the value idempotent, too.

## Main results

* `BorderedKnot.MinimaFirst.kappa_upperMinima`: the value of the product.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations Duality PureElement CrossingLocal MinimumQuotient
  MinimumVertex

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- The minimum at `3` above a leftmost one sends an element of degree one with equal weights at
its legs and none elsewhere to the idempotent below both. -/
theorem kappa_upperMinima (h6 : 6 ≤ m) (hk : 2 * k = m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S) {p q : (upperMinima m k S).Gen}
    {ξ : DualBasis m k S} (hp : ξ.start = (upperMinima m k S).right p)
    (hq : ξ.stop = (upperMinima m k S).right q) (hdeg : ξ.elem.maslov = -1) {n : ℕ}
    (hn : n = 1 ∨ n = 2) (h3 : ξ.elem.totalWeight 3 = n) (h4 : ξ.elem.totalWeight 4 = n)
    (h0 : ∀ t, t ≠ 3 → t ≠ 4 → ξ.elem.totalWeight t = 0) :
    kappa (DualBasis.retraction m k S) (upperMinima m k S).op p ξ q =
      basisElem (PureElement.idem ((upperMinima m k S).left p)) := by
  have hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule := fun _ _ _ _ => positiveCrossing_isDABimodule
  have hleg := (legs_twoMinima (c := 3) (Or.inr rfl) h12 h34).2
  have hM := isThirdMinimum (k := k) (by omega) hS h34
  have hN := minimum_isDABimodule (m := m - 2) (k := k - 1) (S := minimumPoints 3 S)
    (fun _ _ _ _ => positiveCrossing_isDABimodule) (c := 1) le_rfl (by omega)
    (minimumPoints_subset_line (by omega) (by omega) hS) hleg
  rw [minimumPoints_minimumPoints_three] at hN
  have hflat := minimum_flat (k := k) hcross (c := 3) (by omega) (by omega) hS h34
  -- word by word the leftmost minimum below reads one output
  have hkey : kappa (DualBasis.retraction m k S) (upperMinima m k S).op p ξ q =
      extend (fun b => (reducedMinimumOver (m - 2) (k - 1) (minimumPoints 1 (minimumPoints 1 S)) 1
          (minimumPoints 3 S)).op p.1.1 [b] q.1.1)
        (kappa (DualBasis.retraction m k S) (reducedMinimumOver m k (minimumPoints 3 S) 3 S).op p.1.2 ξ
          q.1.2) := by
    change Finsupp.linearCombination (ZMod 2) (fun w => (upperMinima m k S).op p w q)
        (DualBasis.incl ξ) = extend _ (Finsupp.linearCombination (ZMod 2)
      (fun w => (reducedMinimumOver m k (minimumPoints 3 S) 3 S).op p.1.2 w q.1.2) (DualBasis.incl ξ))
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [map_smul]
    refine congrArg (DualBasis.incl ξ w • ·) (box_op_of_single_step fun steps hfl hc hop => ?_)
    have hi := Finsupp.mem_support_iff.1 hw
    rw [DualBasis.incl_apply] at hi
    split_ifs at hi with hword
    swap
    · exact absurd rfl hi
    obtain ⟨-, hout⟩ := steps_weight hflat steps _ _ hc
    rw [hfl] at hout
    have hclear : ∀ b ∈ (reducedMinimumOver m k (minimumPoints 3 S) 3 S).outputsOf steps, ClearLegs b :=
      fun b hb => by
        have key : ∀ v, v = 1 ∨ v = 2 → b.totalWeight v = 0 := fun v hv => by
          have e := hout v (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
          rw [data_of_coeff_wordMap hi, h0 _ (by unfold shiftUp; split_ifs <;> omega)
            (by unfold shiftUp; split_ifs <;> omega)] at e
          exact List.sum_eq_zero_iff.1 e _ (List.mem_map.2 ⟨b, hb, rfl⟩)
        exact clearLegs_of_totalWeight (key 1 (Or.inl rfl)) (key 2 (Or.inr rfl))
    obtain ⟨b, hb, -⟩ | ⟨v, hp'⟩ := clearLegs_or_isPath_of_op hleg hop
    · simpa [outputsOf] using congrArg List.length hb
    · cases hs : (reducedMinimumOver m k (minimumPoints 3 S) 3 S).outputsOf steps with
      | nil => rw [hs] at hp'; exact hp'.elim
      | cons b l =>
        exact absurd (hclear b (hs ▸ List.mem_cons_self ..))
          (not_clearLegs_of_isPath hp' b (hs ▸ List.mem_cons_self ..))
  have hval := hM.kappa_legEntry h6 hk hn (x := p.1.2) (y := q.1.2) ⟨hdeg, h3, h4, h0⟩ hp hq
  obtain ⟨w, -, -, hop, -, -⟩ := of_coeff_kappa hM.bimodule
    (b := PureElement.idem ((reducedMinimumOver m k (minimumPoints 3 S) 3 S).left p.1.2))
    (by rw [hval]; exact Finsupp.single_eq_same.trans_ne one_ne_zero)
  have hout : p.1.1 = q.1.1 :=
    Subtype.ext (p.2.trans (((hM.bimodule.outgoing _ _ _ _ hop).2).trans q.2.symm))
  rw [hkey, hval, extend_basisElem, ← hout,
    show (reducedMinimumOver m k (minimumPoints 3 S) 3 S).left p.1.2 =
      (reducedMinimumOver (m - 2) (k - 1) (minimumPoints 1 (minimumPoints 1 S)) 1
        (minimumPoints 3 S)).right p.1.1 from p.2.symm]
  exact hN.unit_self p.1.1

end BorderedKnot.MinimaFirst
