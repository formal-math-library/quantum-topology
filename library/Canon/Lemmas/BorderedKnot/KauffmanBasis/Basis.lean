/-
The basis of the Kauffman-state complex.
-/
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Existence
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Generators
import Canon.Lemmas.BorderedKnot.TerminalLaws

/-!
# The basis of the complex

The generators of the complex correspond one to one to the Kauffman states, and their gradings
are the sums of the local ones.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.bijOn_stateOfGen`: the correspondence.
* `BorderedKnot.MarkedSlicedDiagram.maslov_alexander_stateOfGen`: the gradings.

This file contains auxiliary lemmas only.
-/

namespace BorderedKnot.MarkedSlicedDiagram

open Diagram BorderedKnot.Regions BorderedKnot.StateSum Finset

variable (D : MarkedSlicedDiagram)

/-- The Maslov grading of a state, crossing by crossing. -/
theorem stateMaslov_eq_sum (q : List Corner) :
    D.stateMaslov q = ∑ i ∈ range D.numCrossings, D.maslovTerm i (q.getD i .north) := by
  rw [stateMaslov, sum_range]
  rfl

/-- The Alexander grading of a state, crossing by crossing. -/
theorem stateAlexander_eq_sum (q : List Corner) :
    D.stateAlexander q = ∑ i ∈ range D.numCrossings, D.alexanderTerm i (q.getD i .north) := by
  rw [stateAlexander, sum_range]
  rfl

/-- The line above the last row has two points and one occupied interval. -/
theorem productUpTo_last :
    (D.productUpTo (D.word.length - 1)).points = 2 ∧
      (D.productUpTo (D.word.length - 1)).occupied = 1 := by
  have hA := D.isPartialOf (D.word.length - 1) (by omega)
  have hp := hA.points.trans (last_row D.isRowDiagram).2.2
  have := hA.occupied
  omega

/-- Over the line above the last row every generator of the product sits at the middle
interval. -/
theorem left_productUpTo_last {m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅}
    {corners : X.Gen → List Corner} (h : D.IsTracked (D.word.length - 1) X corners) (hm : m = 2)
    (hk : k = 1) (g : X.Gen) : (X.left g).1 = {1} := by
  obtain ⟨τ, hτ, -⟩ := h
  subst hm hk
  obtain ⟨hf, hl, -⟩ := hτ g
  have := D.isRowDiagram.two_le
  obtain ⟨h0, h2⟩ := hf.outer (by omega) le_rfl
  rw [show lineCount D.word (D.word.length - 1) = 2 from (last_row D.isRowDiagram).2.2] at h2
  obtain ⟨a, ha⟩ := card_eq_one.1 (show (τ g (D.word.length - 1)).card = 1 from
    (congrArg card hl).trans (X.left g).card)
  have hsub := hl.le.trans (mem_powersetCard.1 (X.left g).2).1
  rw [ha, singleton_subset_iff, mem_range] at hsub
  rw [ha, mem_singleton] at h0 h2
  rw [← hl, ha, show a = 1 by omega]

/-- The complex with the corners of its generators has the Kauffman states as a basis, with
their gradings. -/
theorem stateOfGen_spec :
    Set.BijOn D.stateOfGen Set.univ {q | D.IsKauffmanState q} ∧
      ∀ g, D.complex.maslov g = D.stateMaslov (D.stateOfGen g) ∧
        D.complex.alexander g = D.stateAlexander (D.stateOfGen g) := by
  have hlen := D.isRowDiagram.two_le
  suffices ∀ A : PartialProduct, D.IsTracked (D.word.length - 1) A.module A.corners →
      A.points = 2 → A.occupied = 1 → A.upward = {1} ∨ A.upward = {2} →
      Set.BijOn A.close.2 Set.univ {q | D.IsKauffmanState q} ∧
        ∀ g, A.close.1.maslov g = D.stateMaslov (A.close.2 g) ∧
          A.close.1.alexander g = D.stateAlexander (A.close.2 g) by
    have h := this _ (D.isTracked_productUpTo _ (by omega)) D.productUpTo_last.1
      D.productUpTo_last.2 D.upward_productUpTo_last
    rwa [← partialProduct_eq_productUpTo] at h
  rintro ⟨m, k, S, X, corners, dfd⟩ htr hm hk hS
  dsimp only at hm hk hS
  have hleft := D.left_productUpTo_last htr hm hk
  obtain ⟨τ, hτ, hinj, hsurj, hgr⟩ := htr
  subst hm hk
  rw [PartialProduct.close_eq hS]
  have hmid : ∀ g, τ g (D.word.length - 1) = {1} := fun g => (hτ g).2.1.trans (hleft g)
  have hfull : ∀ g, D.IsFullFamily (corners g) (τ g) := fun g =>
    ⟨(hτ g).1, hmid g, (hτ g).2.2 _ (by omega)⟩
  have hone : ({1} : Finset ℕ) ∈ (range (2 + 1)).powersetCard 1 := by simp
  refine ⟨⟨fun p _ => (hfull p.1.2).isKauffmanState, fun p _ p' _ h => ?_, fun q hq => ?_⟩,
    fun p => ?_⟩
  · change corners p.1.2 = corners p'.1.2 at h
    have hg : p.1.2 = p'.1.2 := hinj <| Prod.ext (funext fun i => by
      dsimp only
      rcases le_or_gt i (D.word.length - 1) with hi | hi
      · exact (hfull p.1.2).eq_of_corners (h ▸ hfull p'.1.2) hi
      · rw [(hτ p.1.2).2.2 i hi, (hτ p'.1.2).2.2 i hi]) h
    have ht : p.1.1 = p'.1.1 := Subtype.ext (p.2.trans ((congrArg X.left hg).trans p'.2.symm))
    exact Subtype.ext (Prod.ext ht hg)
  · obtain ⟨x, hx⟩ := exists_isFullFamily hq
    obtain ⟨g, hg, -⟩ := hsurj q x hx.family
    exact ⟨⟨(⟨⟨{1}, hone⟩, Or.inl rfl⟩, g), Subtype.ext (hleft g).symm⟩, trivial, hg⟩
  · have hlen' : (corners p.1.2).length = D.numCrossings :=
      (hfull p.1.2).isKauffmanState.1
    change 0 + X.maslov p.1.2 = _ ∧ (0 : ℚ) + X.alexander p.1.2 = _
    rw [zero_add, zero_add, (hgr p.1.2).1, (hgr p.1.2).2, stateMaslov_eq_sum,
      stateAlexander_eq_sum, hlen']
    exact ⟨rfl, rfl⟩

/-- **The basis elements correspond one to one to the Kauffman states.** -/
theorem bijOn_stateOfGen : Set.BijOn D.stateOfGen Set.univ {q | D.IsKauffmanState q} :=
  D.stateOfGen_spec.1

/-- **The gradings of a basis element are those of its Kauffman state.** -/
theorem maslov_alexander_stateOfGen (g : D.complex.Gen) :
    D.complex.maslov g = D.stateMaslov (D.stateOfGen g) ∧
      D.complex.alexander g = D.stateAlexander (D.stateOfGen g) :=
  D.stateOfGen_spec.2 g

end BorderedKnot.MarkedSlicedDiagram
