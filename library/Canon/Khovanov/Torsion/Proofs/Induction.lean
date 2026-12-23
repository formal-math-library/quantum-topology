/-
Alternating diagrams without 2-torsion: the induction on crossings.
-/
import Canon.Bridge.Proofs.Diagram.ConnectSumCurl
import Canon.Bridge.Proofs.Diagram.ConnectSumLink
import Canon.Bridge.Proofs.Diagram.SmallCodeUnknot
import Canon.Bridge.Proofs.Diagram.TwoCrossingHopf
import Canon.Khovanov.Torsion.Statements
import Canon.Lemmas.Diagram.ConnectSumAlternating
import Canon.Lemmas.Diagram.ConnectSumInherit
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.Diagram.CurlSplit
import Canon.Lemmas.Diagram.CurlTransfer
import Canon.Lemmas.Khovanov.Torsion.AlternatingPrime
import Canon.Lemmas.Khovanov.Torsion.ConnectSum
import Canon.Lemmas.Khovanov.Torsion.PairingWeight
import Canon.Lemmas.Knot.LinkSumCard
/-!
# Alternating diagrams without a pairing modulo four

By induction on the number of crossings: curls are removed by first Reidemeister moves, a prime
code has at most two crossings, and a code that is not prime is the code of a connected sum.

## Main results

* `KhovanovB.exists_curl_avoiding`: the codes of knots have curls away from any given arc.
* `KhovanovB.isUnknot_or_isHopfChain`: their links are the unknot and the Hopf chains.
-/

open scoped Manifold
open Diagram

namespace KhovanovB

variable {n : ℕ} {D A B P : PD} {a : A.Dart} {b : B.Dart} {o : P.Orientation}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A connected sum without a pairing modulo four has none in its summands. -/
theorem not_pairing_summands (hA0 : 0 < A.numCrossings) (hB0 : 0 < B.numCrossings)
    (h1 : A.IsConnected) (h2 : B.IsConnected)
    (hi : (A.connectSum a B b).Iso D) (h : ¬∃ i j, HasTwoTorsionPairing D i j) :
    (¬∃ i j, HasTwoTorsionPairing A i j) ∧ ¬∃ i j, HasTwoTorsionPairing B i j := by
  have l1 := (h1.loops_eq_zero_and_reflTransGen ⟨0, hA0⟩).1
  have l2 := (h2.loops_eq_zero_and_reflTransGen ⟨0, hB0⟩).1
  constructor
  · intro hA
    obtain ⟨i, j, hp⟩ := exists_hasTwoTorsionPairing_connectSum_left l1 l2 a b hA
    exact h (hp.of_iso hi)
  · intro hB
    obtain ⟨i, j, hp⟩ := exists_hasTwoTorsionPairing_connectSum_right l1 l2 a b hB
    exact h (hp.of_iso hi)

/-- **A torsion-free alternating knot code has a curl on every side.**  In a connected alternating
code of a knot, with a crossing and without a pairing modulo four, every arc is avoided by an arc
that returns to its crossing. -/
theorem exists_curl_avoiding (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : P.IsDiagramOf o K) (hc : P.IsConnected) (ha : P.IsAlternating)
    (h0 : 0 < P.numCrossings) (ht : ¬∃ i j, HasTwoTorsionPairing P i j) (d₀ : P.Dart) :
    ∃ d : P.Dart, (P.edge d).1 = d.1 ∧ d ≠ d₀ ∧ d ≠ P.edge d₀ := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, P.numCrossings ≤ m := ⟨_, le_rfl⟩
  induction m generalizing P K with
  | zero => omega
  | succ m ih =>
    by_cases h1 : P.numCrossings = 1
    · have hsub : ∀ c c' : P.Crossing, c = c' := fun c c' =>
        Fin.ext (by have := c.2; have := c'.2; omega)
      obtain ⟨d, hd⟩ : ∃ d : P.Dart, d ∉ ({d₀, P.edge d₀} : Finset P.Dart) := by
        by_contra hcon
        push Not at hcon
        have := Finset.card_le_card (s := Finset.univ) fun d _ => hcon d
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card] at this
        have h2 := this.trans (Finset.card_le_two (a := d₀) (b := P.edge d₀))
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact ⟨d, hsub _ _, hd.1, hd.2⟩
    by_cases hp : P.IsPrime
    · rcases (by omega : P.numCrossings = 2 ∨ 3 ≤ P.numCrossings) with h2 | h3
      · obtain ⟨h, -⟩ := hK.exists_unorientedEquivalent_hopfLink hp ha h2 hc
        omega
      · exact absurd (exists_hasTwoTorsionPairing_of_isPrime hp ha h3) ht
    obtain ⟨A, B, a, b, hA, hB, hA0, hB0, hi⟩ := PD.exists_iso_connectSum_of_not_isPrime hc hp
    obtain ⟨haA, haB⟩ := (hi.isAlternating_iff.2 ha).of_connectSum
    obtain ⟨htA, htB⟩ := not_pairing_summands hA0 hB0 hA hB hi ht
    obtain ⟨n₁, n₂, oA, oB, l₁, l₂, L', hlA, hlB, hsum, -⟩ :=
      PD.exists_isConnectedSum_of_iso_connectSum hA hi hK
    have hcard := hsum.card_eq
    have hn₁ : 0 < n₁ := by
      obtain ⟨l₁', l₂', l', i₁, -⟩ := hsum
      exact i₁.pos
    have hn₂ : 0 < n₂ := by
      obtain ⟨l₁', l₂', l', i₁, i₂, -⟩ := hsum
      exact i₂.pos
    obtain rfl : n₁ = 1 := by omega
    obtain rfl : n₂ = 1 := by omega
    obtain ⟨e, r, hv⟩ := (PD.iso_iff _ _).1 hi
    have hnum : A.numCrossings + B.numCrossings = P.numCrossings := hi.numCrossings_eq
    obtain ⟨x, rfl⟩ := hv.dartEquiv.surjective d₀
    rcases PD.exists_sumInl_or_sumInr x with ⟨x', rfl⟩ | ⟨x', rfl⟩
    · obtain ⟨d, hd, hd1, hd2⟩ := ih l₂ hlB hB haB hB0 htB b (by omega)
      have hd' := PD.connectSum_edge_sumInr_fst (a := a) hd hd1 hd2
      refine ⟨hv.dartEquiv (PD.sumInr a b d), hv.edge_dartEquiv_fst hd', ?_, ?_⟩
      · exact fun h => PD.sumInl_ne_sumInr _ _ (hv.dartEquiv.injective h).symm
      · intro h
        rw [hv.edge_dartEquiv] at h
        have h' := congrArg (A.connectSum a B b).edge (hv.dartEquiv.injective h)
        rw [PD.edge_edge, PD.connectSum_edge_sumInr_of_ne hd1 hd2] at h'
        exact PD.sumInl_ne_sumInr _ _ h'.symm
    · obtain ⟨d, hd, hd1, hd2⟩ := ih l₁ hlA hA haA hA0 htA a (by omega)
      have hd' := PD.connectSum_edge_sumInl_fst (b := b) hd hd1 hd2
      refine ⟨hv.dartEquiv (PD.sumInl a b d), hv.edge_dartEquiv_fst hd', ?_, ?_⟩
      · exact fun h => PD.sumInl_ne_sumInr _ _ (hv.dartEquiv.injective h)
      · intro h
        rw [hv.edge_dartEquiv] at h
        have h' := congrArg (A.connectSum a B b).edge (hv.dartEquiv.injective h)
        rw [PD.edge_edge, PD.connectSum_edge_sumInl_of_ne hd1 hd2] at h'
        exact PD.sumInl_ne_sumInr _ _ h'

/-- **Connected alternating codes without a pairing modulo four** are codes of the unknot and of
the Hopf chains. -/
theorem isUnknot_or_isHopfChain (hP : P.IsDiagramOf o L) (hc : P.IsConnected)
    (ha : P.IsAlternating) (ht : ¬∃ i j, HasTwoTorsionPairing P i j) :
    (∃ h : n = 1, (h ▸ L).IsUnknot) ∨ L.IsHopfChain := by
  obtain ⟨m, hm⟩ : ∃ m, P.numCrossings ≤ m := ⟨_, le_rfl⟩
  induction m generalizing n P with
  | zero => exact Or.inl (hP.exists_isUnknot_of_numCrossings_le_one hc ha (by omega))
  | succ m ih =>
    by_cases h1 : P.numCrossings ≤ 1
    · exact Or.inl (hP.exists_isUnknot_of_numCrossings_le_one hc ha h1)
    by_cases hcurl : ∃ d : P.Dart, (P.edge d).1 = d.1
    · obtain ⟨d, hd⟩ := hcurl
      obtain ⟨A, B, a, b, hA, hB, hAn, hBn, hi⟩ :=
        PD.exists_iso_connectSum_of_curl hc ha (by omega) d hd
      obtain ⟨haA, haB⟩ := (hi.isAlternating_iff.2 ha).of_connectSum
      obtain ⟨n₁, n₂, oA', oB', l₁, l₂, L', hlA, hlB, hsum, -⟩ :=
        PD.exists_isConnectedSum_of_iso_connectSum hA hi hP
      obtain ⟨hn₂, -⟩ := hlB.exists_isUnknot_of_numCrossings_le_one hB haB (by omega)
      have hcard := hsum.card_eq
      obtain ⟨oA, hoA⟩ := PD.exists_isDiagramOf_of_iso_connectSum_curl haB hBn
        (hlA.numComponents_eq.trans (by omega)) hi hP
      exact ih hoA hA haA (not_pairing_summands (by omega) (by omega) hA hB hi ht).1 (by omega)
    by_cases hp : P.IsPrime
    · rcases (by omega : P.numCrossings = 2 ∨ 3 ≤ P.numCrossings) with h2 | h3
      · obtain ⟨h, hH⟩ := hP.exists_unorientedEquivalent_hopfLink hp ha h2 hc
        subst h
        exact Or.inr (.hopf hH)
      · exact absurd (exists_hasTwoTorsionPairing_of_isPrime hp ha h3) ht
    obtain ⟨A, B, a, b, hA, hB, hA0, hB0, hi⟩ := PD.exists_iso_connectSum_of_not_isPrime hc hp
    obtain ⟨haA, haB⟩ := (hi.isAlternating_iff.2 ha).of_connectSum
    obtain ⟨htA, htB⟩ := not_pairing_summands hA0 hB0 hA hB hi ht
    obtain ⟨n₁, n₂, oA, oB, l₁, l₂, L', hlA, hlB, hsum, hL⟩ :=
      PD.exists_isConnectedSum_of_iso_connectSum hA hi hP
    obtain ⟨e, r, hv⟩ := (PD.iso_iff _ _).1 hi
    have hnum : A.numCrossings + B.numCrossings = P.numCrossings := hi.numCrossings_eq
    have hcA : n₁ ≠ 1 := by
      rintro rfl
      obtain ⟨d, hd, hd1, hd2⟩ := exists_curl_avoiding l₁ hlA hA haA hA0 htA a
      exact hcurl ⟨_, hv.edge_dartEquiv_fst (PD.connectSum_edge_sumInl_fst (b := b) hd hd1 hd2)⟩
    have hcB : n₂ ≠ 1 := by
      rintro rfl
      obtain ⟨d, hd, hd1, hd2⟩ := exists_curl_avoiding l₂ hlB hB haB hB0 htB b
      exact hcurl ⟨_, hv.edge_dartEquiv_fst (PD.connectSum_edge_sumInr_fst (a := a) hd hd1 hd2)⟩
    refine Or.inr (.connectedSum ?_ ?_ hsum hL)
    · exact (ih hlA hA haA htA (by omega)).resolve_left fun ⟨h, _⟩ => hcA h
    · exact (ih hlB hB haB htB (by omega)).resolve_left fun ⟨h, _⟩ => hcB h

end KhovanovB
