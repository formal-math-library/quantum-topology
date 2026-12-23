/-
A prime non-split alternating link has a connected reduced prime alternating diagram.
-/
import Canon.Bridge.Proofs.Knot.Menasco.PrimeDiagramOfLink
import Canon.Bridge.Proofs.Knot.Menasco.UnknotOfLongitude
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Knot.Menasco.UnknotSummand
import Canon.Lemmas.Knot.SplitDiagram

/-!
# Reduced prime diagrams of prime alternating links

A connected code that is not prime is a connected sum, and one summand of a prime link is
trivial, so the other summand draws the link with fewer crossings.  A prime alternating code with
at least two crossings is reduced.

## Main results

* `Diagram.PD.IsDiagramOf.exists_orientation_of_unorientedEquivalent`;
* `Knot.Link.exists_isReduced_isPrime_diagram`.
-/

open scoped Manifold

namespace Diagram.PD

variable {D : PD}

namespace IsDiagramOf

variable {n : ℕ} {o : D.Orientation}
  {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A code of a link is, with some directions, a code of every link that is the same up to
numbering and orientation. -/
theorem exists_orientation_of_unorientedEquivalent (h : D.IsDiagramOf o L)
    (he : L.UnorientedEquivalent L') : ∃ o', D.IsDiagramOf o' L' := by
  obtain ⟨σ, ε, he⟩ := he
  obtain ⟨P, ⟨comp, par, hm⟩, hP⟩ := h.reindex σ
  refine ⟨⟨fun d => o.out d != ε (comp d), fun d => ?_, fun d => ?_, o.loopDir⟩,
    P.reorient ε, ⟨comp, _, hm.reorient ε fun _ => rfl⟩, (hP.reorient ε).of_isotopic he⟩
  · show (o.out (D.edge d) != ε (comp (D.edge d))) = !(o.out d != ε (comp d))
    rw [o.out_edge, hm.comp_edge]
    cases o.out d <;> cases ε (comp d) <;> rfl
  · show (o.out (D.opp d) != ε (comp (D.opp d))) = !(o.out d != ε (comp d))
    rw [o.out_opp, (hm.1 d).1]
    cases o.out d <;> cases ε (comp d) <;> rfl

/-- A connected alternating code with at most one crossing draws a knot. -/
theorem numComponents_eq_one (h : D.IsDiagramOf o L) (hc : D.IsConnected)
    (ha : D.IsAlternating) (h1 : D.numCrossings ≤ 1) : n = 1 := by
  obtain ⟨P, ⟨comp, par, hm⟩, -⟩ := h
  obtain ⟨e, -⟩ := hm.exists_componentEquiv
  suffices hu : Nonempty D.Component ∧ Subsingleton D.Component by
    have := hu.1; have := hu.2
    have : Unique D.Component := uniqueOfSubsingleton (Classical.arbitrary _)
    simpa using (Fintype.card_congr e).symm
  obtain ⟨h0, hl⟩ | ⟨hl, hcon⟩ := hc
  · have : IsEmpty D.Crossing := ⟨fun x : Fin D.numCrossings => absurd x.2 (by omega)⟩
    refine ⟨⟨Sum.inr ⟨0, hl ▸ one_pos⟩⟩, ⟨?_⟩⟩
    rintro (x | x) (y | y)
    · exact x.inductionOn fun d => isEmptyElim d.1
    · exact x.inductionOn fun d => isEmptyElim d.1
    · exact y.inductionOn fun d => isEmptyElim d.1
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · have hpos : 0 < D.numCrossings := by
      by_contra hz
      have : IsEmpty D.Crossing := ⟨fun x : Fin D.numCrossings => absurd x.2 (by omega)⟩
      exact hcon.nonempty.elim fun c => isEmptyElim c
    refine ⟨⟨Sum.inl ⟦(⟨0, hpos⟩, 0)⟧⟩, ⟨?_⟩⟩
    suffices hrel : ∀ d, D.componentSetoid (⟨0, hpos⟩, 0) d by
      rintro (x | x) (y | y)
      · refine congrArg Sum.inl ?_
        induction x, y using Quotient.inductionOn₂ with
        | h d d' => exact (Quotient.sound (hrel d)).symm.trans (Quotient.sound (hrel d'))
      all_goals first
        | exact absurd x.2 (by omega)
        | exact absurd y.2 (by omega)
    set c : D.Crossing := ⟨0, hpos⟩
    have hopp : ∀ j, D.componentSetoid (c, j) (c, j + 2) := fun j =>
      Relation.EqvGen.rel _ _ (Or.inr rfl)
    have hedge : ∀ j, D.componentSetoid (c, j) (D.edge (c, j)) := fun j =>
      Relation.EqvGen.rel _ _ (Or.inl rfl)
    have hpar : (D.edge (c, 0)).2 = 1 ∨ (D.edge (c, 0)).2 = 3 := by
      have hfst : (D.edge (c, 0)).1 = c := Fin.ext (by omega)
      have hne : (D.edge (c, 0)).2 ≠ 0 := fun h =>
        D.edge_ne (c, 0) (Prod.ext hfst h)
      have hne2 : (D.edge (c, 0)).2 ≠ 2 := fun h => by
        have h' := ha (c, 0)
        rw [show D.edge (c, 0) = (c, 0 + 1 + 1) from Prod.ext hfst (h.trans rfl), D.isOver_rot,
          D.isOver_rot] at h'
        cases hq : D.isOver (c, 0) <;> rw [hq] at h' <;> exact Bool.noConfusion h'
      revert hne hne2
      generalize (D.edge (c, 0)).2 = z
      decide +revert
    have h01 : D.componentSetoid (c, 0) (c, 1) := by
      have hfst : (D.edge (c, 0)).1 = c := Fin.ext (by omega)
      rcases hpar with h | h
      · exact show D.componentSetoid (c, 0) (c, 1) from
          (show D.edge (c, 0) = (c, 1) from Prod.ext hfst h) ▸ hedge 0
      · exact Setoid.trans' _ ((show D.edge (c, 0) = (c, 3) from Prod.ext hfst h) ▸ hedge 0)
          (Setoid.symm' _ (hopp 1))
    rintro ⟨x, j⟩
    obtain rfl : x = c := Fin.ext (by omega)
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide +revert
    · exact Setoid.refl' _ _
    · exact h01
    · exact hopp 0
    · exact Setoid.trans' _ h01 (hopp 1)

/-- A knot with a code with at most two crossings is trivial. -/
theorem unorientedEquivalent_trivialLink_of_numCrossings_le_two
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : D.IsDiagramOf o K)
    (h2 : D.numCrossings ≤ 2) : K.UnorientedEquivalent (Knot.trivialLink 1) := by
  obtain ⟨P, hp, hP⟩ := h
  exact ((hP.isotopic_unknot_of_crossingNumber_le_two (hp.numCrossings_eq ▸ h2)).trans
    Knot.trivialLink_one_isotopic_unknot.symm).equivalent.unorientedEquivalent

end IsDiagramOf

end Diagram.PD

namespace Knot.Link

open Diagram

/-- **A prime non-split alternating link has a connected reduced prime alternating diagram with a
crossing.** -/
theorem exists_isReduced_isPrime_diagram {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hL : L.IsAlternating)
    (hs : ¬L.IsSplitLink) (hp : L.toSphere.IsPrime) :
    ∃ (D : PD) (o : D.Orientation), D.IsDiagramOf o L ∧ D.IsConnected ∧ D.IsReduced ∧
      D.IsAlternating ∧ D.IsPrime ∧ 1 < D.numCrossings := by
  obtain ⟨D₀, o₀, hD₀, ha₀⟩ := hL
  suffices main : ∀ (N : ℕ) (D : PD) (o : D.Orientation), D.numCrossings = N →
      D.IsDiagramOf o L → D.IsConnected → D.IsAlternating →
      ∃ (D : PD) (o : D.Orientation), D.IsDiagramOf o L ∧ D.IsConnected ∧ D.IsReduced ∧
        D.IsAlternating ∧ D.IsPrime ∧ 1 < D.numCrossings from
    main _ D₀ o₀ rfl hD₀ (hD₀.isConnected_of_not_isSplitLink hn hs) ha₀
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro D o hN hD hc ha
    have h2 : 1 < D.numCrossings := by
      by_contra h1
      obtain rfl := hD.numComponents_eq_one hc ha (not_lt.1 h1)
      exact hp.1 ⟨le_rfl, one_le_two, unorientedEquivalent_toSphere_iff.2
        (hD.unorientedEquivalent_trivialLink_of_numCrossings_le_two (by omega))⟩
    by_cases hpr : D.IsPrime
    · exact ⟨D, o, hD, hc, hpr.isReduced ha h2, ha, hpr, h2⟩
    obtain ⟨A, B, a, b, hA, hB, hA0, hB0, hi⟩ := PD.exists_iso_connectSum_of_not_isPrime hc hpr
    obtain ⟨haA, haB⟩ := (hi.isAlternating_iff.2 ha).of_connectSum
    have hsum := hi.numCrossings_eq
    rw [PD.connectSum_numCrossings] at hsum
    obtain ⟨n₁, n₂, oA, oB, l₁, l₂, L', hlA, hlB, hcs, hL'⟩ :=
      PD.exists_isConnectedSum_of_iso_connectSum hA hi hD
    -- the non-trivial summand draws the link
    have step : ∀ {m m' : ℕ} {X : PD} {oX : X.Orientation}
        {u : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {v : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'},
        u.IsConnectedSum v L' → m = 1 → u.UnorientedEquivalent (trivialLink m) →
        X.IsDiagramOf oX v → ∃ o', X.IsDiagramOf o' L := by
      intro m m' X oX u v huv hm hu hv
      subst hm
      obtain ⟨σ, hσ⟩ := huv.exists_isotopicB_sublink_of_unknot_left
        (isotopicB_unknot_of_unorientedEquivalent hu)
      obtain rfl : n = m' := by simpa using Fintype.card_congr σ
      exact hv.exists_orientation_of_unorientedEquivalent
        (((equivalent_reindex v σ).trans hσ.symm.equivalent).unorientedEquivalent.trans hL')
    rcases hp.2 n₁ n₂ l₁ l₂ L' (unorientedEquivalent_toSphere_iff.2 hL') hcs with
      ⟨h1, h⟩ | ⟨h1, h⟩
    · obtain ⟨o', ho'⟩ := step hcs h1 h hlB
      exact ih _ (by omega) B o' rfl ho' hB haB
    · obtain ⟨o', ho'⟩ := step hcs.comm_links h1 h hlA
      exact ih _ (by omega) A o' rfl ho' hA haA

end Knot.Link
