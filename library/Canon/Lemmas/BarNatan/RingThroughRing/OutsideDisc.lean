/-
A component of a diagram does not lie inside the disc of a Reidemeister move.
-/
import Canon.Diagram.PlaneMoves

/-!
# The components outside the disc of a Reidemeister move

If one of the two diagrams of a Reidemeister move has no crossing, then no component of the diagrams
lies inside the disc of the move: the disc meets them in one arc, or in two disjoint ones.

## Main results

* `AdditionalLemmas.exists_notMem_disc`.
-/

open Set Diagram PlaneDiagram

namespace AdditionalLemmas

variable {n : ℕ} {P Q : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- An arc without double points is not a whole component. -/
theorem exists_not_onArc {i : Fin n} {a b : ℝ} (h : P.arcSelfMeet i a b = ∅) (j : Fin n) :
    ∃ u, ¬ OnArc i a b j u := by
  by_contra! hall
  have hlen : a + 2 * Real.pi ≤ b := by
    by_contra! hlt
    obtain ⟨-, k, hk⟩ := hall ((a + b) / 2 - Real.pi)
    rcases le_or_gt k 0 with h0 | h0
    · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0) Real.two_pi_pos.le
      linarith [hk.1]
    · have : 1 * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h0) Real.two_pi_pos.le
      linarith [hk.2]
  have : (a, a + 2 * Real.pi) ∈ P.arcSelfMeet i a b :=
    ⟨⟨le_rfl, by linarith [Real.two_pi_pos]⟩, ⟨by linarith [Real.two_pi_pos], hlen⟩,
      by linarith [Real.two_pi_pos], (P.periodic i a).symm⟩
  rw [h] at this
  exact this

/-- Two disjoint arcs without double points are not a whole component together. -/
theorem exists_not_onArc_or {i i' : Fin n} {a b a' b' : ℝ} (h : P.arcSelfMeet i a b = ∅)
    (h' : P.arcSelfMeet i' a' b' = ∅) (hd : P.arcMeet i a b i' a' b' = ∅) (j : Fin n) :
    ∃ u, ¬ (OnArc i a b j u ∨ OnArc i' a' b' j u) := by
  by_contra! hall
  have hmem : ∀ {k a b u}, OnArc k a b j u → P j u ∈ P k '' Icc a b := by
    rintro k a b u ⟨rfl, m, hm⟩
    exact ⟨_, hm, by simpa using (P.periodic j).int_mul m u⟩
  obtain ⟨u, hu⟩ := exists_not_onArc h j
  obtain ⟨u', hu'⟩ := exists_not_onArc h' j
  have hcl : ∀ k a b, IsClosed (P k '' Icc a b) := fun k a b =>
    (isCompact_Icc.image (P.contDiff k).continuous).isClosed
  obtain ⟨x, -, ⟨s, hs, hsx⟩, t, ht, htx⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range (P.contDiff j).continuous) _ _ (hcl i a b) (hcl i' a' b')
    (by rintro _ ⟨v, rfl⟩; exact (hall v).imp hmem hmem)
    ⟨_, mem_range_self u', hmem ((hall u').resolve_right hu')⟩
    ⟨_, mem_range_self u, hmem ((hall u).resolve_left hu)⟩
  have : (s, t) ∈ P.arcMeet i a b i' a' b' := ⟨hs, ht, hsx.trans htx.symm⟩
  rw [hd] at this
  exact this

/-- **No component lies inside the disc of a Reidemeister move** if one of its diagrams has no
crossing. -/
theorem exists_notMem_disc
    (h : (∃ i a b u v, P.AddsKink Q c r i a b u v ∨ Q.AddsKink P c r i a b u v) ∨
      (∃ i j a b a' b' p q, P.AddsBigon Q c r i j a b a' b' p q ∨
        Q.AddsBigon P c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        P.SlidesTriangle Q c r i j k a b a' b' a'' b'' x y z x' y' z')
    (h0 : P.crossings = ∅ ∨ Q.crossings = ∅) (j : Fin n) :
    ∃ u, P j u ∉ Metric.closedBall c r := by
  have hno : ∀ {R : PlaneDiagram n} {i s}, R.crossings = ∅ → ¬ R.IsOver i s := fun hR hs => by
    obtain ⟨k, t, ht, hne⟩ := PlaneDiagram.isOver_crossing _ hs
    exact Set.eq_empty_iff_forall_notMem.1 hR _ ⟨_, k, _, t, rfl, ht.symm, hne⟩
  rcases h with ⟨i, a, b, u, v, h | h⟩ | ⟨i, i', a, b, a', b', p, q, h | h⟩ |
    ⟨i, i', k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact (exists_not_onArc h.2.1 j).imp fun u hu => mt (h.1.2.1.1 j u).1 hu
  · exact (exists_not_onArc h.2.1 j).imp fun u hu => mt (h.1.2.2.1 j u).1 hu
  · exact (exists_not_onArc_or h.2.1 h.2.2.1 h.2.2.2.1 j).imp fun u hu => mt (h.1.2.1.1 j u).1 hu
  · exact (exists_not_onArc_or h.2.1 h.2.2.1 h.2.2.2.1 j).imp fun u hu => mt (h.1.2.2.1 j u).1 hu
  · rcases h0 with h0 | h0
    · exact absurd h.2.1.2.2.2.2.2.2.2.1 (hno h0)
    · exact absurd h.2.2.1.2.2.2.2.2.2.2.1 (hno h0)

end AdditionalLemmas
