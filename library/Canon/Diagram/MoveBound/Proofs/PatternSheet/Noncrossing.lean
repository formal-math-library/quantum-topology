/-
Chords read from a pattern do not interleave when every page path has sides.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Pieces

/-!
# No interleaving from sides in the pages

Suppose that for each path of a page a function on the points of the page is constant along every
other arc, counts at the other points of the level the ends of the path before them, and counts
alike at the two ends of an arc of the rim.  Then no chord separates the ends of another.

## Main results

* `LowDimensionalTopology.SheetPieces.isNoncrossing_of_sides`.

This file contains auxiliary lemmas only.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern
open Equiv StateCircles LowDimensionalTopology.Matching

namespace LowDimensionalTopology

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {n : ℕ} {R : Rim n}

namespace SheetPieces

variable (D : SheetPieces P R)

/-- A point with equal counts before it is on the same side. -/
theorem side_eq_of_count_eq {u v q r : Point n}
    (h : ((if R.key u < R.key q then 1 else 0) + if R.key v < R.key q then 1 else 0 : ZMod 2) =
      (if R.key u < R.key r then 1 else 0) + if R.key v < R.key r then 1 else 0) :
    R.side u v q = R.side u v r := by
  simp only [Rim.side]
  by_cases a : R.key u < R.key q <;> by_cases b : R.key v < R.key q <;>
    by_cases c : R.key u < R.key r <;> by_cases d : R.key v < R.key r <;>
    simp [a, b, c, d] at h ⊢

/-- A point of a page path that is a point of the level is one of its two ends. -/
theorem eq_or_eq_of_pagePath {k : ZMod n} {p q : Point n} (hp : p ∈ R.levelPts D.pts k)
    (hq : q ∈ R.levelPts D.pts k) (hpi : ¬ R.IsStart p ∧ ¬ R.IsEnd p)
    (hqi : ¬ R.IsStart q ∧ ¬ R.IsEnd q) {F : Finset V}
    (h : (D.pagePart k).pathChain (D.pos p) F (D.pos q) = 1) : q = p ∨ q = D.mate k p := by
  obtain ⟨he, hi, hrel⟩ := PatternPart.pathChain_eq_one_iff.1 h
  have hqe := D.isEnd_pos hq
  rw [D.piece_of_inner hqi] at hqe
  obtain ⟨hm, hpos, -⟩ := D.pos_mate hp
  rw [D.piece_of_inner hpi] at hpos
  rcases he.eq_or_eq hqe rfl hrel with e | e
  · exact .inl (D.pos_injOn ⟨k, hq⟩ ⟨k, hp⟩ e)
  · exact .inr (D.pos_injOn ⟨k, hq⟩ ⟨k, hm⟩ (e.trans hpos.symm))

/-- **Sides in the pages keep chords from interleaving.** -/
theorem isNoncrossing_of_sides
    (hside : ∀ (k : ZMod n) (p q : Point n), p ∈ R.levelPts D.pts k → q ∈ R.levelPts D.pts k →
      (¬ R.IsStart p ∧ ¬ R.IsEnd p) → (¬ R.IsStart q ∧ ¬ R.IsEnd q) →
      ∀ c ∈ P.chains, (∀ F x, F ∉ D.page k → c F x = 0) →
      boundary (K := K) c = Pi.single (D.pos p) 1 + Pi.single (D.pos q) 1 →
      ∃ σ : Finset V × ℤ → ZMod 2,
        (∀ F ∈ D.page k, ∀ x, P.IsIncidence F x → c F x = 0 → σ (P.partner F x) = σ x) ∧
        (∀ r ∈ R.levelPts D.pts k, (¬ R.IsStart r ∧ ¬ R.IsEnd r) → r ≠ p → r ≠ q →
          σ (D.pos r) =
            (if R.key p < R.key r then 1 else 0) + if R.key q < R.key r then 1 else 0) ∧
        ∀ s, ((R.lo s : ZMod n) = k →
            R.side p q (R.startPt s) = R.side p q (R.startPt (R.loMate s))) ∧
          ((R.hi s : ZMod n) = k →
            R.side p q (R.endPt s) = R.side p q (R.endPt (R.hiMate s)))) :
    D.IsNoncrossing := by
  classical
  intro k p₀ hp₀ q₀ hq₀ h₁ h₂
  refine R.noncrossing_of_side (A := R.levelPts D.pts k) (m := D.mate k)
    (fun r hr => D.mate_mate hr) (fun p hp q hq hqp hqm => ?_) hp₀ hq₀ h₁ h₂
  -- the counts for a path in the page
  have inner : ∀ p ∈ R.levelPts D.pts k, (¬ R.IsStart p ∧ ¬ R.IsEnd p) →
      ∀ q ∈ R.levelPts D.pts k, q ≠ p → q ≠ D.mate k p →
      R.side p (D.mate k p) (D.mate k q) = R.side p (D.mate k p) q := by
    intro p hp hpi q hq hqp hqm
    obtain ⟨hm, hpos, -, hs, he⟩ := D.pos_mate hp
    have hE := D.isEnd_pos hp
    rw [D.piece_of_inner hpi] at hE hpos
    obtain ⟨σ, hσ, hval, harc⟩ := hside k p _ hp hm hpi ⟨fun h => hpi.1 (hs.1 h), fun h =>
      hpi.2 (he.1 h)⟩ _ ((D.pagePart k).pathChain_mem_chains (D.pos p))
      (fun F x hF => PatternPart.pathChain_eq_zero hF) (by rw [hE.boundary_pathChain, hpos])
    by_cases hqi : ¬ R.IsStart q ∧ ¬ R.IsEnd q
    · obtain ⟨hm', hpos', -, hs', he'⟩ := D.pos_mate hq
      have hmi : ¬ R.IsStart (D.mate k q) ∧ ¬ R.IsEnd (D.mate k q) :=
        ⟨fun h => hqi.1 (hs'.1 h), fun h => hqi.2 (he'.1 h)⟩
      have hmp : D.mate k q ≠ p := fun e => hqm (by rw [← e, D.mate_mate hq])
      have hmm : D.mate k q ≠ D.mate k p := fun e => hqp <| by
        rw [← D.mate_mate hq, e, D.mate_mate hp]
      have hQ := D.isEnd_pos hq
      rw [D.piece_of_inner hqi] at hQ hpos'
      set T := D.pagePart k
      set c := T.pathChain (D.pos p) with hcdef
      have hzero : c hQ.inc.1.1 hQ.inc.1.2 = 0 := by
        by_contra hne
        have h1 := (by decide : ∀ a : ZMod 2, ¬ a = 0 → a = 1) _ hne
        rw [hQ.inc_snd, hcdef] at h1
        rcases D.eq_or_eq_of_pagePath hp hq hpi hqi h1 with e | e
        exacts [hqp e, hqm e]
      have key : σ (T.endMate (D.pos q)) = σ (D.pos q) := by
        have hrel := hQ.rel_endMate
        have hker : (fun i : T.Inc => if c i.1.1 i.1.2 = 0 then some (σ i.1.2) else none) hQ.inc =
            (fun i : T.Inc => if c i.1.1 i.1.2 = 0 then some (σ i.1.2) else none)
              hQ.endMate.inc := by
          refine circleSetoid_le (r := Setoid.ker fun i : T.Inc =>
            if c i.1.1 i.1.2 = 0 then some (σ i.1.2) else none) (fun i => ?_) (fun i => ?_) hrel
          · show (if c i.1.1 i.1.2 = 0 then some (σ i.1.2) else none) =
              if c i.1.1 (P.partner i.1.1 i.1.2) = 0 then some (σ (P.partner i.1.1 i.1.2)) else none
            have hi := mem_incidences.1 i.2.1
            rw [show c i.1.1 (P.partner i.1.1 i.1.2) = c i.1.1 i.1.2 from
              (T.pathChain_mem_chains (D.pos p)).2 _ _ hi]
            split_ifs with h0
            · rw [hσ _ i.2.2 _ hi h0]
            · rfl
          · show (if c i.1.1 i.1.2 = 0 then some (σ i.1.2) else none) =
              if c (T.turn i).1.1 (T.turn i).1.2 = 0 then some (σ (T.turn i).1.2) else none
            have hc : c i.1.1 i.1.2 = c (T.turn i).1.1 (T.turn i).1.2 := by
              have iff : c i.1.1 i.1.2 = 1 ↔ c (T.turn i).1.1 (T.turn i).1.2 = 1 := by
                rw [hcdef, PatternPart.pathChain_eq_one_iff, PatternPart.pathChain_eq_one_iff]
                constructor <;> rintro ⟨h, hq', hr⟩
                · exact ⟨h, (T.turn i).2, Setoid.trans' _ hr (circleSetoid_right T.arc T.turn i)⟩
                · exact ⟨h, i.2, Setoid.trans' _ hr
                    (Setoid.symm' _ (circleSetoid_right T.arc T.turn i))⟩
              exact (by decide : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b) _ _ iff
            rw [hc, T.turn_snd i]
        simp only [hzero, if_true] at hker
        split_ifs at hker with h0
        simpa [hQ.inc_snd, hQ.endMate.inc_snd] using hker.symm
      refine side_eq_of_count_eq ?_
      rw [← hval _ hm' hmi hmp hmm, ← hval q hq hqi hqp hqm, hpos', key]
    · rcases not_and_or.1 hqi with h | h <;> rw [not_not] at h <;> obtain ⟨s, rfl⟩ := h
      · obtain rfl := D.eq_of_startPt_mem hq
        rw [D.mate_startPt]
        exact ((harc s).1 rfl).symm
      · obtain rfl := D.eq_of_endPt_mem hq
        rw [D.mate_endPt]
        exact ((harc s).2 rfl).symm
  by_cases hpi : ¬ R.IsStart p ∧ ¬ R.IsEnd p
  · exact inner p hp hpi q hq hqp hqm
  by_cases hqi : ¬ R.IsStart q ∧ ¬ R.IsEnd q
  · have n₁ : p ≠ D.mate k q := fun e => hqm (by rw [e, D.mate_mate hq])
    have h := inner q hq hqi p hp hqp.symm n₁
    have n₂ : D.mate k p ≠ q := hqm.symm
    have n₃ : D.mate k p ≠ D.mate k q := fun e => hqp <| by
      rw [← D.mate_mate hp, e, D.mate_mate hq]
    exact (R.side_eq_side_swap hqp.symm n₁ n₂ n₃ h.symm).symm
  · exfalso
    rcases not_and_or.1 hpi with hps | hps <;> rw [not_not] at hps <;> obtain ⟨s, rfl⟩ := hps <;>
      rcases not_and_or.1 hqi with hqs | hqs <;> rw [not_not] at hqs <;> obtain ⟨t, rfl⟩ := hqs
    · obtain rfl := D.eq_of_startPt_mem hp
      rw [D.mate_startPt] at hqm
      rcases R.eq_or_eq_of_lo s t (D.eq_of_startPt_mem hq).symm with rfl | rfl
      exacts [hqp rfl, hqm rfl]
    · exact R.lo_ne_hi s t ((D.eq_of_startPt_mem hp).symm.trans (D.eq_of_endPt_mem hq))
    · exact R.lo_ne_hi t s ((D.eq_of_startPt_mem hq).symm.trans (D.eq_of_endPt_mem hp))
    · obtain rfl := D.eq_of_endPt_mem hp
      rw [D.mate_endPt] at hqm
      rcases R.eq_or_eq_of_hi s t (D.eq_of_endPt_mem hq).symm with rfl | rfl
      exacts [hqp rfl, hqm rfl]

end SheetPieces

end LowDimensionalTopology
