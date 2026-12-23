import Canon.FurtherTheory.AdmissibleTangle
import Canon.Lemmas.FurtherTheory.Kirby.FixedAdmissible

/-!
# Tests for admissible Kirby tangles

The tangle that is the identity of a pair of ends, minima, maxima and closed diagrams are
admissible, straight strands are not, nor are arcs that join other ends than neighbours of a pair.
Admissible tangles stay so under 2-deformations, stacking and juxtaposition.
-/

namespace FurtherTheory.AdmissibleTangleSanity

open Kirby KirbyDiagram FurtherTheory.KirbyArcs

/-- The identity of a pair of ends, the first diagram of the source's figure: a bottom arc and a
top arc which pass together through one dotted unknot. -/
theorem isAdmissible_identityPair :
    IsAdmissible (((KirbyDiagram.id 2).tensor cup).comp
      ((((KirbyDiagram.id 1).tensor (ring 2)).comp (cap.tensor (KirbyDiagram.id 1))).tensor
        (KirbyDiagram.id 1))) :=
  ⟨1, 1, rfl, rfl, arcLabels_identityPair⟩

/-- A top arc is admissible. -/
theorem isAdmissible_cup : IsAdmissible cup :=
  ⟨0, 1, rfl, rfl, fun _ _ => ⟨fun ⟨hx, c, hy⟩ => ⟨hx, [], c, hy, rfl⟩,
    fun ⟨hx, y', c, hy, (h : y' = [])⟩ => ⟨hx, c, by rw [hy, h]; rfl⟩⟩⟩

/-- A bottom arc is admissible. -/
theorem isAdmissible_cap : IsAdmissible cap :=
  ⟨1, 0, rfl, rfl, fun _ _ => ⟨fun ⟨hy, c, hx⟩ => ⟨⟨[], c, hx, rfl⟩, hy⟩,
    fun ⟨⟨x', c, hx, (h : x' = [])⟩, hy⟩ => ⟨hy, c, by rw [hx, h]; rfl⟩⟩⟩

/-- Without ends there is no arc, and every diagram is admissible. -/
theorem isAdmissible_closed (T : KirbyDiagram 0 0) : IsAdmissible T :=
  ⟨0, 0, rfl, rfl, fun x y =>
    ⟨fun h => ⟨List.eq_nil_of_length_eq_zero (arcLabels_length h).1,
        List.eq_nil_of_length_eq_zero (arcLabels_length h).2⟩,
      fun ⟨(hx : x = []), (hy : y = [])⟩ => by rw [hx, hy]; exact arcLabels_replicate 0 T⟩⟩

/-- The identity of the category of all Kirby tangles is not admissible: its arcs run from the
bottom to the top. -/
theorem not_isAdmissible_strands (s : ℕ) : ¬ IsAdmissible (KirbyDiagram.id (2 * (s + 1))) :=
  not_isAdmissible_id s

/-- A tangle with an odd number of bottom ends is not admissible. -/
theorem not_isAdmissible_odd {k l : ℕ} (T : KirbyDiagram (2 * k + 1) l) : ¬ IsAdmissible T :=
  fun ⟨s, _, h, _⟩ => by omega

/-- Two nested top arcs join the outer ends and the inner ones, not those of a pair. -/
theorem not_isAdmissible_nestedCup : ¬ IsAdmissible (nestedCup 2) := by
  intro h
  obtain ⟨y, c, e, -⟩ := ((isAdmissible_iff_paired (g := 0) (h := 2).1 h [] [0, 1, 1, 0]).1
    ((arcLabels_nestedCup 2 _ _).2 ⟨rfl, [0, 1], rfl, rfl⟩)).2
  have e₁ := congrArg List.reverse e
  simp at e₁
  omega

/-- Two top arcs whose inner strands cross join the first end to the third. -/
theorem not_isAdmissible_crossedCups :
    ¬ IsAdmissible ((cup.tensor cup).comp
      (((KirbyDiagram.id 1).tensor (crossing 1 1)).tensor (KirbyDiagram.id 1))) := by
  intro h
  obtain ⟨y, c, e, -⟩ := ((isAdmissible_iff_paired (g := 0) (h := 2).1 h [] [0, 1, 0, 1]).1
    ⟨[0, 0, 1, 1], ⟨[], [], [0, 0], [1, 1], rfl, rfl, ⟨rfl, 0, rfl⟩, rfl, 1, rfl⟩,
      [0, 0, 1], [1], [0, 1, 0], [1], rfl, rfl,
      ⟨[0], [0, 1], [0], [1, 0], rfl, rfl, ⟨rfl, rfl⟩, [0], [1], rfl, rfl, rfl, rfl⟩,
      rfl, rfl⟩).2
  have e₁ := congrArg List.reverse e
  simp at e₁
  omega

/-- 2-deformations preserve admissibility. -/
theorem isAdmissible_iff_of_twoDeformation {k l : ℕ} {T U : KirbyDiagram k l}
    (h : TwoDeformation T U) : IsAdmissible T ↔ IsAdmissible U :=
  isAdmissible_iff h

/-- Admissible tangles may be stacked. -/
theorem isAdmissible_comp {k l m : ℕ} {T : KirbyDiagram k l} {U : KirbyDiagram l m}
    (hT : IsAdmissible T) (hU : IsAdmissible U) : IsAdmissible (T.comp U) :=
  hT.comp hU

/-- Admissible tangles may stand side by side. -/
theorem isAdmissible_tensor {k l k' l' : ℕ} {T : KirbyDiagram k l} {U : KirbyDiagram k' l'}
    (hT : IsAdmissible T) (hU : IsAdmissible U) : IsAdmissible (T.tensor U) :=
  hT.tensor hU

/-- Two pairs of top ends of an admissible tangle may cross each other as bands, in either way. -/
theorem isAdmissible_comp_crossing {k : ℕ} {T : KirbyDiagram k (2 + 2)} (hT : IsAdmissible T)
    (isOver : Bool) : IsAdmissible (T.comp (bundleCrossing isOver 2 2)) := by
  obtain ⟨s, t, rfl, ht, h⟩ := hT
  obtain rfl : t = 2 := by omega
  refine ⟨s, 2, rfl, rfl, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨_, hz, hy⟩
    obtain ⟨u, v, hu, -, rfl, rfl⟩ := (arcLabels_bundleCrossing _ _ _ _ _).1 hy
    obtain ⟨hx, _, c, e, _, d, rfl, rfl⟩ := (h _ _).1 hz
    obtain ⟨rfl, rfl⟩ := List.append_inj (s₂ := [d, d]) (t₂ := [c, c]) e hu
    exact ⟨hx, [c, c], d, rfl, [], c, rfl, rfl⟩
  · rintro ⟨hx, _, c, rfl, _, d, rfl, rfl⟩
    exact ⟨[c, c, d, d], (h _ _).2 ⟨hx, [c, c], d, rfl, [], c, rfl, rfl⟩,
      (arcLabels_bundleCrossing _ _ _ _ _).2 ⟨[c, c], [d, d], rfl, rfl, rfl, rfl⟩⟩

/-- The top arcs of two pairs, crossed. -/
theorem isAdmissible_crossedPairs : IsAdmissible ((cup.tensor cup).comp (crossing 2 2)) :=
  isAdmissible_comp_crossing (isAdmissible_cup.tensor isAdmissible_cup) true

/-- The identity of `s` pairs, which is that of one pair `s` times side by side. -/
theorem idDiagram_isAdmissible (s : ℕ) : IsAdmissible (idDiagram s) :=
  isAdmissible_idDiagram s

/-- The braiding of the source's figure and its inverse: the identity of two pairs, whose top arcs
cross. -/
theorem isAdmissible_braiding (isOver : Bool) :
    IsAdmissible ((idDiagram 2).comp (bundleCrossing isOver 2 2)) :=
  isAdmissible_comp_crossing (isAdmissible_idDiagram 2) isOver

/-- The identities of pairs are identities for the admissible tangles, and for no others. -/
theorem isAdmissible_iff_unit {s t : ℕ} (T : KirbyDiagram (2 * s) (2 * t)) : IsAdmissible T ↔
    TwoDeformation ((idDiagram s).comp T) T ∧ TwoDeformation (T.comp (idDiagram t)) T :=
  (isAdmissible_iff_fixed T).trans (and_congr
    ⟨fun h => Quotient.exact h, KirbyTangleCat.homMk_sound⟩
    ⟨fun h => Quotient.exact h, KirbyTangleCat.homMk_sound⟩)

/-- No arc of an admissible tangle runs from the bottom to the top: the bottom ends may carry one
label and the top ends another. -/
theorem bottom_top_separate {k l : ℕ} {T : KirbyDiagram k l} (hT : IsAdmissible T) (a b : ℕ) :
    arcLabels T (List.replicate k a) (List.replicate l b) := by
  obtain ⟨s, t, rfl, rfl, h⟩ := hT
  exact (h _ _).2 ⟨paired_replicate a s, paired_replicate b t⟩

/-- The two ends of each pair lie on one arc, so every labelling gives them one label. -/
theorem ends_of_pair {T : KirbyDiagram 2 2} (hT : IsAdmissible T) {a b c d : ℕ}
    (h : arcLabels T [a, b] [c, d]) : a = b ∧ c = d := by
  obtain ⟨⟨x, p, hx, (rfl : x = [])⟩, y, q, hy, (rfl : y = [])⟩ :=
    (isAdmissible_iff_paired (g := 1) (h := 1).1 hT _ _).1 h
  simp at hx hy
  omega

end FurtherTheory.AdmissibleTangleSanity
