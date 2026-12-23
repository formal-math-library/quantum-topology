/-
The components of diagrams without maxima.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BraidValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Interchange

/-!
# Diagrams without maxima

In a diagram without maxima a component that runs upwards goes on upwards, so no component is a
circle.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.closed_eq_false_of_noMaxima`: there are no circles.
-/

namespace FiniteTypeFoundations.QTangleDecomposition

open Kontsevich (Level)
open Autonomous.WordCat (Slab Gen)
open TangleB (RibbonCat)

variable {X : Type} {D : QTangleDecomposition X}
  (hD : ∀ s ∈ D.slabWord, ∀ b, s.gen ≠ Gen.cap (S := RibbonCat.sig) b)

include hD in
/-- No point below a level is an end of a maximum. -/
theorem not_isCapEnd_of_noMaxima {j : ℕ} (hj : j < D.levels.length) (q : ℕ) :
    ¬ D.levels[j].shape.IsCapEnd q := by
  intro h
  cases hs : D.levels[j].shape with
  | cap t i =>
    obtain ⟨σ, hσ, b, e⟩ : ∃ σ, levelSlab D.levels[j] = some σ ∧
        ∃ b, σ.gen = Gen.cap (S := RibbonCat.sig) b := by
      simp only [levelSlab, hs, Option.some.injEq, exists_eq_left']
      exact ⟨_, rfl⟩
    refine hD σ (List.mem_flatten.mpr ⟨(levelSlab D.levels[j]).toList,
      List.mem_reverse.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩), ?_⟩) b e
    simp [hσ]
  | crossing p t i => rw [hs] at h; exact h
  | cup t i => rw [hs] at h; exact h
  | move r t i A B C => rw [hs] at h; exact h

include hD in
/-- **A step without maxima**: upwards leads upwards to the cut above, and downwards leads either
upwards or to the cut below. -/
theorem next_of_noMaxima {s u : ℕ × ℕ} (hs : s ∈ QTangle.points D.top D.levels)
    (he : QTangle.next? D.top D.levels s = some u) :
    (D.isUp s = true → D.isUp u = true ∧ u.1 + 1 = s.1) ∧
      (D.isUp s = false → D.isUp u = true ∨ u.1 = s.1 + 1) := by
  obtain ⟨j, hj, x, hx, hin, rfl, rfl⟩ := QTangle.exists_end_of_next? D.joins hs he
  have hout := (QTangle.out_of_in D.joins hj hx).2
  obtain ⟨d, q⟩ := x
  cases d
  · have hq : q < D.levels[j].shape.below.length := by
      rwa [Level.Shape.simpleEnds_row.2] at hx
    obtain ⟨p, hp, hne, rfl⟩ :=
      Level.Shape.exists_thru_eq hq (not_isCapEnd_of_noMaxima hD hj q)
    have h := Diagram.simpleThrough_simpleThrough_of_lt (s := D.levels[j].shape.row)
      (x := (true, p)) (by rw [Level.Shape.simpleEnds_row.1]; exact hp)
    rw [(Level.Shape.simpleThrough_row hp hne).1] at h
    rw [h] at hout ⊢
    change D.isUp _ = _ at hin hout
    refine ⟨fun _ => ⟨?_, rfl⟩, fun hd => absurd (hin.symm.trans hd) (by simp)⟩
    rw [hout, show QTangle.isUp D.top D.levels _ = D.isUp _ from rfl, hin]
    rfl
  · change D.isUp _ = _ at hin hout
    refine ⟨fun hd => absurd (hd.symm.trans hin) (by simp), fun _ => ?_⟩
    rw [show QTangle.isUp D.top D.levels _ = D.isUp _ from rfl] at hout
    generalize Diagram.simpleThrough D.levels[j].shape.row (true, q) = y at hout ⊢
    obtain ⟨e, r⟩ := y
    cases e
    · exact Or.inr rfl
    · left
      rw [hout, hin]
      rfl

include hD in
/-- **Without maxima there are no circles.** -/
theorem closed_eq_false_of_noMaxima (x : X) : D.closed x = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  have hnext : ∀ s ∈ D.walk x, ∃ u ∈ D.walk x,
      QTangle.next? D.top D.levels s = some u := by
    intro s hs
    have h' := List.mem_map_of_mem (f := QTangle.next? D.top D.levels) hs
    rw [D.walk_circle x h] at h'
    obtain ⟨u, hu, e⟩ := List.mem_map.mp h'
    exact ⟨u, List.mem_rotate.mp hu, e.symm⟩
  have hpt := (D.walk_nodup x).2
  by_cases hup : ∃ s ∈ D.walk x, D.isUp s = true
  · obtain ⟨s, hs, hmin⟩ := ((D.walk x).filter D.isUp).toFinset.exists_min_image Prod.fst
      (by
        obtain ⟨s, hs, hu⟩ := hup
        exact ⟨s, by simp [hs, hu]⟩)
    simp only [List.mem_toFinset, List.mem_filter] at hs hmin
    obtain ⟨u, hu, e⟩ := hnext s hs.1
    obtain ⟨hu', hlt⟩ := (next_of_noMaxima hD (hpt s hs.1) e).1 hs.2
    have := hmin u ⟨hu, hu'⟩
    omega
  · simp only [not_exists, not_and, Bool.not_eq_true] at hup
    obtain ⟨s, hs, hmax⟩ := (D.walk x).toFinset.exists_max_image Prod.fst
      ⟨_, List.mem_toFinset.mpr (List.head_mem (D.walk_ne_nil x))⟩
    simp only [List.mem_toFinset] at hs hmax
    obtain ⟨u, hu, e⟩ := hnext s hs
    rcases (next_of_noMaxima hD (hpt s hs) e).2 (hup s hs) with h' | h'
    · simp [hup u hu] at h'
    · have := hmax u hu
      omega

end FiniteTypeFoundations.QTangleDecomposition
