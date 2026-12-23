/-
What Lackenby's bound for the unknot reduces to.
-/
import Canon.Diagram.MoveBound.Statements
import Canon.Diagram.MoveBound.Proofs.Simplifies
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Budget
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Descent
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Flags
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GridRim

/-!
# Assembly of the polynomial bound for the unknot

A state of the simplification is a grid diagram with a plane diagram picturing it and a spanning
sheet on one of its rims.  From a first state, rounds that lower the weight by a fixed proportion
lead below a threshold, from where the end game reaches a trivial diagram.

## Main definitions

* `LowDimensionalTopology.GridState`.

## Main results

* `LowDimensionalTopology.exists_steps_isTrivial_of_state`: a state gives the sequence of the theorem.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open Matching

/-- A grid diagram of grid number `n` with a diagram picturing it and a connected spherical sheet on
one of its rims. -/
structure GridState (Pictured : ∀ {n : ℕ}, Grid.Diagram n → PlaneDiagram 1 → Prop) (n : ℕ) where
  /-- The grid diagram. -/
  grid : Grid.Diagram n
  /-- The plane diagram. -/
  picture : PlaneDiagram 1
  /-- The rim. -/
  rim : Rim n
  /-- The sheet. -/
  sheet : Sheet rim
  pictured : Pictured grid picture
  isRimOf : rim.IsRimOf grid
  isSpherical : sheet.IsSpherical
  isConnected : sheet.IsConnected

/-- A state of grid number `n ≤ 8 c` reached from `D` gives the sequence of Lackenby's theorem,
provided that above the threshold a round lowers the weight by the factor `1 - 1 / (q + 1)` and
below it the end game reaches a trivial diagram, and that the constants fit in the budget. -/
theorem exists_steps_isTrivial_of_state
    {Pictured : ∀ {n : ℕ}, Grid.Diagram n → PlaneDiagram 1 → Prop} {c n : ℕ} {D : PlaneDiagram 1}
    (hn : 1 ≤ n) (hn' : n ≤ 8 * c) {C q T L E I a b K e i : ℕ} {B : ℕ} (hB : B ≤ (7 * c) ^ 2)
    (s₀ : GridState Pictured n) (hstart : SimplifiesWithin I B D s₀.picture)
    (hweight : s₀.sheet.weight ≤ 2 ^ L)
    (hpicture : ∀ s : GridState Pictured n, s.picture.crossingNumber ≤ B)
    (hround : ∀ s : GridState Pictured n, T < s.sheet.weight → ∃ s' : GridState Pictured n,
      SimplifiesWithin C B s.picture s'.picture ∧
        ((q + 1) * s'.sheet.weight ≤ q * s.sheet.weight ∨ s'.sheet.weight ≤ T))
    (hend : ∀ s : GridState Pictured n, s.sheet.weight ≤ T → ∃ D' : PlaneDiagram 1,
      SimplifiesWithin (C * E) B s.picture D' ∧ D'.IsTrivial)
    (hC : C ≤ a * n ^ 3) (hQ : q + 1 ≤ b * n ^ 6) (hL : L ≤ K * n ^ 2) (hE : E ≤ e * n ^ 8)
    (hI : I ≤ i * c ^ 11) (hconst : a * (b * K + 1 + e) * 8 ^ 11 + i ≤ 236 ^ 11) :
    ∃ m ≤ (236 * c) ^ 11, ∃ G : Fin (m + 1) → PlaneDiagram 1, G 0 = D ∧
      (∀ j : Fin m, (G j.castSucc).ReidemeisterStep (G j.succ)) ∧ (G (Fin.last m)).IsTrivial ∧
      ∀ j, (G j).crossingNumber ≤ (7 * c) ^ 2 := by
  obtain ⟨s, hs, -, hsT⟩ := exists_le_threshold
    (R := fun m (s s' : GridState Pictured n) => SimplifiesWithin m B s.picture s'.picture)
    (fun s => SimplifiesWithin.of_planeIsotopic (PlaneIsotopic.refl _) (hpicture s))
    (fun hm h => h.mono hm le_rfl) (fun h h' => h.trans h') (Good := fun _ => True)
    (w := fun s => s.sheet.weight) (C := C) (q := q) (T := T)
    (fun s _ hT => by
      obtain ⟨s', h, hw⟩ := hround s hT
      exact ⟨s', h, trivial, hw⟩) L s₀ trivial hweight
  obtain ⟨D', hD', htriv⟩ := hend s hsT
  have hall := (hstart.trans hs).trans hD'
  refine ((hall.mono ?_ hB).exists_steps_isTrivial htriv)
  refine le_trans (le_of_eq ?_) (budget_le hn hn' hC hQ hL hE hI hconst)
  ring

end LowDimensionalTopology
