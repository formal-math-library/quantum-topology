/-
The position of the four families of a handleslide.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.HS.PlaneModel
import Canon.Lemmas.FloerAnalysis.ISO.BandJump

/-!
# The position of a handleslide

In a quadruple for the slide of the circle `slid` over the circle `kept` the last three families
are, away from these two circles, graphs in bands; in a disc that holds the thickened pants they
are round circles with real centres: three translates of the kept circle, two of the old one and
the slid one, which leaves out a cap of the old hole.  The three families lie in a closed set
which misses the rims of the pants and of the bands and each component of whose complement holds
a basepoint.

## Main definitions

* `FloerAnalysis.HS.SlideModel`: these data.
-/

open Set

noncomputable section

namespace FloerAnalysis.HS

/-- The index in the quadruple and in a family of the circles on the pants: three translates of
the kept circle `i`, two of the old circle `j` and the slid one. -/
def pantsIndex {d : ℕ} (i j : Fin d) : Fin 3 ⊕ Fin 2 ⊕ Unit → Fin 4 × Fin d :=
  Sum.elim (fun k => (k.succ, i)) (Sum.elim (fun k => (![1, 3] k, j)) fun _ => (2, j))

/-- The position of the four families of a slide of the circle `slid` over the circle `kept`. -/
structure SlideModel (M : MultiDiagram 4) where
  /-- The kept circle. -/
  kept : Fin M.d
  /-- The slid circle. -/
  slid : Fin M.d
  kept_ne : kept ≠ slid
  /-- The chart of the pants. -/
  chart : ℂ → M.Surface
  /-- Its domain. -/
  domain : Set ℂ
  /-- The open thickened pants. -/
  window : Set ℂ
  isDisc : BP.IsDisc chart domain
  isOpen_window : IsOpen window
  isPreconnected_window : IsPreconnected window
  window_subset : window ⊆ domain
  /-- The bands. -/
  band : {l : Fin M.d // l ≠ kept ∧ l ≠ slid} → ℝ × ℝ → M.Surface
  isBandSystem : IsBandSystem band
  disjoint : ∀ l, Disjoint (band l '' bandStrip) (chart '' window)
  /-- The functions whose graphs are the circles of the last three families. -/
  height : {l : Fin M.d // l ≠ kept ∧ l ≠ slid} → Fin 3 → ℝ → ℝ
  continuous_height : ∀ l c, Continuous (height l c)
  periodic_height : ∀ l c, Function.Periodic (height l c) (2 * Real.pi)
  abs_height : ∀ l c θ, |height l c θ| < 1 / 2
  range_graph : ∀ l c, range (M.curve (Fin.succ c) l.1) =
    range fun θ => band l (θ, height l c θ)
  /-- An angle at which the graphs have distinct heights. -/
  angle₀ : {l : Fin M.d // l ≠ kept ∧ l ≠ slid} → ℝ
  /-- An angle at which they come in the opposite order. -/
  angle₁ : {l : Fin M.d // l ≠ kept ∧ l ≠ slid} → ℝ
  injective_height : ∀ l, Function.Injective fun c => height l c (angle₀ l)
  reversed_height : ∀ l c c', height l c (angle₀ l) < height l c' (angle₀ l) →
    height l c' (angle₁ l) < height l c (angle₁ l)
  /-- The left end of the diameter of a circle on the pants. -/
  leftEnd : Fin 4 → Fin M.d → ℝ
  /-- The right end of the diameter of a circle on the pants. -/
  rightEnd : Fin 4 → Fin M.d → ℝ
  left_lt_right : ∀ c : Fin 3 ⊕ Fin 2 ⊕ Unit,
    leftEnd (pantsIndex kept slid c).1 (pantsIndex kept slid c).2 <
      rightEnd (pantsIndex kept slid c).1 (pantsIndex kept slid c).2
  range_circle : ∀ c : Fin 3 ⊕ Fin 2 ⊕ Unit,
    range (M.curve (pantsIndex kept slid c).1 (pantsIndex kept slid c).2) =
      chart '' roundCircle (leftEnd (pantsIndex kept slid c).1 (pantsIndex kept slid c).2)
        (rightEnd (pantsIndex kept slid c).1 (pantsIndex kept slid c).2)
  circle_subset : ∀ c : Fin 3 ⊕ Fin 2 ⊕ Unit,
    roundCircle (leftEnd (pantsIndex kept slid c).1 (pantsIndex kept slid c).2)
      (rightEnd (pantsIndex kept slid c).1 (pantsIndex kept slid c).2) ⊆ window
  /-- Seven points of the axis between the groups of ends. -/
  mark : Fin 7 → ℝ
  left_kept : ∀ a, a ≠ 0 → mark 3 < leftEnd a kept ∧ leftEnd a kept < mark 4
  right_kept : ∀ a, a ≠ 0 → mark 5 < rightEnd a kept ∧ rightEnd a kept < mark 6
  left_old : ∀ a, a = 1 ∨ a = 3 → mark 0 < leftEnd a slid ∧ leftEnd a slid < mark 1
  right_old : ∀ a, a = 1 ∨ a = 3 → mark 2 < rightEnd a slid ∧ rightEnd a slid < mark 3
  injective_kept : Function.Injective fun k : Fin 3 => leftEnd k.succ kept
  order_kept : ∀ k k' : Fin 3, leftEnd k.succ kept < leftEnd k'.succ kept →
    rightEnd k.succ kept < rightEnd k'.succ kept
  left_old_ne : leftEnd 1 slid ≠ leftEnd 3 slid
  order_old : ∀ a b, (a = 1 ∨ a = 3) → (b = 1 ∨ b = 3) →
    leftEnd a slid < leftEnd b slid → rightEnd a slid < rightEnd b slid
  mark_slid : mark 1 < leftEnd 2 slid ∧ leftEnd 2 slid < mark 2 ∧ mark 6 < rightEnd 2 slid
  mark_lt : mark 0 < mark 1 ∧ mark 2 < mark 3 ∧ mark 3 < mark 4 ∧ mark 4 ≤ mark 5 ∧
    mark 5 < mark 6
  axis_subset : ∀ x ∈ Icc (mark 0) (mark 1) ∪ Icc (mark 2) (mark 4) ∪ Icc (mark 5) (mark 6),
    (x : ℂ) ∈ window
  /-- A closed set that holds the last three families. -/
  core : Set M.Surface
  isClosed_core : IsClosed core
  curve_subset : ∀ a : Fin 4, a ≠ 0 → ∀ c, range (M.curve a c) ⊆ core
  rim_notMem : ∀ x ∈ ({mark 0, mark 2, mark 4} : Set ℝ), chart x ∉ core
  edge_notMem : ∀ l, band l (0, 3 / 4) ∉ core ∧ band l (0, -(3 / 4)) ∉ core
  exists_w : ∀ p ∉ core, ∃ m, M.w m ∈ connectedComponentIn coreᶜ p

end FloerAnalysis.HS
