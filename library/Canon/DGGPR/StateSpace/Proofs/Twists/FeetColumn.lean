/-
Consecutive feet in the middle of a column round the coupon of a filling.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapColumn
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedFigure

/-!
# Feet in the middle of a column

Consecutive feet of the loops round an abscissa `m` can be taken as the middle part of the row on
the coupon of a filling, in a column which carries the places of the row to the abscissae of the
ends, when the other feet are away from `m`.

## Main results

* `FieldTheoryResults.DGGPR.exists_feetColumn`.
-/

open scoped ContDiff Topology
open RibbonGraphB Set Filter Function DGGPR DGGPR.StateSpace DGGPR.Spanning CategoryTheory
open DefectTQFT.HandlebodyModel (footAbscissa footAbscissa_lt footAbscissa_mem footLabel)

noncomputable section

universe u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} {g : ℕ} {s : Shrink}

/-- The abscissae of the feet increase, weakly. -/
theorem footAbscissa_le {a b : ℕ} (h : a ≤ b) : footAbscissa a ≤ footAbscissa b := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  · exact (footAbscissa_lt h).le

/-- **The bracketing and the column at consecutive feet**: those with the numbers from `n₀` on,
at the places of `P`, in the middle. -/
theorem exists_feetColumn (row : List (C × Bool)) (X : Fin (g + 1) → C) {n₀ len : ℕ}
    (hn : n₀ + len ≤ 2 * (g + 1)) (P : FreeMonoidalCategory (C × Bool)) (m : ℝ)
    (hPm : (rowSpots P).map (fun b => (m + (b.1 - 1 / 2) / 5, b.2)) =
      (List.range' n₀ len).map fun n => (footAbscissa n, footLabel X n))
    (hP : ∀ b ∈ rowSpots P, b.1 ∈ Icc (1 / 5 : ℝ) (4 / 5))
    (hm : 1 < m ∧ m < 3 * g + 440 / 100) (hlow : ∀ n < n₀, footAbscissa n < m - 7 / 100)
    (hhigh : ∀ n, n₀ + len ≤ n → m + 7 / 100 < footAbscissa n) :
    ∃ (L R : FreeMonoidalCategory (C × Bool)) (A h : ℝ → ℝ),
      RibbonDiagramB.ends (L.tensor (P.tensor R)) = row ++ (List.range (2 * (g + 1))).map
          (footLabel X) ∧
      (RibbonDiagramB.ends L).length = row.length + n₀ ∧ IsColumn g A h ∧
      (∀ y ∈ Icc (11 / 20 : ℝ) (7 / 10), A y = m + 4 / 5 * (y - 5 / 8)) ∧
      (rowSpots (L.tensor (P.tensor R))).map (fun b => (A b.1, b.2)) =
        fillingLegs g s row X := by
  let rest := List.range' (n₀ + len) (2 * (g + 1) - (n₀ + len))
  have hsplit : List.range (2 * (g + 1)) = List.range n₀ ++ (List.range' n₀ len ++ rest) := by
    simp only [rest, List.range_eq_range']
    rw [List.range'_append_1]
    conv_lhs => rw [show 2 * (g + 1) = n₀ + (len + (2 * (g + 1) - (n₀ + len))) by omega]
    simpa using (List.range'_append_1 (s := 0) (m := n₀)
      (n := len + (2 * (g + 1) - (n₀ + len)))).symm
  let L := rowTree (row ++ (List.range n₀).map (footLabel X))
  let R := rowTree (rest.map (footLabel X))
  let lL : List (ℝ × C × Bool) :=
    (List.ofFn fun i : Fin row.length => ((rowSpot s row.length i).1, row.get i)) ++
      (List.range n₀).map fun n => (footAbscissa n, footLabel X n)
  let lR : List (ℝ × C × Bool) := rest.map fun n => (footAbscissa n, footLabel X n)
  have hPe : RibbonDiagramB.ends P = (List.range' n₀ len).map (footLabel X) := by
    have := congrArg (List.map Prod.snd) hPm
    simpa [List.map_map, Function.comp_def, ← map_snd_rowSpots P] using this
  have hrow : ∀ i : Fin row.length, (rowSpot s row.length i).1 ∈ Icc (-(9 / 10) : ℝ) (9 / 10) :=
    fun i => abs_le.1 (abs_rowSpot_le (s := s) row.length i)
  have hfeet : ∀ l : List ℕ, l.Pairwise (· < ·) →
      (l.map fun n => (footAbscissa n, footLabel X n)).Pairwise fun p q => p.1 < q.1 :=
    fun l hl => List.pairwise_map.2 (hl.imp fun h => footAbscissa_lt h)
  obtain ⟨A, h, hc, haff, hlegs⟩ := exists_isColumn (g := g) L P R m lL lR
    (by
      simp only [lL, L, ends_rowTree, List.map_append, List.map_map, List.map_ofFn]
      refine congrArg₂ _ ?_ rfl
      exact List.ofFn_getElem)
    (by simp [lR, R, ends_rowTree, List.map_map, Function.comp_def])
    (by
      refine List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i i' hi => ?_,
        hfeet _ List.pairwise_lt_range, fun p hp q hq => ?_⟩
      · exact add_lt_add_left (mul_lt_mul_of_pos_left
          (Handlebody.strictMono_rowPlace row.length hi) s.scale_pos) _
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        obtain ⟨n, -, rfl⟩ := List.mem_map.1 hq
        dsimp only
        linarith [(hrow i).2, show (31 / 20 : ℝ) ≤ footAbscissa n by
          simp only [footAbscissa]
          linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (n % 2)]])
    (hfeet _ List.pairwise_lt_range')
    (fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        dsimp only
        constructor
        · linarith [(hrow i).1]
        · linarith [(hrow i).2, hm.1]
      · obtain ⟨n, hn', rfl⟩ := List.mem_map.1 hp
        have hlt := List.mem_range.1 hn'
        exact ⟨(footAbscissa_mem (g := g) (by omega)).1, hlow n hlt⟩)
    (fun p hp => by
      obtain ⟨n, hn', rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hn'
      exact ⟨hhigh n h1, (footAbscissa_mem (show n < 2 * (g + 1) by omega)).2⟩)
    ⟨by linarith [hm.1], hm.2⟩ hP
  refine ⟨L, R, A, h, ?_, ?_, hc, haff, ?_⟩
  · simp only [L, R, RibbonDiagramB.ends, ends_rowTree, hsplit, hPe, List.map_append,
      List.append_assoc]
  · simp [L, ends_rowTree]
  · rw [hlegs, hPm, fillingLegs, hsplit]
    simp only [lL, lR, List.map_append, List.append_assoc]

end FieldTheoryResults.DGGPR

end
