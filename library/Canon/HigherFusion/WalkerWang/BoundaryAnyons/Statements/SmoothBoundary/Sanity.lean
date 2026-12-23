/-
Tests for cellulations with smooth boundary.
-/
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SmoothBoundary
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.PieceGenus
import Canon.Models.FurtherNotions.WalkerWangBoundary.SolidTorusString

/-!
# Tests for cellulations with smooth boundary

* Without genus they are the cellulations of closed manifolds (`isBoundedCellulation_zero_iff`),
  and in general `g` is the sum of the genera of the pieces (`isBoundedCellulation_iff_genus`); it
  is determined by the curves.
* Two lattices on the solid torus have `g = 1`: six hexagons on the boundary with a meridian disc
  (`discs_isBoundedCellulation`), which a disc along a longitude closes to the three-sphere
  (`longitude_isBoundedCellulation`), and one with a single two-cell
  (`outer_isBoundedCellulation`).
* No `g` serves when an edge is on no two-cell or the link of a vertex is not connected
  (`lollipop_not_isBoundedCellulation`, `finger_not_isBoundedCellulation`).
-/

namespace FurtherNotions.WalkerWang.SmoothBoundaryTest

open CombinatorialMapB LatticeConjectures SolidTorus LatticeConjectures.DumbbellCurves

universe u

section General

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- A boundary of total genus zero is none at all, once spheres are filled by three-cells. -/
theorem isBoundedCellulation_zero_iff : IsBoundedCellulation L 0 ↔ L.IsCellulation :=
  Iff.rfl

/-- The total genus of the boundary is determined by the curves. -/
theorem isBoundedCellulation_unique {g h : ℕ} (hg : IsBoundedCellulation L g)
    (hh : IsBoundedCellulation L h) : g = h := by
  have h1 := hg.2
  have h2 := hh.2
  omega

/-- The number `g` is the sum of the genera of the pieces of the cut surface, each closed by discs
on its boundary circles. -/
theorem isBoundedCellulation_iff_genus [Finite V] [Fintype E] [Finite P]
    [Fintype (Quot L.AreAdjacent)] (g : ℕ) :
    IsBoundedCellulation L g ↔ (∀ d, L.HasPassage d) ∧ ∑ c, pieceGenus L c = g := by
  have h := card_add_sum_pieceGenus L
  unfold IsBoundedCellulation
  refine and_congr_right fun _ => ⟨fun hg => ?_, fun hg => ?_⟩ <;> omega

end General

/-- The solid torus with six hexagons on its boundary and a meridian disc: one ball is inside, and
the boundary is a torus. -/
theorem discs_isBoundedCellulation : IsBoundedCellulation (ofSystem discs) 1 :=
  isBoundedCellulation_discs

/-- A disc along a curve that runs once round the solid torus closes it to a manifold without
boundary, the three-sphere. -/
theorem longitude_isBoundedCellulation :
    IsBoundedCellulation (ofSystem (discsAndCurve false)) 0 := by
  refine ⟨fun d => ?_, by rw [natCard_pieces_ofSystem, natCard_pieces_longitude]; simp⟩
  have key : ∀ d, ∃ x : hexagons.SidePoint (mid (some false)) fun _ => 0,
      x.2.1 = false ∧ x.1 = d ∧ (partner (some false) x).2.1 = false ∧
        (partner (some false) x).1 ≠ d := by
    decide +kernel
  obtain ⟨x, hx, hd, hy, hne⟩ := key d
  exact ⟨x, 0, hx, hd, fun k hk => absurd hk (Nat.not_lt_zero k), hy, hne⟩

/-- The outside curve of the plane dumbbell is a two-cell that makes the handlebody of genus two a
solid torus: nothing but the boundary torus is left of the surface. This two-cell lies inside, and
the boundary is not cellulated. -/
theorem outer_isBoundedCellulation : IsBoundedCellulation outer 1 := by
  refine ⟨fun d => ?_, by rw [natCard_pieces_outer]; simp⟩
  have key : ∀ d, ∃ x : Dumbbell.dumbbell.SidePoint outer.mid outer.corner,
      x.2.1 = false ∧ x.1 = d ∧ (outer.chord x).2.1 = false ∧ (outer.chord x).1 ≠ d := by
    decide +kernel
  obtain ⟨x, hx, hd, hy, hne⟩ := key d
  exact ⟨x, 0, hx, hd, fun k hk => absurd hk (Nat.not_lt_zero k), hy, hne⟩

/-- The discs on the two loops of the dumbbell leave the bridge on no two-cell. -/
theorem lollipop_not_isBoundedCellulation (g : ℕ) : ¬ IsBoundedCellulation lollipop g := by
  rintro ⟨h, -⟩
  obtain ⟨⟨d, c, top, i⟩, n, rfl, rfl, -⟩ := h 2
  cases top <;> exact Nat.not_lt_zero _ i.isLt

/-- In `finger` every edge is on a two-cell, but the curves at the first vertex do not connect the
bridge with the loop. -/
theorem finger_not_isBoundedCellulation (g : ℕ) : ¬ IsBoundedCellulation finger g := by
  rintro ⟨h, -⟩
  obtain ⟨x, n, hx, hd, hk, hy, hne⟩ := h 2
  cases n with
  | zero => exact hne ((by decide +kernel : ∀ y, y.1 = 2 → (finger.chord y).1 = 2) x hd)
  | succ n =>
    have h0 := hk 0 n.succ_pos
    exact absurd h0
      ((by decide +kernel : ∀ y, y.1 = 2 → ¬ (finger.chord y).2.1 = true) x hd)

end FurtherNotions.WalkerWang.SmoothBoundaryTest
