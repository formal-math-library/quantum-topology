/-
The square grid in which two bands of parallel strands cross.
-/
import Canon.Lemmas.BarNatan.PlanarEuler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Prod.Lex

/-!
# The grid of two crossing bands

Two bands of `m` strands cross in a square grid of `m * m` small holes.  The hole `(a, b)` stands
in the column `a` from the left and in the row `b` from below, and its points `0`, `1`, `2`, `3`
lie at its bottom, right, top and left.  The `4 * m` points of the disk are numbered
counterclockwise from the left end of its bottom side, `m` points on each side.

## Main definitions and results

* `BarNatan.gridArcs`: the wiring diagram of the grid.
* `BarNatan.isDrawable_gridArcs`: it is planar.
-/

namespace BarNatan

variable {m : ℕ}

/-- The hole in the column `a` and the row `b`. -/
def gridHole (a b : Fin m) (d : Fin 4) : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) :=
  Sum.inr ⟨toLex (a, b), d⟩

/-- The point at the position `p` of the side `s` of the disk. -/
def gridSide (s : Fin 4) (p : Fin m) : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) :=
  Sum.inl (finProdFinEquiv (s, p))

/-- Where the point `d` of the hole `(a, b)` is joined: to the facing point of the next hole in
that direction, or to the side of the disk. -/
def gridPairHole (a b : Fin m) : Fin 4 → ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) :=
  ![if h : 0 < (b : ℕ) then gridHole a ⟨b - 1, by omega⟩ 2 else gridSide 0 a,
    if h : (a : ℕ) + 1 < m then gridHole ⟨a + 1, h⟩ b 3 else gridSide 1 b,
    if h : (b : ℕ) + 1 < m then gridHole a ⟨b + 1, h⟩ 0 else gridSide 2 a.rev,
    if h : 0 < (a : ℕ) then gridHole ⟨a - 1, by omega⟩ b 1 else gridSide 3 b.rev]

/-- Where the position `p` of the side `s` of the disk is joined. -/
def gridPairSide (s : Fin 4) (p : Fin m) : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) :=
  ![gridHole p ⟨0, p.pos⟩ 0,
    gridHole ⟨m - 1, Nat.sub_lt p.pos Nat.one_pos⟩ p 1,
    gridHole p.rev ⟨m - 1, Nat.sub_lt p.pos Nat.one_pos⟩ 2,
    gridHole ⟨0, p.pos⟩ p.rev 3] s

/-- The arcs of the grid. -/
def gridPair :
    ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) → ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m)
  | Sum.inl q => gridPairSide (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  | Sum.inr ⟨c, d⟩ => gridPairHole (ofLex c).1 (ofLex c).2 d

theorem gridPair_gridHole (a b : Fin m) (d : Fin 4) :
    gridPair (gridHole a b d) = gridPairHole a b d := rfl

theorem gridPair_gridSide (s : Fin 4) (p : Fin m) :
    gridPair (gridSide s p) = gridPairSide s p := by
  simp [gridPair, gridSide]

theorem grid_cases {motive : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) → Prop}
    (side : ∀ s p, motive (gridSide s p)) (hole : ∀ a b d, motive (gridHole a b d)) :
    ∀ x, motive x
  | Sum.inl q => by
    have := side (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
    rwa [gridSide, Prod.mk.eta, Equiv.apply_symm_apply] at this
  | Sum.inr ⟨c, d⟩ => hole (ofLex c).1 (ofLex c).2 d

theorem gridPair_gridPair (x : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m)) :
    gridPair (gridPair x) = x := by
  induction x using grid_cases with
  | side s p =>
    have := p.isLt
    fin_cases s <;> simp [gridPair_gridSide, gridPairSide, gridPair_gridHole, gridPairHole] <;>
      omega
  | hole a b d =>
    have := a.isLt
    have := b.isLt
    fin_cases d <;> simp only [gridPair_gridHole, gridPairHole] <;> dsimp <;> split_ifs <;>
      simp only [gridPair_gridSide, gridPairSide, gridPair_gridHole, gridPairHole] <;> dsimp <;>
      (try split_ifs) <;> simp [gridHole, gridSide, Fin.ext_iff] <;> omega

theorem gridPair_ne (x : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m)) : gridPair x ≠ x := by
  induction x using grid_cases with
  | side s p =>
    fin_cases s <;> simp only [gridPair_gridSide, gridPairSide] <;> dsimp <;>
      simp [gridHole, gridSide]
  | hole a b d =>
    fin_cases d <;> simp only [gridPair_gridHole, gridPairHole] <;> dsimp <;> split_ifs <;>
      simp [gridHole, gridSide, Fin.ext_iff, Sigma.ext_iff]

/-- **The grid of two crossing bands**: a wiring diagram with `m * m` holes of four points in a
disk with `4 * m` points, the strand that enters at the bottom going up through the column and the
strand that enters on the left going right through the row. -/
def gridArcs (m : ℕ) : ArcDiagram (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) where
  pair := gridPair
  pair_pair := gridPair_gridPair
  pair_ne := gridPair_ne
  loops := 0

section Planar

variable (z : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) → ℤ)

/-- The flow up through the left side of the row `j`. -/
def gridWest (j : ℕ) : ℤ :=
  if h : j < m then z (gridHole ⟨0, Nat.zero_lt_of_lt h⟩ ⟨j, h⟩ 3) else 0

/-- The flow across the segment of the line `j` in the column `i`. -/
def gridSouth (i j : ℕ) : ℤ :=
  if hi : i < m then
    if hj : j < m then z (gridHole ⟨i, hi⟩ ⟨j, hj⟩ 0)
    else -z (gridHole ⟨i, hi⟩ ⟨m - 1, by omega⟩ 2)
  else 0

/-- The potential at the corner `(i, j)` of the grid. -/
def gridPotential (i j : ℕ) : ℤ :=
  (∑ l ∈ Finset.range j, gridWest z l) - ∑ l ∈ Finset.range i, gridSouth z l j

theorem gridPotential_succ_left (i j : ℕ) :
    gridPotential z i j - gridPotential z (i + 1) j = gridSouth z i j := by
  simp [gridPotential, Finset.sum_range_succ]

/-- The potential at the corner before a point, along the rotation of its circle. -/
def gridCorner : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) → ℤ
  | Sum.inl q =>
    let p : ℕ := (finProdFinEquiv.symm q).2
    ![gridPotential z (p + 1) 0, gridPotential z m (p + 1), gridPotential z (m - 1 - p) m,
      gridPotential z 0 (m - 1 - p)] (finProdFinEquiv.symm q).1
  | Sum.inr ⟨c, d⟩ =>
    let a : ℕ := (ofLex c).1
    let b : ℕ := (ofLex c).2
    ![gridPotential z a b, gridPotential z (a + 1) b, gridPotential z (a + 1) (b + 1),
      gridPotential z a (b + 1)] d

theorem gridCorner_gridSide (s : Fin 4) (p : Fin m) :
    gridCorner z (gridSide s p) =
      ![gridPotential z (p + 1) 0, gridPotential z m (p + 1), gridPotential z (m - 1 - p) m,
        gridPotential z 0 (m - 1 - p)] s := by
  simp [gridCorner, gridSide]

theorem gridCorner_gridHole (a b : Fin m) (d : Fin 4) :
    gridCorner z (gridHole a b d) =
      ![gridPotential z a b, gridPotential z (a + 1) b, gridPotential z (a + 1) (b + 1),
        gridPotential z a (b + 1)] d := rfl

theorem rotPerm_gridHole (a b : Fin m) (d : Fin 4) :
    ArcDiagram.rotPerm _ _ _ (gridHole a b d) = gridHole a b (d + 1) :=
  congrArg Sum.inr (congrArg (Sigma.mk _) (finRotate_apply d))

theorem gridCorner_rot_side (s : Fin 4) (p : Fin m) :
    gridCorner z (ArcDiagram.rotPerm _ _ _ (gridSide s p)) =
      ![gridPotential z p 0, gridPotential z m p, gridPotential z (m - p) m,
        gridPotential z 0 (m - p)] s := by
  have hp := p.pos
  rcases Nat.eq_zero_or_pos (p : ℕ) with h0 | h0
  · have e : ArcDiagram.rotPerm _ _ _ (gridSide s p) = gridSide (s - 1) p.rev := by
      refine congrArg Sum.inl ((Equiv.symm_apply_eq _).2 (Fin.ext ?_))
      rw [finRotate_apply, Fin.val_add, finProdFinEquiv_apply_val]
      fin_cases s <;> simp [Fin.val_rev, h0, Nat.mod_eq_of_lt (show 1 < 4 * m by omega)]
      all_goals
        first
        | rw [show m - 1 + m * 3 + 1 = 4 * m by omega, Nat.mod_self]
        | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [e, gridCorner_gridSide]
    fin_cases s <;> simp [Fin.val_rev, h0] <;> congr 1 <;> omega
  · have e : ArcDiagram.rotPerm _ _ _ (gridSide s p) = gridSide s ⟨p - 1, by omega⟩ := by
      refine congrArg Sum.inl ((Equiv.symm_apply_eq _).2 (Fin.ext ?_))
      rw [finRotate_apply, Fin.val_add, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
      have := p.isLt
      have hs : m * (s : ℕ) + m ≤ 4 * m := by fin_cases s <;> simp <;> omega
      simp [Nat.mod_eq_of_lt (show 1 < 4 * m by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e, gridCorner_gridSide]
    fin_cases s <;> simp <;> congr 1 <;> omega

variable (hz : ∀ x, z ((gridArcs m).pair x) = -z x)
  (hcell : ∀ c, ∑ d : Fin 4, z (Sum.inr ⟨c, d⟩) = 0)

include hz

theorem z_gridPairHole (a b : Fin m) (d : Fin 4) :
    z (gridPairHole a b d) = -z (gridHole a b d) := hz (gridHole a b d)

theorem gridPotential_top (a b : Fin m) :
    gridPotential z (a + 1) (b + 1) - gridPotential z a (b + 1) = z (gridHole a b 2) := by
  have h := gridPotential_succ_left z a (b + 1)
  rw [gridSouth, dif_pos a.isLt] at h
  split_ifs at h with hb
  · have h' := z_gridPairHole z hz a b 2
    simp [gridPairHole, hb] at h'
    simp at h
    omega
  · have e : (⟨m - 1, by omega⟩ : Fin m) = b := Fin.ext (by simp; omega)
    simp [e] at h
    omega

include hcell

/-- Around a hole the potential goes round with the flow. -/
theorem gridPotential_left (a b : Fin m) :
    gridPotential z a (b + 1) - gridPotential z a b = z (gridHole a b 3) := by
  obtain ⟨i, hi⟩ := a
  induction i with
  | zero =>
    simp [gridPotential, Finset.sum_range_succ, gridWest]
  | succ i ih =>
    have ih := ih (by omega)
    have hsum := hcell (toLex (⟨i, by omega⟩, b))
    rw [Fin.sum_univ_four] at hsum
    change z (gridHole _ b 0) + z (gridHole _ b 1) + z (gridHole _ b 2) + z (gridHole _ b 3) = 0
      at hsum
    have h0 := gridPotential_succ_left z i b
    rw [gridSouth, dif_pos (by omega), dif_pos b.isLt] at h0
    have h2 := gridPotential_top z hz ⟨i, by omega⟩ b
    have h1 := z_gridPairHole z hz ⟨i, by omega⟩ b 1
    simp [gridPairHole, hi] at h1 ih h0 h2 ⊢
    omega

end Planar

/-- **The grid is planar.** -/
theorem isDrawable_gridArcs (m : ℕ) : (gridArcs m).IsDrawable := by
  refine ArcDiagram.isDrawable_of_forall_exists_potential fun z hz _ hcell => ?_
  refine ⟨fun x => gridCorner z x, fun x => ?_, fun x => ?_⟩
  · refine Int.cast_inj.2 ?_
    induction x using grid_cases with
    | side s p =>
      change gridCorner z (ArcDiagram.rotPerm _ _ _ (gridPair (gridSide s p))) = _
      have := p.isLt
      fin_cases s <;> simp [gridPair_gridSide, gridPairSide, rotPerm_gridHole,
        gridCorner_gridHole, gridCorner_gridSide, Fin.val_rev] <;> congr 1 <;> omega
    | hole a b d =>
      change gridCorner z (ArcDiagram.rotPerm _ _ _ (gridPair (gridHole a b d))) = _
      have := a.isLt
      have := b.isLt
      fin_cases d <;> simp only [gridPair_gridHole, gridPairHole] <;> dsimp <;> split_ifs <;>
        simp [rotPerm_gridHole, gridCorner_rot_side, gridCorner_gridHole, Fin.val_rev] <;>
        congr 1 <;> omega
  · have main : ∀ a b d, z (gridHole a b d) =
        gridCorner z (gridHole a b d) - gridCorner z (gridPair (gridHole a b d)) := by
      intro a b d
      have := a.isLt
      have := b.isLt
      have hsum := hcell (toLex (a, b))
      rw [Fin.sum_univ_four] at hsum
      change z (gridHole a b 0) + z (gridHole a b 1) + z (gridHole a b 2) + z (gridHole a b 3) = 0
        at hsum
      have h0 := gridPotential_succ_left z a b
      rw [gridSouth, dif_pos a.isLt, dif_pos b.isLt] at h0
      have h2 := gridPotential_top z hz a b
      have h3 := gridPotential_left z hz hcell a b
      simp at h0
      have ea : m - (1 + (m - ((a : ℕ) + 1))) = a := by omega
      have eb : m - (1 + (m - ((b : ℕ) + 1))) = b := by omega
      fin_cases d <;> simp only [gridPair_gridHole, gridPairHole] <;> dsimp <;> split_ifs <;>
        simp [gridCorner_gridHole, gridCorner_gridSide, Fin.val_rev, Nat.sub_sub, ea, eb] <;>
        first
        | omega
        | (rw [show (b : ℕ) - 1 + 1 = b by omega]; omega)
        | (rw [show (a : ℕ) - 1 + 1 = a by omega]; omega)
        | (rw [congrArg (gridPotential z · ((b : ℕ) + 1)) (show m = (a : ℕ) + 1 by omega)]; omega)
        | (rw [congrArg (gridPotential z (a : ℕ)) (show m = (b : ℕ) + 1 by omega)]; omega)
        | (simp only [show (b : ℕ) = 0 by omega] at *; omega)
        | (simp only [show (a : ℕ) = 0 by omega] at *; omega)
    rw [← Int.cast_sub, Int.cast_inj]
    induction x using grid_cases with
    | side s p =>
      obtain ⟨a, b, d, e⟩ : ∃ a b d, gridPair (gridSide s p) = gridHole a b d := by
        fin_cases s <;> exact ⟨_, _, _, gridPair_gridSide _ _⟩
      change z _ = _ - gridCorner z (gridPair (gridSide s p))
      have h1 := hz (gridHole a b d)
      have h2 := main a b d
      rw [← e] at h1 h2
      change z (gridPair (gridPair _)) = _ at h1
      rw [gridPair_gridPair] at h1 h2
      omega
    | hole a b d => exact main a b d

end BarNatan
