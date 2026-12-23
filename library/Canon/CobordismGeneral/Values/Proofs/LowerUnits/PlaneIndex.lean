import Canon.CobordismGeneral.Generation.Proofs.Exports.PlanarModel
import Canon.CobordismGeneral.Values.Proofs.LowerUnits.Transverse
import Canon.CobordismGeneral.Values.Proofs.Targets.Truncation

/-!
# Two directions among `j + 3`

Reading in the first two of the last three directions, the last index being zero, puts an index in
two directions behind `j` intervals and in front of a zero.  A plane grid extends to that index by
intervals far out in the earlier directions and a small one around zero in the last.

## Main definitions

* `CobordismGeneral.Values.planeIndex j`, `planeReading j`: the indices and the reading.
* `CobordismGeneral.Values.cellGrid j D`: the extended intervals.

## Main results

* `CobordismGeneral.Values.appendLast_comp_lastThree`: it is the reading of `truncatedTwo`.
* `CobordismGeneral.Values.reindex_cellGrid`, `grid_cellGrid_congr`: its naturality.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Generation (planeDir)

noncomputable section

namespace CobordismGeneral.Values

/-- Indices in two directions behind `j` intervals and in front of a zero. -/
abbrev planeIndex : (j : ℕ) → (Fin 2 → SimplexCategory) ⥤ (Fin (j + 3) → SimplexCategory)
  | 0 => appendZeroFunctor 2 1
  | j + 1 => planeIndex j ⋙ consIndex (.mk 1) (j + 3)

/-- Diagrams in `j + 3` directions read in the two. -/
abbrev planeReading (j : ℕ) : Local.Index 2 ⥤ Local.Index (j + 3) :=
  (𝟭 HigherCat.SegalGamma).prod (planeIndex j).op

/-- The reading of `truncatedTwo`. -/
theorem appendLast_comp_lastThree : ∀ j : ℕ, Slices.appendLast 2 ⋙ lastThree j = planeReading j
  | 0 => rfl
  | j + 1 => congrArg (· ⋙ fixIndex (.mk 1) (j + 3)) (appendLast_comp_lastThree j)

/-- A map which is an identity in the other direction is one outside the corresponding one of the
`j + 3`. -/
theorem planeIndex_map_eq_id : ∀ (j : ℕ) {k : Fin 2 → SimplexCategory} (θ : k ⟶ k) (s : Fin 2),
    (∀ r, r ≠ s → θ r = 𝟙 _) → ∀ i, i ≠ (planeDir j s).castSucc →
      (planeIndex j).map θ i = 𝟙 _
  | 0, k, θ, s, hθ, i, hi => by
    change Fin 3 at i
    fin_cases i
    · exact hθ 0 fun e ↦ hi (by subst e; rfl)
    · exact hθ 1 fun e ↦ hi (by subst e; rfl)
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  | j + 1, k, θ, s, hθ, i, hi => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact planeIndex_map_eq_id j θ s hθ i fun e ↦ hi (Fin.ext (by subst e; simp; omega))

variable {P : Type} [TopologicalSpace P] {k k' : Fin 2 → SimplexCategory}

/-- The intervals of a plane grid, far ones before them and a small one around zero after. -/
def cellGrid (D : MovingGrid P fun r ↦ (k r).len) :
    ∀ j, MovingGrid P fun r ↦ ((planeIndex j).obj k r).len
  | 0 =>
    { lo := fun r ↦ match r with
        | 0 => D.lo 0
        | 1 => D.lo 1
        | 2 => fun _ ↦ ContinuousMap.const P (-1 / 100)
      hi := fun r ↦ match r with
        | 0 => D.hi 0
        | 1 => D.hi 1
        | 2 => fun _ ↦ ContinuousMap.const P (1 / 100)
      lo_lt_hi := fun r ↦ match r with
        | 0 => D.lo_lt_hi 0
        | 1 => D.lo_lt_hi 1
        | 2 => fun _ _ ↦ by change (-1 / 100 : ℝ) < 1 / 100; norm_num
      monotone_lo := fun r ↦ match r with
        | 0 => D.monotone_lo 0
        | 1 => D.monotone_lo 1
        | 2 => fun _ _ _ _ ↦ le_rfl
      monotone_hi := fun r ↦ match r with
        | 0 => D.monotone_hi 0
        | 1 => D.monotone_hi 1
        | 2 => fun _ _ _ _ ↦ le_rfl }
  | j + 1 =>
    { lo := Fin.cases (fun x ↦ ContinuousMap.const P ((![-8, 7] : Fin 2 → ℝ) x)) (cellGrid D j).lo
      hi := Fin.cases (fun x ↦ ContinuousMap.const P ((![-7, 8] : Fin 2 → ℝ) x)) (cellGrid D j).hi
      lo_lt_hi := Fin.cases (fun x s ↦ by
          change (![-8, 7] : Fin 2 → ℝ) x < (![-7, 8] : Fin 2 → ℝ) x
          change Fin 2 at x
          fin_cases x <;> norm_num)
        (cellGrid D j).lo_lt_hi
      monotone_lo := Fin.cases (fun _ ↦ Sites.Exchange.monotone_pair (by norm_num))
        (cellGrid D j).monotone_lo
      monotone_hi := Fin.cases (fun _ ↦ Sites.Exchange.monotone_pair (by norm_num))
        (cellGrid D j).monotone_hi }

variable (D : MovingGrid P fun r ↦ (k r).len)

/-- The two directions keep their intervals and spans. -/
theorem cellGrid_plane : ∀ (j : ℕ) (i : Fin (j + 3)) (s : Fin 2), (i : ℕ) = j + s →
    (∀ p, (cellGrid D j).lo i 0 p = D.lo s 0 p ∧
      (cellGrid D j).hi i (Fin.last _) p = D.hi s (Fin.last _) p) ∧
    ∀ y, ∃ x, (cellGrid D j).lo i y = D.lo s x ∧ (cellGrid D j).hi i y = D.hi s x
  | 0, i, s, h => by
    obtain rfl : i = s.castSucc := Fin.ext (h.trans (Nat.zero_add _))
    fin_cases s <;> exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun y ↦ ⟨y, rfl, rfl⟩⟩
  | j + 1, i, s, h => by
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact cellGrid_plane j i s (by simp at h; omega)

/-- The intervals of the earlier directions are far from zero. -/
theorem seven_le_abs_cellGrid : ∀ (j : ℕ) (i : Fin (j + 3)), (i : ℕ) < j → ∀ y p x,
    x ∈ Icc ((cellGrid D j).lo i y p) ((cellGrid D j).hi i y p) → 7 ≤ |x|
  | 0, i, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | j + 1, i, h, y, p, x, hx => by
    induction i using Fin.cases with
    | zero =>
      change Fin 2 at y
      have hx' : x ∈ Icc ((![-8, 7] : Fin 2 → ℝ) y) ((![-7, 8] : Fin 2 → ℝ) y) := hx
      fin_cases y <;> simp at hx' <;> rw [le_abs]
      · exact Or.inr (by linarith [hx'.2])
      · exact Or.inl (by linarith [hx'.1])
    | succ i => exact seven_le_abs_cellGrid j i (by simp at h; omega) y p x hx

/-- The interval of the last direction. -/
theorem cellGrid_last : ∀ (j : ℕ) y p, (cellGrid D j).lo (Fin.last (j + 2)) y p = -1 / 100 ∧
    (cellGrid D j).hi (Fin.last (j + 2)) y p = 1 / 100
  | 0, _, _ => ⟨rfl, rfl⟩
  | j + 1, y, p => cellGrid_last j y p

/-- Faces of extended intervals are extended faces. -/
theorem reindex_cellGrid (θ : k' ⟶ k) : ∀ j,
    (cellGrid D j).reindex (fun r ↦ ((planeIndex j).map θ r).toOrderHom) =
      cellGrid (D.reindex fun r ↦ (θ r).toOrderHom) j
  | 0 => by
    have h : ∀ {D₁ D₂ : MovingGrid P fun r ↦ ((planeIndex 0).obj k' r).len},
        D₁.lo = D₂.lo → D₁.hi = D₂.hi → D₁ = D₂ := fun {D₁ D₂} hl hh ↦ by
      cases D₁; cases D₂; cases hl; cases hh; rfl
    refine h (funext fun r ↦ ?_) (funext fun r ↦ ?_) <;>
      (change Fin 3 at r; fin_cases r <;> rfl)
  | j + 1 => by
    have ih := reindex_cellGrid θ j
    have h : ∀ {D₁ D₂ : MovingGrid P fun r ↦ ((planeIndex (j + 1)).obj k' r).len},
        D₁.lo = D₂.lo → D₁.hi = D₂.hi → D₁ = D₂ := fun {D₁ D₂} hl hh ↦ by
      cases D₁; cases D₂; cases hl; cases hh; rfl
    refine h (funext fun r ↦ ?_) (funext fun r ↦ ?_) <;> induction r using Fin.cases with
    | zero => rfl
    | succ r => first
        | exact congrFun (congrArg MovingGrid.lo ih) r
        | exact congrFun (congrArg MovingGrid.hi ih) r

/-- Grids with the same spans extend to grids with the same spans. -/
theorem cellGrid_ends (D' : MovingGrid P fun r ↦ (k r).len)
    (hlo : ∀ r p, D.lo r 0 p = D'.lo r 0 p)
    (hhi : ∀ r p, D.hi r (Fin.last _) p = D'.hi r (Fin.last _) p) :
    ∀ (j : ℕ) (i : Fin (j + 3)) p, (cellGrid D j).lo i 0 p = (cellGrid D' j).lo i 0 p ∧
      (cellGrid D j).hi i (Fin.last _) p = (cellGrid D' j).hi i (Fin.last _) p
  | 0, i, p => by
    fin_cases i
    exacts [⟨hlo 0 p, hhi 0 p⟩, ⟨hlo 1 p, hhi 1 p⟩, ⟨rfl, rfl⟩]
  | j + 1, i, p => by
    induction i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact cellGrid_ends D' hlo hhi j i p

/-- Equal intervals along two simplices of parameters extend to equal ones. -/
theorem grid_cellGrid_congr {Q : Type} [TopologicalSpace Q] {D' : MovingGrid Q fun r ↦ (k r).len}
    {a : ℕ} (g : C(Canon.TopologicalSimplex a, P)) (g' : C(Canon.TopologicalSimplex a, Q))
    (h : D.grid g = D'.grid g') : ∀ j, (cellGrid D j).grid g = (cellGrid D' j).grid g'
  | 0 => funext fun r ↦ by
    change Fin 3 at r
    fin_cases r
    exacts [congrFun h 0, congrFun h 1, rfl]
  | j + 1 => funext fun r ↦ by
    induction r using Fin.cases with
    | zero => rfl
    | succ r => exact congrFun (grid_cellGrid_congr g g' h j) r

end CobordismGeneral.Values

end
