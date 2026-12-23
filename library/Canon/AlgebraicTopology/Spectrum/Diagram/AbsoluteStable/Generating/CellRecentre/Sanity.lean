import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.CellRecentre
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace CWRecentreSanity

open Set Metric Topology OnePoint PointedTop
open ComplementaryLemmas.WSpaceRepresented
open CWRecentre

/-- The sphere `Sⁿ = (ℝⁿ)⁺` as a bare type (a notation, no declaration). -/
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

/-- A value inside the ball: at `q = 1/2` in `ℝ`, the point `1/4` goes to
`1/4 + (3/4)(1/2) = 5/8`. -/
theorem recentreFun_quarter : recentreFun (1 / 2 : ℝ) (1 / 4) = 5 / 8 := by
  unfold recentreFun
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - 1 / 4)]
  norm_num

/-- A value near the boundary: at `q = 1/2`, the point `-9/10` goes to `-9/10 + (1/10)(1/2)`,
still inside the ball (a translation by `q` would leave it at `-2/5`). -/
theorem recentreFun_near_boundary : recentreFun (1 / 2 : ℝ) (-9 / 10) = -17 / 20 := by
  unfold recentreFun
  rw [Real.norm_eq_abs, abs_of_neg (by norm_num : (-9 / 10 : ℝ) < 0),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - -(-9 / 10))]
  norm_num

/-- Off the ball nothing moves: at `q = 1/2`, the point `-2` is fixed. -/
theorem recentreFun_far : recentreFun (1 / 2 : ℝ) (-2) = -2 := by
  unfold recentreFun
  rw [Real.norm_eq_abs, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
    max_eq_left (by norm_num : (1 : ℝ) - -(-2) ≤ 0)]
  norm_num

/-- The hypothesis `‖q‖ < 1` is needed: at `q = 1` the map sends both `0` and `1` to `1`. -/
theorem recentreFun_one_not_injective : ¬ Function.Injective (recentreFun (1 : ℝ)) := by
  intro hinj
  have h0 : recentreFun (1 : ℝ) 0 = 1 := by simp [recentreFun]
  have h1 : recentreFun (1 : ℝ) 1 = 1 := by simp [recentreFun]
  exact zero_ne_one (hinj (h0.trans h1.symm))

/-- The norm of `1/2` in `ℝ` is below `1`. -/
theorem half_lt : ‖(1 / 2 : ℝ)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
  norm_num

/-- The re-centring homeomorphism at `q = 1/2` is inverted at named points: its inverse sends
`q` back to the centre `0` and `5/8` back to `1/4`. -/
theorem recentre_symm_values :
    (recentre (1 / 2 : ℝ) half_lt).symm (1 / 2) = 0 ∧
      (recentre (1 / 2 : ℝ) half_lt).symm (5 / 8) = 1 / 4 := by
  constructor
  · rw [Homeomorph.symm_apply_eq, recentre_apply, recentreFun_zero]
  · rw [Homeomorph.symm_apply_eq, recentre_apply, recentreFun_quarter]

attribute [local instance] OnePoint.cwComplex

/-- The `1`-cell of `S¹` under `OnePoint.cwComplex 1`. -/
def top : RelCWComplex.cell (univ : Set (𝕊 1)) 1 := Sum.inr ⟨rfl⟩

/-- The characteristic map of the `1`-cell is the radial map `OnePoint.radialCell 1`. -/
theorem map_top : RelCWComplex.map (C := (univ : Set (𝕊 1))) 1 top = OnePoint.radialCell 1 := rfl

/-- The constant vector `1/2` of `ℝ¹` (sup norm `1/2`). -/
local macro "Q" : term => `((fun _ => (1 / 2 : ℝ) : Fin 1 → ℝ))

/-- The norm of the vector `1/2` of `ℝ¹` is below `1`. -/
theorem q_lt : ‖Q‖ < 1 := by
  rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  norm_num

/-- `OnePoint.cwComplex 1` is finite. -/
theorem circle_finite : RelCWComplex.Finite (univ : Set (𝕊 1)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- The radial characteristic map of the `1`-cell sends `1/2` to the point `1`:
`(1 - 1/2)⁻¹ • 1/2 = 1`. -/
theorem cubeMap_half : OnePoint.radialCell 1 Q = ((fun _ => (1 : ℝ) : Fin 1 → ℝ) : 𝕊 1) := by
  have hq : ‖Q‖ = 1 / 2 := by
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  show (if ‖Q‖ < 1 then (((1 - ‖Q‖)⁻¹ • Q : Fin 1 → ℝ) : 𝕊 1) else ∞) = _
  rw [if_pos q_lt, hq]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  norm_num

/-- `centreAt` is `q` at the chosen cell and `0` at the other cells. -/
theorem centreAt_values :
    centreAt (C := (univ : Set (𝕊 1))) top Q ⟨1, top⟩ = Q ∧
      centreAt (C := (univ : Set (𝕊 1))) top Q ⟨0, Sum.inl ⟨rfl⟩⟩ = 0 := by
  classical
  constructor
  · unfold centreAt
    rw [Function.update_self]
  · unfold centreAt
    rw [Function.update_of_ne (fun h => zero_ne_one (congrArg Sigma.fst h))]

/-- Re-centring the `1`-cell of `S¹` at `1/2` moves its centre from the point `0` to the point
`1` (the old characteristic map at `1/2`). -/
theorem recentreAt_circle :
    @RelCWComplex.map (𝕊 1) _ univ ∅
      (@CWComplex.instRelCWComplex (𝕊 1) _ univ (recentreAt top q_lt)) 1 top 0 =
        ((fun _ => (1 : ℝ) : Fin 1 → ℝ) : 𝕊 1) := by
  rw [recentreAt_map_zero, map_top]
  exact cubeMap_half

/-- The old centre of the `1`-cell is the point `0`, which differs from the new centre `1`: the
re-centring is not the identity. -/
theorem recentreAt_circle_moves :
    RelCWComplex.map (C := (univ : Set (𝕊 1))) 1 top 0 ≠
      @RelCWComplex.map (𝕊 1) _ univ ∅
        (@CWComplex.instRelCWComplex (𝕊 1) _ univ (recentreAt top q_lt)) 1 top 0 := by
  rw [recentreAt_circle, map_top]
  have h0 : OnePoint.radialCell 1 0 = ((0 : Fin 1 → ℝ) : 𝕊 1) := by
    show (if ‖(0 : Fin 1 → ℝ)‖ < 1 then (((1 - ‖(0 : Fin 1 → ℝ)‖)⁻¹ • (0 : Fin 1 → ℝ) :
      Fin 1 → ℝ) : 𝕊 1) else ∞) = _
    rw [norm_zero, if_pos zero_lt_one, smul_zero]
  rw [h0]
  intro h
  have := congrFun (OnePoint.coe_injective h) 0
  norm_num at this

/-- The re-parametrised characteristic map of the `1`-cell is the old one after the
re-centring: at the centre it is the old map at `1/2`. -/
theorem reparamMap_circle :
    reparamMap (C := (univ : Set (𝕊 1)))
      (fun m j => recentre (centreAt top Q ⟨m, j⟩) (norm_centreAt_lt top q_lt ⟨m, j⟩)) 1 top 0 =
        ((fun _ => (1 : ℝ) : Fin 1 → ℝ) : 𝕊 1) := by
  rw [reparamMap_apply, recentre_apply, recentreFun_zero, centreAt_values.1, map_top]
  exact cubeMap_half

/-- The re-centred `1`-cell is the same open set as before: re-centring changes the map, not the
cell (a mis-reading that re-centred by a translation would move the cell). -/
theorem reparamMap_circle_image :
    reparamMap (C := (univ : Set (𝕊 1)))
      (fun m j => recentre (centreAt top Q ⟨m, j⟩) (norm_centreAt_lt top q_lt ⟨m, j⟩)) 1 top ''
        ball 0 1 = RelCWComplex.map (C := (univ : Set (𝕊 1))) 1 top '' ball 0 1 :=
  reparamMap_image_ball _ (fun _ _ _ hx => recentreFun_of_one_le _ hx)
    (fun m j _ hx => norm_recentreFun_lt (norm_centreAt_lt top q_lt ⟨m, j⟩) hx) 1 top

/-- The re-centred structure on `S¹` is finite, with the same cells: no `2`-cell, one `1`-cell. -/
theorem recentreAt_circle_finite :
    letI := recentreAt (C := (univ : Set (𝕊 1))) top q_lt
    RelCWComplex.Finite (univ : Set (𝕊 1)) ∧
      IsEmpty (RelCWComplex.cell (univ : Set (𝕊 1)) 2) := by
  have : RelCWComplex.Finite (univ : Set (𝕊 1)) := circle_finite
  refine ⟨finite_reparam _ _ _, ⟨fun c => ?_⟩⟩
  change OnePoint.Cell 1 2 at c
  rcases c with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ <;> omega

/-- The circle `S¹` based at the point `0`, an interior point of its `1`-cell. -/
def circleAtZero : PointedTop.{0} := ⟨𝕊 1, ((0 : Fin 1 → ℝ) : 𝕊 1)⟩

/-- The circle based at `0` lies in `W`. -/
theorem circleAtZero_isFiniteCW : IsFiniteCW circleAtZero :=
  ⟨inferInstanceAs (T2Space (𝕊 1)), OnePoint.cwComplex 1, circle_finite⟩

/-- Under `OnePoint.cwComplex 1` the basepoint `0` of `circleAtZero` is no `0`-cell. -/
theorem circleAtZero_not_cell :
    ¬ ∃ i : RelCWComplex.cell (univ : Set (𝕊 1)) 0,
      RelCWComplex.map 0 i 0 = circleAtZero.base := by
  rintro ⟨i, hi⟩
  change OnePoint.Cell 1 0 at i
  rcases i with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · exact OnePoint.infty_ne_coe _ hi
  · omega

/-- The basepoint theorem at `circleAtZero`: its basepoint, no `0`-cell of `OnePoint.cwComplex 1`,
is the centre of a cell of a finite CW structure on `S¹`. -/
theorem circleAtZero_base_centre :
    ∃ _ : CWComplex (univ : Set circleAtZero), RelCWComplex.Finite (univ : Set circleAtZero) ∧
      ∃ (n : ℕ) (i : RelCWComplex.cell (univ : Set circleAtZero) n),
        RelCWComplex.map n i 0 = circleAtZero.base :=
  exists_base_eq_centre circleAtZero_isFiniteCW

/-- `exists_map_zero_eq` at the point `1` of `S¹`: it is the centre of a cell of a re-centred
structure. -/
theorem circle_one_centre :
    ∃ (n : ℕ) (i : RelCWComplex.cell (univ : Set (𝕊 1)) n) (q : Fin n → ℝ) (hq : ‖q‖ < 1),
      @RelCWComplex.map (𝕊 1) _ univ ∅
        (@CWComplex.instRelCWComplex (𝕊 1) _ univ (recentreAt i hq)) n i 0 =
          ((fun _ => (1 : ℝ) : Fin 1 → ℝ) : 𝕊 1) :=
  exists_map_zero_eq (mem_univ _)

/-- The `W₀` case: `S¹` based at `∞`, the centre of the `0`-cell of `OnePoint.cwComplex 1`, lies in
`W₀`. -/
theorem sphere_isFiniteCWBased_of_centre :
    IsFiniteCWBased ((MatrixGroupSpectrum.sphere ℝ).level 1) := by
  have := (sphere_isFiniteCW 1).1
  exact isFiniteCWBased_of_centre_zero (A := (MatrixGroupSpectrum.sphere ℝ).level 1)
    (OnePoint.cwComplex 1) circle_finite (Sum.inl ⟨rfl⟩) rfl

attribute [local instance] circle_finite

/-- `half (-1)` carries the end `1` of `[-1, 1]` to the midpoint `0` and fixes the end `-1`;
`half 1` carries `-1` to `0` (a mis-reading `t ↦ t / 2 ± 1` would fail the first). -/
theorem half_values :
    CWSplit.half (-1) (fun _ => 1) = 0 ∧ CWSplit.half (-1) (fun _ => -1) = (fun _ => -1) ∧
      CWSplit.half 1 (fun _ => -1) = 0 := by
  refine ⟨CWSplit.fin_one_ext ?_, CWSplit.fin_one_ext ?_, CWSplit.fin_one_ext ?_⟩ <;>
    simp only [CWSplit.half_apply] <;> norm_num

/-- The new `0`-cell at a point `p` has the single point `p` as open cell. -/
theorem pointAt_image : CWSplit.pointAt (∞ : 𝕊 1) '' ball 0 1 = {∞} :=
  (nonempty_ball.2 zero_lt_one).image_const _

/-- The radial map at the origin: the point `0` of `S¹`. -/
theorem cubeMap_zero : OnePoint.radialCell 1 0 = ((0 : Fin 1 → ℝ) : 𝕊 1) := by
  show (if ‖(0 : Fin 1 → ℝ)‖ < 1 then (((1 - ‖(0 : Fin 1 → ℝ)‖)⁻¹ • (0 : Fin 1 → ℝ) :
    Fin 1 → ℝ) : 𝕊 1) else ∞) = _
  rw [norm_zero, if_pos zero_lt_one, smul_zero]

/-- The left half of the `1`-cell of `S¹` sends its centre to the point `-1`: the old map at
`-1/2`, `(1 - 1/2)⁻¹ • (-1/2) = -1`. -/
theorem halfMap_left_centre :
    CWSplit.halfMap top (-1) 0 = ((fun _ => (-1 : ℝ) : Fin 1 → ℝ) : 𝕊 1) := by
  rw [CWSplit.halfMap_apply, map_top]
  have hh : CWSplit.half (-1) 0 = (fun _ => (-1 / 2 : ℝ)) :=
    CWSplit.fin_one_ext (by rw [CWSplit.half_apply]; norm_num)
  have hn : ‖(fun _ => (-1 / 2 : ℝ) : Fin 1 → ℝ)‖ = 1 / 2 := by
    rw [pi_norm_const, Real.norm_eq_abs]
    norm_num
  rw [hh]
  show (if ‖(fun _ => (-1 / 2 : ℝ) : Fin 1 → ℝ)‖ < 1 then
    (((1 - ‖(fun _ => (-1 / 2 : ℝ) : Fin 1 → ℝ)‖)⁻¹ • (fun _ => (-1 / 2 : ℝ)) : Fin 1 → ℝ) :
      𝕊 1) else ∞) = _
  rw [hn, if_pos (by norm_num)]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  norm_num

/-- The split adds one `0`-cell and two `1`-cells and nothing above dimension `1`. -/
theorem extra_cells :
    IsEmpty (CWSplit.Extra.{0} 2) ∧ (ULift.up false : CWSplit.Extra.{0} 1) ≠ ULift.up true :=
  ⟨inferInstanceAs (IsEmpty PEmpty), fun h => Bool.false_ne_true (congrArg ULift.down h)⟩

/-- In the split of the circle, the `1`-cells are exactly the two halves: the old `1`-cell is
gone (a reading that kept it beside the halves would fail). -/
theorem splitCell_circle_one (c : CWSplit.splitCell top 1) :
    ∃ b : Bool, c = Sum.inr (ULift.up b) := by
  rcases c with ⟨j, hj⟩ | e
  · exfalso
    change OnePoint.Cell 1 1 at j
    rcases j with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
    · omega
    · exact hj rfl
  · exact ⟨ULift.down (e : ULift Bool), rfl⟩

/-- The new `0`-cell of the split of the circle sits at the point `0`; the right half sends its
centre to the point `1`. -/
theorem splitMap_circle_values :
    CWSplit.splitMap top 0 (Sum.inr PUnit.unit) 0 = ((0 : Fin 1 → ℝ) : 𝕊 1) ∧
      CWSplit.splitMap top 1 (Sum.inr (ULift.up true)) 0 =
        ((fun _ => (1 : ℝ) : Fin 1 → ℝ) : 𝕊 1) := by
  constructor
  · show RelCWComplex.map (C := (univ : Set (𝕊 1))) 1 top 0 = _
    rw [map_top]
    exact cubeMap_zero
  · show CWSplit.halfMap top (if true then 1 else -1) 0 = _
    rw [CWSplit.halfMap_apply, map_top]
    have hh : CWSplit.half (if true then 1 else -1) 0 = Q :=
      CWSplit.fin_one_ext (by rw [CWSplit.half_apply]; norm_num)
    rw [hh]
    exact cubeMap_half

/-- `splitCW_centre` at the circle: under the split, the point `0` of `S¹` is a `0`-cell, and
the split is finite. -/
theorem splitCW_circle :
    @RelCWComplex.map (𝕊 1) _ univ ∅
      (@CWComplex.instRelCWComplex (𝕊 1) _ univ (CWSplit.splitCW top)) 0 (Sum.inr PUnit.unit) 0
        = ((0 : Fin 1 → ℝ) : 𝕊 1) ∧
      (letI := CWSplit.splitCW top; RelCWComplex.Finite (univ : Set (𝕊 1))) := by
  refine ⟨?_, CWSplit.finite_splitCW top⟩
  rw [CWSplit.splitCW_centre, map_top]
  exact cubeMap_zero

/-- The circle based at `0` lies in `W₀`: its basepoint is no `0`-cell of `OnePoint.cwComplex 1`
(`circleAtZero_not_cell`), but it lies in the open `1`-cell, so re-centring and splitting make it
one. -/
theorem circleAtZero_isFiniteCWBased : IsFiniteCWBased circleAtZero :=
  @isFiniteCWBased_of_mem_openCell_one circleAtZero (inferInstanceAs (T2Space (𝕊 1)))
    (OnePoint.cwComplex 1) circle_finite top
    ⟨0, mem_ball_self zero_lt_one, (map_top ▸ cubeMap_zero)⟩

/-- `OnePoint.cwComplex 1` has no cell of dimension `2` or more. -/
theorem circle_dim_le_one (n : ℕ) (hn : 2 ≤ n) :
    IsEmpty (RelCWComplex.cell (univ : Set (𝕊 1)) n) :=
  ⟨fun c => by
    change OnePoint.Cell 1 n at c
    rcases c with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ <;> omega⟩

/-- The graph theorem at the circle based at `0`: `S¹` has a CW structure of dimension `1`, so it
lies in `W₀` at every basepoint, here at the interior point `0` of its `1`-cell. -/
theorem circleAtZero_isFiniteCWBased' : IsFiniteCWBased circleAtZero :=
  @isFiniteCWBased_of_dim_le_one circleAtZero (inferInstanceAs (T2Space (𝕊 1)))
    (OnePoint.cwComplex 1)
    circle_finite circle_dim_le_one

/-- The `0`-cell case of `isFiniteCWBased_of_mem_openCell_le_one`: `S¹` based at `∞`, the open
`0`-cell of `OnePoint.cwComplex 1`. -/
theorem sphere_isFiniteCWBased_of_cell_zero :
    IsFiniteCWBased ((MatrixGroupSpectrum.sphere ℝ).level 1) :=
  @isFiniteCWBased_of_mem_openCell_le_one ((MatrixGroupSpectrum.sphere ℝ).level 1)
    (sphere_isFiniteCW 1).1 (OnePoint.cwComplex 1) circle_finite 0 zero_le_one (Sum.inl ⟨rfl⟩)
    ⟨0, mem_ball_self zero_lt_one, rfl⟩

end CWRecentreSanity
