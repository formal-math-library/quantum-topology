import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.CellSlit
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace CWReplaceSanity

open Set Metric Topology OnePoint PointedTop
open ComplementaryLemmas.WSpaceRepresented
open CWReplace

/-- The sphere `Sⁿ = (ℝⁿ)⁺` as a bare type (a notation, no declaration). -/
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

/-- The constant vector `1/2` of `ℝ¹` (sup norm `1/2`). -/
local macro "Q" : term => `((fun _ => (1 / 2 : ℝ) : Fin 1 → ℝ))

attribute [local instance] OnePoint.cwComplex

/-- The `1`-cell of `S¹` under `OnePoint.cwComplex 1`. -/
def top : RelCWComplex.cell (univ : Set (𝕊 1)) 1 := Sum.inr ⟨rfl⟩

/-- The characteristic map of the `1`-cell is the radial map `OnePoint.radialCell 1`. -/
theorem map_top : RelCWComplex.map (C := (univ : Set (𝕊 1))) 1 top = OnePoint.radialCell 1 := rfl

/-- `OnePoint.cwComplex 1` is finite. -/
theorem circle_finite : RelCWComplex.Finite (univ : Set (𝕊 1)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

attribute [local instance] circle_finite

/-- The norm of the vector `1/2` of `ℝ¹` is below `1`. -/
theorem q_lt : ‖Q‖ < 1 := by
  rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  norm_num

/-- The radial map at the origin: the point `0` of `S¹`. -/
theorem cubeMap_zero : OnePoint.radialCell 1 0 = ((0 : Fin 1 → ℝ) : 𝕊 1) := by
  show (if ‖(0 : Fin 1 → ℝ)‖ < 1 then (((1 - ‖(0 : Fin 1 → ℝ)‖)⁻¹ • (0 : Fin 1 → ℝ) :
    Fin 1 → ℝ) : 𝕊 1) else ∞) = _
  rw [norm_zero, if_pos zero_lt_one, smul_zero]

/-- The radial map sends `1/2` to the point `1`: `(1 - 1/2)⁻¹ • 1/2 = 1`. -/
theorem cubeMap_half : OnePoint.radialCell 1 Q = ((fun _ => (1 : ℝ) : Fin 1 → ℝ) : 𝕊 1) := by
  have hq : ‖Q‖ = 1 / 2 := by
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  show (if ‖Q‖ < 1 then (((1 - ‖Q‖)⁻¹ • Q : Fin 1 → ℝ) : 𝕊 1) else ∞) = _
  rw [if_pos q_lt, hq]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  norm_num

/-- The split of the `1`-cell of `S¹` at its centre, as a replacement: a new `0`-cell and two
new `1`-cells; its clauses hold at cells that exist. -/
def splitCircle : Replacement top := CWSplit.replacement top

/-- In the replacement of the circle's `1`-cell, the new `0`-cell sits at the point `0` of `S¹`,
the centre of the old cell; the replacement is finite. -/
theorem replaceCW_circle_centre :
    @RelCWComplex.map (𝕊 1) _ univ ∅
      (@CWComplex.instRelCWComplex (𝕊 1) _ univ (replaceCW splitCircle)) 0 (Sum.inr PUnit.unit)
        0 = ((0 : Fin 1 → ℝ) : 𝕊 1) ∧
      (letI := replaceCW splitCircle; RelCWComplex.Finite (univ : Set (𝕊 1))) := by
  refine ⟨?_, finite_replaceCW splitCircle⟩
  have h := CWSplit.replaceCW_replacement_centre top
  rw [map_top, cubeMap_zero] at h
  exact h

/-- `replaceMap` at the right half of the circle's `1`-cell sends its centre to the point `1`:
the old map at `1/2`. -/
theorem replaceMap_circle_right :
    replaceMap top splitCircle.φ 1 (Sum.inr (ULift.up true)) 0 =
      ((fun _ => (1 : ℝ) : Fin 1 → ℝ) : 𝕊 1) := by
  show CWSplit.halfMap top (if true then 1 else -1) 0 = _
  rw [CWSplit.halfMap_apply, map_top]
  have hh : CWSplit.half (if true then 1 else -1) 0 = Q :=
    CWSplit.fin_one_ext (by rw [CWSplit.half_apply]; norm_num)
  rw [hh]
  exact cubeMap_half

/-- In the replacement of the circle's `1`-cell, the `1`-cells are exactly the two halves: the old
`1`-cell is gone (a reading that kept it beside the new cells would fail). -/
theorem replaceCell_circle_one (c : replaceCell top splitCircle.E 1) :
    ∃ b : Bool, c = Sum.inr (ULift.up b) := by
  rcases c with ⟨j, hj⟩ | e
  · exfalso
    change OnePoint.Cell 1 1 at j
    rcases j with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
    · omega
    · exact hj rfl
  · exact ⟨ULift.down (e : ULift Bool), rfl⟩

/-- The replacement of the circle's `1`-cell does not keep the cells above dimension `0`: no new
`1`-cell has the old characteristic map (each half sends `0` off the old centre). So
`KeepsAbove` asks for the same map, not only for a cell of the same dimension. -/
theorem not_keepsAbove_splitCircle :
    ¬ KeepsAbove (OnePoint.cwComplex 1) (replaceCW splitCircle) 0 := by
  intro h
  obtain ⟨j', hj'⟩ := h 1 zero_lt_one top
  obtain ⟨b, hb⟩ := replaceCell_circle_one j'
  subst hb
  have h0 := congrArg (fun f : PartialEquiv (Fin 1 → ℝ) (𝕊 1) => f 0) hj'
  change RelCWComplex.map 1 top (CWSplit.half (if b then 1 else -1) 0) =
    RelCWComplex.map 1 top 0 at h0
  have hh := CWSplit.injOn_map top
    (CWSplit.half_mem_ball (CWSplit.abs_sign b).le (mem_ball_self zero_lt_one))
    (mem_ball_self zero_lt_one) h0
  have h1 := congrFun hh 0
  rw [CWSplit.half_apply] at h1
  cases b <;> norm_num at h1

/-- The circle `S¹` based at the point `0`, an interior point of its `1`-cell. -/
def circleAtZero : PointedTop.{0} := ⟨𝕊 1, ((0 : Fin 1 → ℝ) : 𝕊 1)⟩

/-- Under `OnePoint.cwComplex 1` the basepoint `0` of `circleAtZero` is no `0`-cell. -/
theorem circleAtZero_not_cell :
    ¬ ∃ i : RelCWComplex.cell (univ : Set (𝕊 1)) 0,
      RelCWComplex.map 0 i 0 = circleAtZero.base := by
  rintro ⟨i, hi⟩
  change OnePoint.Cell 1 0 at i
  rcases i with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · exact OnePoint.infty_ne_coe _ hi
  · omega

/-- The circle based at `0` lies in `W₀` through the replacement: its basepoint, no `0`-cell of
`OnePoint.cwComplex 1`, is the new `0`-cell of the split. -/
theorem circleAtZero_isFiniteCWBased : IsFiniteCWBased circleAtZero :=
  @isFiniteCWBased_of_replacement circleAtZero (inferInstanceAs (T2Space (𝕊 1)))
    (OnePoint.cwComplex 1)
    circle_finite 1 top splitCircle PUnit.unit (by
      show RelCWComplex.map (C := (univ : Set (𝕊 1))) 1 top 0 = _
      rw [map_top]
      exact cubeMap_zero)

/-- The `2`-cell of `S²` under `OnePoint.cwComplex 2`. -/
def top2 : RelCWComplex.cell (univ : Set (𝕊 2)) 2 := Sum.inr ⟨rfl⟩

/-- The constant vector `1` of `ℝ²` lies on the unit sphere of the sup norm. -/
theorem one_mem_sphere : (fun _ => (1 : ℝ) : Fin 2 → ℝ) ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]

/-- The boundary lemma at `S²`: the corner `(1, 1)` of the `2`-cube goes to an open cell of
dimension below `2`; it is the point `∞`, the open `0`-cell. -/
theorem boundary_S2 :
    (∃ k < 2, ∃ j : RelCWComplex.cell (univ : Set (𝕊 2)) k,
      RelCWComplex.map 2 top2 (fun _ => 1) ∈ RelCWComplex.openCell k j) ∧
      RelCWComplex.map 2 top2 (fun _ => 1) = (∞ : 𝕊 2) := by
  refine ⟨exists_lt_mem_openCell_of_mem_sphere top2 one_mem_sphere, ?_⟩
  show (if ‖(fun _ => (1 : ℝ) : Fin 2 → ℝ)‖ < 1 then
    (((1 - ‖(fun _ => (1 : ℝ) : Fin 2 → ℝ)‖)⁻¹ • (fun _ => (1 : ℝ)) : Fin 2 → ℝ) : 𝕊 2)
      else ∞) = _
  rw [mem_sphere_zero_iff_norm.1 one_mem_sphere, if_neg (lt_irrefl 1)]

attribute [local instance] FiniteCWProd.prodCW FiniteCWProd.finite_prodCW

/-- The `0`-cell `∞` of `S¹`. -/
def base1 : RelCWComplex.cell (univ : Set (𝕊 1)) 0 := Sum.inl ⟨rfl⟩

/-- The `1`-cell `top × ∞` of the torus `S¹ × S¹`. -/
def edge : RelCWComplex.cell (univ : Set (𝕊 1 × 𝕊 1)) 1 :=
  (⟨(⟨1, top⟩, ⟨0, base1⟩), rfl⟩ : FiniteCWProd.prodCell (𝕊 1) (𝕊 1) 1)

/-- The `2`-cell `top × top` of the torus `S¹ × S¹`. -/
def face : RelCWComplex.cell (univ : Set (𝕊 1 × 𝕊 1)) 2 :=
  (⟨(⟨1, top⟩, ⟨1, top⟩), rfl⟩ : FiniteCWProd.prodCell (𝕊 1) (𝕊 1) 2)

/-- The split of the `1`-cell `edge` of the torus at its centre, as a replacement. -/
def splitEdge : Replacement edge := CWSplit.replacement edge

/-- Splitting the `1`-cell `edge` of the torus keeps the `2`-cell `face` with its map (the cell
above the replaced one stays). -/
theorem torus_split_keeps_face :
    ∃ j' : @RelCWComplex.cell _ _ (univ : Set (𝕊 1 × 𝕊 1)) ∅
        (@CWComplex.instRelCWComplex _ _ univ (replaceCW splitEdge)) 2,
      @RelCWComplex.map _ _ (univ : Set (𝕊 1 × 𝕊 1)) ∅
        (@CWComplex.instRelCWComplex _ _ univ (replaceCW splitEdge)) 2 j' =
          RelCWComplex.map 2 face :=
  keepsAbove_replaceCW splitEdge 2 one_lt_two face

/-- `replaceCW_map_inl` at the torus: the old `2`-cell, as a cell of the split, has its old map. -/
theorem torus_split_face_map :
    @RelCWComplex.map _ _ (univ : Set (𝕊 1 × 𝕊 1)) ∅
        (@CWComplex.instRelCWComplex _ _ univ (replaceCW splitEdge)) 2
          (Sum.inl ⟨face, fun h => absurd (congrArg Sigma.fst h) (by norm_num)⟩) =
      RelCWComplex.map 2 face :=
  replaceCW_map_inl splitEdge face _

/-- The norm of the vector `1/2` of `ℝ¹` is below `1` (for the torus edge). -/
theorem q_lt' : ‖Q‖ < 1 := q_lt

/-- Re-centring the `1`-cell `edge` of the torus at `1/2` keeps the `2`-cell `face` with its
map. -/
theorem torus_recentre_keeps_face :
    ∃ j' : @RelCWComplex.cell _ _ (univ : Set (𝕊 1 × 𝕊 1)) ∅
        (@CWComplex.instRelCWComplex _ _ univ (CWRecentre.recentreAt edge q_lt')) 2,
      @RelCWComplex.map _ _ (univ : Set (𝕊 1 × 𝕊 1)) ∅
        (@CWComplex.instRelCWComplex _ _ univ (CWRecentre.recentreAt edge q_lt')) 2 j' =
          RelCWComplex.map 2 face :=
  keepsAbove_recentreAt edge q_lt' 2 one_lt_two face

/-- The two steps compose: re-centring `edge`, then keeping what the identity keeps, keeps the
`2`-cell (`KeepsAbove.trans` at the torus). -/
theorem torus_keeps_trans :
    KeepsAbove inferInstance (CWRecentre.recentreAt edge q_lt') 1 :=
  (keepsAbove_recentreAt edge q_lt').trans (keepsAbove_refl _ 1)

open CWSlit

/-- The meridian vector of `z = 1/2` in `ℝ¹`: `(2 · 1/2 - 1, (1 - 1/2) · 1/2) = (0, 1/4)`. -/
theorem meridian_half :
    meridian (Q) = (Fin.cons 0 (fun _ => 1 / 4) : Fin 2 → ℝ) := by
  have hq : ‖Q‖ = 1 / 2 := by
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [meridian, hq]
  congr 1
  · norm_num
  · funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    norm_num

/-- `sphereOf` at `z = 1/2`: the meridian vector `(0, 1/4)` scaled to the unit sphere of the sup
norm, `(0, 1)` (the equator of the meridian). -/
theorem sphereOf_half : sphereOf (Q) = (Fin.cons 0 (fun _ => 1) : Fin 2 → ℝ) := by
  have hn : ‖(Fin.cons 0 (fun _ => 1 / 4) : Fin 2 → ℝ)‖ = 1 / 4 := by
    rw [norm_cons, abs_zero, pi_norm_const, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  rw [sphereOf, meridian_half, hn]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp only [Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
    norm_num

/-- The slit map does not fix the centre of the square: `slit 0 = (1/2) • sphereOf 0 = (-1/2, 0)`
(a reading in which the cone point is the centre of the cube would fail). -/
theorem slit_centre : slit (0 : Fin 2 → ℝ) = (Fin.cons (-1 / 2) 0 : Fin 2 → ℝ) := by
  have ht : Fin.tail (0 : Fin 2 → ℝ) = 0 := rfl
  rw [slit, ht, sphereOf_zero]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Pi.smul_apply, Fin.cons_zero, Pi.zero_apply, smul_eq_mul]
    norm_num
  · simp

/-- The slit map at `(0, 1/2)`: radius `1/2`, direction `sphereOf (1/2) = (0, 1)`, so the point
`(0, 1/2)` is fixed. -/
theorem slit_half : slit (Fin.cons 0 (Q) : Fin 2 → ℝ) = (Fin.cons 0 (Q) : Fin 2 → ℝ) := by
  rw [slit, Fin.cons_zero, Fin.tail_cons, sphereOf_half]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp only [Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
    norm_num

/-- The face `x 0 = 1` with a tail of norm `1` goes to `e₀`, the end of the slit: `slit (1, 1)`
is `e₀ = (1, 0)`. -/
theorem slit_corner : slit (fun _ => 1 : Fin 2 → ℝ) = (Fin.cons 1 0 : Fin 2 → ℝ) := by
  have ht : ‖Fin.tail (fun _ => 1 : Fin 2 → ℝ)‖ = 1 := by
    show ‖(fun _ => (1 : ℝ) : Fin 1 → ℝ)‖ = 1
    rw [pi_norm_const, norm_one]
  rw [slit_of_norm_tail ht]
  norm_num [e₀]

/-- `cellMap` of the identity of `ℝ¹`: its inverse sends `1/2` back to `1/2` (a point of the
source). -/
theorem cellMap_id_symm :
    (cellMap (id : (Fin 1 → ℝ) → Fin 1 → ℝ) (injOn_id _)).symm (Q) = Q := by
  have hb : (Q) ∈ ball (0 : Fin 1 → ℝ) 1 := mem_ball_zero_iff.2 q_lt
  exact (cellMap (id : (Fin 1 → ℝ) → Fin 1 → ℝ) (injOn_id _)).left_inv hb

/-- For `k = 1` the slit adds a cell in dimensions `0`, `1` and `2`, and none in dimension `3`
(a reading that put the slit cell in dimension `k` would have two `1`-cells here, not one). -/
theorem slitCell_dims :
    Nonempty (SlitCell.{0} 1 0) ∧ Nonempty (SlitCell.{0} 1 2) ∧ IsEmpty (SlitCell.{0} 1 3) ∧
      ∀ a b : SlitCell.{0} 1 1, a = b := by
  refine ⟨⟨.inl ⟨PUnit.unit, rfl⟩⟩, ⟨.inr (.inr ⟨PUnit.unit, rfl⟩)⟩,
    slitCell_isEmpty 3 (by norm_num), ?_⟩
  rintro (⟨⟨⟩, h⟩ | ⟨⟨⟩, -⟩ | ⟨⟨⟩, h⟩) (⟨⟨⟩, h'⟩ | ⟨⟨⟩, -⟩ | ⟨⟨⟩, h'⟩) <;>
    first | omega | rfl

/-- `OnePoint.cwComplex 2` is finite. -/
theorem sphere2_finite : RelCWComplex.Finite (univ : Set (𝕊 2)) :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

attribute [local instance] sphere2_finite

/-- The `0`-cell `∞` of `S²`. -/
def base2 : RelCWComplex.cell (univ : Set (𝕊 2)) 0 := Sum.inl ⟨rfl⟩

/-- The radial map of `S²` sends a point of the sup-norm sphere to `∞`. -/
theorem cubeMap_two_of_norm {x : Fin 2 → ℝ} (hx : ‖x‖ = 1) :
    OnePoint.radialCell 2 x = (∞ : 𝕊 2) := by
  show (if ‖x‖ < 1 then (((1 - ‖x‖)⁻¹ • x : Fin 2 → ℝ) : 𝕊 2) else ∞) = _
  rw [hx, if_neg (lt_irrefl 1)]

/-- The radial map of `S²` sends the centre to the point `0`. -/
theorem cubeMap_two_zero : OnePoint.radialCell 2 0 = ((0 : Fin 2 → ℝ) : 𝕊 2) := by
  show (if ‖(0 : Fin 2 → ℝ)‖ < 1 then (((1 - ‖(0 : Fin 2 → ℝ)‖)⁻¹ • (0 : Fin 2 → ℝ) :
    Fin 2 → ℝ) : 𝕊 2) else ∞) = _
  rw [norm_zero, if_pos zero_lt_one, smul_zero]

/-- The end `e₀` of the slit of the `2`-cell of `S²` goes to `∞`, the `0`-cell. -/
theorem map_top2_e₀ : RelCWComplex.map 0 base2 0 = RelCWComplex.map 2 top2 (e₀ (k := 1)) :=
  (cubeMap_two_of_norm norm_e₀).symm

/-- The segment of the `2`-cell of `S²` runs from the point `0` (at `t = -1`) to `∞` (at
`t = 1`). -/
theorem segment_top2 :
    segment top2 (fun _ => -1) = ((0 : Fin 2 → ℝ) : 𝕊 2) ∧
      segment top2 (fun _ => 1) = (∞ : 𝕊 2) := by
  constructor
  · show OnePoint.radialCell 2 (((-1 + 1) / 2 : ℝ) • e₀) = _
    rw [show ((-1 + 1) / 2 : ℝ) = 0 by norm_num, zero_smul]
    exact cubeMap_two_zero
  · show OnePoint.radialCell 2 (((1 + 1) / 2 : ℝ) • e₀) = _
    rw [show ((1 + 1) / 2 : ℝ) = 1 by norm_num, one_smul]
    exact cubeMap_two_of_norm norm_e₀

/-- The slit cell of `S²` sends the face `x 0 = -1` to the point `0` and the centre of the square
to the point `(-1, 0)` of `ℝ²` (the radial map at `(-1/2, 0)`). -/
theorem slitted_top2 :
    slitted top2 (Fin.cons (-1) 0) = ((0 : Fin 2 → ℝ) : 𝕊 2) ∧
      slitted top2 0 = ((Fin.cons (-1) 0 : Fin 2 → ℝ) : 𝕊 2) := by
  constructor
  · show OnePoint.radialCell 2 (slit (Fin.cons (-1) 0)) = _
    rw [slit_of_head_neg_one (Fin.cons_zero _ _)]
    exact cubeMap_two_zero
  · show OnePoint.radialCell 2 (slit 0) = _
    rw [slit_centre]
    have hn : ‖(Fin.cons (-1 / 2) 0 : Fin 2 → ℝ)‖ = 1 / 2 := by
      rw [norm_cons, norm_zero, abs_of_neg (by norm_num)]
      norm_num
    show (if ‖(Fin.cons (-1 / 2) 0 : Fin 2 → ℝ)‖ < 1 then
      (((1 - ‖(Fin.cons (-1 / 2) 0 : Fin 2 → ℝ)‖)⁻¹ • (Fin.cons (-1 / 2) 0 : Fin 2 → ℝ) :
        Fin 2 → ℝ) : 𝕊 2) else ∞) = _
    rw [hn, if_pos (by norm_num)]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Pi.smul_apply, Fin.cons_zero, smul_eq_mul]
      norm_num
    · simp

/-- The slit of the `2`-cell of `S²` at its centre: a new `0`-cell at the point `0`, a new
`1`-cell from `0` to `∞`, and the slit `2`-cell. -/
def slitSphere : Replacement top2 := slitReplacement top2 one_pos base2 map_top2_e₀

/-- In the slit of `S²`, the new `0`-cell sits at the point `0`, and the new `1`-cell ends at
`∞`; the result is finite. -/
theorem slitSphere_values :
    @RelCWComplex.map (𝕊 2) _ univ ∅
      (@CWComplex.instRelCWComplex (𝕊 2) _ univ (replaceCW slitSphere)) 0
        (Sum.inr (Sum.inl ⟨PUnit.unit, rfl⟩)) 0 = ((0 : Fin 2 → ℝ) : 𝕊 2) ∧
      slitPiece top2 1 (Sum.inr (Sum.inl ⟨PUnit.unit, rfl⟩)) (fun _ => 1) = (∞ : 𝕊 2) ∧
      (letI := replaceCW slitSphere; RelCWComplex.Finite (univ : Set (𝕊 2))) := by
  refine ⟨?_, segment_top2.2, finite_replaceCW slitSphere⟩
  have h := slitReplacement_centre top2 one_pos base2 map_top2_e₀
  exact h.trans cubeMap_two_zero

/-- `S²` based at the point `0`, the centre of its `2`-cell. -/
def sphereAtZero : PointedTop.{0} := ⟨𝕊 2, ((0 : Fin 2 → ℝ) : 𝕊 2)⟩

/-- Under `OnePoint.cwComplex 2` the basepoint `0` of `sphereAtZero` is no `0`-cell. -/
theorem sphereAtZero_not_cell :
    ¬ ∃ i : RelCWComplex.cell (univ : Set (𝕊 2)) 0,
      RelCWComplex.map 0 i 0 = sphereAtZero.base := by
  rintro ⟨i, hi⟩
  change OnePoint.Cell 2 0 at i
  rcases i with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · exact OnePoint.infty_ne_coe _ hi
  · omega

/-- `S²` based at the centre of its `2`-cell lies in `W₀`: slit the `2`-cell. -/
theorem sphereAtZero_isFiniteCWBased : IsFiniteCWBased sphereAtZero :=
  @isFiniteCWBased_of_slit sphereAtZero (inferInstanceAs (T2Space (𝕊 2))) (OnePoint.cwComplex 2)
    sphere2_finite 1 one_pos top2 base2 map_top2_e₀ cubeMap_two_zero

/-- `S²` based at the point `(1/2, 1/2)`, an interior point of its `2`-cell that is not the
centre. -/
def sphereAtHalf : PointedTop.{0} := ⟨𝕊 2, ((fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ) : 𝕊 2)⟩

/-- `S²` based at `(1/2, 1/2)` lies in `W`. -/
theorem sphereAtHalf_isFiniteCW : IsFiniteCW sphereAtHalf :=
  ⟨inferInstanceAs (T2Space (𝕊 2)), OnePoint.cwComplex 2, sphere2_finite⟩

/-- `W₀ = W` at `S²` based at `(1/2, 1/2)`: the induction re-centres the `2`-cell there, finds
the image of `e₀` at the `0`-cell `∞`, and slits. -/
theorem sphereAtHalf_isFiniteCWBased : IsFiniteCWBased sphereAtHalf :=
  isFiniteCWBased_of_isFiniteCW sphereAtHalf_isFiniteCW

/-- `W₀ = W` as object properties, read at `S²` based at `(1/2, 1/2)`. -/
theorem sphereAtHalf_mem : IsFiniteCWBased sphereAtHalf :=
  isFiniteCWBased_eq_isFiniteCW ▸ sphereAtHalf_isFiniteCW

/-- The equivalence `W₀ ⥤ W` at `S²` based at `(1/2, 1/2)`: that object of `W` is in the
essential image of `W₀`. -/
theorem sphereAtHalf_essImage :
    FiniteCWBased.toFiniteCW.essImage
      (⟨sphereAtHalf, sphereAtHalf_isFiniteCW⟩ : FiniteCW.{0}) := by
  have := FiniteCWBased.isEquivalence_toFiniteCW.{0}
  exact CategoryTheory.Functor.EssSurj.mem_essImage (F := FiniteCWBased.toFiniteCW.{0}) _

/-- The induction at the torus: the point `(0, 0)` of `S¹ × S¹`, in the open `2`-cell, is a
`0`-cell of a finite CW structure that keeps the cells above dimension `2`. -/
theorem torus_zero_zeroCell :
    ∃ T : CWComplex (univ : Set (𝕊 1 × 𝕊 1)),
      @RelCWComplex.Finite _ _ univ ∅ (@CWComplex.instRelCWComplex _ _ univ T) ∧
      KeepsAbove (FiniteCWProd.prodCW (𝕊 1) (𝕊 1)) T 2 ∧
      ∃ j : @RelCWComplex.cell _ _ (univ : Set (𝕊 1 × 𝕊 1)) ∅
          (@CWComplex.instRelCWComplex _ _ univ T) 0,
        @RelCWComplex.map _ _ (univ : Set (𝕊 1 × 𝕊 1)) ∅
          (@CWComplex.instRelCWComplex _ _ univ T) 0 j 0 =
            (((0 : Fin 1 → ℝ) : 𝕊 1), ((0 : Fin 1 → ℝ) : 𝕊 1)) := by
  refine exists_zeroCell_of_mem_openCell 2 inferInstance inferInstance face _ ⟨0,
    mem_ball_self zero_lt_one, ?_⟩
  show FiniteCWProd.prodMap 2 _ 0 = _
  rw [FiniteCWProd.prodMap_apply, FiniteCWProd.split_zero]
  show (OnePoint.radialCell 1 0, OnePoint.radialCell 1 0) = _
  rw [cubeMap_zero]

open CategoryTheory FiniteCWBased KTop KTopStar

/-- The circle based at `0` lies in `W`. -/
theorem circleAtZero_isFiniteCW : IsFiniteCW circleAtZero :=
  ⟨inferInstanceAs (T2Space (𝕊 1)), OnePoint.cwComplex 1, circle_finite⟩

/-- The circle based at `0`, as an object of `W`; under `OnePoint.cwComplex 1` its basepoint is no
`0`-cell. -/
def CZ : FiniteCW.{0} := ⟨circleAtZero, circleAtZero_isFiniteCW⟩

/-- The point `1` of `S¹` (a notation). -/
local macro "P1" : term => `((((fun _ => (1 : ℝ)) : Fin 1 → ℝ) : 𝕊 1))

/-- The point `0` of `S¹`, the basepoint of `circleAtZero` (a notation). -/
local macro "P0" : term => `((((0 : Fin 1 → ℝ)) : 𝕊 1))

/-- The represented W-space `W(CZ, −)`. -/
abbrev XZ : ComplementaryLemmas.WSpaceRepresented.WT := ComplementaryLemmas.WSpaceRepresented.representedW CZ

/-- The identity of `circleAtZero` as a point of `W(CZ, CZ)`. -/
abbrev IDZ : XZ.obj CZ := 𝟙 circleAtZero

/-- `liftW` at the circle based at `0`: an object of `W₀`, though its basepoint is no `0`-cell of
the given structure `sphereCW 1` (so a reading of `liftW` that requires the basepoint to be a
`0`-cell of the given CW structure fails). -/
theorem liftW_circleAtZero :
    IsFiniteCWBased (liftW.obj CZ).obj ∧
      ¬ ∃ i : RelCWComplex.cell (univ : Set (𝕊 1)) 0,
        RelCWComplex.map 0 i 0 = circleAtZero.base :=
  ⟨(liftW.obj CZ).property, circleAtZero_not_cell⟩

/-- In `(− ∧ CZ)(CZ)`, the smash of the circle based at `0` with itself, `0 ∧ 1` is the basepoint
and `1 ∧ 1` is not (a reading that kept `∞` as the basepoint would fail the first). -/
theorem smashRightW_circle_base :
    (smashPairing circleAtZero circleAtZero).toFun P0 P1 = ((smashRightW CZ).obj CZ).obj.base ∧
      (smashPairing circleAtZero circleAtZero).toFun P1 P1 ≠
        ((smashRightW CZ).obj CZ).obj.base := by
  constructor
  · exact FiniteCWSmash.mk_eq_base (Or.inl rfl)
  · intro h
    have hw : ((P1, P1) : 𝕊 1 × 𝕊 1) ∉ FiniteCWSmash.wedge P0 P0 := by
      rintro (h | h) <;> exact absurd (congrFun (OnePoint.coe_injective h) 0) (by norm_num)
    have := FiniteCWSmash.eq_of_mk_eq (p := ((P1, P1) : 𝕊 1 × 𝕊 1)) (q := ((P0, P0))) hw h
    exact absurd (congrFun (OnePoint.coe_injective (congrArg Prod.fst this)) 0) (by norm_num)

/-- `continuous_smashRightW_map` at `A = A' = B = CZ`: the maps `n` whose smash with `CZ` keeps
`1 ∧ 1` off the basepoint form an open set of `T(CZ, CZ)`; it holds the identity. -/
theorem isOpen_smashRightW_moves :
    IsOpen {n : circleAtZero ⟶ circleAtZero |
        ((smashRightW CZ).map (ObjectProperty.homMk n : CZ ⟶ CZ)).hom.1
          ((smashPairing circleAtZero circleAtZero).toFun P1 P1) ≠
          ((smashRightW CZ).obj CZ).obj.base} ∧
      ((smashRightW CZ).map (𝟙 CZ)).hom.1 ((smashPairing circleAtZero circleAtZero).toFun P1 P1) ≠
        ((smashRightW CZ).obj CZ).obj.base := by
  have : T2Space ((smashRightW CZ).obj CZ).obj :=
    (smashW (liftW.obj CZ) (liftW.obj CZ)).property.1
  refine ⟨isOpen_ne_fun ((continuous_eval_const _).comp
    (continuous_subtype_val.comp (continuous_smashRightW_map CZ CZ CZ))) continuous_const, ?_⟩
  rw [(smashRightW CZ).map_id CZ]
  exact smashRightW_circle_base.2

/-- `shiftW` at `X = W(CZ, −)`, `B = CZ`: the identity keeps the point `a ↦ a ∧ 1` of
`X(CZ ∧ CZ)` away from the zero map (it sends `1` to `1 ∧ 1`), and the zero map sends it to the
zero map (the W-space is reduced, not zero). -/
theorem shiftW_slice :
    (((shiftW XZ CZ).map (𝟙 CZ)).1 (smashSlice (liftW.obj CZ) (liftW.obj CZ) P1).hom).1 P1 ≠
        ((smashRightW CZ).obj CZ).obj.base ∧
      ((shiftW XZ CZ).map (ObjectProperty.homMk (const CZ.obj CZ.obj))).1
          (smashSlice (liftW.obj CZ) (liftW.obj CZ) P1).hom =
        const CZ.obj ((smashRightW CZ).obj CZ).obj := by
  constructor
  · rw [(shiftW XZ CZ).map_id]
    exact smashRightW_circle_base.2
  · rw [(shiftW XZ CZ).map_const]
    rfl

/-- p. 49's `Top` map over `W` at `X = W(CZ, −)`, `B = A = CZ`: `σ(id ∧ 1)` is the map
`a ↦ a ∧ 1`, which sends `1` off the basepoint. -/
theorem smashToShiftW_circle :
    ((((smashToShiftW XZ CZ).app CZ).1 (SmashProduct.mk _ _ IDZ P1)).1 P1) ≠
      ((smashRightW CZ).obj CZ).obj.base :=
  smashRightW_circle_base.2

/-- p. 49's map over `W` in based k-spaces at `X = W(CZ, −)` k-ified, `B = A = CZ`: `σ(id ∧ 1)`
sends `1` off the basepoint, as in `Top`. -/
theorem kSmashToShiftW_circle :
    (fromK (ap ((kSmashToShiftW (WSpace.KWSpace.ofW XZ) CZ).app CZ).right
      (smk (toK IDZ) (toK P1)))).1 P1 ≠ ((smashRightW CZ).obj CZ).obj.base :=
  smashRightW_circle_base.2

/-- `smashPairingW_natural` at `B = A = A' = CZ`: along the zero map `g`, `(g ∧ id)(1 ∧ 1)` is
`g(1) ∧ 1 = 0 ∧ 1`, the basepoint; along the identity it is `1 ∧ 1`, not the basepoint (so the
pairing is not the constant one, and `− ∧ CZ` is not the zero functor). -/
theorem smashPairingW_natural_circle :
    ((smashRightW CZ).map (ObjectProperty.homMk (const CZ.obj CZ.obj) : CZ ⟶ CZ)).hom.1
        ((smashPairing circleAtZero circleAtZero).toFun P1 P1) =
      ((smashRightW CZ).obj CZ).obj.base ∧
    ((smashRightW CZ).map (𝟙 CZ)).hom.1 ((smashPairing circleAtZero circleAtZero).toFun P1 P1) ≠
      ((smashRightW CZ).obj CZ).obj.base :=
  ⟨(smashPairingW_natural CZ (ObjectProperty.homMk (const CZ.obj CZ.obj)) P1 P1).trans
      (FiniteCWSmash.mk_eq_base (Or.inl rfl)),
    fun h => smashRightW_circle_base.2 ((smashPairingW_natural CZ (𝟙 CZ) P1 P1).symm.trans h)⟩

/-- The head map `WSpace.smashBasedToShift` with its hypotheses `S`, `φ`, `hφ` met at
`B = CZ` (the circle based at `0`, not the unit `S⁰`): `S = − ∧ CZ`, `φ` the smash pairings. At
`X = W(CZ, −)`, `A = CZ`, `σ(id ∧ 1)` sends `1` off the basepoint; and the head is p. 49's map
`smashToShiftW` over `W`. -/
theorem smashBasedToShift_circle :
    ((((WSpace.smashBasedToShift XZ CZ.obj (smashRightW CZ)
        (fun A => smashPairing A.obj CZ.obj) (fun g a b => smashPairingW_natural CZ g a b)).app
          CZ).1 (SmashProduct.mk _ _ IDZ P1)).1 P1) ≠ ((smashRightW CZ).obj CZ).obj.base ∧
    WSpace.smashBasedToShift XZ CZ.obj (smashRightW CZ)
        (fun A => smashPairing A.obj CZ.obj) (fun g a b => smashPairingW_natural CZ g a b) =
      smashToShiftW XZ CZ := by
  refine ⟨?_, smashBasedToShift_smashRightW XZ CZ⟩
  rw [smashBasedToShift_smashRightW]
  exact smashToShiftW_circle

/-- The naturality of `σ` in `B` (`WSpace.smashBasedAssembly_natural_right`) at `X = W(CZ, −)`,
`A = B = B' = CZ`, the smash pairings, `h` the zero map of `CZ` (not the identity) and
`k = id ∧ h` on `CZ ∧ CZ`: `σ ∘ (X(CZ) ∧ h) = X(id ∧ h) ∘ σ`. At this `h` both sides
are the zero map: a trivial member. -/
theorem smashBasedAssembly_natural_right_circle :
    PointedTop.smashMap (𝟙 ((XZ).obj CZ)) (const CZ.obj CZ.obj) ≫
        WSpace.smashBasedAssembly XZ (M := (smashRightW CZ).obj CZ)
          (smashPairing CZ.obj CZ.obj) =
      WSpace.smashBasedAssembly XZ (M := (smashRightW CZ).obj CZ) (smashPairing CZ.obj CZ.obj) ≫
        (XZ).map (ObjectProperty.homMk (PointedTop.smashMap (𝟙 CZ.obj) (const CZ.obj CZ.obj)) :
          (smashRightW CZ).obj CZ ⟶ (smashRightW CZ).obj CZ) :=
  WSpace.smashBasedAssembly_natural_right XZ _ _ _ _ fun _ _ => rfl

end CWReplaceSanity
