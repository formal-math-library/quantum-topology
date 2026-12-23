/-
The fillings with rows in the cube of the unshrunk bend.
-/
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DGGPR.StateSpace.Proofs.Twists.CouponColumn

/-!
# Fillings in the unshrunk cube

The chart of a filling with a shrunk row is the one of the unshrunk bend after a change of the
abscissa of the cube, so all fillings are drawings in one cube: upright ribbons over the points of
the row, the loops, which start upright over their feet, and the coupon.

## Main definitions

* `FieldTheoryResults.DGGPR.cubeLines`: upright ribbons in the middle plane of the cube.
* `FieldTheoryResults.DGGPR.cubeShrink`: the change of the abscissa of a shrinking.
* `FieldTheoryResults.DGGPR.loopRibbons`: the loops.

## Main results

* `FieldTheoryResults.DGGPR.figure_rowFilling_cube`, `FieldTheoryResults.DGGPR.fst_shrunkFigure`: the figures.
* `FieldTheoryResults.DGGPR.sep_shrunkFigure_low`: below `877/3000` it is upright ribbons.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function DGGPR
open DGGPR.StateSpace DGGPR.Spanning
open DefectTQFT.HandlebodyModel (layer layer_pos cubeToSpace cubeToSpace_xinv
  contDiff_cubeToSpace hasFDerivAt_cubeToSpace injective_cubeToSpace footAbscissa footLabel)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {s : Shrink} {C : Type u}

/-! ### The shrinking in the cube -/

variable (g s) in
/-- The change of the abscissa of the cube of a shrinking. -/
def cubeShrink (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Handlebody.xinv g (s.extend ((3 * g + 6) * p.1 - 3 / 2)), p.2)

theorem contDiff_cubeShrink : ContDiff ℝ ∞ (cubeShrink g s) :=
  (((s.contDiff_extend.comp (by fun_prop)).add contDiff_const).div_const _).prodMk contDiff_snd

theorem cubeShrink_xinv (q : ℝ) (w : ℝ × ℝ) :
    cubeShrink g s (Handlebody.xinv g q, w) = (Handlebody.xinv g (s.extend q), w) := by
  rw [cubeShrink, xinv_left_inverse]

theorem extend_id (q : ℝ) : Shrink.id.extend q = q := by
  simp [Shrink.extend]

/-- The chart of a shrunk row is the unshrunk one after the change of the abscissa. -/
theorem rowChart_eq_comp : rowChart g s = rowChart g Shrink.id ∘ cubeShrink g s :=
  funext fun p => congrArg (Handlebody.ofSpace g) (by
    simp [rowMap, bentMap, cubeShrink, rowOffset, extend_id, xinv_left_inverse])

/-- Below the bend and near the middle plane the unshrunk bend is flat. -/
theorem rowMap_id_eventuallyEq {p : ℝ × ℝ × ℝ} (hy : p.2.1 = 1 / 2) (ht : p.2.2 < 9 / 10) :
    rowMap g Shrink.id =ᶠ[𝓝 p] cubeToSpace g := by
  filter_upwards [rowMap_eventuallyEq (g := g) (s := Shrink.id) hy ht] with q hq
  rw [hq, extend_id]

/-- On upright vectors the change of the abscissa does nothing. -/
theorem fderiv_cubeShrink (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (cubeShrink g s) p (0, v) = (0, v) := by
  have hx : HasFDerivAt (fun p : ℝ × ℝ × ℝ => s.extend ((3 * (g : ℝ) + 6) * p.1 - 3 / 2)) _ p :=
    (s.contDiff_extend.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (3 * (g : ℝ) + 6)).sub_const (3 / 2))
  have H : HasFDerivAt (cubeShrink g s) _ p :=
    ((hx.add_const (3 / 2 : ℝ)).mul_const (3 * (g : ℝ) + 6)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [Handlebody.xinv, div_eq_mul_inv])
      |>.prodMk (hasFDerivAt_snd (p := p))
  rw [H.fderiv]
  simp

/-- The change of the abscissa goes from the domain of a shrunk bend to the unshrunk one. -/
theorem cubeShrink_mem_rowNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ rowNhd g s) :
    cubeShrink g s p ∈ rowNhd g Shrink.id := by
  obtain ⟨⟨⟨⟨hx, hy⟩, ht⟩, hw⟩, hs⟩ := hp
  have hg := Nat.cast_nonneg (α := ℝ) g
  have hG : (0 : ℝ) < 3 * g + 6 := by positivity
  refine ⟨⟨⟨⟨?_, hy⟩, ht⟩, hw⟩, ?_⟩
  · refine Handlebody.xinv_mem g ?_ ?_
    · rw [← s.extend_of_le_abs (q := -(3 / 2)) (by norm_num)]
      exact s.strictMono_extend (by nlinarith [hx.1])
    · rw [← s.extend_of_le_abs (q := 3 * (g : ℝ) + 9 / 2) (le_abs.2 (Or.inl (by linarith)))]
      exact s.strictMono_extend (by nlinarith [hx.2])
  · show rowMap g Shrink.id (cubeShrink g s p) ∈ Handlebody.openSolid g
    rwa [show rowMap g Shrink.id (cubeShrink g s p) = rowMap g s p by
      simp [rowMap, bentMap, cubeShrink, rowOffset, extend_id, xinv_left_inverse]]

/-! ### Upright ribbons and loops -/

variable (g) in
/-- Upright ribbons in the middle plane of the cube over the abscissae of a list, at the heights
that `T` gives to an abscissa. -/
def cubeLines (l : List (ℝ × C × Bool)) (T : ℝ → Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ a ∈ l, ∃ t ∈ T a.1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ((Handlebody.xinv g a.1, 1 / 2, t), (0, 0, x * outward a.2.2), (0, -y, w), a.2.1)}

theorem cubeLines_append (l l' : List (ℝ × C × Bool)) (T : ℝ → Set ℝ) :
    cubeLines g (l ++ l') T = cubeLines g l T ∪ cubeLines g l' T := by
  ext z
  simp only [cubeLines, List.mem_append, or_and_right, exists_or, mem_ofPred_eq, mem_union]

theorem cubeLines_congr {l : List (ℝ × C × Bool)} {T T' : ℝ → Set ℝ}
    (h : ∀ a ∈ l, T a.1 = T' a.1) : cubeLines g l T = cubeLines g l T' := by
  refine Set.ext fun z => exists_congr fun a => and_congr_right fun ha => ?_
  rw [h a ha]

/-- The abscissae of the points of a row, with the entries. -/
def rowLegs (s : Shrink) (row : List (C × Bool)) : List (ℝ × C × Bool) :=
  List.ofFn fun i : Fin row.length => ((rowSpot s row.length i).1, row.get i)

/-- The abscissae of the feet of the loops, with the ends. -/
def footLegs (X : Fin (g + 1) → C) : List (ℝ × C × Bool) :=
  (List.range (2 * (g + 1))).map fun n => (footAbscissa n, footLabel X n)

theorem fillingLegs_eq (row : List (C × Bool)) (X : Fin (g + 1) → C) :
    fillingLegs g s row X = rowLegs s row ++ footLegs X :=
  rfl

variable (g) in
/-- The loops in the cube. -/
def loopRibbons (X : Fin (g + 1) → C) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (Handlebody.loopStrand g i t, (-a) • deriv (Handlebody.loopStrand g i) t,
      b • ((0, -1, 0) : ℝ × ℝ × ℝ) + c • deriv (Handlebody.loopStrand g i) t, X i)}

/-- The loops stay to the right of the segment for marks. -/
theorem exists_of_mem_loopRibbons {X : Fin (g + 1) → C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ loopRibbons g X) :
    ∃ q ≥ (31 / 20 : ℝ), z.1.1 = Handlebody.xinv g q ∧ z.1.2.1 = 1 / 2 ∧
      z.1.2.2 ≤ 43 / 50 := by
  obtain ⟨i, t, ht, a, -, b, -, c, rfl⟩ := hz
  refine ⟨Handlebody.loopPlace g i t, ?_, rfl, rfl, ?_⟩
  · linarith [(Handlebody.loopPlace_mem g i t).1, Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · simp only [Handlebody.loopStrand, Handlebody.loopHeight]
    linarith [Real.sin_le_one (Real.pi * t)]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {row : List (C × Bool)} {X : Fin (g + 1) → C} {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)}

/-- **The ribbons of a shrunk filling in the unshrunk cube.** -/
theorem fst_shrunkFigure :
    ((rowCubeFigure g row X φ).map (cubeShrink g s)).1 =
      cubeLines g (rowLegs s row) (fun _ => Ico (1 / 6 : ℝ) 1) ∪ loopRibbons g X := by
  have hrow : ∀ (i : Fin row.length) (t : ℝ), cubeShrink g s (Handlebody.rowStrand g row.length i t)
      = (Handlebody.xinv g (rowSpot s row.length i).1, 1 / 2, 1 / 6 + 5 / 6 * t) := fun i t => by
    rw [Handlebody.rowStrand, cubeShrink_xinv, s.extend_of_abs_le (abs_rowPlace_lt _ i).le]
    rfl
  have hloop : ∀ (i : Fin (g + 1)) (t : ℝ),
      cubeShrink g s =ᶠ[𝓝 (Handlebody.loopStrand g i t)] id := fun i t => by
    have hc : Continuous fun p : ℝ × ℝ × ℝ => (3 * (g : ℝ) + 6) * p.1 - 3 / 2 := by fun_prop
    have h0 : 11 / 10 < (3 * (g : ℝ) + 6) * (Handlebody.loopStrand g i t).1 - 3 / 2 := by
      rw [Handlebody.loopStrand, xinv_left_inverse]
      linarith [(Handlebody.loopPlace_mem g i t).1, Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h0] with p hp
    rw [cubeShrink, s.extend_of_le_abs (le_abs.2 (Or.inl (le_of_lt hp)))]
    refine Prod.ext ?_ rfl
    simp only [id, Handlebody.xinv]
    field_simp
    ring
  ext z
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    rcases mem_rowCubeFigure.1 hz₀ with ⟨i, t, ht, a, ha, b, hb, c, rfl⟩ |
      ⟨i, t, ht, a, ha, b, hb, c, rfl⟩
    · refine Or.inl ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, 1 / 6 + 5 / 6 * t,
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, a * (5 / 6), by positivity, b, hb, c * (5 / 6),
        ?_⟩
      simp only [map_add, map_smul, hrow, fderiv_cubeShrink]
      simp [mul_right_comm]
    · refine Or.inr ⟨i, t, ht, a, ha, b, hb, c, ?_⟩
      simp only [(hloop i t).eq_of_nhds, (hloop i t).fderiv_eq, fderiv_id]
      rfl
  · rintro (⟨_, hl, u, hu, x, hx, y, hy, w, rfl⟩ | ⟨i, t, ht, a, ha, b, hb, c, rfl⟩)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      refine ⟨_, mem_rowCubeFigure.2 (Or.inl ⟨i, 6 / 5 * (u - 1 / 6),
        ⟨by linarith [hu.1], by linarith [hu.2]⟩, x * (6 / 5), by positivity, y, hy, w * (6 / 5),
        rfl⟩), ?_⟩
      simp only [map_add, map_smul, hrow, fderiv_cubeShrink]
      simp
      ring_nf
      trivial
    · refine ⟨_, mem_rowCubeFigure.2 (Or.inr ⟨i, t, ht, a, ha, b, hb, c, rfl⟩), ?_⟩
      simp only [(hloop i t).eq_of_nhds, (hloop i t).fderiv_eq, fderiv_id]
      rfl

/-- **The figure of a filling through the chart of the unshrunk bend.** -/
theorem figure_rowFilling_cube : (rowFilling g s row X φ).graph.figure =
    Figure.image (𝓡∂ (2 + 1)) (rowChart g Shrink.id)
      ((rowCubeFigure g row X φ).map (cubeShrink g s)) := by
  rw [figure_rowFilling, figureImage_map (fun z hz => ?_)
    (contDiff_cubeShrink.differentiable (by simp)), ← rowChart_eq_comp]
  refine ((contMDiffOn_rowChart g Shrink.id).contMDiffAt
    ((isOpen_rowNhd g Shrink.id).mem_nhds (cubeShrink_mem_rowNhd
      ((mem_rowNhd_of_mem_rowCubeFigure s).1 z hz)))).mdifferentiableAt (by simp)

/-- **Low down a filling is upright ribbons over the ends on its coupon.** -/
theorem sep_shrunkFigure_low :
    {z ∈ ((rowCubeFigure g row X φ).map (cubeShrink g s)).1 | z.1.2.2 < 877 / 3000} =
      cubeLines g (fillingLegs g s row X) fun _ => Ico (1 / 6 : ℝ) (877 / 3000) := by
  set F := (rowCubeFigure g row X φ).map (cubeShrink g s) with hF
  set D := fderiv ℝ (cubeToSpace g) (0 : ℝ × ℝ × ℝ) with hD
  have hl := layer_pos
  have hG : (3 * (g : ℝ) + 6) ≠ 0 := by positivity
  have hinj : Function.Injective D := fun v w h => by
    rw [hD, (hasFDerivAt_cubeToSpace g 0).fderiv] at h
    simp [hl.ne', hG] at h
    exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
  -- below the bend the unshrunk bend moves a point and its vectors by the flat map
  set P : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C →
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
    fun z => (cubeToSpace g z.1, D z.2.1, D z.2.2.1, z.2.2.2) with hP
  have hPinj : Function.Injective P := fun z z' h => by
    simp only [hP, Prod.mk.injEq] at h
    exact Prod.ext (injective_cubeToSpace g h.1) (Prod.ext (hinj h.2.1)
      (Prod.ext (hinj h.2.2.1) h.2.2.2))
  have hflat : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1.2.1 = 1 / 2 →
      z.1.2.2 < 9 / 10 → (rowMap g Shrink.id z.1, fderiv ℝ (rowMap g Shrink.id) z.1 z.2.1,
        fderiv ℝ (rowMap g Shrink.id) z.1 z.2.2.1, z.2.2.2) = P z := fun z hy ht => by
    have e := rowMap_id_eventuallyEq (g := g) hy ht
    simp only [hP, hD, e.eq_of_nhds, e.fderiv_eq, (hasFDerivAt_cubeToSpace g _).fderiv]
  have hline : ∀ z ∈ cubeLines g (fillingLegs g s row X) fun _ => Ico (1 / 6 : ℝ) (877 / 3000),
      P z ∈ straightPoints (fillingLegs g s row X) (Ico (-2) (-(1246 / 1000))) := by
    rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨a, ha, 6 * t - 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, 6 * x, by positivity,
      layer * y, mul_pos hl hy, 6 * w, ?_⟩
    simp only [hP, hD, cubeToSpace_xinv, (hasFDerivAt_cubeToSpace g _).fderiv]
    simp [mul_assoc]
  have hmap : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      z ∈ straightPoints (fillingLegs g s row X) (Ico (-2) (-(1246 / 1000))) ↔
        (∃ z' ∈ F.1, P z' = z ∧ z'.1.2.2 < 877 / 3000) := fun z => by
    rw [← mem_rowFigure_low (φ := φ), show (rowCubeFigure g row X φ).map (rowMap g s) =
      F.map (rowMap g Shrink.id) by
        rw [hF, Figure.map_map (contDiff_cubeShrink.differentiable (by simp))
          ((contDiff_rowMap g Shrink.id).differentiable (by simp))]
        congr 1
        funext p
        simp [rowMap, bentMap, cubeShrink, rowOffset, extend_id, xinv_left_inverse]]
    have hmid : ∀ z' ∈ F.1, z'.1.2.1 = 1 / 2 := fun z' hz' => by
      rcases fst_shrunkFigure.subset hz' with ⟨a, -, t, -, x, -, y, -, w, rfl⟩ | hz'
      · rfl
      · obtain ⟨q, -, -, e, -⟩ := exists_of_mem_loopRibbons hz'
        exact e
    have hlow : ∀ z' ∈ F.1, (rowMap g Shrink.id z'.1).2.1 < -(1246 / 1000) ↔
        z'.1.2.2 < 877 / 3000 := fun z' hz' => by
      rcases lt_or_ge z'.1.2.2 (9 / 10) with h | h
      · rw [rowMap_of_le g _ (hmid z' hz') h.le]
        constructor <;> intro <;> linarith
      · have hbend : 12 / 5 ≤ Handlebody.bendAlong z'.1.2.2 := by
          have h0 : 0 ≤ Handlebody.bendShare z'.1.2.2 := Real.smoothTransition.nonneg _
          have h1 : Handlebody.bendShare z'.1.2.2 ≤ 1 := Real.smoothTransition.le_one _
          rw [Handlebody.bendAlong]
          nlinarith
        refine iff_of_false (fun h' => ?_) (by linarith)
        simp [rowMap, bentMap, Handlebody.bendMap, rowOffset, hmid z' hz'] at h'
        linarith
    constructor
    · rintro ⟨⟨z', hz', rfl⟩, hz⟩
      have h := (hlow z' hz').1 hz
      exact ⟨z', hz', (hflat z' (hmid z' hz') (by linarith)).symm, h⟩
    · rintro ⟨z', hz', rfl, h⟩
      have e := hflat z' (hmid z' hz') (by linarith)
      refine ⟨⟨z', hz', e⟩, ?_⟩
      rw [← e]
      exact (hlow z' hz').2 h
  refine Set.ext fun z => ⟨fun ⟨hz, h⟩ => ?_, fun hz => ?_⟩
  · obtain ⟨a, ha, o, ho, x, hx, y, hy, w, e⟩ := (hmap (P z)).2 ⟨z, hz, rfl, h⟩
    refine ⟨a, ha, (o + 3) / 6, ⟨by linarith [ho.1], by linarith [ho.2]⟩, x / 6, by positivity,
      y / layer, div_pos hy hl, w / 6, hPinj (e.trans ?_)⟩
    simp only [hP, hD, cubeToSpace_xinv, (hasFDerivAt_cubeToSpace g _).fderiv]
    simp
    field_simp
    ring_nf
    simp
  · obtain ⟨z', hz', e, h⟩ := (hmap _).1 (hline z hz)
    obtain rfl := hPinj e
    exact ⟨hz', h⟩

end FieldTheoryResults.DGGPR

end
