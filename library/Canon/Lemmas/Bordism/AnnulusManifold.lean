import Canon.Lemmas.Bordism.UnitSquareOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The annulus as a surface with quadrant charts

The annulus `S¹ × [0, 1]`, with the circle `ℝ / ℤ`, as a surface with quadrant charts: the angle
is read in an interval of length one on the positive half-line and the radial coordinate in the
charts of `[0, 1]`, so that the changes of charts are locally affine.  The annulus has no
corners; its boundary consists of the two circles `{u = 0}` and `{u = 1}`.  As a `⟨2⟩`-manifold
its face `∂₀` is empty and its face `∂₁` is the whole boundary.

* `WindowAnnulus.Ann`, `WindowAnnulus.isManifold`: the annulus and its smooth structure.
* `WindowAnnulus.janichStructure`, `WindowAnnulus.orientation`: its faces and its orientation.
* `WindowAnnulus.componentHomeomorph`: every component of its boundary is a circle.
* `WindowAnnulus.ncard_setOf_component`: its boundary has exactly two components.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff

noncomputable section

namespace WindowAnnulus

/-- The annulus `S¹ × [0, 1]`, as a type of its own so that it can carry quadrant charts; the
circle is `ℝ / ℤ`. -/
def Ann : Type := UnitAddCircle × unitInterval

/-- The product topology of the annulus. -/
instance : TopologicalSpace Ann := inferInstanceAs (TopologicalSpace (UnitAddCircle × unitInterval))

/-- The annulus is compact. -/
instance : CompactSpace Ann := inferInstanceAs (CompactSpace (UnitAddCircle × unitInterval))

/-- The annulus is Hausdorff. -/
instance : T2Space Ann := inferInstanceAs (T2Space (UnitAddCircle × unitInterval))

/-- The annulus is second countable. -/
instance : SecondCountableTopology Ann :=
  inferInstanceAs (SecondCountableTopology (UnitAddCircle × unitInterval))

/-- The point `(z, u)` of the annulus. -/
def pt (z : UnitAddCircle) (u : unitInterval) : Ann := (z, u)

/-- The angle coordinate of a point of the annulus. -/
def ac (p : Ann) : UnitAddCircle := Prod.fst (α := UnitAddCircle) (β := unitInterval) p

/-- The radial coordinate of a point of the annulus. -/
def rc (p : Ann) : unitInterval := Prod.snd (α := UnitAddCircle) (β := unitInterval) p

/-- Two points of the annulus with the same coordinates are equal. -/
theorem ext_coord {p q : Ann} (ha : ac p = ac q) (hr : (rc p : ℝ) = rc q) : p = q :=
  Prod.ext (α := UnitAddCircle) (β := unitInterval) ha (Subtype.ext hr)

/-- The open half-line `(0, ∞)` as an open piece of the closed half-line `[0, ∞)`. -/
def posHalf : OpenPartialHomeomorph ℝ (EuclideanHalfSpace 1) where
  toFun x := ⟨WithLp.toLp 2 fun _ => max x 0, le_max_right _ _⟩
  invFun y := y.1 0
  source := Ioi 0
  target := {y | 0 < y.1 0}
  map_source' x hx := by
    show 0 < max x 0
    exact lt_max_of_lt_left hx
  map_target' y hy := hy
  left_inv' x hx := by
    show max x 0 = x
    exact max_eq_left (le_of_lt hx)
  right_inv' y hy := by
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    show max (y.1 0) 0 = y.1 0
    exact max_eq_left (le_of_lt hy)
  open_source := isOpen_Ioi
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_id.max continuous_const)) _).continuousOn
  continuousOn_invFun := ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousOn

/-- The base point of the angle chart at `z`: the chart at `z` is the inverse of the quotient
map on the interval `(base z, base z + 1)`, where `base z` is `1` for `z ≠ 0` and `3/2` for
`z = 0`. -/
def base (z : UnitAddCircle) : ℝ := open Classical in if z = 0 then 3 / 2 else 1

/-- The base point of an angle chart is positive. -/
theorem base_pos (z : UnitAddCircle) : 0 < base z := by
  unfold base
  split_ifs <;> norm_num

/-- The class of `3/2` in `ℝ / ℤ` is not `0`. -/
theorem coe_three_halves_ne_zero : ((3 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (2 * n : ℤ) = 3 := by
    have : (2 : ℝ) * n = 3 := by
      rw [zsmul_eq_mul, mul_one] at hn
      linarith
    exact_mod_cast this
  omega

/-- A point of the circle is not the class of the base point of its chart. -/
theorem ne_coe_base (z : UnitAddCircle) : z ≠ (base z : UnitAddCircle) := by
  unfold base
  split_ifs with h
  · rw [h]
    exact coe_three_halves_ne_zero.symm
  · intro h'
    apply h
    rw [h']
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨1, by simp⟩

/-- The angle of `w` read in the interval `[a, a + 1)`. -/
def angle (a : ℝ) (w : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 a w : ℝ)

/-- The angle read in `[a, a + 1)` lies in that interval. -/
theorem angle_mem (a : ℝ) (w : UnitAddCircle) : angle a w ∈ Ico a (a + 1) :=
  (AddCircle.equivIco 1 a w).2

/-- The class of the angle of `w` is `w`. -/
theorem coe_angle (a : ℝ) (w : UnitAddCircle) : ((angle a w : ℝ) : UnitAddCircle) = w :=
  AddCircle.coe_equivIco

/-- The angle of the class of a point of `[a, a + 1)` is that point. -/
theorem angle_coe {a x : ℝ} (hx : x ∈ Ico a (a + 1)) : angle a (x : UnitAddCircle) = x := by
  unfold angle
  rw [AddCircle.equivIco_coe_eq hx]

/-- Away from the class of `a` the angle read in `[a, a + 1)` lies in the open interval. -/
theorem angle_mem_Ioo {a : ℝ} {w : UnitAddCircle} (hw : w ≠ (a : UnitAddCircle)) :
    angle a w ∈ Ioo a (a + 1) := by
  refine ⟨lt_of_le_of_ne (angle_mem a w).1 fun h => hw ?_, (angle_mem a w).2⟩
  rw [← coe_angle a w, ← h]

/-- The angle chart on the complement of the class of `a`, read in the half-line. -/
def angleChart (a : ℝ) : OpenPartialHomeomorph UnitAddCircle (EuclideanHalfSpace 1) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm.trans posHalf

/-- For `a > 0` the angle chart is defined off the class of `a`. -/
theorem angleChart_source {a : ℝ} (ha : 0 < a) :
    (angleChart a).source = {(a : UnitAddCircle)}ᶜ := by
  ext w
  simp only [angleChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    AddCircle.openPartialHomeomorphCoe_target, mem_inter_iff, mem_compl_iff, mem_singleton_iff,
    mem_preimage, and_iff_left_iff_imp]
  intro _
  show (0 : ℝ) < angle a w
  exact lt_of_lt_of_le ha (angle_mem a w).1

/-- The value of an angle chart: the angle. -/
theorem angleChart_apply {a : ℝ} (ha : 0 < a) (w : UnitAddCircle) :
    (angleChart a w).1 0 = angle a w := by
  show max (angle a w) 0 = angle a w
  exact max_eq_left (le_of_lt (lt_of_lt_of_le ha (angle_mem a w).1))

/-- The inverse of an angle chart: the class of the coordinate. -/
theorem angleChart_symm_apply (a : ℝ) (y : EuclideanHalfSpace 1) :
    (angleChart a).symm y = ((y.1 0 : ℝ) : UnitAddCircle) := rfl

/-- The chart of the annulus at `p`: the angle chart at the angle of `p` times the chart of
`[0, 1]` at the radial coordinate of `p`, read in the quadrant. -/
def chart (p : Ann) : OpenPartialHomeomorph Ann (EuclideanQuadrant 2) :=
  ((angleChart (base (ac p))).prod (chartAt (EuclideanHalfSpace 1) (rc p))).trans
    quadEquiv.toOpenPartialHomeomorph

/-- The annulus is charted on the quadrant. -/
instance : ChartedSpace (EuclideanQuadrant 2) Ann where
  atlas := range chart
  chartAt := chart
  mem_chart_source p := ⟨⟨by
    rw [angleChart_source (base_pos _)]
    exact ne_coe_base _, mem_chart_source _ (rc p)⟩, trivial⟩
  chart_mem_atlas p := ⟨p, rfl⟩

/-- The source of the chart of the annulus at `x`. -/
theorem mem_chart_source_iff (x q : Ann) :
    q ∈ (chartAt (EuclideanQuadrant 2) x).source ↔
      ac q ≠ (base (ac x) : UnitAddCircle) ∧
        rc q ∈ (chartAt (EuclideanHalfSpace 1) (rc x)).source := by
  show q ∈ (chart x).source ↔ _
  simp only [chart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  rw [angleChart_source (base_pos _)]
  exact Iff.rfl

/-- A point in the source of the chart of `[0, 1]` at `u` has chart coordinate below `1`. -/
theorem chartCoord_lt_one_of_mem_source {u v : unitInterval}
    (hv : v ∈ (chartAt (EuclideanHalfSpace 1) u).source) : chartCoord u v < 1 := by
  rw [Icc_chartedSpaceChartAt] at hv
  unfold chartCoord
  split_ifs with h
  · rw [if_pos h] at hv
    exact hv
  · rw [if_neg h] at hv
    have : (0 : ℝ) < v := hv
    linarith

/-- The chart of the annulus at `x`, extended to `ℝ²`, sends `p` to
`(angle (base (ac x)) (ac p), chartCoord (rc x) (rc p))`. -/
theorem extend_chartAt_apply (x p : Ann) :
    (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) p =
      WithLp.toLp 2 ![angle (base (ac x)) (ac p), chartCoord (rc x) (rc p)] := by
  ext i
  fin_cases i
  · show ((angleChart (base (ac x))) (ac p)).1 0 = _
    exact angleChart_apply (base_pos _) _
  · show ((chartAt (EuclideanHalfSpace 1) (rc x)) (rc p)).1 0 = _
    rw [Icc_chartedSpaceChartAt]
    simp only [chartCoord]
    split_ifs <;> simp [IccLeftChart_apply, IccRightChart_apply]

/-- On the quadrant, below height `1`, the inverse of the extended chart at `x` is the class of
the first coordinate and `chartCoord` in the second. -/
theorem extend_chartAt_symm_apply (x : Ann) (w : EuclideanSpace ℝ (Fin 2)) (h0 : 0 ≤ w 0)
    (h1 : 0 ≤ w 1) (h1' : w 1 ≤ 1) :
    ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)).symm w =
      pt (w 0 : UnitAddCircle) ⟨chartCoord (rc x) (w 1), by
          unfold chartCoord; split_ifs <;> constructor <;> linarith⟩ := by
  refine ext_coord ?_ ?_
  · show (angleChart (base (ac x))).symm
      (⟨WithLp.toLp 2 fun _ => ((modelWithCornersEuclideanQuadrant 2).symm w).1 0,
        ((modelWithCornersEuclideanQuadrant 2).symm w).2 0⟩ : EuclideanHalfSpace 1) = _
    rw [angleChart_symm_apply]
    simp [pt, ac, modelWithCornersEuclideanQuadrant, h0]
  · show (((chartAt (EuclideanHalfSpace 1) (rc x)).symm
      (⟨WithLp.toLp 2 fun _ => ((modelWithCornersEuclideanQuadrant 2).symm w).1 1,
        ((modelWithCornersEuclideanQuadrant 2).symm w).2 1⟩ : EuclideanHalfSpace 1)
      : unitInterval) : ℝ) = _
    rw [Icc_chartedSpaceChartAt]
    simp only [chartCoord]
    split_ifs <;> simp only [rc, pt] <;>
      simp [IccLeftChart_symm_apply, IccRightChart_symm_apply, modelWithCornersEuclideanQuadrant,
        h1, h1']

/-- The diagonal of the change of chart from the chart at `x` to the chart at `x₀`: the angle
is translated, the radial coordinate is kept or reversed. -/
def transitionSigns (x₀ x : Ann) : Fin 2 → ℝ :=
  ![1, ((chartSign (rc x₀) * chartSign (rc x) : ℝˣ) : ℝ)]

/-- Near the image of a point `q` of both chart domains, within the quadrant, the change of
chart from the chart at `x` to the chart at `x₀` is an affine map with linear part
`diagonalMap (transitionSigns x₀ x)`. -/
theorem transition_eventuallyEq (x₀ x q : Ann)
    (hq : q ∈ (chartAt (EuclideanQuadrant 2) x).source)
    (hq₀ : q ∈ (chartAt (EuclideanQuadrant 2) x₀).source) :
    ((chartAt (EuclideanQuadrant 2) x₀).extend (modelWithCornersEuclideanQuadrant 2) ∘
      ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)).symm)
      =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 2)]
        ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) q)]
      fun w => diagonalMap (transitionSigns x₀ x) w + WithLp.toLp 2
        ![angle (base (ac x₀)) (ac q) - angle (base (ac x)) (ac q),
          chartCoord (rc x₀) (chartCoord (rc x) 0)] := by
  have hr : range (modelWithCornersEuclideanQuadrant 2) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  set a := base (ac x) with ha
  set a₀ := base (ac x₀) with ha₀
  set c := angle a₀ (ac q) - angle a (ac q) with hc
  have hθ₀ : angle a₀ (ac q) ∈ Ioo a₀ (a₀ + 1) :=
    angle_mem_Ioo ((mem_chart_source_iff x₀ q).1 hq₀).1
  have hcz : ((c : ℝ) : UnitAddCircle) = 0 := by
    rw [hc, AddCircle.coe_sub, coe_angle, coe_angle, sub_self]
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | a₀ < w 0 + c ∧ w 0 + c < a₀ + 1 ∧
      w 1 < 1} :=
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).add continuous_const)).inter
      ((isOpen_lt ((PiLp.continuous_apply 2 _ 0).add continuous_const) continuous_const).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const))
  have hz : (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) q ∈
      {w : EuclideanSpace ℝ (Fin 2) | a₀ < w 0 + c ∧ w 0 + c < a₀ + 1 ∧ w 1 < 1} := by
    rw [extend_chartAt_apply]
    refine ⟨?_, ?_, chartCoord_lt_one_of_mem_source ((mem_chart_source_iff x q).1 hq).2⟩
    · show a₀ < angle a (ac q) + c
      rw [hc, add_sub_cancel]
      exact hθ₀.1
    · show angle a (ac q) + c < a₀ + 1
      rw [hc, add_sub_cancel]
      exact hθ₀.2
  filter_upwards [inter_mem_nhdsWithin (range (modelWithCornersEuclideanQuadrant 2))
    (hopen.mem_nhds hz), self_mem_nhdsWithin] with w hw hwr
  rw [hr] at hwr
  simp only [Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1) hw.2.2.2.le, extend_chartAt_apply,
    diagonalMap_apply]
  have hang : angle a₀ ((w 0 : ℝ) : UnitAddCircle) = w 0 + c := by
    have h1 : ((w 0 : ℝ) : UnitAddCircle) = ((w 0 + c : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_add, hcz, add_zero]
    rw [h1]
    exact angle_coe ⟨hw.2.1.le, hw.2.2.1⟩
  ext i
  fin_cases i
  · simp only [ac, pt]
    simp [transitionSigns]
    exact hang
  · simp only [rc, pt]
    simp [transitionSigns]
    rw [chartCoord_chartCoord, Units.val_mul]
    rfl

/-- The annulus is a smooth manifold with corners: its changes of charts are locally affine. -/
instance isManifold : IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ Ann := by
  refine isManifold_of_contDiffOn (modelWithCornersEuclideanQuadrant 2) ∞ Ann ?_
  rintro _ _ ⟨x, rfl⟩ ⟨x₀, rfl⟩
  rintro w ⟨⟨hw1, hw2⟩, hw3⟩
  set q : Ann := (chart x).symm ((modelWithCornersEuclideanQuadrant 2).symm w) with hqdef
  have hqx : q ∈ (chartAt (EuclideanQuadrant 2) x).source := (chart x).map_target hw1
  have hqx₀ : q ∈ (chartAt (EuclideanQuadrant 2) x₀).source := hw2
  have hwq : (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) q =
      w := by
    show (modelWithCornersEuclideanQuadrant 2) ((chart x) q) = w
    rw [hqdef, (chart x).right_inv hw1]
    exact (modelWithCornersEuclideanQuadrant 2).right_inv hw3
  have hev := transition_eventuallyEq x₀ x q hqx hqx₀
  rw [hwq] at hev
  have haff : ContDiffWithinAt ℝ ∞ (fun w => diagonalMap (transitionSigns x₀ x) w +
      WithLp.toLp 2 ![angle (base (ac x₀)) (ac q) - angle (base (ac x)) (ac q),
        chartCoord (rc x₀) (chartCoord (rc x) 0)])
      ((modelWithCornersEuclideanQuadrant 2).symm ⁻¹' ((chart x).symm.trans (chart x₀)).source ∩
        range (modelWithCornersEuclideanQuadrant 2)) w :=
    ((diagonalMap (transitionSigns x₀ x)).contDiff.add contDiff_const).contDiffWithinAt
  exact haff.congr_of_eventuallyEq (hev.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (hev.self_of_nhdsWithin hw3)

/-- The angle coordinate of a chart of the annulus at its own point is positive. -/
theorem chart_self_zero_pos (p : Ann) : 0 < (chart p p).1 0 := by
  have h : (chart p p).1 0 = angle (base (ac p)) (ac p) := angleChart_apply (base_pos _) _
  rw [h]
  exact lt_of_lt_of_le (base_pos _) (angle_mem _ _).1

/-- The corner index of a point of the annulus is `1` on the two boundary circles and `0`
elsewhere: the annulus has no corners. -/
theorem cornerIndex_eq (p : Ann) :
    cornerIndex (m := 2) p = if rc p = 0 ∨ rc p = 1 then 1 else 0 := by
  change (Finset.univ.filter fun i : Fin 2 => (chart p p).1 i = 0).card = _
  rw [Finset.card_filter, Fin.sum_univ_two]
  have e1 : (chart p p).1 1 = (chartAt (EuclideanHalfSpace 1) (rc p) (rc p)).1 0 := rfl
  rw [if_neg (chart_self_zero_pos p).ne', e1, zero_add]
  simp only [chartAt_unitInterval_self_eq_zero]

/-- The circle `{u = a}` of the annulus. -/
def circ (a : unitInterval) : Set Ann := {p | rc p = a}

/-- The boundary of the annulus is the union of its two boundary circles. -/
theorem boundary_eq :
    (modelWithCornersEuclideanQuadrant 2).boundary Ann = circ 0 ∪ circ 1 := by
  ext x
  have hI : (modelWithCornersEuclideanQuadrant 2).IsInteriorPoint x ↔ ∀ i, 0 < (chart x x).1 i := by
    rw [ModelWithCorners.IsInteriorPoint]
    change (chart x x).1 ∈ interior (range (Subtype.val : EuclideanQuadrant 2 → _)) ↔ _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    exact Iff.rfl
  have e1 : (chart x x).1 1 = (chartAt (EuclideanHalfSpace 1) (rc x) (rc x)).1 0 := rfl
  change (modelWithCornersEuclideanQuadrant 2).IsBoundaryPoint x ↔ _
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hI,
    Fin.forall_fin_two, e1, chartAt_unitInterval_self_pos]
  simp only [circ, mem_union, mem_ofPred_eq, chart_self_zero_pos x, true_and]


/-- The angle coordinate is continuous. -/
theorem continuous_ac : Continuous ac :=
  continuous_fst (X := UnitAddCircle) (Y := unitInterval)

/-- The radial coordinate is continuous. -/
theorem continuous_rc : Continuous fun y : Ann => (rc y : ℝ) :=
  continuous_subtype_val.comp (continuous_snd (X := UnitAddCircle) (Y := unitInterval))

/-- A boundary circle is closed. -/
theorem isClosed_circ (a : unitInterval) : IsClosed (circ a) :=
  isClosed_eq (continuous_snd (X := UnitAddCircle) (Y := unitInterval)) continuous_const

/-- A boundary circle is connected: it is the image of the circle. -/
theorem isPreconnected_circ (a : unitInterval) : IsPreconnected (circ a) := by
  have h : circ a = (fun z : UnitAddCircle => pt z a) '' univ := by
    ext p
    constructor
    · intro hp
      exact ⟨ac p, trivial, ext_coord rfl (congrArg Subtype.val hp.symm)⟩
    · rintro ⟨z, -, rfl⟩
      rfl
  rw [h]
  exact isPreconnected_univ.image _
    (Continuous.prodMk continuous_id continuous_const).continuousOn

/-- The two boundary circles are disjoint. -/
theorem disjoint_circ : Disjoint (circ 0) (circ 1) := disjoint_left.2 fun x h h' => by
  have : (0 : unitInterval) = 1 := (h : rc x = 0).symm.trans h'
  exact absurd (congrArg Subtype.val this) (by norm_num)

/-- The points of corner index `1` are the points of the two boundary circles. -/
theorem setOf_cornerIndex_eq_one :
    {y : Ann | cornerIndex (m := 2) y = 1} = circ 0 ∪ circ 1 := by
  ext y
  rw [mem_ofPred_eq, cornerIndex_eq]
  split_ifs with h
  · simpa [circ] using h
  · simpa [circ] using h

/-- The connected component of a point of a boundary circle in the union of the two boundary
circles is that circle. -/
theorem connectedComponentIn_circ {a : unitInterval} (ha : a = 0 ∨ a = 1) {x : Ann}
    (hx : x ∈ circ a) : connectedComponentIn (circ 0 ∪ circ 1) x = circ a := by
  have hsub : circ a ⊆ circ 0 ∪ circ 1 := by
    rcases ha with rfl | rfl
    exacts [subset_union_left, subset_union_right]
  apply Subset.antisymm
  · intro y hy
    by_contra hya
    have hKim := (isPreconnected_connectedComponentIn (F := circ 0 ∪ circ 1) (x := x)).image
      (fun y : Ann => (rc y : ℝ)) continuous_rc.continuousOn
    have hy' : y ∈ circ 0 ∪ circ 1 := connectedComponentIn_subset _ _ hy
    have h1 : (rc x : ℝ) ∈ (fun y : Ann => (rc y : ℝ)) ''
        connectedComponentIn (circ 0 ∪ circ 1) x := ⟨x, mem_connectedComponentIn (hsub hx), rfl⟩
    have h2 : (rc y : ℝ) ∈ (fun y : Ann => (rc y : ℝ)) ''
        connectedComponentIn (circ 0 ∪ circ 1) x := ⟨y, hy, rfl⟩
    have hhalf : (1 / 2 : ℝ) ∈ (fun y : Ann => (rc y : ℝ)) ''
        connectedComponentIn (circ 0 ∪ circ 1) x := by
      rcases ha with rfl | rfl
      · have hy1 : rc y = 1 := hy'.resolve_left hya
        have hx0 : rc x = 0 := hx
        refine hKim.Icc_subset h1 h2 ⟨?_, ?_⟩
        · rw [hx0]; norm_num
        · rw [hy1]; norm_num
      · have hy0 : rc y = 0 := hy'.resolve_right hya
        have hx1 : rc x = 1 := hx
        refine hKim.Icc_subset h2 h1 ⟨?_, ?_⟩
        · rw [hy0]; norm_num
        · rw [hx1]; norm_num
    obtain ⟨z, hz, hz2⟩ := hhalf
    have hz3 : (rc z : ℝ) = 1 / 2 := hz2
    rcases connectedComponentIn_subset _ _ hz with h | h
    · rw [show rc z = 0 from h] at hz3
      norm_num at hz3
    · rw [show rc z = 1 from h] at hz3
      norm_num at hz3
  · exact (isPreconnected_circ a).subset_connectedComponentIn hx hsub

/-- The connected faces of the annulus are its two boundary circles. -/
theorem connectedFaces_eq : connectedFaces (m := 2) Ann = {circ 0, circ 1} := by
  unfold connectedFaces
  rw [setOf_cornerIndex_eq_one]
  ext F
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ circ 0 ∪ circ 1 := by
      rw [← setOf_cornerIndex_eq_one]
      exact hx
    rcases hx' with h | h
    · rw [connectedComponentIn_circ (Or.inl rfl) h, (isClosed_circ 0).closure_eq]
      exact Or.inl rfl
    · rw [connectedComponentIn_circ (Or.inr rfl) h, (isClosed_circ 1).closure_eq]
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · have h : pt 0 0 ∈ circ 0 := rfl
      have h' : pt 0 0 ∈ {y : Ann | cornerIndex (m := 2) y = 1} := by
        rw [setOf_cornerIndex_eq_one]
        exact Or.inl h
      exact ⟨pt 0 0, h', by
        rw [connectedComponentIn_circ (Or.inl rfl) h, (isClosed_circ 0).closure_eq]⟩
    · have h : pt 0 1 ∈ circ 1 := rfl
      have h' : pt 0 1 ∈ {y : Ann | cornerIndex (m := 2) y = 1} := by
        rw [setOf_cornerIndex_eq_one]
        exact Or.inr h
      exact ⟨pt 0 1, h', by
        rw [connectedComponentIn_circ (Or.inr rfl) h, (isClosed_circ 1).closure_eq]⟩

/-- The number of boundary circles through a point of the annulus is its corner index. -/
theorem encard_circ (x : Ann) :
    {F ∈ ({circ 0, circ 1} : Set (Set Ann)) | x ∈ F}.encard = cornerIndex (m := 2) x := by
  rw [cornerIndex_eq]
  have h01 : (0 : unitInterval) ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num at this
  by_cases h0 : rc x = 0
  · have : {F ∈ ({circ 0, circ 1} : Set (Set Ann)) | x ∈ F} = {circ 0} := by
      ext F
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd ((h0.symm.trans (hx : rc x = 1))) h01
      · rintro rfl
        exact ⟨Or.inl rfl, h0⟩
    rw [this, encard_singleton, if_pos (Or.inl h0)]
    rfl
  · by_cases h1 : rc x = 1
    · have : {F ∈ ({circ 0, circ 1} : Set (Set Ann)) | x ∈ F} = {circ 1} := by
        ext F
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · exact absurd hx h0
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, h1⟩
      rw [this, encard_singleton, if_pos (Or.inr h1)]
      rfl
    · have : {F ∈ ({circ 0, circ 1} : Set (Set Ann)) | x ∈ F} = ∅ := by
        ext F
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
          iff_false]
        rintro ⟨rfl | rfl, hx⟩
        exacts [h0 hx, h1 hx]
      rw [this, encard_empty, if_neg (by tauto)]
      rfl

/-- The annulus as a `⟨2⟩`-manifold: the face `∂₀` is empty and the face `∂₁` is the whole
boundary, the two circles `{u = 0}` and `{u = 1}`. -/
def janichStructure : JanichStructure (m := 2) Ann 2 :=
  JanichStructure.ofNotSubsetInter ![∅, circ 0 ∪ circ 1]
    (fun x => by rw [connectedFaces_eq, encard_circ x])
    (fun i => by
      fin_cases i
      · exact ⟨∅, empty_subset _, pairwiseDisjoint_empty, sUnion_empty.symm⟩
      · refine ⟨{circ 0, circ 1}, ?_, ?_, (sUnion_pair _ _).symm⟩
        · rw [connectedFaces_eq]
        · exact pairwise_pair.2 fun _ => ⟨disjoint_circ, disjoint_circ.symm⟩)
    (by
      rw [boundary_eq]
      ext x
      simp [Fin.exists_fin_two])
    (fun i j hij F hF hsub => by
      rw [connectedFaces_eq] at hF
      have hne : F.Nonempty := by
        rcases hF with rfl | rfl
        · exact ⟨pt 0 0, rfl⟩
        · exact ⟨pt 0 1, rfl⟩
      obtain ⟨y, hy⟩ := hne
      have := hsub hy
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact this.1
      · exact this.2
      · exact absurd rfl hij)

/-- The derivative of the change of chart from the chart at `x` to the chart at `x₀`, at the
image of a point `x` of the domain of the chart at `x₀`, is
`diagonalMap (transitionSigns x₀ x)`. -/
theorem fderivWithin_transition (x₀ x : Ann)
    (hx : x ∈ (chartAt (EuclideanQuadrant 2) x₀).source) :
    fderivWithin ℝ
        ((chartAt (EuclideanQuadrant 2) x₀).extend (modelWithCornersEuclideanQuadrant 2) ∘
          ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)).symm)
        (range (modelWithCornersEuclideanQuadrant 2))
        ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x) =
      diagonalMap (transitionSigns x₀ x) := by
  have hc := transition_eventuallyEq x₀ x x (mem_chart_source _ x) hx
  have hf : HasFDerivWithinAt (fun w => diagonalMap (transitionSigns x₀ x) w + WithLp.toLp 2
        ![angle (base (ac x₀)) (ac x) - angle (base (ac x)) (ac x),
          chartCoord (rc x₀) (chartCoord (rc x) 0)])
      (diagonalMap (transitionSigns x₀ x)) (range (modelWithCornersEuclideanQuadrant 2))
      ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x) :=
    ((diagonalMap (transitionSigns x₀ x)).hasFDerivAt.add_const _).hasFDerivWithinAt
  exact (hf.congr_of_eventuallyEq hc (hc.eq_of_nhdsWithin (mem_range_self _))).fderivWithin
    ((modelWithCornersEuclideanQuadrant 2).uniqueDiffOn _ (mem_range_self _))

/-- The change-of-chart derivative of the annulus is an involution (its entries are `1`
and `±1`). -/
theorem diagonalMap_transitionSigns_involutive (x₀ x : Ann) (w : EuclideanSpace ℝ (Fin 2)) :
    diagonalMap (transitionSigns x₀ x) (diagonalMap (transitionSigns x₀ x) w) = w := by
  rw [diagonalMap_apply, diagonalMap_apply]
  ext i
  fin_cases i
  · simp [transitionSigns]
  · simp only [transitionSigns, Units.val_mul]
    simp
    rw [← mul_assoc, ← mul_assoc]
    linear_combination (w 1) * ((chartSign (rc x) : ℝ) * (chartSign (rc x) : ℝ)) *
      (chartSign_mul_self (rc x₀)) + (w 1) * (chartSign_mul_self (rc x))

/-- The signs of the chart of the annulus at `x`: `1` on the angle, `-1` on the radial
coordinate where it is `1`. -/
def chartSigns (x : Ann) : Fin 2 → ℝˣ := ![1, chartSign (rc x)]

/-- The standard orientation of the annulus: at every point `(∂/∂θ, ∂/∂u)` is positive. In the
chart at `x` these vectors read `e₀`, `± e₁` (a sign `-1` where the radial coordinate of `x` is
`1`), so the orientation at `x` is that of the basis `(e₀, ± e₁)`. -/
def orientation : TangentOrientation (modelWithCornersEuclideanQuadrant 2) Ann 2 where
  toFun x := (stdBasis.unitsSMul (chartSigns x)).orientation
  exists_frame x₀ := by
    set T := trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (modelWithCornersEuclideanQuadrant 2)) x₀
    have hB : T.baseSet = (chartAt (EuclideanQuadrant 2) x₀).source := rfl
    refine ⟨T.baseSet, hB ▸ (chartAt (EuclideanQuadrant 2) x₀).open_source.mem_nhds
      (mem_chart_source _ x₀), fun i x => ⟨x, T.symm x (stdBasis i)⟩, fun i => ?_,
      decide (0 < (((∏ i, chartSigns x₀ i)⁻¹ : ℝˣ) : ℝ)), fun x hx => ?_⟩
    · refine (T.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx => T.mem_target.2 hx).congr
        fun x hx => (T.mk_symm hx (stdBasis i))
    · have hD := fderivWithin_transition x₀ x (hB ▸ hx)
      have hsymm : ∀ w, T.symm x w = diagonalMap (transitionSigns x₀ x) w := by
        intro w
        have h2 : (T ⟨x, diagonalMap (transitionSigns x₀ x) w⟩).2 = w := by
          rw [TangentBundle.trivializationAt_apply]
          rw [show fderivWithin ℝ _ _ _ = diagonalMap (transitionSigns x₀ x) from hD]
          exact diagonalMap_transitionSigns_involutive x₀ x w
        conv_lhs => rw [← h2]
        exact T.symm_apply_apply_mk hx _
      let b : Module.Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) x) :=
        stdBasis.map (T.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv
      have hb : ∀ i, b i = diagonalMap (transitionSigns x₀ x) (stdBasis i) := fun i => by
        show (T.continuousLinearEquivAt ℝ x hx).symm (stdBasis i) = _
        rw [congrFun (T.symm_continuousLinearEquivAt_eq (R := ℝ) hx) _, T.symmL_apply, hsymm]
        all_goals exact hx
      refine ⟨b, fun i => ⟨rfl, by rw [hb]; exact (hsymm _).symm⟩, ?_⟩
      let c : Module.Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) x) :=
        stdBasis.unitsSMul (chartSigns x)
      have hbc : b = c.unitsSMul (chartSigns x₀) := by
        refine Module.Basis.eq_of_apply_eq fun i => ?_
        rw [hb, Module.Basis.unitsSMul_apply]
        show (diagonalMap (transitionSigns x₀ x) (stdBasis i) : EuclideanSpace ℝ (Fin 2)) =
          chartSigns x₀ i • (stdBasis.unitsSMul (chartSigns x) i)
        rw [Module.Basis.unitsSMul_apply, diagonalMap_apply]
        ext j
        fin_cases i <;> fin_cases j <;>
          simp [stdBasis, transitionSigns, chartSigns, smul_smul, Units.smul_def]
      change b.orientation = c.orientation ↔ _
      rw [hbc, Module.Basis.orientation_unitsSMul, units_smul_eq_self_iff, decide_eq_true_iff]

/-- On the boundary `{u = 0} ∪ {u = 1}` of the annulus, the side of a point: `true` on the
circle `{u = 0}`, `false` on the circle `{u = 1}`. -/
def side (p : janichStructure.face 1) : Bool := decide ((rc p.1 : ℝ) < 1 / 2)

/-- A point of the boundary of the annulus has `u = 0` or `u = 1`. -/
theorem rc_eq_zero_or_one (p : janichStructure.face 1) : rc p.1 = 0 ∨ rc p.1 = 1 := p.2

/-- The side map (`true` on `{u = 0}`, `false` on `{u = 1}`) is continuous. -/
theorem continuous_side : Continuous side := by
  have hs : Continuous fun p : janichStructure.face 1 => (rc p.1 : ℝ) :=
    continuous_rc.comp continuous_subtype_val
  rw [continuous_discrete_rng]
  intro v
  have h1 : side ⁻¹' {true} = {p | (rc p.1 : ℝ) < 1 / 2} := by
    ext p
    simp [side]
  have h2 : side ⁻¹' {false} = {p | 1 / 2 < (rc p.1 : ℝ)} := by
    ext p
    simp only [side, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt,
      mem_ofPred_eq]
    rcases rc_eq_zero_or_one p with h | h <;> rw [h] <;> norm_num
  cases v
  · rw [h2]
    exact isOpen_lt continuous_const hs
  · rw [h1]
    exact isOpen_lt hs continuous_const

/-! ### The boundary circles -/

/-- The point of angle `z` on the boundary circle `{u = 0}`. -/
def innerPt (z : UnitAddCircle) : janichStructure.face 1 := ⟨pt z 0, Or.inl rfl⟩

/-- The point of angle `z` on the boundary circle `{u = 1}`. -/
def outerPt (z : UnitAddCircle) : janichStructure.face 1 := ⟨pt z 1, Or.inr rfl⟩

/-- A boundary point with `u = 0` is a point `innerPt z`. -/
theorem eq_innerPt (x : janichStructure.face 1) (h : rc x.1 = 0) : x = innerPt (ac x.1) :=
  Subtype.ext (ext_coord rfl (by rw [h]; rfl))

/-- A boundary point with `u = 1` is a point `outerPt z`. -/
theorem eq_outerPt (x : janichStructure.face 1) (h : rc x.1 = 1) : x = outerPt (ac x.1) :=
  Subtype.ext (ext_coord rfl (by rw [h]; rfl))

/-- The points of the boundary with the same radial coordinate as `x` form the connected
component of `x` in the boundary. -/
theorem connectedComponent_eq (x : janichStructure.face 1) :
    connectedComponent x = {y | rc y.1 = rc x.1} := by
  apply Subset.antisymm
  · intro y hy
    have hs : side y = side x := by
      have := congrArg continuous_side.connectedComponentsLift
        (ConnectedComponents.coe_eq_coe'.2 hy)
      simpa [Continuous.connectedComponentsLift_apply_coe] using this
    rcases rc_eq_zero_or_one x with hx | hx <;> rcases rc_eq_zero_or_one y with hy' | hy'
    · exact hy'.trans hx.symm
    · simp [side, hx, hy'] at hs
      norm_num at hs
    · simp [side, hx, hy'] at hs
      norm_num at hs
    · exact hy'.trans hx.symm
  · intro y hy
    have hc : Continuous fun z : UnitAddCircle =>
        (⟨pt z (rc x.1), x.2⟩ : janichStructure.face 1) :=
      Continuous.subtype_mk (Continuous.prodMk continuous_id continuous_const) _
    have hpre := isPreconnected_range hc
    have hx' : x ∈ range fun z : UnitAddCircle =>
        (⟨pt z (rc x.1), x.2⟩ : janichStructure.face 1) := ⟨ac x.1, rfl⟩
    have hy' : y ∈ range fun z : UnitAddCircle =>
        (⟨pt z (rc x.1), x.2⟩ : janichStructure.face 1) :=
      ⟨ac y.1, Subtype.ext (ext_coord rfl (congrArg Subtype.val (Eq.symm hy)))⟩
    exact hpre.subset_connectedComponent hx' hy'

/-- Two boundary points lie in the same component exactly when they have the same radial
coordinate. -/
theorem mk_eq_mk_iff (x y : janichStructure.face 1) :
    (ConnectedComponents.mk x : ConnectedComponents (janichStructure.face 1)) = .mk y ↔
      rc x.1 = rc y.1 := by
  rw [show (ConnectedComponents.mk x : ConnectedComponents (janichStructure.face 1)) = .mk y ↔
    x ∈ connectedComponent y from ConnectedComponents.coe_eq_coe', connectedComponent_eq]
  exact Iff.rfl

/-- The point of angle `z` on the boundary circle through `x`. -/
def circlePt (x : janichStructure.face 1) (z : UnitAddCircle) : janichStructure.face 1 :=
  ⟨pt z (rc x.1), x.2⟩

/-- The points of the boundary circle through `x` lie in the connected component of `x`. -/
theorem circlePt_mem (x : janichStructure.face 1) (z : UnitAddCircle) :
    circlePt x z ∈ connectedComponent x := by
  rw [connectedComponent_eq]
  rfl

/-- The parametrisation of the boundary circle through `x` is continuous. -/
theorem continuous_circlePt (x : janichStructure.face 1) : Continuous (circlePt x) :=
  Continuous.subtype_mk (Continuous.prodMk continuous_id continuous_const) _

/-- Every connected component of the boundary of the annulus is a circle. -/
def componentHomeomorph (x : janichStructure.face 1) : connectedComponent x ≃ₜ Circle :=
  (Homeomorph.trans
    { toFun := fun y : connectedComponent x => ac y.1.1
      invFun := fun z => ⟨circlePt x z, circlePt_mem x z⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (ext_coord rfl (by
        have hy : y.1 ∈ {y : janichStructure.face 1 | rc y.1 = rc x.1} := by
          rw [← connectedComponent_eq]
          exact y.2
        exact congrArg Subtype.val (Eq.symm hy))))
      right_inv := fun z => rfl
      continuous_toFun := continuous_ac.comp
        (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := (continuous_circlePt x).subtype_mk _ }
    (AddCircle.homeomorphCircle one_ne_zero))

/-- The boundary of the annulus has exactly two connected components, that of `innerPt 0` and
that of `outerPt 0`: the number of components with a property `P` is the number of these two
that have it. -/
theorem ncard_setOf_component (P : ConnectedComponents (janichStructure.face 1) → Prop)
    {p q : Prop} [Decidable p] [Decidable q] (hp : P (.mk (innerPt 0)) ↔ p)
    (hq : P (.mk (outerPt 0)) ↔ q) :
    {c | P c}.ncard = (if p then 1 else 0) + (if q then 1 else 0) := by
  have hne : (ConnectedComponents.mk (innerPt 0) :
      ConnectedComponents (janichStructure.face 1)) ≠ .mk (outerPt 0) := by
    rw [Ne, mk_eq_mk_iff]
    intro h
    have h' : ((0 : unitInterval) : ℝ) = (1 : unitInterval) := congrArg Subtype.val h
    norm_num at h'
  have hall : ∀ c : ConnectedComponents (janichStructure.face 1),
      c = .mk (innerPt 0) ∨ c = .mk (outerPt 0) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases rc_eq_zero_or_one x with h | h
    · exact Or.inl ((mk_eq_mk_iff _ _).2 h)
    · exact Or.inr ((mk_eq_mk_iff _ _).2 h)
  by_cases h0 : P (.mk (innerPt 0)) <;> by_cases h1 : P (.mk (outerPt 0))
  · have : {c | P c} = {ConnectedComponents.mk (innerPt 0), .mk (outerPt 0)} := by
      ext c
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun _ => hall c, fun h => by rcases h with rfl | rfl <;> assumption⟩
    rw [this, ncard_pair hne, if_pos (hp.1 h0), if_pos (hq.1 h1)]
  · have : {c | P c} = {ConnectedComponents.mk (innerPt 0)} := by
      ext c
      simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h => (hall c).resolve_right fun e => h1 (e ▸ h), fun h => h ▸ h0⟩
    rw [this, ncard_singleton, if_pos (hp.1 h0), if_neg (mt hq.2 h1)]
  · have : {c | P c} = {ConnectedComponents.mk (outerPt 0)} := by
      ext c
      simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h => (hall c).resolve_left fun e => h0 (e ▸ h), fun h => h ▸ h1⟩
    rw [this, ncard_singleton, if_neg (mt hp.2 h0), if_pos (hq.1 h1)]
  · have : {c | P c} = ∅ := by
      ext c
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      rcases hall c with e | e
      · exact h0 (e ▸ h)
      · exact h1 (e ▸ h)
    rw [this, ncard_empty, if_neg (mt hp.2 h0), if_neg (mt hq.2 h1)]

end WindowAnnulus
