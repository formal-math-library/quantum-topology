/-
The half turn of the annulus with two windows, which exchanges its two boundary circles.
-/
import Canon.Lemmas.Bordism.AnnulusEnds
import Canon.Lemmas.Bordism.ColouredUnitSquareOpposite
import Canon.Lemmas.Bordism.WindowAnnulus

/-!
# The half turn of the annulus

The map `(z, u) ↦ (-z, 1 - u)` of the annulus `S¹ × [0, 1]`, the half turn about an axis in the
plane of the annulus, is a diffeomorphism of `⟨2⟩`-manifolds that exchanges the two boundary
circles.  It reverses both the angle and the radial coordinate, so it preserves the standard
orientation.  It carries the colouring of `WindowAnnulus.annulus a b` to that of
`WindowAnnulus.annulus b a`.

* `WindowAnnulus.turnJanich`: the half turn, as a diffeomorphism of `⟨2⟩`-manifolds.
* `WindowAnnulus.isPreservedBy_turn`: it preserves the orientation.
* `WindowAnnulus.colouring_turn`: it exchanges the two colours.
-/

noncomputable section

namespace WindowAnnulus

open Set Topology Manifold SquareTwoBordism ColouredUnitSquare Filter ChartedSpace
open scoped ContDiff

/-- The half turn of the annulus about an axis in its plane: `(z, u) ↦ (-z, 1 - u)`. -/
def turn (p : Ann) : Ann := pt (-ac p) (unitInterval.symm (rc p))

/-- The half turn reverses the radial coordinate. -/
theorem rc_turn (p : Ann) : rc (turn p) = unitInterval.symm (rc p) := rfl

/-- The half turn is an involution. -/
theorem turn_turn (p : Ann) : turn (turn p) = p :=
  Prod.ext (α := UnitAddCircle) (β := unitInterval) (neg_neg (ac p))
    (unitInterval.symm_symm (rc p))

/-- The half turn is continuous. -/
theorem continuous_turn : Continuous turn :=
  (continuous_neg.comp continuous_fst).prodMk (unitInterval.continuous_symm.comp continuous_snd)

/-- The reversal of the unit interval is the affine map `t ↦ -t + 1`. -/
theorem coe_symm_eq_affine (t : unitInterval) :
    ((unitInterval.symm t : unitInterval) : ℝ) = -1 * t + 1 := by
  rw [unitInterval.coe_symm_eq]
  ring

/-- The slope of the half turn along the radial coordinate, in the charts at `x` and at its
image. -/
def turnSlope (x : Ann) : ℝ := vertSlope unitInterval.symm (-1) x

/-- Near the image of `x`, within the quadrant, the half turn reads in the charts at `x` and at
its image as an affine map with linear part `diagonalMap ![-1, turnSlope x]`. -/
theorem writtenInExtChartAt_turn (x : Ann) :
    writtenInExtChartAt quadrant quadrant x turn =ᶠ[𝓝[range quadrant] (extChartAt quadrant x x)]
      fun w => diagonalMap ![-1, turnSlope x] w +
        WithLp.toLp 2 ![angle (base (-ac x)) (-ac x) + angle (base (ac x)) (ac x),
          chartCoord (unitInterval.symm (rc x)) (-1 * chartCoord (rc x) 0 + 1)] := by
  have hr : range quadrant = {y : Plane | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  set a := base (ac x) with ha
  set a' := base (-ac x) with ha'
  set K := angle a' (-ac x) + angle a (ac x) with hK
  have hθ : angle a (ac x) ∈ Ioo a (a + 1) := angle_mem_Ioo (ne_coe_base (ac x))
  have hφ : angle a' (-ac x) ∈ Ioo a' (a' + 1) := angle_mem_Ioo (ne_coe_base (-ac x))
  have hK0 : ((K : ℝ) : UnitAddCircle) = 0 := by
    rw [hK, AddCircle.coe_add, coe_angle, coe_angle, neg_add_cancel]
  have hopen : IsOpen {w : Plane | (a < w 0 ∧ w 0 < a + 1) ∧ (a' < -w 0 + K ∧ -w 0 + K < a' + 1) ∧
      w 1 < 1} := by
    have c0 : Continuous fun w : Plane => w 0 := PiLp.continuous_apply 2 _ 0
    have c1 : Continuous fun w : Plane => w 1 := PiLp.continuous_apply 2 _ 1
    exact ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const)).inter
      (((isOpen_lt continuous_const (c0.neg.add continuous_const)).inter
        (isOpen_lt (c0.neg.add continuous_const) continuous_const)).inter
        (isOpen_lt c1 continuous_const))
  have hz : (chartAt (EuclideanQuadrant 2) x).extend quadrant x ∈
      {w : Plane | (a < w 0 ∧ w 0 < a + 1) ∧ (a' < -w 0 + K ∧ -w 0 + K < a' + 1) ∧ w 1 < 1} := by
    rw [extend_chartAt_apply]
    refine ⟨⟨hθ.1, hθ.2⟩, ⟨?_, ?_⟩, chartCoord_self_lt_one _⟩
    · show a' < -angle a (ac x) + K
      rw [hK]
      linarith [hφ.1]
    · show -angle a (ac x) + K < a' + 1
      rw [hK]
      linarith [hφ.2]
  filter_upwards [inter_mem_nhdsWithin (range quadrant) (hopen.mem_nhds hz),
    self_mem_nhdsWithin] with w hw hwr
  rw [hr] at hwr
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1) hw.2.2.2.le, extend_chartAt_apply,
    diagonalMap_apply]
  have hneg : -((w 0 : ℝ) : UnitAddCircle) = ((-w 0 + K : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, hK0, add_zero, AddCircle.coe_neg]
  ext i
  fin_cases i
  · show angle a' (-((w 0 : ℝ) : UnitAddCircle)) = -1 * w 0 + K
    rw [hneg, angle_coe ⟨hw.2.2.1.1.le, hw.2.2.1.2⟩]
    ring
  · show chartCoord (unitInterval.symm (rc x))
        ((unitInterval.symm ⟨chartCoord (rc x) (w 1), _⟩ : unitInterval) : ℝ) =
      turnSlope x * w 1 + chartCoord (unitInterval.symm (rc x)) (-1 * chartCoord (rc x) 0 + 1)
    rw [coe_symm_eq_affine, turnSlope, vertSlope]
    exact chartCoord_affine _ _ _ _ _


/-- The half turn of the annulus is smooth. -/
theorem contMDiff_turn : ContMDiff quadrant quadrant ∞ turn := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_turn.continuousAt, ?_⟩
  have hev := writtenInExtChartAt_turn x
  have haff : ContDiffWithinAt ℝ ∞ (fun w => diagonalMap ![-1, turnSlope x] w +
      WithLp.toLp 2 ![angle (base (-ac x)) (-ac x) + angle (base (ac x)) (ac x),
        chartCoord (unitInterval.symm (rc x)) (-1 * chartCoord (rc x) 0 + 1)])
      (range quadrant) (extChartAt quadrant x x) :=
    ((diagonalMap ![-1, turnSlope x]).contDiff.add contDiff_const).contDiffWithinAt
  exact haff.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_range_self _))

/-- The half turn of the annulus, a diffeomorphism that is its own inverse. -/
def turnDiffeomorph : Diffeomorph quadrant quadrant Ann Ann ∞ where
  toFun := turn
  invFun := turn
  left_inv := turn_turn
  right_inv := turn_turn
  contMDiff_toFun := contMDiff_turn
  contMDiff_invFun := contMDiff_turn

/-- The derivative of the half turn, in the charts at `x` and at its image, is
`diagonalMap ![-1, turnSlope x]`. -/
theorem mfderiv_turn (x : Ann) :
    (mfderiv quadrant quadrant turn x : Plane →L[ℝ] Plane) = diagonalMap ![-1, turnSlope x] := by
  have hmd : MDifferentiableAt quadrant quadrant turn x :=
    contMDiff_turn.mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hc := writtenInExtChartAt_turn x
  have hf : HasFDerivWithinAt (fun w => diagonalMap ![-1, turnSlope x] w +
        WithLp.toLp 2 ![angle (base (-ac x)) (-ac x) + angle (base (ac x)) (ac x),
          chartCoord (unitInterval.symm (rc x)) (-1 * chartCoord (rc x) 0 + 1)])
      (diagonalMap ![-1, turnSlope x]) (range quadrant) (extChartAt quadrant x x) :=
    ((diagonalMap ![-1, turnSlope x]).hasFDerivAt.add_const _).hasFDerivWithinAt
  exact (hf.congr_of_eventuallyEq hc (hc.eq_of_nhdsWithin (mem_range_self _))).fderivWithin
    (quadrant.uniqueDiffOn _ (mem_range_self _))

/-- The determinant of the images of two vectors under a diagonal map. -/
theorem det_diagonalMap_pair (d₀ d₁ : ℝ) (b : Fin 2 → Plane) :
    stdBasis.det (fun i => diagonalMap ![d₀, d₁] (b i)) = d₀ * d₁ * stdBasis.det b := by
  rw [det_stdBasis, det_stdBasis]
  simp only [diagonalMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The half turn of the annulus preserves its orientation: it reverses both the angle and the
radial coordinate. -/
theorem isPreservedBy_turn : orientation.IsPreservedBy orientation turn := by
  intro x b b' hb
  let bb : Module.Basis (Fin 2) ℝ Plane := b
  let bb' : Module.Basis (Fin 2) ℝ Plane := b'
  change bb.orientation = (stdBasis.unitsSMul (chartSigns x)).orientation ↔
    bb'.orientation = (stdBasis.unitsSMul (chartSigns (turn x))).orientation
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, eq_comm,
    Module.Basis.orientation_eq_iff_det_pos]
  have hb' : ⇑bb' = fun i => diagonalMap ![-1, turnSlope x] (bb i) :=
    funext fun i => by
      rw [← mfderiv_turn x]
      exact hb i
  have hs : (((∏ i, chartSigns (turn x) i)⁻¹ : ℝˣ) : ℝ) * turnSlope x =
      (((∏ i, chartSigns x i)⁻¹ : ℝˣ) : ℝ) * (-1) :=
    signs_vert unitInterval.symm (-1) x
  rw [hb', Module.Basis.det_unitsSMul, Module.Basis.det_unitsSMul, AlternatingMap.smul_apply,
    AlternatingMap.smul_apply, det_diagonalMap_pair, smul_eq_mul, smul_eq_mul]
  have e : (((∏ i, chartSigns (turn x) i)⁻¹ : ℝˣ) : ℝ) * (-1 * turnSlope x * stdBasis.det ⇑bb) =
      (((∏ i, chartSigns x i)⁻¹ : ℝˣ) : ℝ) * stdBasis.det ⇑bb := by
    linear_combination (-stdBasis.det ⇑bb) * hs
  rw [e]


/-- The half turn maps each of the two faces of the annulus onto itself: the face `∂₀` is empty
and the two circles of the face `∂₁` are exchanged. -/
theorem image_face_turn (j : Fin 2) :
    turn '' janichStructure.face j = janichStructure.face j := by
  have key : ∀ j : Fin 2, ∀ x ∈ janichStructure.face j, turn x ∈ janichStructure.face j := by
    intro j
    fin_cases j
    · intro x hx
      exact hx.elim
    · rintro x (hx | hx)
      · right
        show unitInterval.symm (rc x) = 1
        rw [show rc x = 0 from hx, unitInterval.symm_zero]
      · left
        show unitInterval.symm (rc x) = 0
        rw [show rc x = 1 from hx, unitInterval.symm_one]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact key j x hx
  · intro hy
    exact ⟨turn y, key j y hy, turn_turn y⟩

/-- The half turn of the annulus, a diffeomorphism of `⟨2⟩`-manifolds: it exchanges the two
circles of the face `∂₁`. -/
def turnJanich : JanichStructure.Diffeomorph janichStructure janichStructure where
  toDiffeomorph := turnDiffeomorph
  image_face := image_face_turn

/-- The half turn carries the colouring of the annulus with the colours `a` and `b` to the
colouring of the annulus with the colours `b` and `a`: a boundary point and its image have the
same colour. -/
theorem colouring_turn {S : Type} (a b : S) (x : (annulus a b).faces.face 1)
    (y : (annulus b a).faces.face 1) (hxy : y.1 = turn x.1) :
    (annulus b a).colouring (.mk y) = (annulus a b).colouring (.mk x) := by
  have hy : rc y.1 = unitInterval.symm (rc x.1) := by
    rw [hxy]
    rfl
  rcases rc_eq_zero_or_one x with h | h
  · rw [colouring_of_rc_eq_zero a b x h,
      colouring_of_rc_eq_one b a y (by rw [hy, h, unitInterval.symm_zero])]
  · rw [colouring_of_rc_eq_one a b x h,
      colouring_of_rc_eq_zero b a y (by rw [hy, h, unitInterval.symm_one])]

end WindowAnnulus
