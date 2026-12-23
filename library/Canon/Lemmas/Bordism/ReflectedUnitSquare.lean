/-
The reflection of the coloured unit square in its horizontal midline.
-/
import Canon.Lemmas.Bordism.AnnulusEnds
import Canon.Lemmas.Bordism.ColouredUnitSquareOpposite

/-!
# The reflection of the unit square in its horizontal midline

The map `(s, t) ↦ (s, 1 - t)` of the unit square `[0, 1]²` is a diffeomorphism of
`⟨2⟩`-manifolds: it exchanges the lower and the upper edge, which form the face `∂₀`, and maps
the left and the right edge, which form the face `∂₁`, each to itself.  It carries the standard
orientation of the square to the opposite orientation, and it respects the colours of the left
and the right edge.

* `ColouredUnitSquare.reflectJanich`: the reflection, as a diffeomorphism of `⟨2⟩`-manifolds.
* `ColouredUnitSquare.isPreservedBy_neg_reflectSq`: it reverses the orientation.
* `ColouredUnitSquare.colouring_reflectSq`: a point of the coloured boundary and its image
  have the same colour.
-/

noncomputable section

namespace ColouredUnitSquare

open Set Topology Manifold SquareTwoBordism Filter ChartedSpace
open scoped ContDiff

/-- The reflection `(s, t) ↦ (s, 1 - t)` of the unit square in its horizontal midline. -/
def reflectSq (p : Sq) : Sq := pt (sc p) (unitInterval.symm (tc p))

/-- The reflection keeps the coordinate `s`. -/
theorem sc_reflectSq (p : Sq) : sc (reflectSq p) = sc p := rfl

/-- The reflection reverses the coordinate `t`. -/
theorem tc_reflectSq (p : Sq) : tc (reflectSq p) = unitInterval.symm (tc p) := rfl

/-- The reflection is an involution. -/
theorem reflectSq_reflectSq (p : Sq) : reflectSq (reflectSq p) = p :=
  Prod.ext (α := unitInterval) (β := unitInterval) rfl (unitInterval.symm_symm (tc p))

/-- The reflection is continuous. -/
theorem continuous_reflectSq : Continuous reflectSq :=
  (continuous_fst (X := unitInterval) (Y := unitInterval)).prodMk
    (unitInterval.continuous_symm.comp continuous_snd)

/-- The slope of the reflection along `t`, in the charts at `x` and at its image: the chart of
`[0, 1]` is reversed where the coordinate is `1`. -/
def reflectSlope (x : Sq) : ℝ :=
  ((chartSign (unitInterval.symm (tc x)) : ℝˣ) : ℝ) * (-1) * ((chartSign (tc x) : ℝˣ) : ℝ)

/-- Near the image of `x`, within the quadrant, the reflection reads in the charts at `x` and
at its image as an affine map with linear part `diagonalMap ![1, reflectSlope x]`. -/
theorem writtenInExtChartAt_reflectSq (x : Sq) :
    writtenInExtChartAt quadrant quadrant x reflectSq
      =ᶠ[𝓝[range quadrant] (extChartAt quadrant x x)]
      fun w => diagonalMap ![1, reflectSlope x] w +
        WithLp.toLp 2
          ![0, chartCoord (unitInterval.symm (tc x)) (-1 * chartCoord (tc x) 0 + 1)] := by
  have hr : range quadrant = {y : Plane | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  have hopen : IsOpen {w : Plane | w 0 < 1 ∧ w 1 < 1} :=
    (isOpen_lt ((PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt ((PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hz : (chartAt (EuclideanQuadrant 2) x).extend quadrant x ∈
      {w : Plane | w 0 < 1 ∧ w 1 < 1} := by
    rw [extend_chartAt_apply]
    exact ⟨chartCoord_self_lt_one _, chartCoord_self_lt_one _⟩
  filter_upwards [inter_mem_nhdsWithin (range quadrant) (hopen.mem_nhds hz),
    self_mem_nhdsWithin] with w hw hwr
  rw [hr] at hwr
  simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1) hw.2.1.le hw.2.2.le, extend_chartAt_apply,
    diagonalMap_apply]
  ext i
  fin_cases i
  · show chartCoord (sc x) (chartCoord (sc x) (w 0)) = 1 * w 0 + 0
    unfold chartCoord
    split_ifs <;> ring
  · show chartCoord (unitInterval.symm (tc x))
        ((unitInterval.symm ⟨chartCoord (tc x) (w 1), _⟩ : unitInterval) : ℝ) =
      reflectSlope x * w 1 +
        chartCoord (unitInterval.symm (tc x)) (-1 * chartCoord (tc x) 0 + 1)
    rw [unitInterval.coe_symm_eq, reflectSlope,
      show (1 : ℝ) - chartCoord (tc x) (w 1) = -1 * chartCoord (tc x) (w 1) + 1 by ring]
    exact WindowAnnulus.chartCoord_affine _ _ _ _ _

/-- The reflection of the unit square is smooth. -/
theorem contMDiff_reflectSq : ContMDiff quadrant quadrant ∞ reflectSq := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_reflectSq.continuousAt, ?_⟩
  have hev := writtenInExtChartAt_reflectSq x
  have haff : ContDiffWithinAt ℝ ∞ (fun w => diagonalMap ![1, reflectSlope x] w +
      WithLp.toLp 2
        ![0, chartCoord (unitInterval.symm (tc x)) (-1 * chartCoord (tc x) 0 + 1)])
      (range quadrant) (extChartAt quadrant x x) :=
    ((diagonalMap ![1, reflectSlope x]).contDiff.add contDiff_const).contDiffWithinAt
  exact haff.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_range_self _))

/-- The reflection of the unit square in its horizontal midline, a diffeomorphism that is its
own inverse. -/
def reflectDiffeomorph : Diffeomorph quadrant quadrant Sq Sq ∞ where
  toFun := reflectSq
  invFun := reflectSq
  left_inv := reflectSq_reflectSq
  right_inv := reflectSq_reflectSq
  contMDiff_toFun := contMDiff_reflectSq
  contMDiff_invFun := contMDiff_reflectSq

/-- The derivative of the reflection, in the charts at `x` and at its image, is
`diagonalMap ![1, reflectSlope x]`. -/
theorem mfderiv_reflectSq (x : Sq) :
    (mfderiv quadrant quadrant reflectSq x : Plane →L[ℝ] Plane) =
      diagonalMap ![1, reflectSlope x] := by
  have hmd : MDifferentiableAt quadrant quadrant reflectSq x :=
    contMDiff_reflectSq.mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hc := writtenInExtChartAt_reflectSq x
  have hf : HasFDerivWithinAt (fun w => diagonalMap ![1, reflectSlope x] w +
        WithLp.toLp 2
          ![0, chartCoord (unitInterval.symm (tc x)) (-1 * chartCoord (tc x) 0 + 1)])
      (diagonalMap ![1, reflectSlope x]) (range quadrant) (extChartAt quadrant x x) :=
    ((diagonalMap ![1, reflectSlope x]).hasFDerivAt.add_const _).hasFDerivWithinAt
  exact (hf.congr_of_eventuallyEq hc (hc.eq_of_nhdsWithin (mem_range_self _))).fderivWithin
    (quadrant.uniqueDiffOn _ (mem_range_self _))

/-- The chart signs at the image of `x` and the slope of the reflection in the charts multiply
to the opposite of the chart signs at `x`. -/
theorem signs_reflectSq (x : Sq) :
    (((∏ i, chartSigns (reflectSq x) i)⁻¹ : ℝˣ) : ℝ) * reflectSlope x =
      -(((∏ i, chartSigns x i)⁻¹ : ℝˣ) : ℝ) := by
  simp only [Fin.prod_univ_two, chartSigns, reflectSlope, sc_reflectSq, tc_reflectSq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold chartSign
  split_ifs <;> simp

/-- The reflection of the unit square in its horizontal midline carries the standard
orientation to its opposite. -/
theorem isPreservedBy_neg_reflectSq : orientation.IsPreservedBy orientation.neg reflectSq := by
  intro x b b' hb
  let bb : Module.Basis (Fin 2) ℝ Plane := b
  let bb' : Module.Basis (Fin 2) ℝ Plane := b'
  let c : Module.Basis (Fin 2) ℝ Plane := stdBasis.unitsSMul (chartSigns x)
  let c' : Module.Basis (Fin 2) ℝ Plane := stdBasis.unitsSMul (chartSigns (reflectSq x))
  change bb.orientation = c.orientation ↔ bb'.orientation = -c'.orientation
  have hb' : ⇑bb' = fun i => diagonalMap ![1, reflectSlope x] (bb i) := funext fun i => by
    rw [← mfderiv_reflectSq x]
    exact hb i
  have hdet : c'.det bb' = -c.det bb := by
    show (stdBasis.unitsSMul (chartSigns (reflectSq x))).det bb' =
      -(stdBasis.unitsSMul (chartSigns x)).det bb
    rw [hb', Module.Basis.det_unitsSMul, Module.Basis.det_unitsSMul, AlternatingMap.smul_apply,
      AlternatingMap.smul_apply, WindowAnnulus.det_diagonalMap, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, signs_reflectSq, neg_mul]
  have hne : c'.det bb' ≠ 0 := (c'.isUnit_det bb').ne_zero
  have h1 : bb.orientation = c.orientation ↔ 0 < c.det bb := by
    rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos]
  have h2 : bb'.orientation = -c'.orientation ↔ ¬ 0 < c'.det bb' := by
    rw [← Module.Basis.orientation_ne_iff_eq_neg, ne_comm, Ne,
      Module.Basis.orientation_eq_iff_det_pos]
  rw [h1, h2, hdet]
  constructor
  · intro h h'
    linarith
  · intro h
    by_contra h'
    rw [hdet] at hne
    exact h (lt_of_le_of_ne (by linarith) (Ne.symm hne))

/-- The reflection maps each of the two faces of the square onto itself: it exchanges the
lower and the upper edge and keeps the left and the right edge. -/
theorem image_face_reflectSq (j : Fin 2) :
    reflectSq '' janichStructure.face j = janichStructure.face j := by
  have key : ∀ j : Fin 2, ∀ x ∈ janichStructure.face j,
      reflectSq x ∈ janichStructure.face j := by
    intro j
    fin_cases j
    · rintro x (hx | hx)
      · right
        show unitInterval.symm (tc x) = 1
        rw [show tc x = 0 from hx, unitInterval.symm_zero]
      · left
        show unitInterval.symm (tc x) = 0
        rw [show tc x = 1 from hx, unitInterval.symm_one]
    · intro x hx
      exact hx
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact key j x hx
  · intro hy
    exact ⟨reflectSq y, key j y hy, reflectSq_reflectSq y⟩

/-- The reflection of the unit square in its horizontal midline, a diffeomorphism of
`⟨2⟩`-manifolds: it exchanges the two edges of the face `∂₀` and maps each edge of the face
`∂₁` to itself. -/
def reflectJanich : JanichStructure.Diffeomorph janichStructure janichStructure where
  toDiffeomorph := reflectDiffeomorph
  image_face := image_face_reflectSq

/-- The reflection respects the colours of the unit square, with either orientation: a point
of the left or of the right edge and its image have the same colour. -/
theorem colouring_reflectSq {S : Type} (a b : S) (x : (square a b).faces.face 1)
    (y : (oppSquare a b).faces.face 1) (hxy : y.1 = reflectSq x.1) :
    (oppSquare a b).colouring (.mk y) = (square a b).colouring (.mk x) := by
  have hy : sc y.1 = sc x.1 := by
    rw [hxy]
    rfl
  rcases sc_eq_zero_or_one x with h | h
  · have ex : x = leftPt (tc x.1) :=
      Subtype.ext (Prod.ext (α := unitInterval) (β := unitInterval) h rfl)
    have ey : y = leftPt (tc y.1) :=
      Subtype.ext (Prod.ext (α := unitInterval) (β := unitInterval) (hy.trans h) rfl)
    rw [ex, ey]
    exact (colouring_left a b _).trans (colouring_left a b _).symm
  · have ex : x = rightPt (tc x.1) :=
      Subtype.ext (Prod.ext (α := unitInterval) (β := unitInterval) h rfl)
    have ey : y = rightPt (tc y.1) :=
      Subtype.ext (Prod.ext (α := unitInterval) (β := unitInterval) (hy.trans h) rfl)
    rw [ex, ey]
    exact (colouring_right a b _).trans (colouring_right a b _).symm

end ColouredUnitSquare
