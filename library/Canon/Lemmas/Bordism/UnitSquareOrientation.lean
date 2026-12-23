import Canon.Lemmas.Bordism.UnitSquare
import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The standard orientation of the unit square

The unit square `[0, 1]²` of `Canon.Lemmas.Bordism.UnitSquare` is a `⟨2⟩`-manifold whose charts at
the points with a coordinate `1` reverse that coordinate.  This file computes its charts and
their transition maps, and builds the standard orientation of the square, in which
`(∂/∂s, ∂/∂t)` is a positive basis at every point, together with the continuous map that tells
the two components `{s = 0}` and `{s = 1}` of the face `∂₁` apart.

* `ColouredUnitSquare.orientation`: the standard orientation of the square.
* `ColouredUnitSquare.side`, `ColouredUnitSquare.continuous_side`: the side of a point of `∂₁`.
-/

noncomputable section

namespace ColouredUnitSquare

open Set Topology Manifold SquareTwoBordism Filter
open scoped ContDiff

/-- The chart of `[0, 1]` at `u`, read on real numbers: `r ↦ r` if `u < 1`, `r ↦ 1 - r` if
`u = 1`. It is its own inverse on `[0, 1]`. -/
def chartCoord (u : unitInterval) (r : ℝ) : ℝ := if (u : ℝ) < 1 then r else 1 - r

/-- The sign of the chart of `[0, 1]` at `u`: `1` if `u < 1`, `-1` if `u = 1`. -/
def chartSign (u : unitInterval) : ℝˣ := if (u : ℝ) < 1 then 1 else -1

/-- The chart of the square at `x`, extended to `ℝ²`, sends `p` to
`(chartCoord (s x) (s p), chartCoord (t x) (t p))`. -/
theorem extend_chartAt_apply (x p : Sq) :
    (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) p =
      WithLp.toLp 2 ![chartCoord (sc x) (sc p), chartCoord (tc x) (tc p)] := by
  ext i
  fin_cases i
  · show ((chartAt (EuclideanHalfSpace 1) (sc x)) (sc p)).1 0 = _
    rw [Icc_chartedSpaceChartAt]
    simp only [chartCoord]
    split_ifs <;> simp [IccLeftChart_apply, IccRightChart_apply]
  · show ((chartAt (EuclideanHalfSpace 1) (tc x)) (tc p)).1 0 = _
    rw [Icc_chartedSpaceChartAt]
    simp only [chartCoord]
    split_ifs <;> simp [IccLeftChart_apply, IccRightChart_apply]

/-- On `[0, 1]²` the inverse of the extended chart at `x` is `chartCoord` in each coordinate. -/
theorem extend_chartAt_symm_apply (x : Sq) (w : EuclideanSpace ℝ (Fin 2)) (h0 : 0 ≤ w 0)
    (h1 : 0 ≤ w 1) (h0' : w 0 ≤ 1) (h1' : w 1 ≤ 1) :
    ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)).symm w =
      pt ⟨chartCoord (sc x) (w 0), by unfold chartCoord; split_ifs <;> constructor <;> linarith⟩
        ⟨chartCoord (tc x) (w 1), by
          unfold chartCoord; split_ifs <;> constructor <;> linarith⟩ := by
  refine ext_coord ?_ ?_
  · show (((chartAt (EuclideanHalfSpace 1) (sc x)).symm
      (⟨WithLp.toLp 2 fun _ => ((modelWithCornersEuclideanQuadrant 2).symm w).1 0,
        ((modelWithCornersEuclideanQuadrant 2).symm w).2 0⟩ : EuclideanHalfSpace 1)
      : unitInterval) : ℝ) = _
    rw [Icc_chartedSpaceChartAt]
    simp only [chartCoord]
    split_ifs <;> simp only [sc, pt] <;>
      simp [IccLeftChart_symm_apply, IccRightChart_symm_apply, modelWithCornersEuclideanQuadrant,
        h0, h0']
  · show (((chartAt (EuclideanHalfSpace 1) (tc x)).symm
      (⟨WithLp.toLp 2 fun _ => ((modelWithCornersEuclideanQuadrant 2).symm w).1 1,
        ((modelWithCornersEuclideanQuadrant 2).symm w).2 1⟩ : EuclideanHalfSpace 1)
      : unitInterval) : ℝ) = _
    rw [Icc_chartedSpaceChartAt]
    simp only [chartCoord]
    split_ifs <;> simp only [tc, pt] <;>
      simp [IccLeftChart_symm_apply, IccRightChart_symm_apply, modelWithCornersEuclideanQuadrant,
        h1, h1']

/-- A change of chart of `[0, 1]` is affine with slope the product of the two signs. -/
theorem chartCoord_chartCoord (a b : unitInterval) (r : ℝ) :
    chartCoord a (chartCoord b r) =
      ((chartSign a * chartSign b : ℝˣ) : ℝ) * r + chartCoord a (chartCoord b 0) := by
  unfold chartCoord chartSign
  split_ifs <;> simp <;> ring

/-- A chart sign squares to `1`. -/
theorem chartSign_mul_self (a : unitInterval) :
    ((chartSign a : ℝˣ) : ℝ) * (chartSign a : ℝˣ) = 1 := by
  unfold chartSign
  split_ifs <;> simp

/-- The diagonal linear map `w ↦ (d₀ w₀, d₁ w₁)` of `ℝ²`. -/
def diagonalMap (d : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  d 0 • (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    d 1 • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The value of `diagonalMap d` at `w` is `(d₀ w₀, d₁ w₁)`. -/
theorem diagonalMap_apply (d : Fin 2 → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    diagonalMap d w = WithLp.toLp 2 ![d 0 * w 0, d 1 * w 1] := by
  ext i
  fin_cases i <;> simp [diagonalMap]

/-- The signs of the chart of the square at `x`: `-1` on each coordinate of `x` equal to `1`. -/
def chartSigns (x : Sq) : Fin 2 → ℝˣ := ![chartSign (sc x), chartSign (tc x)]

/-- The diagonal of the change of chart from the chart at `x` to the chart at `x₀`. -/
def transitionSigns (x₀ x : Sq) : Fin 2 → ℝ :=
  fun i => ((chartSigns x₀ i * chartSigns x i : ℝˣ) : ℝ)

/-- A point of `[0, 1]` read in its own chart lies below `1`. -/
theorem chartCoord_self_lt_one (a : unitInterval) : chartCoord a a < 1 := by
  unfold chartCoord
  split_ifs with h
  · exact h
  · have : (a : ℝ) = 1 := le_antisymm a.2.2 (not_lt.1 h)
    linarith

/-- Near the image of `x`, within the quadrant, the change of chart from the chart at `x` to the
chart at `x₀` is the affine map with linear part `diagonalMap (transitionSigns x₀ x)`. -/
theorem transition_eventuallyEq (x₀ x : Sq) :
    ((chartAt (EuclideanQuadrant 2) x₀).extend (modelWithCornersEuclideanQuadrant 2) ∘
      ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)).symm)
      =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 2)]
        ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x)]
      fun w => diagonalMap (transitionSigns x₀ x) w + WithLp.toLp 2
        ![chartCoord (sc x₀) (chartCoord (sc x) 0), chartCoord (tc x₀) (chartCoord (tc x) 0)] := by
  have hr : range (modelWithCornersEuclideanQuadrant 2) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 0 < 1 ∧ w 1 < 1} :=
    (isOpen_lt ((PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt ((PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hz : (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x ∈
      {w : EuclideanSpace ℝ (Fin 2) | w 0 < 1 ∧ w 1 < 1} := by
    rw [extend_chartAt_apply]
    exact ⟨chartCoord_self_lt_one _, chartCoord_self_lt_one _⟩
  filter_upwards [inter_mem_nhdsWithin (range (modelWithCornersEuclideanQuadrant 2))
    (hopen.mem_nhds hz), self_mem_nhdsWithin] with w hw hwr
  rw [hr] at hwr
  simp only [Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1) hw.2.1.le hw.2.2.le, extend_chartAt_apply,
    diagonalMap_apply]
  ext i
  fin_cases i
  · simp only [sc, pt]
    simp [transitionSigns, chartSigns]
    rw [chartCoord_chartCoord, Units.val_mul]
    rfl
  · simp only [tc, pt]
    simp [transitionSigns, chartSigns]
    rw [chartCoord_chartCoord, Units.val_mul]
    rfl

/-- The derivative of the change of chart from the chart at `x` to the chart at `x₀`, at the
image of `x`, is `diagonalMap (transitionSigns x₀ x)`. -/
theorem fderivWithin_transition (x₀ x : Sq) :
    fderivWithin ℝ
        ((chartAt (EuclideanQuadrant 2) x₀).extend (modelWithCornersEuclideanQuadrant 2) ∘
          ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)).symm)
        (range (modelWithCornersEuclideanQuadrant 2))
        ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x) =
      diagonalMap (transitionSigns x₀ x) := by
  have hc := transition_eventuallyEq x₀ x
  have hf : HasFDerivWithinAt (fun w => diagonalMap (transitionSigns x₀ x) w + WithLp.toLp 2
        ![chartCoord (sc x₀) (chartCoord (sc x) 0), chartCoord (tc x₀) (chartCoord (tc x) 0)])
      (diagonalMap (transitionSigns x₀ x)) (range (modelWithCornersEuclideanQuadrant 2))
      ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x) :=
    ((diagonalMap (transitionSigns x₀ x)).hasFDerivAt.add_const _).hasFDerivWithinAt
  exact (hf.congr_of_eventuallyEq hc (hc.eq_of_nhdsWithin (mem_range_self _))).fderivWithin
    ((modelWithCornersEuclideanQuadrant 2).uniqueDiffOn _ (mem_range_self _))

/-- The change-of-chart derivative of the square is an involution (its entries are `±1`). -/
theorem diagonalMap_transitionSigns_involutive (x₀ x : Sq) (w : EuclideanSpace ℝ (Fin 2)) :
    diagonalMap (transitionSigns x₀ x) (diagonalMap (transitionSigns x₀ x) w) = w := by
  rw [diagonalMap_apply, diagonalMap_apply]
  ext i
  fin_cases i
  · simp only [transitionSigns, chartSigns, Units.val_mul]
    simp
    rw [← mul_assoc, ← mul_assoc]
    linear_combination (w 0) * ((chartSign (sc x) : ℝ) * (chartSign (sc x) : ℝ)) *
      (chartSign_mul_self (sc x₀)) + (w 0) * (chartSign_mul_self (sc x))
  · simp only [transitionSigns, chartSigns, Units.val_mul]
    simp
    rw [← mul_assoc, ← mul_assoc]
    linear_combination (w 1) * ((chartSign (tc x) : ℝ) * (chartSign (tc x) : ℝ)) *
      (chartSign_mul_self (tc x₀)) + (w 1) * (chartSign_mul_self (tc x))

/-- The standard basis `(e₀, e₁)` of `ℝ²`. -/
def stdBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The standard orientation of the unit square: at every point `(∂/∂s, ∂/∂t)` is positive. In
the chart at `x` the vectors `∂/∂s`, `∂/∂t` read `± e₀`, `± e₁` (a sign `-1` where the coordinate
of `x` is `1`), so the orientation at `x` is that of the basis `(± e₀, ± e₁)`. Near `x₀` the frame
is the constant frame `(e₀, e₁)` of the chart at `x₀`, whose sign against the orientation is the
product of the chart signs of `x₀`. -/
def orientation : TangentOrientation (modelWithCornersEuclideanQuadrant 2) Sq 2 where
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
    · have hD := fderivWithin_transition x₀ x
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

/-- At the corner `(0, 0)`, whose chart is the identity in both coordinates, the orientation of
the square is the standard orientation `[e₀, e₁]`. -/
theorem orientation_toFun_zero_zero :
    orientation.toFun (pt 0 0) = stdBasis.orientation := by
  show (stdBasis.unitsSMul (chartSigns (pt 0 0))).orientation = _
  rw [Module.Basis.orientation_unitsSMul]
  have h : ∏ i, chartSigns (pt 0 0) i = 1 := by
    simp [chartSigns, chartSign, sc, tc, pt]
  rw [h, inv_one, one_smul]

/-- At the corner `(1, 0)`, whose chart reverses `s`, the same orientation reads
`-[e₀, e₁]`: it is not the orientation that is `[e₀, e₁]` in every chart. -/
theorem orientation_toFun_one_zero :
    orientation.toFun (pt 1 0) = -stdBasis.orientation := by
  show (stdBasis.unitsSMul (chartSigns (pt 1 0))).orientation = _
  rw [Module.Basis.orientation_unitsSMul, units_smul_eq_neg_iff]
  simp [chartSigns, chartSign, sc, tc, pt]

/-- Read in their charts, the orientations at `(0, 0)` and `(1, 0)` differ. -/
theorem orientation_toFun_one_zero_ne :
    orientation.toFun (pt 1 0) ≠ stdBasis.orientation := by
  rw [orientation_toFun_one_zero]
  exact (Module.Ray.ne_neg_self _).symm

/-- The determinant of two vectors of `ℝ²` against the standard basis:
`b₀₀ b₁₁ - b₁₀ b₀₁`. -/
theorem det_stdBasis (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    stdBasis.det b = b 0 0 * b 1 1 - b 1 0 * b 0 1 := by
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply, stdBasis]

/-- The tangent bundle's coordinates in the chart at `x₀` of a tangent vector `w` at `x`:
`diagonalMap (transitionSigns x₀ x) w`. -/
theorem trivializationAt_snd (x₀ x : Sq)
    (z : TangentBundle (modelWithCornersEuclideanQuadrant 2) Sq) (hz : z.proj = x) :
    (trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (modelWithCornersEuclideanQuadrant 2)) x₀ z).2 =
      diagonalMap (transitionSigns x₀ x) z.2 := by
  rcases z with ⟨p, w⟩
  simp only at hz
  subst hz
  rw [TangentBundle.trivializationAt_apply]
  rw [show fderivWithin ℝ _ _ _ = diagonalMap (transitionSigns x₀ p) from
    fderivWithin_transition x₀ p]

/-- Every neighbourhood of the corner `(1, 0)` holds a point with `s < 1` and `t < 1` (the points
`(1 - 1/(n+1), 0)`). -/
theorem exists_near_one_zero (N : Set Sq) (hN : N ∈ 𝓝 (pt 1 0)) :
    ∃ x ∈ N, (sc x : ℝ) < 1 ∧ (tc x : ℝ) < 1 := by
  let a : ℕ → unitInterval := fun n => ⟨1 - 1 / ((n : ℝ) + 1), by
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    constructor <;> linarith⟩
  have ha : Tendsto a atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1 : ℝ)
    rw [sub_zero] at this
    exact this
  have hp : Tendsto (fun n => pt (a n) 0) atTop (𝓝 (pt 1 0)) :=
    ha.prodMk_nhds tendsto_const_nhds
  obtain ⟨n, hn⟩ := (hp.eventually hN).exists
  refine ⟨_, hn, ?_, ?_⟩
  · show 1 - 1 / ((n : ℝ) + 1) < 1
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · show ((0 : unitInterval) : ℝ) < 1
    norm_num

/-- Near miss: the assignment that is `[e₀, e₁]` in every chart of the square is no orientation
of it. The change of chart at `s = 1` reverses orientation, so near the corner `(1, 0)` the
determinant of any continuous frame, read in the chart at `(1, 0)`, would have to change sign
between `(1, 0)` and the nearby points with `s < 1` without passing through zero. -/
theorem not_exists_chartConstant :
    ¬∃ o : TangentOrientation (modelWithCornersEuclideanQuadrant 2) Sq 2,
      ∀ x, o.toFun x = stdBasis.orientation := by
  rintro ⟨o, ho⟩
  obtain ⟨U, hU, v, hv, s, hs⟩ := o.exists_frame (pt 1 0)
  set T := trivializationAt (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (modelWithCornersEuclideanQuadrant 2)) (pt 1 0)
  have hB : T.baseSet = (chartAt (EuclideanQuadrant 2) (pt 1 0)).source := rfl
  have hbase : T.baseSet ∈ 𝓝 (pt 1 0) :=
    hB ▸ (chartAt (EuclideanQuadrant 2) (pt 1 0)).open_source.mem_nhds (mem_chart_source _ _)
  let c : Sq → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun x i => (T (v i x)).2
  let g : Sq → ℝ := fun x => c x 0 0 * c x 1 1 - c x 1 0 * c x 0 1
  have hc : ∀ i, ContinuousAt (fun x => c x i) (pt 1 0) := by
    intro i
    have h1 : ContinuousAt (v i) (pt 1 0) := (hv i).continuousAt hU
    obtain ⟨b, hb, -⟩ := hs (pt 1 0) (mem_of_mem_nhds hU)
    have h2 : v i (pt 1 0) ∈ T.source := by
      rw [T.mem_source, (hb i).1]
      exact mem_of_mem_nhds hbase
    exact continuous_snd.continuousAt.comp
      ((T.continuousOn.continuousAt (T.open_source.mem_nhds h2)).comp h1)
  have hg : ContinuousAt g (pt 1 0) := by
    have hc' : ∀ i j, ContinuousAt (fun x => c x i j) (pt 1 0) := fun i j =>
      (PiLp.continuous_apply 2 _ j).continuousAt.comp (hc i)
    exact ((hc' 0 0).mul (hc' 1 1)).sub ((hc' 1 0).mul (hc' 0 1))
  have hgx : ∀ x ∈ U ∩ T.baseSet, ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      (0 < stdBasis.det b ↔ s) ∧ g x = (transitionSigns (pt 1 0) x 0 *
        transitionSigns (pt 1 0) x 1) * stdBasis.det b := by
    intro x hx
    obtain ⟨b, hb, hbs⟩ := hs x hx.1
    let b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
    have hbs' : b'.orientation = stdBasis.orientation ↔ s := by
      rw [ho x] at hbs
      exact hbs
    refine ⟨b', (stdBasis.orientation_eq_iff_det_pos b').symm.trans (eq_comm.trans hbs'), ?_⟩
    have hci : ∀ i, c x i = diagonalMap (transitionSigns (pt 1 0) x) (b' i) := fun i => by
      show (T (v i x)).2 = _
      rw [trivializationAt_snd (pt 1 0) x (v i x) (hb i).1]
      exact congrArg (diagonalMap (transitionSigns (pt 1 0) x)) (hb i).2.symm
    rw [det_stdBasis]
    show c x 0 0 * c x 1 1 - c x 1 0 * c x 0 1 = _
    rw [hci 0, hci 1, diagonalMap_apply, diagonalMap_apply]
    simp
    ring
  obtain ⟨b₀, hb₀s, hg₀⟩ := hgx (pt 1 0) ⟨mem_of_mem_nhds hU, mem_of_mem_nhds hbase⟩
  have hσ₀ : transitionSigns (pt 1 0) (pt 1 0) 0 * transitionSigns (pt 1 0) (pt 1 0) 1 = 1 := by
    simp [transitionSigns, chartSigns, chartSign, sc, tc, pt]
  have hdet₀ : stdBasis.det b₀ ≠ 0 := (stdBasis.isUnit_det b₀).ne_zero
  have hg₀ne : g (pt 1 0) ≠ 0 := by
    rw [hg₀, hσ₀, one_mul]
    exact hdet₀
  have hev : ∀ᶠ x in 𝓝 (pt 1 0), 0 < g x * g (pt 1 0) :=
    Tendsto.eventually (hg.mul continuousAt_const) (lt_mem_nhds (mul_self_pos.2 hg₀ne))
  obtain ⟨x, hxN, hsx, htx⟩ := exists_near_one_zero _ (inter_mem (inter_mem hU hbase) hev)
  obtain ⟨b, hbs, hgx'⟩ := hgx x hxN.1
  have hσ : transitionSigns (pt 1 0) x 0 * transitionSigns (pt 1 0) x 1 = -1 := by
    have hsx' : ((Prod.fst (α := unitInterval) (β := unitInterval) x : unitInterval) : ℝ) < 1 :=
      hsx
    have htx' : ((Prod.snd (α := unitInterval) (β := unitInterval) x : unitInterval) : ℝ) < 1 :=
      htx
    simp [transitionSigns, chartSigns, chartSign, sc, tc, pt, hsx', htx']
  have hdet : stdBasis.det b ≠ 0 := (stdBasis.isUnit_det b).ne_zero
  have hsame : 0 < stdBasis.det b ↔ 0 < stdBasis.det b₀ := hbs.trans hb₀s.symm
  have hpos : 0 < stdBasis.det b * stdBasis.det b₀ := by
    rcases lt_or_gt_of_ne hdet with h | h
    · have h0 : stdBasis.det b₀ < 0 := by
        rcases lt_or_gt_of_ne hdet₀ with h' | h'
        · exact h'
        · exact absurd (hsame.2 h') (not_lt.2 h.le)
      exact mul_pos_of_neg_of_neg h h0
    · exact mul_pos h (hsame.1 h)
  have hpx : 0 < g x * g (pt 1 0) := hxN.2
  rw [hgx', hσ, hg₀, hσ₀] at hpx
  linarith

/-- On the coloured boundary `{s = 0} ∪ {s = 1}`, the side of a point: `true` on the left edge
`{s = 0}`, `false` on the right edge `{s = 1}`. -/
def side (p : janichStructure.face 1) : Bool := decide ((sc p.1 : ℝ) < 1 / 2)

/-- A point of the coloured boundary has `s = 0` or `s = 1`. -/
theorem sc_eq_zero_or_one (p : janichStructure.face 1) : sc p.1 = 0 ∨ sc p.1 = 1 := p.2

/-- The side map (`true` left, `false` right) is continuous. -/
theorem continuous_side : Continuous side := by
  have hs : Continuous fun p : janichStructure.face 1 => (sc p.1 : ℝ) :=
    continuous_sc.comp continuous_subtype_val
  rw [continuous_discrete_rng]
  intro v
  have h1 : side ⁻¹' {true} = {p | (sc p.1 : ℝ) < 1 / 2} := by
    ext p
    simp [side]
  have h2 : side ⁻¹' {false} = {p | 1 / 2 < (sc p.1 : ℝ)} := by
    ext p
    simp only [side, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt,
      mem_ofPred_eq]
    rcases sc_eq_zero_or_one p with h | h <;> rw [h] <;> norm_num
  cases v
  · rw [h2]
    exact isOpen_lt continuous_const hs
  · rw [h1]
    exact isOpen_lt hs continuous_const

end ColouredUnitSquare
