import Canon.Lemmas.Bordism.AnnulusEnds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A flattened copy of the upper half of the annulus

The map `(z, u) ↦ (z, (1 + 2 u - u ^ 2) / 2)` is a homeomorphism of the annulus onto its upper
half, smooth and orientation preserving wherever its derivative is invertible, but its derivative
is singular along the circle `{u = 1}`. It separates smooth gluings from purely topological ones.
Nothing here mentions open-closed cobordisms, so the file can be used with
any definition of them.

* `WindowAnnulus.foldedHalf`: the map.
* `WindowAnnulus.isPreservedBy_foldedHalf`, `WindowAnnulus.not_injective_mfderiv_foldedHalf`.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff

noncomputable section

namespace WindowAnnulus

/-- The radial profile of the flattened half, as a function on the line. -/
def foldProfile (r : ℝ) : ℝ := (1 + 2 * r - r ^ 2) / 2

/-- The radial profile of the flattened half, on the interval. -/
def σFold (t : unitInterval) : unitInterval :=
  ⟨foldProfile t, by
    have h₀ := t.2.1; have h₁ := t.2.2; unfold foldProfile
    constructor <;> nlinarith⟩

/-- The flattened copy of the upper half: `(z, u) ↦ (z, (1 + 2 u - u ^ 2) / 2)`. -/
def foldedHalf : Ann → Ann := vert σFold

/-- The profile is continuous. -/
theorem continuous_σFold : Continuous σFold :=
  Continuous.subtype_mk (by unfold foldProfile; fun_prop) _

/-- The profile is injective on the interval. -/
theorem injective_σFold : Function.Injective σFold := fun s t h => by
  have h' : foldProfile s = foldProfile t := congrArg Subtype.val h
  have hs := s.2.2; have ht := t.2.2
  unfold foldProfile at h'
  rcases mul_eq_zero.1 (show ((s : ℝ) - t) * (2 - s - t) = 0 by linear_combination 2 * h') with
    h0 | h0
  · exact Subtype.ext (sub_eq_zero.1 h0)
  · exact Subtype.ext (by linarith)

/-- The flattened half is a closed embedding. -/
theorem isClosedEmbedding_foldedHalf : IsClosedEmbedding foldedHalf :=
  isClosedEmbedding_vert continuous_σFold injective_σFold

/-- The flattened half agrees with the upper half on the circle `{u = 0}` and on `{u = 1}`. -/
theorem foldedHalf_eq_upperHalf {p : Ann} (hp : rc p = 0 ∨ rc p = 1) :
    foldedHalf p = upperHalf p := by
  refine ext_coord rfl ?_
  show foldProfile (rc p : ℝ) = (1 + (rc p : ℝ)) / 2
  rcases hp with h | h <;> simp [h, foldProfile]

/-- The flattened half has the image of the upper half. -/
theorem range_foldedHalf : range foldedHalf = range upperHalf := by
  rw [range_upperHalf]
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨q, rfl⟩
    show 1 / 2 ≤ foldProfile (rc q : ℝ)
    unfold foldProfile
    nlinarith [(rc q).2.1, (rc q).2.2]
  · have h1 := (rc p).2.2
    have hp' : 1 / 2 ≤ (rc p : ℝ) := hp
    have hs : Real.sqrt (2 - 2 * (rc p : ℝ)) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have hs0 := Real.sqrt_nonneg (2 - 2 * (rc p : ℝ))
    refine ⟨pt (ac p) ⟨1 - Real.sqrt (2 - 2 * (rc p : ℝ)), by constructor <;> linarith⟩,
      ext_coord rfl ?_⟩
    show foldProfile (1 - Real.sqrt (2 - 2 * (rc p : ℝ))) = _
    unfold foldProfile
    linear_combination (-1 / 2 : ℝ) * Real.sq_sqrt (show 0 ≤ 2 - 2 * (rc p : ℝ) by linarith)

/-- The slope of the flattened half in the charts at `x` and at its image. -/
def foldSlope (x : Ann) : ℝ :=
  ((chartSign (σFold (rc x)) : ℝˣ) : ℝ) * (1 - rc x) * ((chartSign (rc x) : ℝˣ) : ℝ)

/-- A coordinate of a point of the interval in a chart is an affine function. -/
theorem chartCoord_eq (u : unitInterval) (r : ℝ) :
    chartCoord u r = ((chartSign u : ℝˣ) : ℝ) * r + chartCoord u 0 := by
  unfold chartCoord chartSign
  split_ifs <;> simp
  ring

/-- In the charts at `x` and at its image the derivative of the flattened half is
`diagonalMap ![1, foldSlope x]`. -/
theorem mfderiv_foldedHalf (x : Ann) :
    MDifferentiableAt (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2)
        foldedHalf x ∧
      (mfderiv (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2)
        foldedHalf x : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      diagonalMap ![1, foldSlope x] := by
  set z := extChartAt (modelWithCornersEuclideanQuadrant 2) x x with hz
  set G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w =>
    WithLp.toLp 2 ![w 0, chartCoord (σFold (rc x)) (foldProfile (chartCoord (rc x) (w 1)))]
  have hr : range (modelWithCornersEuclideanQuadrant 2) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  have hev : writtenInExtChartAt (modelWithCornersEuclideanQuadrant 2)
      (modelWithCornersEuclideanQuadrant 2) x foldedHalf
      =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 2)] z] G := by
    set a := base (ac x) with ha
    have hθ : angle a (ac x) ∈ Ioo a (a + 1) := angle_mem_Ioo (ne_coe_base (ac x))
    have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | a < w 0 ∧ w 0 < a + 1 ∧ w 1 < 1} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const))
    have hz' : z ∈ {w : EuclideanSpace ℝ (Fin 2) | a < w 0 ∧ w 0 < a + 1 ∧ w 1 < 1} := by
      rw [hz, extChartAt, OpenPartialHomeomorph.extend_coe]
      show ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)) x ∈ _
      rw [extend_chartAt_apply]
      exact ⟨hθ.1, hθ.2, chartCoord_self_lt_one _⟩
    filter_upwards [inter_mem_nhdsWithin (range (modelWithCornersEuclideanQuadrant 2))
      (hopen.mem_nhds hz'), self_mem_nhdsWithin] with w hw hwr
    rw [hr] at hwr
    simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
    rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1) hw.2.2.2.le, extend_chartAt_apply]
    have hang : angle a ((w 0 : ℝ) : UnitAddCircle) = w 0 := angle_coe ⟨hw.2.1.le, hw.2.2.1⟩
    ext i
    fin_cases i
    · exact hang
    · rfl
  have hcz : chartCoord (rc x) (z 1) = rc x := by
    rw [hz]
    show chartCoord (rc x)
      (((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x) 1) = _
    rw [extend_chartAt_apply]
    show chartCoord (rc x) (chartCoord (rc x) (rc x)) = _
    unfold chartCoord; split_ifs <;> ring
  have hG : HasFDerivAt G (diagonalMap ![1, foldSlope x]) z := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    simp only [hasFDerivWithinAt_univ]
    intro i
    fin_cases i
    · have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w 0)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0) z :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt
      refine h0.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp [diagonalMap_apply]
    · have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w 1)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1) z :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).hasFDerivAt
      have hu : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => chartCoord (rc x) (w 1))
          (((chartSign (rc x) : ℝˣ) : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1) z := by
        rw [show (fun w : EuclideanSpace ℝ (Fin 2) => chartCoord (rc x) (w 1)) = fun w =>
          ((chartSign (rc x) : ℝˣ) : ℝ) * w 1 + chartCoord (rc x) 0 from
            funext fun w => chartCoord_eq (rc x) (w 1)]
        exact (h1.const_mul _).add_const _
      have hp : HasDerivAt foldProfile (1 - (rc x : ℝ)) (rc x : ℝ) := by
        unfold foldProfile
        exact ((((hasDerivAt_id _).const_mul 2).const_add 1).sub (hasDerivAt_pow 2 _)).div_const 2
          |>.congr_deriv (by simp; ring)
      have hq : HasDerivAt (fun r => chartCoord (σFold (rc x)) (foldProfile r))
          (((chartSign (σFold (rc x)) : ℝˣ) : ℝ) * (1 - rc x)) (chartCoord (rc x) (z 1)) := by
        rw [hcz, show (fun r => chartCoord (σFold (rc x)) (foldProfile r)) = fun r =>
          ((chartSign (σFold (rc x)) : ℝˣ) : ℝ) * foldProfile r + chartCoord (σFold (rc x)) 0 from
            funext fun r => chartCoord_eq _ _]
        exact (hp.const_mul _).add_const _
      refine (hq.comp_hasFDerivAt z hu).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp [diagonalMap_apply, foldSlope]
      ring
  have hf := hG.hasFDerivWithinAt (s := range (modelWithCornersEuclideanQuadrant 2))
  have hf' := hf.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin (mem_range_self _))
  have hmd : MDifferentiableAt (modelWithCornersEuclideanQuadrant 2)
      (modelWithCornersEuclideanQuadrant 2) foldedHalf x :=
    (mdifferentiableAt_iff _ _).2
      ⟨(continuous_vert continuous_σFold).continuousAt, hf'.differentiableWithinAt⟩
  refine ⟨hmd, ?_⟩
  rw [hmd.mfderiv]
  exact hf'.fderivWithin ((modelWithCornersEuclideanQuadrant 2).uniqueDiffOn _ (mem_range_self _))

/-- The flattened half preserves the orientation wherever its derivative is invertible. -/
theorem isPreservedBy_foldedHalf : orientation.IsPreservedBy orientation foldedHalf := by
  intro x b b' hb
  let bb : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  let bb' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b'
  change bb.orientation = (stdBasis.unitsSMul (chartSigns x)).orientation ↔
    bb'.orientation = (stdBasis.unitsSMul (chartSigns (foldedHalf x))).orientation
  have hb' : ⇑bb' = fun i => diagonalMap ![1, foldSlope x] (bb i) :=
    funext fun i => by
      rw [← (mfderiv_foldedHalf x).2]
      exact hb i
  have hne : foldSlope x ≠ 0 := fun h0 =>
    (stdBasis.isUnit_det bb').ne_zero (by rw [hb', det_diagonalMap, h0, zero_mul])
  have hle : 0 ≤ 1 - (rc x : ℝ) := sub_nonneg.2 (rc x).2.2
  have hpos : 0 < 1 - (rc x : ℝ) := lt_of_le_of_ne hle fun h0 => hne (by
    simp [foldSlope, ← h0])
  have hs : (((∏ i, chartSigns (foldedHalf x) i)⁻¹ : ℝˣ) : ℝ) * foldSlope x =
      (((∏ i, chartSigns x i)⁻¹ : ℝˣ) : ℝ) * (1 - rc x) :=
    signs_vert σFold (1 - rc x) x
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, eq_comm,
    Module.Basis.orientation_eq_iff_det_pos, hb', Module.Basis.det_unitsSMul,
    Module.Basis.det_unitsSMul, AlternatingMap.smul_apply, AlternatingMap.smul_apply,
    det_diagonalMap, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs, mul_comm _ (1 - (rc x : ℝ)),
    mul_assoc]
  exact ⟨fun h => mul_pos hpos h, fun h => pos_of_mul_pos_right h hle⟩

/-- On the circle `{u = 1}` the derivative of the flattened half kills the radial direction. -/
theorem not_injective_mfderiv_foldedHalf {x : Ann} (hx : rc x = 1) :
    ¬ Function.Injective (mfderiv (modelWithCornersEuclideanQuadrant 2)
      (modelWithCornersEuclideanQuadrant 2) foldedHalf x) := by
  intro h
  have hzero : diagonalMap ![1, foldSlope x] (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) =
      diagonalMap ![1, foldSlope x] 0 := by
    simp [diagonalMap_apply, foldSlope, hx]
  rw [← (mfderiv_foldedHalf x).2] at hzero
  have h1 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = 0 := h hzero
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  simp at this

end WindowAnnulus
