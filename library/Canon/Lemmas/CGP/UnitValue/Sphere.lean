/-
The 3-sphere with the great circle through the poles and a square beside it.
-/
import Canon.Lemmas.CGP.UnitBall.Circle
import Canon.Lemmas.CGP.UnitValue.Value

/-!
# The closed cobordism of the circle and the coupon of the unit object

The diagram `CGP.UnitValue.loopDiagram` of the time `1`, made round by a similarity and rotated,
is a drawing in the 3-sphere of the circle through the two poles with the band of
`CGP.UnitBall.circleBand`, and of a square beside it.  At an odd level it is a closed decorated
cobordism with the value `η d(0)` of `Z`.

## Main definitions and results

* `CGP.UnitValue.sphereSquare`: the square in `ℝ⁴`.
* `CGP.UnitValue.image_loopDrawing`: the band.
* `CGP.UnitValue.loopCobordism`, `CGP.UnitValue.isValue_loopCobordism`: the cobordism and its
  value.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory MonoidalCategory
  Set Filter

noncomputable section

namespace CGP.UnitValue

/-! ### The rotation -/

/-- The rotation `(w₀, w₁, w₂, w₃) ↦ (-w₁, w₀, -w₃, w₂)` of `ℝ⁴`, as a linear map with inverse. -/
def standTurnLinear : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := !₂[-(v 1), v 0, -(v 3), v 2]
  invFun v := !₂[v 1, -(v 0), v 3, -(v 2)]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' a v := by
    ext i
    fin_cases i <;> simp
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

/-- The rotation as an isometry. -/
def standTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearEquiv := standTurnLinear
  norm_map' v := by
    simp only [standTurnLinear, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp
    ring_nf

/-- The coordinates of a rotated point. -/
theorem standTurn_apply (v : EuclideanSpace ℝ (Fin 4)) :
    standTurn v = !₂[-(v 1), v 0, -(v 3), v 2] := rfl

/-- The rotation has positive determinant. -/
theorem det_standTurn_pos :
    0 < LinearMap.det (standTurn.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (standTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, standTurn, standTurnLinear]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The rotation as a diffeomorphism of the 3-sphere. -/
def standRotation : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  have _hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  ⟨Manifold.sphereEquiv standTurn,
    (Manifold.contMDiff_sphereEquiv (n := 3) standTurn).of_le le_top,
    (Manifold.contMDiff_sphereEquiv (n := 3) standTurn.symm).of_le le_top⟩

/-- The rotation preserves the orientation of the 3-sphere. -/
theorem preserves_standRotation :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) standRotation :=
  (Manifold.preserves_sphereEquiv_iff 3 standTurn).2 det_standTurn_pos

/-! ### The drawing -/

variable (r : ℕ) [NeZero r]

/-- The diagram of the loop coloured by `V_0` and the coupon coloured by the identity of the unit
object. -/
def unitLoop : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty :=
  loopDiagram (typicalModule r 0) (𝟙 (𝟙_ (WeightModuleB r))) (right_mem_Icc.2 zero_le_one)

/-- The drawing in the 3-sphere. -/
def loopDrawing : InManifold.Drawing (WeightModuleB r) (BordismB.sphere 2).orientation :=
  (((sphereDrawing (unitLoop r)).mapDiffeomorph roundSimilarity
      preserves_roundSimilarity).mapDiffeomorph standRotation
        preserves_standRotation).mapDiffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    preserves_diffeomorph_overHalfSpace_sphere

variable {r}

/-- The chart of the drawing in `ℝ⁴`. -/
theorem ballVal_loopDrawing_chart (p : ℝ × ℝ × ℝ) :
    UnitBall.ballVal ((loopDrawing r).chart p) =
      standTurn (roundChart p : EuclideanSpace ℝ (Fin 4)) :=
  (show UnitBall.ballVal ((loopDrawing r).chart p) =
      standTurn (roundSimilarity (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) :
        EuclideanSpace ℝ (Fin 4)) from rfl).trans (by rw [roundSimilarity_stereoInv])

/-- The coordinates of the chart. -/
theorem ballVal_loopDrawing_chart_eq (p : ℝ × ℝ × ℝ) :
    UnitBall.ballVal ((loopDrawing r).chart p) =
      !₂[-(2 * (4 * (p.2.1 - 1 / 2))) / ((4 * (p.1 - 1 / 2)) ^ 2 + (4 * (p.2.1 - 1 / 2)) ^ 2 +
          (4 * (p.2.2 - 1 / 2)) ^ 2 + 1),
        2 * (4 * (p.1 - 1 / 2)) / ((4 * (p.1 - 1 / 2)) ^ 2 + (4 * (p.2.1 - 1 / 2)) ^ 2 +
          (4 * (p.2.2 - 1 / 2)) ^ 2 + 1),
        -(((4 * (p.1 - 1 / 2)) ^ 2 + (4 * (p.2.1 - 1 / 2)) ^ 2 + (4 * (p.2.2 - 1 / 2)) ^ 2 - 1) /
          ((4 * (p.1 - 1 / 2)) ^ 2 + (4 * (p.2.1 - 1 / 2)) ^ 2 + (4 * (p.2.2 - 1 / 2)) ^ 2 + 1)),
        2 * (4 * (p.2.2 - 1 / 2)) / ((4 * (p.1 - 1 / 2)) ^ 2 + (4 * (p.2.1 - 1 / 2)) ^ 2 +
          (4 * (p.2.2 - 1 / 2)) ^ 2 + 1)] := by
  rw [ballVal_loopDrawing_chart, roundChart, roundScale, Knot.stereoInv_apply,
    Skein.ofCoords3_apply, standTurn_apply, Knot.norm_sq_eq_sum_three]
  ext i
  fin_cases i <;> simp
  ring

/-- The points of the circle of the time `1`. -/
theorem loopAt_one (s : ℝ) :
    loopAt 1 s = (1 / 2, 1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s),
      1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s)) := by
  simp [loopAt, planeOne, planeTwo]
  norm_num

/-- The point of the circle at a parameter. -/
theorem ballVal_loopDrawing_loopAt (s : ℝ) :
    UnitBall.ballVal ((loopDrawing r).chart (loopAt 1 s)) =
      !₂[-Real.cos (2 * Real.pi * s), 0, 0, Real.sin (2 * Real.pi * s)] := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [ballVal_loopDrawing_chart_eq, loopAt_one]
  ext i
  fin_cases i <;> simp [add_comm (Real.cos (2 * Real.pi * s) ^ 2), h] <;> ring

variable (r) in
/-- The chart of the drawing is smooth on all of space. -/
theorem contMDiff_loopDrawing_chart :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (loopDrawing r).chart :=
  contMDiffOn_univ.1 (loopDrawing r).contMDiffOn_chart

/-- The circle of the time `1` covers the circle through the poles. -/
theorem image_loopAt_eq :
    (fun s => UnitBall.ballVal ((loopDrawing r).chart (loopAt 1 s))) '' Icc 0 1 =
      UnitBall.circlePoints ∩ univ := by
  rw [inter_univ]
  ext v
  constructor
  · rintro ⟨s, -, rfl⟩
    simp only [ballVal_loopDrawing_loopAt]
    refine ⟨rfl, rfl, ?_⟩
    simp
  · intro hv
    obtain ⟨s, -, hs⟩ : v ∈ (fun s => UnitBall.ballVal
        ((UnitBall.circleDrawing r).chart (roundStrand s))) '' Icc 0 1 := by
      rw [UnitBall.image_roundStrand_eq]
      exact ⟨hv, mem_univ _⟩
    refine ⟨Int.fract (s + 1 / 4), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have he : 2 * Real.pi * Int.fract (s + 1 / 4) =
        (2 * Real.pi * s + Real.pi / 2) - ⌊s + 1 / 4⌋ * (2 * Real.pi) := by
      rw [Int.fract]
      ring
    simp only [ballVal_loopDrawing_loopAt, he, Real.sin_sub_int_mul_two_pi,
      Real.cos_sub_int_mul_two_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg,
      ← hs, UnitBall.ballVal_circleDrawing_roundStrand]

/-- **The band of the circle.**  The ribbon of the drawing is the band of the whole circle. -/
theorem image_loopDrawing :
    UnitBall.sphereLift '' (ManifoldFigure.ofChart (loopDrawing r).chart
      (loopDrawing r).diagram.figure).1 = UnitBall.circleBand r univ := by
  rw [UnitBall.image_sphereLift_ofChart _ (contMDiff_loopDrawing_chart r)]
  have hG : ∀ p : ℝ × ℝ × ℝ,
      DifferentiableAt ℝ (UnitBall.ballVal ∘ (loopDrawing r).chart) p := fun p =>
    (UnitBall.contMDiff_ballVal.comp (contMDiff_loopDrawing_chart r)).contDiff.differentiable
      (by simp) p
  have hfr : loopFrame 1 = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by simp [loopFrame]
  have hset : (loopDrawing r).diagram.figure.1 =
      {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (loopAt 1 s, a • deriv (loopAt 1) s,
          b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (loopAt 1) s, typicalModule r 0)} := by
    have ho : ∀ a : ℝ, a * outward true = a := fun a => by simp [outward]
    ext z
    constructor
    · rintro ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨s, hs, a, ha, b, hb, c, ?_⟩
      change (loopAt 1 s, (a * outward true) • deriv (loopAt 1) s,
        b • loopFrame 1 + c • deriv (loopAt 1) s, _) = _
      rw [ho, hfr]
      rfl
    · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨(0 : Fin 1), s, hs, a, ha, b, hb, c, ?_⟩
      change _ = (loopAt 1 s, (a * outward true) • deriv (loopAt 1) s,
        b • loopFrame 1 + c • deriv (loopAt 1) s, _)
      rw [ho, hfr]
      rfl
  rw [hset]
  refine UnitBall.image_ribbon _ _ _ _ _ _ image_loopAt_eq (fun s _ => ?_) fun s _ => ?_
  · refine ⟨2 * Real.pi, by positivity, ?_⟩
    have h1 : HasDerivAt (fun t => (UnitBall.ballVal ∘ (loopDrawing r).chart) (loopAt 1 t))
        (fderiv ℝ (UnitBall.ballVal ∘ (loopDrawing r).chart) (loopAt 1 s) (deriv (loopAt 1) s))
        s :=
      (hG _).hasFDerivAt.comp_hasDerivAt s
        ((contDiff_loopAt_right 1).differentiable (by simp) s).hasDerivAt
    have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have h := UnitBall.hasDerivAt_vec4 ((Real.hasDerivAt_cos _).comp s hl).fun_neg
      (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_const s (0 : ℝ))
      ((Real.hasDerivAt_sin _).comp s hl)
    refine h1.unique ((h.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ballVal_loopDrawing_loopAt t))
    simp only [Function.comp_apply, ballVal_loopDrawing_loopAt, UnitBall.circleVelocity]
    ext i
    fin_cases i <;> simp <;> ring
  · refine ⟨4, by norm_num, 0, ?_⟩
    have hl : HasDerivAt (fun t : ℝ => loopAt 1 s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ), (0 : ℝ))).const_add
        (loopAt 1 s)
    have h1 : HasDerivAt
        (fun t : ℝ => (UnitBall.ballVal ∘ (loopDrawing r).chart)
          (loopAt 1 s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ))))
        (fderiv ℝ (UnitBall.ballVal ∘ (loopDrawing r).chart) (loopAt 1 s) (1, 0, 0)) 0 :=
      (hG _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    set C := Real.cos (2 * Real.pi * s) with hC
    set S := Real.sin (2 * Real.pi * s) with hS
    have hcs : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hden : HasDerivAt (fun t : ℝ => (1 + 16 * t ^ 2) + 1) 0 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 16).const_add 1).add_const 1
    have hn₁ : HasDerivAt (fun t : ℝ => 2 * (4 * t)) 8 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).const_mul 4).const_mul 2).congr_deriv ?_
      norm_num
    have hn₂ : HasDerivAt (fun t : ℝ => 1 + 16 * t ^ 2 - 1) 0 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 16).const_add 1).sub_const 1
    have hne : (1 + 16 * (0 : ℝ) ^ 2) + 1 ≠ 0 := by norm_num
    have h2 := UnitBall.hasDerivAt_vec4
      ((hasDerivAt_const (0 : ℝ) (-(2 * C))).fun_div hden hne)
      (hn₁.fun_div hden hne) (hn₂.fun_div hden hne).fun_neg
      ((hasDerivAt_const (0 : ℝ) (2 * S)).fun_div hden hne)
    refine h1.unique ((h2.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
    · ext i
      fin_cases i <;> norm_num
    · show UnitBall.ballVal ((loopDrawing r).chart _) = _
      rw [ballVal_loopDrawing_chart_eq, loopAt_one]
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, ← hC,
        ← hS]
      have e : (4 * (1 / 2 + t - 1 / 2)) ^ 2 + (4 * (1 / 2 + 1 / 4 * C - 1 / 2)) ^ 2 +
          (4 * (1 / 2 + 1 / 4 * S - 1 / 2)) ^ 2 = 1 + 16 * t ^ 2 := by
        linear_combination hcs
      rw [e]
      ext i
      fin_cases i <;> simp

variable (r) in
/-- The square in `ℝ⁴`: the square `[-1, 1] × [2, 3]` at a sixteenth of its size, read by the
inverse stereographic projection from the pole below. -/
def sphereSquare (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-(2 * ((2 * q.1 - 1) / 16)) / (((2 * q.1 - 1) / 16) ^ 2 + ((2 + q.2) / 16) ^ 2 + 1), 0,
    -(2 * ((2 + q.2) / 16)) / (((2 * q.1 - 1) / 16) ^ 2 + ((2 + q.2) / 16) ^ 2 + 1),
    (1 - ((2 * q.1 - 1) / 16) ^ 2 - ((2 + q.2) / 16) ^ 2) /
      (((2 * q.1 - 1) / 16) ^ 2 + ((2 + q.2) / 16) ^ 2 + 1)]

/-- The plaque of the drawing is the square. -/
theorem ballVal_loopDrawing_squareAt {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    UnitBall.ballVal ((loopDrawing r).chart (squareAt 1 q)) = sphereSquare q := by
  have hz : 2 + q.2 ≤ 6 := by
    have : q.2 ≤ 1 := hq.2.2
    linarith
  have hpos := moebiusDen_pos (lam := 1 / 16) (by constructor <;> norm_num)
    (2 * q.1 - 1) (2 + q.2)
  rw [moebiusDen_eq hz] at hpos
  rw [ballVal_loopDrawing_chart_eq]
  simp only [squareAt, moebiusRe, moebiusIm, moebiusDen_eq hz, sphereSquare]
  generalize 2 * q.1 - 1 = x at hpos ⊢
  generalize 2 + q.2 = z at hpos ⊢
  have hn : (0 : ℝ) < (x / 16) ^ 2 + (z / 16) ^ 2 + 1 := by positivity
  norm_num at hpos ⊢
  have hB : 4 * (3 / 4 + 1 / 64 * (2 * (z - 1 / 16 * (x ^ 2 + z ^ 2)) /
      (1 / 256 * x ^ 2 + (1 - 1 / 16 * z) ^ 2)) - 1 / 2) =
      (1 - (x / 16) ^ 2 - (z / 16) ^ 2) / (1 / 256 * x ^ 2 + (1 - 1 / 16 * z) ^ 2) := by
    set D := 1 / 256 * x ^ 2 + (1 - 1 / 16 * z) ^ 2 with hD
    field_simp
    rw [hD]
    ring
  have hA : 4 * (1 / 64 * (2 * x / (1 / 256 * x ^ 2 + (1 - 1 / 16 * z) ^ 2))) =
      x / 8 / (1 / 256 * x ^ 2 + (1 - 1 / 16 * z) ^ 2) := by ring
  rw [hA, hB]
  set D := 1 / 256 * x ^ 2 + (1 - 1 / 16 * z) ^ 2 with hD
  have hs : (x / 8 / D) ^ 2 + ((1 - (x / 16) ^ 2 - (z / 16) ^ 2) / D) ^ 2 + 1 =
      2 * ((x / 16) ^ 2 + (z / 16) ^ 2 + 1) / D := by
    field_simp
    rw [hD]
    ring
  have hs' : (x / 8 / D) ^ 2 + ((1 - (x / 16) ^ 2 - (z / 16) ^ 2) / D) ^ 2 - 1 =
      2 * ((x / 16) ^ 2 + (z / 16) ^ 2 + 1) / D - 2 := by linear_combination hs
  rw [hs, hs']
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    rw [hD]
    ring
  · field_simp

/-- At an odd level the colour of the loop has degree zero. -/
theorem hasDegree_zero_loopDrawing (hr : Odd r)
    (ρ : Fin (loopDrawing r).diagram.graph.ribbons) :
    WeightModuleB.hasDegree r 0 ((loopDrawing r).diagram.colouring.ribbon ρ) := by
  have hd := (sphereRightMark r).hasDegree
  rwa [UnitBall.sphereRightMark_degree_eq_zero hr] at hd

/-- Every component of the 3-sphere meets the projective colour of the loop. -/
theorem admissible_loopDrawing (y : (BordismB.sphere 2).carrier) :
    ∃ (ρ : Fin (loopDrawing r).diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      (loopDrawing r).chart ((loopDrawing r).diagram.strand ρ s) ∈ connectedComponent y ∧
      Projective ((loopDrawing r).diagram.colouring.ribbon ρ) :=
  ⟨(0 : Fin 1), 1 / 2, by norm_num,
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,
    WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩)⟩

variable (r) in
/-- The 3-sphere with the loop and the coupon, the zero class and the weight `0`, at an odd
level. -/
def loopCobordism (hr : Odd r) :
    DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
  DecoratedCobordism.ofClosed (E := DecoratedSurface.empty r) (E' := DecoratedSurface.empty r)
    (BordismB.sphere 2) (loopDrawing r) (hasDegree_zero_loopDrawing hr)
    admissible_loopDrawing 0

/-- A value of `Z` on the loop and the coupon is `η d(0)`. -/
theorem isValue_loopCobordism (hr : Odd r) (hr2 : 2 ≤ r) :
    (loopCobordism r hr).IsValue (eta r * modifiedDim r 0) := by
  have h4 : ¬ 4 ∣ r := fun h => by
    obtain ⟨n, rfl⟩ := hr
    omega
  have hP := (((isSurgeryPresentation_sphereGraph (unitLoop r)
      (fun i : Fin 0 => i.elim0)).comp_diffeomorph roundSimilarity
      preserves_roundSimilarity).comp_diffeomorph standRotation
        preserves_standRotation).comp_diffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    preserves_diffeomorph_overHalfSpace_sphere
  have hg : (loopDrawing r).graph =
      (((sphereGraph (unitLoop r)).mapDiffeomorph roundSimilarity
        preserves_roundSimilarity).mapDiffeomorph standRotation
          preserves_standRotation).mapDiffeomorph
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      preserves_diffeomorph_overHalfSpace_sphere := by
    refine (InManifold.Drawing.mapDiffeomorph_graph
      (((sphereDrawing (unitLoop r)).mapDiffeomorph
        roundSimilarity preserves_roundSimilarity).mapDiffeomorph standRotation
          preserves_standRotation) _ _).trans ?_
    refine congrArg (fun T => InManifold.mapDiffeomorph T
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      preserves_diffeomorph_overHalfSpace_sphere) ?_
    refine (InManifold.Drawing.mapDiffeomorph_graph ((sphereDrawing _).mapDiffeomorph
      roundSimilarity preserves_roundSimilarity) _ _).trans ?_
    exact congrArg (fun T => InManifold.mapDiffeomorph T standRotation preserves_standRotation)
      (InManifold.Drawing.mapDiffeomorph_graph (sphereDrawing _) _ _)
  rw [← hg] at hP
  have hc : IsCompatible r ((loopDrawing r).graph.mapDiffeomorph
      (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞)
      (BordismB.sphere 2).orientation.preserves_diffeomorphOpensTop) 0 :=
    isCompatible_zero_mapDiffeomorph (loopDrawing r) (hasDegree_zero_loopDrawing hr) _ _
  have hα : (∀ n : ℤ, (0 : ℂ) ≠ n) ∨ ∃ n : ℤ, (0 : ℂ) = n * r := Or.inr ⟨0, by simp⟩
  have hv := isSurgeryValue_zero_of_emptyTube h4 hc
    (hP.comp_diffeomorph (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞)
      (BordismB.sphere 2).orientation.preserves_diffeomorphOpensTop)
    ⟨(0 : Fin 1), WeightModuleB.projective_typicalModule hα⟩
    (isRenormalizedValue_loopDiagram hr2 hα)
  have h := DecoratedCobordism.isValue_ofClosed hr2 h4 (E := DecoratedSurface.empty r)
    (E' := DecoratedSurface.empty r) (BordismB.sphere 2) (loopDrawing r)
    (hasDegree_zero_loopDrawing hr) admissible_loopDrawing 0 (v := modifiedDim r 0) (Or.inl hv)
  rwa [bettiNumber_one_of_simplyConnectedSpace, map_zero, pow_zero, mul_one, zpow_zero,
    one_mul] at h

end CGP.UnitValue
