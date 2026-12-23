/-
The diagram of genus zero of the three-sphere stabilised inside the half sphere `x₀ ≥ 0`.
-/
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.Naturality.SphereStraightening
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.Manifold.SphereBall

/-!
# A stabilisation of the diagram of genus zero

The straightening of the Clifford torus carries the standard diagram of genus one to a diagram
that agrees with the equator in the half `x₀ < 0` of the sphere; the rest is a closed ball of a
chart, so this diagram is the connected sum of the diagram of genus zero with a torus there.

## Main definitions

* `FloerAnalysis.StabilisationExample.stabilisedBase`: the diagram of genus one.
* `FloerAnalysis.StabilisationExample.ballChart`: the chart of the ball `x₀ ≥ 0`.
-/

noncomputable section

namespace FloerAnalysis.StabilisationExample

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  Manifold.fact_finrank_euclideanSpace_succ

/-- The straightening diffeomorphism of the sphere. -/
def straightening : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  exists_straightening.choose

/-- The standard diagram of genus one moved by the straightening. -/
def stabilisedBase : AnalyticDiagram baseSphere.orientation where
  genus := 1
  lowerBody := straightening '' cliffordBase.lowerBody
  upperBody := straightening '' cliffordBase.upperBody
  Surface := AngleTorus
  topology := inferInstanceAs (TopologicalSpace AngleTorus)
  chartedSpace := inferInstanceAs (ChartedSpace ℂ AngleTorus)
  riemannSurface := inferInstanceAs (RiemannSurface AngleTorus)
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  inclusion := straightening ∘ torusEmbed
  lower := TorusSphereMaps.lowerCircle
  upper := TorusSphereMaps.upperCircle
  basepoint := AngleTorus.mk 1 1
  isDiagram := cliffordBase.isDiagram.map_diffeomorph straightening
    exists_straightening.choose_spec.1
  sphere_eq_const := cliffordBase.sphere_eq_const
  marked := cliffordBase.marked
  nearDiagonal := cliffordBase.nearDiagonal
  metric := cliffordBase.metric
  exists_isNearlySymmetric := cliffordBase.exists_isNearlySymmetric
  meetsEveryRegion := cliffordBase.meetsEveryRegion
  basepoint_mem_marked := cliffordBase.basepoint_mem_marked
  disjoint_closure := cliffordBase.disjoint_closure

/-- A chart in which the half `x₀ ≥ 0` is the closed unit ball. -/
def ballChart : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (EuclideanSpace ℝ (Fin 3)) :=
  (stereographic' 3 Manifold3.UnknotDiagram.wPt).trans
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 3))
      (Units.mk0 (1 / 2 : ℝ) (by norm_num))).toHomeomorph.toOpenPartialHomeomorph

/-- The chart is smooth. -/
theorem ballChart_mem : ballChart ∈ IsManifold.maximalAtlas (𝓡 3) ∞
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Manifold.trans_continuousLinearEquiv_mem_maximalAtlas
    (Manifold.stereographic'_mem_maximalAtlas _) _

/-- The chart takes every value. -/
theorem ballChart_target : ballChart.target = univ := by
  simp [ballChart]

/-- The closed unit ball of the chart is the half `x₀ ≥ 0`. -/
theorem mem_ball_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ ballChart.symm '' closedBall 0 1 ↔ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0 := by
  have key : ∀ y : EuclideanSpace ℝ (Fin 3),
      ((ballChart.symm y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0 =
        (1 - ‖y‖ ^ 2) / (‖y‖ ^ 2 + 1) := fun y => by
    show ((stereographic' 3 Manifold3.UnknotDiagram.wPt).symm
      ((1 / 2 : ℝ)⁻¹ • y) : EuclideanSpace ℝ (Fin 4)) 0 = _
    rw [Manifold.stereographic'_symm_coe]
    have hv : (Manifold3.UnknotDiagram.wPt : EuclideanSpace ℝ (Fin 4)) 0 = -1 := by
      rw [SphereDiagram.coe_wPt]
      simp
    have hi : (((Manifold.stereoIso Manifold3.UnknotDiagram.wPt).symm ((1 / 2 : ℝ)⁻¹ • y) :
        (ℝ ∙ (Manifold3.UnknotDiagram.wPt : EuclideanSpace ℝ (Fin 4)))ᗮ) :
          EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      have := Submodule.mem_orthogonal_singleton_iff_inner_right.1
        ((Manifold.stereoIso Manifold3.UnknotDiagram.wPt).symm ((1 / 2 : ℝ)⁻¹ • y)).2
      have hc : ∀ i, (Manifold3.UnknotDiagram.wPt : EuclideanSpace ℝ (Fin 4)) i = ![-1, 0, 0, 0] i :=
        fun i => by rw [SphereDiagram.coe_wPt]
      simpa [PiLp.inner_apply, Fin.sum_univ_four, hc] using this
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hi, hv, norm_smul]
    norm_num
    field_simp
    ring
  have hs : ∀ y : EuclideanSpace ℝ (Fin 3), (1 - ‖y‖ ^ 2) / (‖y‖ ^ 2 + 1) ≥ 0 ↔ ‖y‖ ≤ 1 :=
    fun y => by
      rw [ge_iff_le, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
      exact sq_le_one_iff₀ (norm_nonneg y)
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [key]
    exact (hs y).2 (mem_closedBall_zero_iff.1 hy)
  · intro hx
    have hne : x ∈ ballChart.source := by
      refine ⟨?_, mem_univ _⟩
      show x ∈ (stereographic' 3 Manifold3.UnknotDiagram.wPt).source
      rw [stereographic'_source, mem_compl_iff, mem_singleton_iff]
      rintro rfl
      rw [SphereDiagram.coe_wPt] at hx
      norm_num at hx
    refine ⟨ballChart x, ?_, ballChart.left_inv hne⟩
    rw [← ballChart.left_inv hne, key] at hx
    exact mem_closedBall_zero_iff.2 ((hs _).1 hx)

/-- The point of the coordinate `ε w`, `ε = 1 / 8`, as a point of the sphere. -/
theorem coe_torusEmbed_angles (a b : ℝ) :
    (torusEmbed (torusCoordinate.symm (((1 / 8 : ℝ) : ℂ) * ⟨a, b⟩)) :
      EuclideanSpace ℝ (Fin 4)) = nearTorus !₂[0, a, b] := by
  rw [torusCoordinate_symm, coe_torusEmbed,
    show (((1 / 8 : ℝ) : ℂ) * ⟨a, b⟩).re = a / 8 by rw [Complex.re_ofReal_mul]; ring,
    show (((1 / 8 : ℝ) : ℂ) * ⟨a, b⟩).im = b / 8 by rw [Complex.im_ofReal_mul]; ring]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h : √(1 / 2) = 1 / √2 := by rw [Real.sqrt_div' _ zero_le_two, Real.sqrt_one]
  ext i
  fin_cases i <;>
    simp [nearTorus, div_eq_inv_mul]

/-- Inside `x₀ < 0` the moved torus is the equator. -/
theorem straightening_torusEmbed {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    straightening (torusEmbed (torusCoordinate.symm (((1 / 8 : ℝ) : ℂ) * ζ))) =
      SphereDiagram.embed (ζ : OnePoint ℂ) := by
  rw [embed_eq_capPoint]
  refine exists_straightening.choose_spec.2 _ _ ?_ (coe_torusEmbed_angles ζ.re ζ.im)
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  have := mul_self_le_mul_self (norm_nonneg ζ) hζ.le
  rw [← pow_two, SphereDiagram.norm_sq_eq] at this
  simpa using by linarith

/-- Every point of `x₀ < 0` is the image of a point near the torus. -/
theorem exists_preimage {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : (x : EuclideanSpace ℝ (Fin 4)) 0 < 0) :
    ∃ (w : EuclideanSpace ℝ (Fin 3)) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ‖w‖ < 1 ∧ (y : EuclideanSpace ℝ (Fin 4)) = nearTorus w ∧ straightening y = x ∧
      x = capPoint w := by
  have hxe : capPoint (capCoord x) = x := capPoint_capCoord (by linarith)
  have hw : ‖capCoord x‖ < 1 := by
    rw [← capPoint_zero_neg_iff, hxe]
    exact hx
  have hn := norm_nearTorus (mem_ball_zero_iff.2 (hw.trans one_lt_two))
  exact ⟨capCoord x, ⟨_, mem_sphere_zero_iff_norm.2 hn⟩, hw, rfl,
    (exists_straightening.choose_spec.2 _ _ (mem_closedBall_zero_iff.2 hw.le) rfl).trans hxe,
    hxe.symm⟩

/-- The squares of the moduli of the two pairs of coordinates of a point near the torus. -/
theorem nearTorus_sq {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ < 1) :
    nearTorus w 0 ^ 2 + nearTorus w 1 ^ 2 = (1 - w 0 / 8) / 2 ∧
      nearTorus w 2 ^ 2 + nearTorus w 3 ^ 2 = (1 + w 0 / 8) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((abs_apply_le w 0).trans hw.le)
  simp only [nearTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow]
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.cos_sq', Real.cos_sq']
  constructor <;> ring

/-- In the half `x₀ < 0` the moved solid tori are the hemispheres. -/
theorem mem_body_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : (x : EuclideanSpace ℝ (Fin 4)) 0 < 0) :
    (x ∈ stabilisedBase.lowerBody ↔ x ∈ base.lowerBody) ∧
      (x ∈ stabilisedBase.upperBody ↔ x ∈ base.upperBody) := by
  obtain ⟨w, y, hw, hy, rfl, hcap⟩ := exists_preimage hx
  obtain ⟨hA, hB⟩ := nearTorus_sq hw
  have hpos : (0 : ℝ) < ‖w‖ ^ 2 + 1 := by positivity
  have h1 : ((straightening y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 1 =
      2 * w 0 / (‖w‖ ^ 2 + 1) := by
    rw [hcap, capPoint_apply]
    rfl
  constructor
  · refine (straightening.injective.mem_set_image (s := cliffordBase.lowerBody)).trans
      (Iff.trans ?_ (Manifold3.UnknotDiagram.mem_lower_iff _).symm)
    show (y : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
      (y : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ↔ _
    rw [h1, hy, hA, hB, le_div_iff₀ hpos, zero_mul]
    constructor <;> intro h <;> linarith
  · refine (straightening.injective.mem_set_image (s := cliffordBase.upperBody)).trans
      (Iff.trans ?_ (Manifold3.UnknotDiagram.mem_upper_iff _).symm)
    show (y : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (y : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ↔ _
    rw [h1, hy, hA, hB, div_le_iff₀ hpos, zero_mul]
    constructor <;> intro h <;> linarith

/-- A point of the moved torus in `x₀ < 0` comes from the disc of the neck. -/
theorem exists_angles {p : AngleTorus}
    (hx : (straightening (torusEmbed p) : EuclideanSpace ℝ (Fin 4)) 0 < 0) :
    ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ p = torusCoordinate.symm (((1 / 8 : ℝ) : ℂ) * ζ) := by
  obtain ⟨w, y, hw, hy, he, -⟩ := exists_preimage hx
  obtain rfl : y = torusEmbed p := straightening.injective he
  obtain ⟨hemb, hrange⟩ := isEmbedding_and_range_of_coe_eq coe_torusEmbed
  obtain ⟨hA, hB⟩ := nearTorus_sq hw
  have hmem := hrange ▸ mem_range_self (f := torusEmbed) p
  have h0 : w 0 = 0 := by
    have h1 := hmem.1
    have h2 := hmem.2
    simp only [mem_ofPred_eq, hy, hA, hB] at h1 h2
    linarith
  have hz : ‖(⟨w 1, w 2⟩ : ℂ)‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), SphereDiagram.norm_sq_eq]
    have h := mul_self_lt_mul_self (norm_nonneg w) hw
    rw [← pow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [h0] using h
  refine ⟨⟨w 1, w 2⟩, hz, hemb.injective (Subtype.ext ?_)⟩
  rw [hy, coe_torusEmbed_angles]
  congr 1
  ext i
  fin_cases i <;> simp [h0]

end FloerAnalysis.StabilisationExample

end
