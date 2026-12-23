/-
A torus of two angles glued to the Riemann sphere: the example of a stabilised diagram.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.FloerAnalysis.Diagram.Basepoint
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.FloerAnalysis.Diagram.TorusData
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.Manifold.HalfSpaceAffineChart
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Lemmas.Surface.TorusType

/-!
# The torus as a plumbing of the sphere and the torus

The diagram of genus zero of the three-sphere, the coordinate of the torus of two angles at
`(1, 1)` with two circles off its unit disc, and the map `ζ ↦ ε ζ` of the sphere without a disc
at infinity into the torus: together they present the torus as the connected sum of the sphere
and the torus with a neck `z w = ε`.  Also the standard diagram of genus one of the three-sphere,
with discs of radius `1/4` inside and outside the open set of its data.

## Main definitions

* `FloerAnalysis.StabilisationExample.oldMap`, `newMap`: the maps of the two summands.
-/

noncomputable section

namespace FloerAnalysis.StabilisationExample

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The three-sphere with a chosen point. -/
def baseSphere : BasedThreeManifold where
  carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  connectedSpace := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  orientation := Manifold.sphereOrientation 3
  basepoint := SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)

/-- The diagram of genus zero. -/
abbrev base : AnalyticDiagram baseSphere.orientation := SphereDiagram.analyticDiagram

/-- The complex structure as a path. -/
abbrev basePath : ℝ → ∀ x : SymmetricProductSpace base.Surface (base.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ) x :=
  fun _ => complexStructure (SymmetricProductSpace base.Surface (base.genus + 1 - 1))

/-- The coordinate of the torus at `(1, 1)`. -/
abbrev torusCoordinate : OpenPartialHomeomorph AngleTorus ℂ := chartAt ℂ (AngleTorus.mk 1 1)

/-- The coordinate takes every value with both parts in `(-π, π)`. -/
theorem mem_torusCoordinate_target {z : ℂ} (h : ‖z‖ < π) : z ∈ torusCoordinate.target := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt h)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt h)
  exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩

/-- The inverse coordinate. -/
theorem torusCoordinate_symm (z : ℂ) :
    torusCoordinate.symm z = AngleTorus.mk (Circle.exp z.re) (Circle.exp z.im) := by
  show (AngleTorus.chart _).symm z = _
  rw [AngleTorus.chart_symm_apply]
  simp [AngleTorus.mk]
  rfl

/-- The closed unit disc lies in the target. -/
theorem closedBall_subset_target : closedBall (0 : ℂ) 1 ⊆ torusCoordinate.target := fun z hz =>
  mem_torusCoordinate_target ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith [Real.two_le_pi]))

/-- An angle of absolute value at most one is not `π`. -/
theorem exp_ne_exp_pi {x : ℝ} (h : |x| ≤ 1) : Circle.exp x ≠ Circle.exp π := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  intro e
  have := congrArg (fun u : Circle => Complex.arg u) e
  have hp := Real.two_le_pi
  rw [Circle.arg_exp (by linarith) (by linarith), Circle.arg_exp (by linarith) le_rfl] at this
  linarith

/-- The new lower circle. -/
def newLower : Circle → AngleTorus := TorusCircles.meridianCurve (Circle.exp π) 0

/-- The new upper circle. -/
def newUpper : Circle → AngleTorus := TorusCircles.longitudeCurve (Circle.exp π) 0

/-- The two circles meet only at `(-1, -1)`. -/
theorem range_newLower_inter_range_newUpper :
    range newLower ∩ range newUpper = {AngleTorus.mk (Circle.exp π) (Circle.exp π)} := by
  ext q
  constructor
  · rintro ⟨⟨u, rfl⟩, v, hv⟩
    exact congrArg₂ AngleTorus.mk (congrArg Prod.fst hv).symm rfl
  · rintro rfl
    exact ⟨⟨_, rfl⟩, _, rfl⟩

/-- The two circles miss the closed unit disc of the coordinate. -/
theorem disjoint_disc_circles :
    Disjoint (torusCoordinate.symm '' closedBall 0 1) (range newLower ∪ range newUpper) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h
  rw [torusCoordinate_symm] at h
  have hz' := mem_closedBall_zero_iff.1 hz
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact exp_ne_exp_pi ((Complex.abs_im_le_norm z).trans hz') (congrArg Prod.snd hu).symm
  · exact exp_ne_exp_pi ((Complex.abs_re_le_norm z).trans hz') (congrArg Prod.fst hu).symm

/-- The disc at infinity of the sphere misses the basepoint of the diagram of genus zero. -/
theorem disjoint_disc_base : Disjoint (chartInfty.symm '' closedBall 0 1)
    ((⋃ i, range (base.lower i)) ∪ (⋃ i, range (base.upper i)) ∪ {base.basepoint}) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ((h | h) | h)
  · obtain ⟨i, -⟩ := mem_iUnion.1 h
    exact Nat.not_lt_zero _ i.isLt
  · obtain ⟨i, -⟩ := mem_iUnion.1 h
    exact Nat.not_lt_zero _ i.isLt
  · change sphereInv (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) at h
    have h' := congrArg sphereInv h
    rw [sphereInv_sphereInv, sphereInv_zero] at h'
    exact OnePoint.coe_ne_infty z h'

/-- The complex structure of the zero-fold symmetric product is smooth in both parameters. -/
theorem contMDiffOn_baseInterp :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ).tangent)
      𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace base.Surface (base.genus + 1 - 1)) =>
        (⟨a.2.1, basePath a.1.2 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (base.genus + 1 - 1) → ℂ)
            (SymmetricProductSpace base.Surface (base.genus + 1 - 1))))
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) :=
  ((ComplexStructurePath.contMDiff_tangent_smul_I
    (X := SymmetricProductSpace base.Surface (base.genus + 1 - 1))).comp contMDiff_snd).contMDiffOn

/-- The complex structure is nearly symmetric for the data of the diagram of genus zero. -/
theorem isNearlySymmetric_baseInterp :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk base.nearDiagonal base.metric basePath :=
  ComplexStructurePath.isNearlySymmetricPathFor_smul_I
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact absurd (fun i => absurd i.isLt (Nat.not_lt_zero _)) hp) _

/-- The map of the old summand: `ζ ↦ ε ζ` in the coordinate of the torus, that is `w = ε / z`. -/
def oldMap {ε : ℝ} (hε : 0 < ε) : OpenPartialHomeomorph (OnePoint ℂ) AngleTorus :=
  (chartZero ≫ₕ (Homeomorph.mulLeft₀ (ε : ℂ) (mod_cast hε.ne')).toOpenPartialHomeomorph ≫ₕ
    (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) 1) isOpen_ball ≫ₕ torusCoordinate.symm) :
    OpenPartialHomeomorph (OnePoint ℂ) AngleTorus)

/-- The map of the torus summand: the inclusion. -/
def newMap (ε : ℝ) (hε : ε ≤ 1) : OpenPartialHomeomorph AngleTorus AngleTorus :=
  (OpenPartialHomeomorph.ofSet (torusCoordinate.symm '' closedBall 0 ε)ᶜ
    ((isCompact_closedBall (0 : ℂ) ε).image_of_continuousOn (torusCoordinate.continuousOn_symm.mono
      ((closedBall_subset_closedBall hε).trans closedBall_subset_target))).isClosed.isOpen_compl :
    OpenPartialHomeomorph AngleTorus AngleTorus)

/-- The old map on a point of the plane. -/
theorem oldMap_coe {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    oldMap hε (ζ : OnePoint ℂ) = torusCoordinate.symm ((ε : ℂ) * ζ) := by
  show torusCoordinate.symm ((ε : ℂ) * chartZero (ζ : OnePoint ℂ)) = _
  rw [chartZero_coe]

/-- The source of the old map: the sphere without the disc of radius `ε` at infinity. -/
theorem mem_oldMap_source {ε : ℝ} (hε : 0 < ε) (x : OnePoint ℂ) :
    x ∈ (oldMap hε).source ↔ ∃ ζ : ℂ, x = ζ ∧ ‖(ε : ℂ) * ζ‖ < 1 := by
  induction x using OnePoint.rec with
  | infty =>
    simp only [oldMap, OpenPartialHomeomorph.trans_source, chartZero_source,
      OnePoint.infty_ne_coe, false_and, exists_false, iff_false]
    exact fun h => h.1.elim fun z hz => OnePoint.coe_ne_infty z hz
  | coe ζ =>
    simp only [oldMap, OpenPartialHomeomorph.trans_source, chartZero_source,
      Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.coe_mulLeft₀, OpenPartialHomeomorph.ofSet_source,
      OpenPartialHomeomorph.ofSet_apply, OpenPartialHomeomorph.symm_source]
    exact ⟨fun h => ⟨ζ, rfl, by simpa [chartZero_coe] using h.2.2.1⟩, fun ⟨ζ', e, h⟩ => by
      obtain rfl := OnePoint.coe_injective e
      have h' : (ε : ℂ) * chartZero (ζ : OnePoint ℂ) ∈ ball (0 : ℂ) 1 := by
        simpa [chartZero_coe] using h
      exact ⟨mem_range_self _, trivial, h',
        closedBall_subset_target (ball_subset_closedBall h')⟩⟩

/-- The two maps glue the sphere and the torus without their discs by `z w = ε` and cover the
torus. -/
theorem isGlued_oldMap_newMap {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (oldMap hε).source = (chartInfty.symm '' closedBall 0 ε)ᶜ ∧
      (newMap ε hε1.le).source = (torusCoordinate.symm '' closedBall 0 ε)ᶜ ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (oldMap hε) (oldMap hε).source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (newMap ε hε1.le) (newMap ε hε1.le).source ∧
      (oldMap hε).target ∪ (newMap ε hε1.le).target = univ ∧
      ∀ x ∈ (oldMap hε).source, ∀ y ∈ (newMap ε hε1.le).source,
        oldMap hε x = newMap ε hε1.le y ↔
          x ∈ chartInfty.source ∧ y ∈ torusCoordinate.source ∧ ‖chartInfty x‖ < 1 ∧
            chartInfty x * torusCoordinate y = (ε : ℂ) := by
  refine ⟨?_, rfl, ?_, mdifferentiableOn_id, ?_, ?_⟩
  · ext x
    refine (mem_oldMap_source hε x).trans ?_
    show _ ↔ x ∉ chartInfty.symm '' closedBall 0 ε
    induction x using OnePoint.rec with
    | infty =>
      simp only [OnePoint.infty_ne_coe, false_and, exists_false, false_iff, not_not]
      exact ⟨0, mem_closedBall_self hε.le, by simp [chartInfty_symm_apply]⟩
    | coe ζ =>
      constructor
      · rintro ⟨ζ', e, h⟩ ⟨z, hz, hzx⟩
        obtain rfl := OnePoint.coe_injective e
        rw [chartInfty_symm_apply] at hzx
        have hz0 : z ≠ 0 := by
          rintro rfl
          simp at hzx
        rw [sphereInv_coe_of_ne hz0] at hzx
        obtain rfl := OnePoint.coe_injective hzx
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε.le,
          ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 hz0)] at h
        exact absurd (mem_closedBall_zero_iff.1 hz) (not_le.2 h)
      · intro h
        refine ⟨ζ, rfl, ?_⟩
        by_contra h1
        have h0 : ζ ≠ 0 := by
          rintro rfl
          simp at h1
        refine h ⟨ζ⁻¹, mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 h0)]
          simpa [norm_mul, Real.norm_of_nonneg hε.le] using not_lt.1 h1
        · rw [chartInfty_symm_apply, sphereInv_coe_of_ne (inv_ne_zero h0), inv_inv]
  · intro x hx
    obtain ⟨ζ, rfl, h⟩ := (mem_oldMap_source hε x).1 hx
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) chartZero (ζ : OnePoint ℂ) :=
      ((contMDiffOn_of_mem_maximalAtlas (n := ω)
        (IsManifold.subset_maximalAtlas (Or.inl rfl))).mdifferentiableOn
        (by simp)).mdifferentiableAt (chartZero.open_source.mem_nhds (by simp [chartZero_source]))
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) torusCoordinate.symm ((ε : ℂ) * ζ) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas _)).mdifferentiableOn
        (by simp)).mdifferentiableAt (torusCoordinate.open_target.mem_nhds
          (closedBall_subset_target (mem_closedBall_zero_iff.2 h.le)))
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => (ε : ℂ) * z) (chartZero (ζ : OnePoint ℂ)) :=
      (differentiableAt_id.const_mul (ε : ℂ)).mdifferentiableAt
    exact h2.comp_of_eq _ (h3.comp _ h1) (by simp [chartZero_coe])
  · rw [eq_univ_iff_forall]
    intro q
    by_cases hq : q ∈ torusCoordinate.symm '' closedBall 0 ε
    · obtain ⟨w, hw, rfl⟩ := hq
      refine Or.inl ?_
      have hε' : (ε : ℂ) ≠ 0 := mod_cast hε.ne'
      rw [← show oldMap hε ((w / ε : ℂ) : OnePoint ℂ) = torusCoordinate.symm w by
        rw [oldMap_coe, mul_div_cancel₀ _ hε']]
      refine (oldMap hε).map_source ((mem_oldMap_source hε _).2 ⟨_, rfl, ?_⟩)
      rw [mul_div_cancel₀ _ hε']
      exact (mem_closedBall_zero_iff.1 hw).trans_lt hε1
    · exact Or.inr hq
  · intro x hx y hy
    obtain ⟨ζ, rfl, hζ⟩ := (mem_oldMap_source hε x).1 hx
    have hwt := closedBall_subset_target (mem_closedBall_zero_iff.2 hζ.le)
    show torusCoordinate.symm ((ε : ℂ) * chartZero (ζ : OnePoint ℂ)) = y ↔ _
    rw [chartZero_coe]
    constructor
    · rintro rfl
      have hgt : ε < ‖(ε : ℂ) * ζ‖ := by
        by_contra h
        exact hy ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
      have h0 : ζ ≠ 0 := by
        rintro rfl
        simp at hgt
        linarith
      have hc : chartInfty (ζ : OnePoint ℂ) = ζ⁻¹ := by
        rw [chartInfty_apply, sphereInv_coe_of_ne h0, chartZero_coe]
      refine ⟨?_, torusCoordinate.map_target hwt, ?_, ?_⟩
      · show (ζ : OnePoint ℂ) ∈ chartInfty.source
        rw [chartInfty_source, mem_preimage, sphereInv_coe_of_ne h0]
        exact mem_range_self _
      · show ‖chartInfty (ζ : OnePoint ℂ)‖ < 1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le] at hgt
        rw [hc, norm_inv]
        exact inv_lt_one_of_one_lt₀ (by nlinarith)
      · show chartInfty (ζ : OnePoint ℂ) * torusCoordinate (torusCoordinate.symm _) = _
        rw [hc, torusCoordinate.right_inv hwt]
        field_simp
    · rintro ⟨hxs, hys, -, hprod⟩
      change chartInfty (ζ : OnePoint ℂ) * torusCoordinate y = _ at hprod
      have h0 : ζ ≠ 0 := by
        rintro rfl
        change ((0 : ℂ) : OnePoint ℂ) ∈ chartInfty.source at hxs
        simp [chartInfty_source] at hxs
      rw [chartInfty_apply, sphereInv_coe_of_ne h0, chartZero_coe] at hprod
      have : torusCoordinate y = (ε : ℂ) * ζ := by
        rw [← hprod]; field_simp
      rw [← this]
      exact torusCoordinate.left_inv hys

/-! ### The standard diagram of genus one -/

/-- The tuples with both angles of cosine above one half. -/
def nearSet : Set (Fin 1 → AngleTorus) :=
  {p | 1 / 2 < ((p 0).1 : ℂ).re ∧ 1 / 2 < ((p 0).2 : ℂ).re}

/-- The set of both cosines above one half gives data around `(1, 1)`. -/
theorem data_nearSet :
    (∃ J, IsNearlySymmetric (range ∘ TorusSphereMaps.lowerCircle)
      (range ∘ TorusSphereMaps.upperCircle) {AngleTorus.mk 1 1}
      (SymmetricProductSpace.mk '' nearSet) AngleTorus.flatMetric J) ∧
    MeetsEveryRegion (range ∘ TorusSphereMaps.lowerCircle) (range ∘ TorusSphereMaps.upperCircle)
      {AngleTorus.mk 1 1} ∧
    Disjoint (closure (SymmetricProductSpace.mk '' nearSet))
      (torus (range ∘ TorusSphereMaps.lowerCircle) ∪
        torus (range ∘ TorusSphereMaps.upperCircle)) := by
  have hc₁ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).1 : ℂ).re :=
    Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp (continuous_apply 0)))
  have hc₂ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).2 : ℂ).re :=
    Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_snd.comp (continuous_apply 0)))
  refine TorusData.data_of_subset
    (P := {p | 1 / 2 ≤ ((p 0).1 : ℂ).re ∧ 1 / 2 ≤ ((p 0).2 : ℂ).re})
    ((isOpen_lt continuous_const hc₁).inter (isOpen_lt continuous_const hc₂))
    ((isClosed_le continuous_const hc₁).inter (isClosed_le continuous_const hc₂))
    (fun p hp => ⟨hp.1.le, hp.2.le⟩) ?_ (fun p hp h => ?_) fun p hp h => ?_
  · constructor <;> (show (1 : ℝ) / 2 < ((1 : Circle) : ℂ).re; norm_num)
  · have := hp.1
    rw [h, TorusData.coe_exp_pi] at this
    norm_num at this
  · have := hp.2
    rw [h, TorusData.coe_exp_pi] at this
    norm_num at this

/-- The standard embedding of the torus of two angles in the three-sphere. -/
def torusEmbed (p : AngleTorus) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold3.cliffordLower p.2 p.1

/-- The coordinates of the standard embedding. -/
theorem coe_torusEmbed (u v : Circle) :
    (torusEmbed (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2] :=
  Manifold3.coe_cliffordLower v u

/-- For the standard embedding of the torus of two angles and some basepoint, the meridian and
the longitude form the Heegaard diagram of genus one of the three-sphere with a complex
structure, between the two solid tori of the Clifford torus. -/
theorem exists_basepoint_isComplexHeegaardDiagram
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]) :
    ∃ z : AngleTorus, IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1
      {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (fun i => ι ∘ TorusSphereMaps.lowerCircle i) (fun i => ι ∘ TorusSphereMaps.upperCircle i) (fun _ => ι z) ι := by
  obtain ⟨-, -, α, β, -, -, hα, hβ⟩ := exists_clifford_data
  obtain ⟨w, hw⟩ := Manifold3.exists_clifford_basepoint
  have hd := Manifold3.isPointedHeegaardDiagram_clifford_sphere hα hβ hw
  obtain ⟨hemb, hrange⟩ := isEmbedding_and_range_of_coe_eq hι
  have hs := AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι
  have hzero : ((Circle.exp π : Circle) : ℂ).re = -1 ∧ ((Circle.exp π : Circle) : ℂ).im = 0 :=
    ⟨by simp [Circle.coe_exp], by simp [Circle.coe_exp]⟩
  have hl : (fun i => ι ∘ TorusSphereMaps.lowerCircle i) = α := funext fun i => funext fun u => Subtype.ext (by
    show (ι (AngleTorus.mk u (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hι, hα, hzero.1, hzero.2, zero_div])
  have hu : (fun i => ι ∘ TorusSphereMaps.upperCircle i) = β := funext fun i => funext fun u => Subtype.ext (by
    show (ι (AngleTorus.mk (Circle.exp π) u) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hι, hβ, hzero.1, hzero.2, zero_div])
  obtain ⟨z, hz⟩ : w ∈ Set.range ι := by
    rw [hrange]
    exact (hd.basepoint_mem 0).1
  refine ⟨z, ?_⟩
  have hw' : (fun _ : Fin 1 => ι z) = ![w] := funext fun i => by
    rw [hz, Subsingleton.elim i 0]; rfl
  rw [hl, hu, hw']
  refine ⟨hd, ⟨hd.isHeegaardSplitting, hemb, hs.1, hs.2, hrange,
      fun c c' s t ε hv hv' hc => pos_of_isHeegaardCrossing_clifford hι hv hv' hc⟩,
    fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2
      (fun u => congrFun (congrFun hl i) u) (hd.lower_isEmbedding i).injective
      (AngleTorus.contMDiff_fst _) fun s => ?_,
    fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2
      (fun u => congrFun (congrFun hu i) u) (hd.upper_isEmbedding i).injective
      (AngleTorus.contMDiff_snd _) fun t => ?_,
    fun i j s t hst => ?_⟩
  · exact (AngleTorus.deriv_chartAt_fst _ s).trans_ne one_ne_zero
  · exact (AngleTorus.deriv_chartAt_snd _ t).trans_ne Complex.I_ne_zero
  · rw [← congrFun (congrFun hl i) s, ← congrFun (congrFun hu j) t] at hst
    have hst' := hemb.injective hst
    obtain rfl : s = Circle.exp π := congrArg Prod.fst hst'
    obtain rfl : t = Circle.exp π := (congrArg Prod.snd hst').symm
    exact ⟨1, isHeegaardCrossing_clifford_exp_pi (hα i) (hβ j)⟩

/-- The standard diagram of genus one of the three-sphere, with basepoint `(1, 1)`. -/
def cliffordBase : AnalyticDiagram baseSphere.orientation :=
  let hd := (exists_basepoint_isComplexHeegaardDiagram coe_torusEmbed).choose_spec
  { genus := 1
    lowerBody := {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
    upperBody := {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
    Surface := AngleTorus
    nonemptySurface := ⟨AngleTorus.mk 1 1⟩
    inclusion := torusEmbed
    lower := TorusSphereMaps.lowerCircle
    upper := TorusSphereMaps.upperCircle
    basepoint := AngleTorus.mk 1 1
    isDiagram := isComplexHeegaardDiagram_basepoint hd fun _ =>
        ⟨fun ⟨_, hu⟩ => Circle.exp_pi_ne_one (congrArg Prod.snd hu),
          fun ⟨_, hu⟩ => Circle.exp_pi_ne_one (congrArg Prod.fst hu)⟩
    sphere_eq_const := fun _ _ hu hv huv _ => TorusSphereMaps.sphere_eq_const hu hv huv
    marked := {AngleTorus.mk 1 1}
    nearDiagonal := SymmetricProductSpace.mk '' nearSet
    metric := AngleTorus.flatMetric
    exists_isNearlySymmetric := data_nearSet.1
    meetsEveryRegion := data_nearSet.2.1
    basepoint_mem_marked := rfl
    disjoint_closure := data_nearSet.2.2 }

/-- The complex structure as a path on the torus. -/
abbrev cliffordPath : cliffordBase.StructurePath :=
  fun _ => complexStructure cliffordBase.SymProduct

/-- The coordinate, scaled by `4`, at the point of both angles `c`. -/
abbrev discChart (c : ℝ) : OpenPartialHomeomorph cliffordBase.Surface ℂ :=
  ((chartAt ℂ (AngleTorus.mk (Circle.exp c) (Circle.exp c)) ≫ₕ
    (Homeomorph.mulLeft₀ (4 : ℂ) (by norm_num)).toOpenPartialHomeomorph) :
    OpenPartialHomeomorph AngleTorus ℂ)

/-- The scaled coordinate is holomorphic. -/
theorem discChart_mem (c : ℝ) :
    discChart c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω cliffordBase.Surface := by
  refine Manifold.trans_mem_maximalAtlas_of_mem_groupoid
    (IsManifold.chart_mem_maximalAtlas _) ?_
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨(contDiff_const.mul contDiff_id).contDiffOn, (contDiff_const.mul contDiff_id).contDiffOn⟩

/-- The scaled coordinate takes every value of the closed unit disc. -/
theorem closedBall_subset_discChart_target (c : ℝ) :
    closedBall (0 : ℂ) 1 ⊆ (discChart c).target := fun z hz => by
  have h : ‖(4 : ℂ)⁻¹ * z‖ < π := by
    rw [norm_mul, norm_inv]
    norm_num
    linarith [Real.two_le_pi, mem_closedBall_zero_iff.1 hz]
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h)
  exact ⟨trivial, ⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩

/-- The angles of the points of the disc about `(c, c)` lie within `1/4` of `c`. -/
theorem exists_angles_of_mem_disc {c : ℝ} {q : cliffordBase.Surface}
    (hq : q ∈ (discChart c).symm '' closedBall 0 1) :
    ∃ a b : ℝ, |a - c| ≤ 1 / 4 ∧ |b - c| ≤ 1 / 4 ∧
      q = AngleTorus.mk (Circle.exp a) (Circle.exp b) := by
  obtain ⟨z, hz, rfl⟩ := hq
  have h4 : ‖(4 : ℂ)⁻¹ * z‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_inv]
    norm_num
    linarith [mem_closedBall_zero_iff.1 hz]
  refine ⟨c + ((4 : ℂ)⁻¹ * z).re, c + ((4 : ℂ)⁻¹ * z).im, ?_, ?_, ?_⟩
  · simpa using (Complex.abs_re_le_norm _).trans h4
  · simpa using (Complex.abs_im_le_norm _).trans h4
  · rw [Circle.exp_add, Circle.exp_add]
    rfl

/-- For `1/2 ≤ c ≤ π/2` the disc misses the circles and the basepoint. -/
theorem disjoint_disc_clifford {c : ℝ} (hc : 1 / 2 ≤ c) (hc' : c ≤ π / 2) :
    Disjoint ((discChart c).symm '' closedBall 0 1)
      ((⋃ i, range (cliffordBase.lower i)) ∪ (⋃ i, range (cliffordBase.upper i)) ∪
        {cliffordBase.basepoint}) := by
  rw [disjoint_left]
  intro q hq h
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_angles_of_mem_disc hq
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hp := Real.two_le_pi
  have hsa := Real.sin_pos_of_pos_of_lt_pi (x := a) (by linarith) (by linarith)
  have hsb := Real.sin_pos_of_pos_of_lt_pi (x := b) (by linarith) (by linarith)
  have hpi : ((Circle.exp π : Circle) : ℂ).im = 0 := by simp
  rcases h with (h | h) | h
  · obtain ⟨i, w, hw⟩ := mem_iUnion.1 h
    have := (congrArg (fun x : Circle => (x : ℂ).im) (congrArg Prod.snd hw)).symm.trans hpi
    simp [AngleTorus.mk, Circle.coe_exp] at this
    linarith
  · obtain ⟨i, w, hw⟩ := mem_iUnion.1 h
    have := (congrArg (fun x : Circle => (x : ℂ).im) (congrArg Prod.fst hw)).symm.trans hpi
    simp [AngleTorus.mk, Circle.coe_exp] at this
    linarith
  · have := congrArg (fun x : Circle => (x : ℂ).im) (congrArg Prod.fst h)
    simp [cliffordBase, AngleTorus.mk, Circle.coe_exp] at this
    linarith

/-- The disc about `(1/2, 1/2)` lies in the open set of the data. -/
theorem disc_half_mem_nearDiagonal (p : Fin (cliffordBase.genus + 1 - 1) → cliffordBase.Surface)
    (hp : ∃ k, p k ∈ (discChart (1 / 2)).symm '' closedBall 0 1) :
    SymmetricProductSpace.mk p ∈ cliffordBase.nearDiagonal := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨a, b, ha, hb, he⟩ := exists_angles_of_mem_disc hk
  have hcos : ∀ x : ℝ, |x - 1 / 2| ≤ 1 / 4 → 1 / 2 < Real.cos x := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  refine ⟨p, ?_, rfl⟩
  have he' : p (0 : Fin 1) = AngleTorus.mk (Circle.exp a) (Circle.exp b) :=
    (congrArg p (Subsingleton.elim (α := Fin 1) _ _)).trans he
  refine ⟨?_, ?_⟩
  · erw [he']
    simpa [AngleTorus.mk, Circle.coe_exp] using hcos a ha
  · erw [he']
    simpa [AngleTorus.mk, Circle.coe_exp] using hcos b hb

/-- The centre of both angles `π/2` lies outside the open set of the data. -/
theorem centre_notMem (p : Fin 1 → AngleTorus)
    (hp : p 0 = (discChart (π / 2)).symm 0) :
    SymmetricProductSpace.mk p ∉ cliffordBase.nearDiagonal := by
  rintro ⟨q, ⟨hq, -⟩, he⟩
  obtain rfl : q = p := TorusModel.mk_injective he
  obtain ⟨a, b, ha, -, hc⟩ := exists_angles_of_mem_disc (c := π / 2)
    (mem_image_of_mem (discChart (π / 2)).symm (mem_closedBall_self (x := (0 : ℂ)) zero_le_one))
  rw [hp] at hq
  erw [hc] at hq
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  simp [AngleTorus.mk, Circle.coe_exp] at hq
  have h1 := Real.abs_sin_le_abs (x := π / 2 - a)
  rw [Real.sin_pi_div_two_sub, abs_sub_comm] at h1
  linarith [le_abs_self (Real.cos a)]

/-- The complex structure is smooth in both parameters. -/
theorem contMDiffOn_cliffordInterp :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin (cliffordBase.genus + 1 - 1) → ℂ).tangent)
      𝓘(ℝ, Fin (cliffordBase.genus + 1 - 1) → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin (cliffordBase.genus + 1 - 1) → ℂ)
          cliffordBase.SymProduct =>
        (⟨a.2.1, cliffordPath a.1.2 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (cliffordBase.genus + 1 - 1) → ℂ) cliffordBase.SymProduct))
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) :=
  ((ComplexStructurePath.contMDiff_tangent_smul_I
    (X := cliffordBase.SymProduct)).comp contMDiff_snd).contMDiffOn

/-- The complex structure is nearly symmetric for the data of the standard diagram. -/
theorem isNearlySymmetric_cliffordInterp :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk cliffordBase.nearDiagonal
      cliffordBase.metric cliffordPath :=
  ComplexStructurePath.isNearlySymmetricPathFor_smul_I
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact absurd (fun i j _ => Subsingleton.elim (α := Fin 1) i j) hp) _

end FloerAnalysis.StabilisationExample

end
