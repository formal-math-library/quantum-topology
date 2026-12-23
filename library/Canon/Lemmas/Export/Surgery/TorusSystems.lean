/-
Straight circles and charts onto the plane on the flat torus.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Trisection.TorusCurves
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Systems of straight circles on the flat torus

The rows and columns of the torus `ℝ² / ℤ²`, smoothly embedded circles, and for each centre a
positive chart onto the whole plane of the open square of side `1` about it, which carries the
rows and columns that meet it to horizontal and vertical lines.

## Main results

* `Export.TorusSystem.squareChart`: the chart, with `Export.TorusSystem.squareChart_preservesAt`.
* `Export.TorusSystem.squareMap_mem_row_iff`: rows in the chart.
* `Export.TorusSystem.existsUnique_mem_component`: the pieces off two opposite rows or columns.
-/

open Set Filter Manifold Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Export.TorusSystem

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The row at height `a`, once round to the right. -/
def row (a : ℝ) : Circle → FlatTorus 2 :=
  circleDescent fun t => FlatTorus.proj !₂[t / (2 * π), a]

/-- The column at abscissa `b`, once round upwards. -/
def col (b : ℝ) : Circle → FlatTorus 2 :=
  circleDescent fun t => FlatTorus.proj !₂[b, t / (2 * π)]

/-- Rows repeat after a full turn. -/
theorem periodic_row (a : ℝ) :
    Function.Periodic (fun t => FlatTorus.proj !₂[t / (2 * π), a]) (2 * π) := fun t => by
  refine (FlatTorus.proj_eq_proj_iff.2 fun i => ?_).symm
  fin_cases i
  · exact ⟨1, by simp [add_div]⟩
  · exact ⟨0, by simp⟩

/-- Columns repeat after a full turn. -/
theorem periodic_col (b : ℝ) :
    Function.Periodic (fun t => FlatTorus.proj !₂[b, t / (2 * π)]) (2 * π) := fun t => by
  refine (FlatTorus.proj_eq_proj_iff.2 fun i => ?_).symm
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [add_div]⟩

/-- A straight path on the torus with velocity `v`. -/
theorem mfderiv_proj_comp {γ : ℝ → E2} {v : E2} {t : ℝ} (h : HasDerivAt γ v t) :
    mfderiv 𝓘(ℝ) (𝓡 2) (fun s => FlatTorus.proj (γ s)) t (1 : ℝ) = v := by
  have hm : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun s => FlatTorus.proj (γ s)) t
      ((mfderiv (𝓡 2) (𝓡 2) (FlatTorus.proj (d := 2)) (γ t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ v)) :=
    (((FlatTorus.contMDiff_proj 1).mdifferentiableAt one_ne_zero).hasMFDerivAt).comp t
      h.hasFDerivAt.hasMFDerivAt
  rw [hm.mfderiv, FlatTorus.mfderiv_proj]
  exact one_smul ℝ _

/-- A row is a smoothly embedded circle. -/
theorem isSmoothEmbedding_row (a : ℝ) : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (row a) := by
  have hd : ∀ t, HasDerivAt (fun s : ℝ => (!₂[s / (2 * π), a] : E2))
      !₂[(2 * π)⁻¹, 0] t := fun t => by
    have h : HasDerivAt (fun s : ℝ => ![s / (2 * π), a]) ![(2 * π)⁻¹, 0] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · simpa using (hasDerivAt_id t).div_const (2 * π)
        · simpa using hasDerivAt_const t a
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h
  refine isSmoothEmbedding_circleDescent (by simp)
    ((FlatTorus.contMDiff_proj ∞).comp (contDiff_euclidean.2 fun i => ?_).contMDiff)
    (periodic_row a) (fun t h0 => ?_) fun s t h => ?_
  · fin_cases i
    · exact contDiff_id.div_const (2 * π)
    · exact contDiff_const
  · have h1 := congrArg (fun A : ℝ →L[ℝ] E2 => A (1 : ℝ) 0) h0
    have h2 := congrArg (fun v : E2 => v 0) (mfderiv_proj_comp (hd t))
    simp at h1 h2
    exact absurd (h1.symm.trans h2) (by positivity)
  · obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h 0
    refine ⟨-n, ?_⟩
    simp at hn
    field_simp at hn
    push_cast
    linarith

/-- A column is a smoothly embedded circle. -/
theorem isSmoothEmbedding_col (b : ℝ) : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (col b) := by
  have hd : ∀ t, HasDerivAt (fun s : ℝ => (!₂[b, s / (2 * π)] : E2))
      !₂[0, (2 * π)⁻¹] t := fun t => by
    have h : HasDerivAt (fun s : ℝ => ![b, s / (2 * π)]) ![0, (2 * π)⁻¹] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · simpa using hasDerivAt_const t b
        · simpa using (hasDerivAt_id t).div_const (2 * π)
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h
  refine isSmoothEmbedding_circleDescent (by simp)
    ((FlatTorus.contMDiff_proj ∞).comp (contDiff_euclidean.2 fun i => ?_).contMDiff)
    (periodic_col b) (fun t h0 => ?_) fun s t h => ?_
  · fin_cases i
    · exact contDiff_const
    · exact contDiff_id.div_const (2 * π)
  · have h1 := congrArg (fun A : ℝ →L[ℝ] E2 => A (1 : ℝ) 1) h0
    have h2 := congrArg (fun v : E2 => v 1) (mfderiv_proj_comp (hd t))
    simp at h1 h2
    exact absurd (h1.symm.trans h2) (by positivity)
  · obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h 1
    refine ⟨-n, ?_⟩
    simp at hn
    field_simp at hn
    push_cast
    linarith

/-- The points of a row. -/
theorem mem_range_row_iff (a : ℝ) (q : E2) :
    FlatTorus.proj q ∈ range (row a) ↔ ∃ n : ℤ, q 1 = a + n := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 hz 1
    exact ⟨n, by simp at hn; linarith⟩
  · rintro ⟨n, hn⟩
    refine ⟨Circle.exp (2 * π * q 0), ?_⟩
    rw [row, circleDescent_exp (periodic_row a)]
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨n, by simp [hn]⟩

/-- The points of a column. -/
theorem mem_range_col_iff (b : ℝ) (q : E2) :
    FlatTorus.proj q ∈ range (col b) ↔ ∃ n : ℤ, q 0 = b + n := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 hz 0
    exact ⟨n, by simp at hn; linarith⟩
  · rintro ⟨n, hn⟩
    refine ⟨Circle.exp (2 * π * q 1), ?_⟩
    rw [col, circleDescent_exp (periodic_col b)]
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨n, by simp [hn]⟩
    · exact ⟨0, by simp⟩

/-- The torus is a closed surface of genus one. -/
theorem isOfType_flatTorus : Surface.IsOfType (FlatTorus 2) 1 0 0 :=
  Surface.IsOfType.of_homeomorph Surface.isOfType_torus
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ Trisection.TorusCurves.coord_bijective)
      Trisection.TorusCurves.continuous_coord).symm

/-! ### Maps into the torus -/

/-- A map of the plane with derivative of positive determinant preserves the orientation. -/
theorem preservesAt_of_hasFDerivAt {f : E2 → E2} {x : E2} (A : E2 ≃L[ℝ] E2)
    (hf : HasFDerivAt f (A : E2 →L[ℝ] E2) x)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : E2 →ₗ[ℝ] E2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2) f x := by
  obtain ⟨B, hB, hBo⟩ := Manifold.Orientation.euclidean_preserves_of_det_pos A hA x
  refine ⟨B, fun v => ?_, hBo⟩
  refine (hB v).trans ?_
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, A.fderiv, hf.fderiv]
  rfl

/-- The projection of the plane onto the torus preserves orientation. -/
theorem preservesAt_proj (x : E2) :
    (Manifold.Orientation.euclidean 2).PreservesAt (FlatTorus.orientation 2) FlatTorus.proj x := by
  refine ⟨LinearEquiv.refl ℝ E2, fun v => ?_, ?_⟩
  · rw [FlatTorus.mfderiv_proj]
    rfl
  · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := E2)
      (Fin (Module.finrank ℝ E2))) _

/-- The diagonal map with positive entries. -/
def diagonal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : E2 ≃L[ℝ] E2 :=
  ({ toFun := fun x => !₂[a * x 0, b * x 1]
     invFun := fun x => !₂[a⁻¹ * x 0, b⁻¹ * x 1]
     map_add' := fun x y => by ext j; fin_cases j <;> simp [mul_add]
     map_smul' := fun r x => by ext j; fin_cases j <;> simp [mul_left_comm]
     left_inv := fun x => by ext j; fin_cases j <;> simp [ha.ne', hb.ne']
     right_inv := fun x => by ext j; fin_cases j <;> simp [ha.ne', hb.ne'] } :
    E2 ≃ₗ[ℝ] E2).toContinuousLinearEquiv

/-- The diagonal map has determinant the product of its entries. -/
theorem det_diagonal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    LinearMap.det ((diagonal a b ha hb).toLinearEquiv : E2 →ₗ[ℝ] E2) = a * b := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, diagonal]

/-- The derivative of a map that acts on each coordinate. -/
theorem hasFDerivAt_pair {F G : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : E2}
    (hF : HasDerivAt F a (u 0)) (hG : HasDerivAt G b (u 1)) :
    HasFDerivAt (fun x : E2 => (!₂[F (x 0), G (x 1)] : E2))
      (diagonal a b ha hb : E2 →L[ℝ] E2) u := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro j
  rw [hasFDerivWithinAt_univ]
  fin_cases j
  · refine ((hF.comp_hasFDerivAt u (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      ).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun x => by simp)
    ext x
    simp [diagonal]
  · refine ((hG.comp_hasFDerivAt u (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      ).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun x => by simp)
    ext x
    simp [diagonal]

/-- The plane onto the open square of side one about `c`. -/
def squeeze (c u : E2) : E2 :=
  !₂[c 0 + Real.arctan (u 0) / π, c 1 + Real.arctan (u 1) / π]

/-- The plane onto the square about `c` in the torus. -/
def squareMap (c : E2) : E2 → FlatTorus 2 := fun u => FlatTorus.proj (squeeze c u)

/-- The squeeze is smooth. -/
theorem contDiff_squeeze (c : E2) : ContDiff ℝ ∞ (squeeze c) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add ((Real.contDiff_arctan.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div_const π)
  · exact contDiff_const.add ((Real.contDiff_arctan.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div_const π)

/-- The squeeze has a positive diagonal derivative everywhere. -/
theorem hasFDerivAt_squeeze (c u : E2) : ∃ A : E2 ≃L[ℝ] E2,
    HasFDerivAt (squeeze c) (A : E2 →L[ℝ] E2) u ∧
      0 < LinearMap.det (A.toLinearEquiv : E2 →ₗ[ℝ] E2) := by
  have hp : ∀ x : ℝ, 0 < 1 / (1 + x ^ 2) / π := fun x => by positivity
  exact ⟨diagonal _ _ (hp (u 0)) (hp (u 1)),
    hasFDerivAt_pair (hp _) (hp _) (((Real.hasDerivAt_arctan _).div_const π).const_add (c 0))
      (((Real.hasDerivAt_arctan _).div_const π).const_add (c 1)),
    (det_diagonal _ _ (hp _) (hp _)).symm ▸ mul_pos (hp _) (hp _)⟩

/-- The coordinates of the squeezed plane differ by less than one half from the centre. -/
theorem abs_arctan_div_lt (x : ℝ) : |Real.arctan x / π| < 1 / 2 := by
  have hpi := Real.pi_pos
  rw [abs_div, abs_of_pos hpi, div_lt_iff₀ hpi, abs_lt]
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x]

/-- An integer of absolute value less than one is zero. -/
theorem int_eq_zero {n : ℤ} {x : ℝ} (h : x = n) (hx : |x| < 1) : x = 0 := by
  subst h
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hx
  simp [hx]

/-- The square is embedded. -/
theorem squareMap_injective (c : E2) : Function.Injective (squareMap c) := by
  intro u v h
  have key : ∀ x y : ℝ, (∃ n : ℤ, Real.arctan y / π - Real.arctan x / π = n) → x = y := by
    rintro x y ⟨n, hn⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arctan_div_lt x)
    obtain ⟨h3, h4⟩ := abs_lt.1 (abs_arctan_div_lt y)
    have := int_eq_zero hn (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine Real.arctan_injective ?_
    field_simp at this
    linarith
  have h0 := FlatTorus.proj_eq_proj_iff.1 h 0
  have h1 := FlatTorus.proj_eq_proj_iff.1 h 1
  simp only [squeeze, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_add_left_eq_sub] at h0 h1
  ext i
  fin_cases i
  · exact key _ _ h0
  · exact key _ _ h1

/-- The square is open and embedded. -/
theorem isOpenEmbedding_squareMap (c : E2) : IsOpenEmbedding (squareMap c) := by
  refine .of_continuous_injective_isOpenMap
    (FlatTorus.continuous_proj.comp (contDiff_squeeze c).continuous) (squareMap_injective c)
    (FlatTorus.isOpenMap_proj.comp ?_)
  choose A hA _ using hasFDerivAt_squeeze c
  exact isOpenMap_of_hasStrictFDerivAt_equiv fun u =>
    (contDiff_squeeze c).contDiffAt.hasStrictFDerivAt' (hA u) (by simp)

/-- The chart of the square about `c` onto the plane. -/
def squareChart (c : E2) : OpenPartialHomeomorph (FlatTorus 2) E2 :=
  ((isOpenEmbedding_squareMap c).toOpenPartialHomeomorph (squareMap c)).symm

/-- The chart inverts the square map. -/
theorem squareChart_apply (c u : E2) : squareChart c (squareMap c u) = u :=
  (isOpenEmbedding_squareMap c).toOpenPartialHomeomorph_left_inv _

/-- The chart is defined on the square. -/
theorem squareChart_source (c : E2) : (squareChart c).source = range (squareMap c) := by
  rw [squareChart, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]

/-- The chart is onto the plane. -/
theorem squareChart_target (c : E2) : (squareChart c).target = univ := by
  rw [squareChart, OpenPartialHomeomorph.symm_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source]

/-- The square map is smooth. -/
theorem contMDiff_squareMap (c : E2) : ContMDiff (𝓡 2) (𝓡 2) ∞ (squareMap c) :=
  (FlatTorus.contMDiff_proj ∞).comp (contDiff_squeeze c).contMDiff

/-- The chart is smooth. -/
theorem contMDiffAt_squareChart (c u : E2) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (squareChart c) (squareMap c u) := by
  set hl := FlatTorus.isLocalDiffeomorph_proj (d := 2) ∞ (squeeze c u)
  let unsqueeze : E2 → E2 := fun z => !₂[Real.tan (π * (z 0 - c 0)), Real.tan (π * (z 1 - c 1))]
  have hun : ∀ w, unsqueeze (squeeze c w) = w := fun w => by
    ext i
    fin_cases i <;>
      simp [unsqueeze, squeeze, mul_div_cancel₀ _ Real.pi_ne_zero, Real.tan_arctan]
  have hinv : hl.localInverse (squareMap c u) = squeeze c u :=
    hl.localInverse_left_inv hl.localInverse_mem_target
  have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ hl.localInverse (squareMap c u) :=
    hl.contmdiffOn_localInverse.contMDiffAt
      (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
  have hu : ContMDiffAt (𝓡 2) (𝓡 2) ∞ unsqueeze (hl.localInverse (squareMap c u)) := by
    rw [hinv]
    refine (contDiffAt_euclidean.2 fun i => ?_).contMDiffAt
    have hcos : ∀ x : ℝ, Real.cos (π * (Real.arctan x / π)) ≠ 0 := fun x => by
      rw [mul_div_cancel₀ _ Real.pi_ne_zero]
      exact (Real.cos_arctan_pos x).ne'
    fin_cases i
    · exact (Real.contDiffAt_tan.2 (by simpa [squeeze] using hcos (u 0))).comp _
        (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
          contDiff_const)).contDiffAt
    · exact (Real.contDiffAt_tan.2 (by simpa [squeeze] using hcos (u 1))).comp _
        (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub
          contDiff_const)).contDiffAt
  refine (hu.comp _ hs).congr_of_eventuallyEq ?_
  choose A hA _ using hasFDerivAt_squeeze c
  have hop : IsOpenMap (squeeze c) := isOpenMap_of_hasStrictFDerivAt_equiv fun w =>
    (contDiff_squeeze c).contDiffAt.hasStrictFDerivAt' (hA w) (by simp)
  have hev : ∀ᶠ y in 𝓝 (squareMap c u), hl.localInverse y ∈ range (squeeze c) :=
    hs.continuousAt.eventually (by
      rw [hinv]
      exact hop.isOpen_range.mem_nhds (mem_range_self u))
  filter_upwards [hev, hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source]
    with y ⟨w, hw⟩ hys
  have hy : squareMap c w = y := by
    rw [squareMap, hw, hl.localInverse_right_inv hys]
  rw [Function.comp_apply, ← hw, hun, ← hy, squareChart_apply]

/-- The chart belongs to the smooth structure. -/
theorem squareChart_mem_maximalAtlas (c : E2) :
    squareChart c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (FlatTorus 2) := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (fun x hx => ?_) ?_
  · rw [squareChart_source] at hx
    obtain ⟨u, rfl⟩ := hx
    exact (contMDiffAt_squareChart c u).contMDiffWithinAt
  · exact (contMDiff_squareMap c).contMDiffOn

/-- The square map preserves orientation. -/
theorem preservesAt_squareMap (c u : E2) :
    (Manifold.Orientation.euclidean 2).PreservesAt (FlatTorus.orientation 2) (squareMap c) u := by
  obtain ⟨A, hA, hdet⟩ := hasFDerivAt_squeeze c u
  exact (preservesAt_proj (squeeze c u)).comp (preservesAt_of_hasFDerivAt A hA hdet)
    ((FlatTorus.contMDiff_proj 1).mdifferentiableAt one_ne_zero)
    ((contDiff_squeeze c).contMDiff.mdifferentiableAt (by simp))

/-- The chart is positive. -/
theorem squareChart_preservesAt (c : E2) {x : FlatTorus 2} (hx : x ∈ (squareChart c).source) :
    (FlatTorus.orientation 2).PreservesAt (Manifold.Orientation.euclidean 2) (squareChart c) x := by
  rw [squareChart_source] at hx
  obtain ⟨u, rfl⟩ := hx
  refine (preservesAt_squareMap c u).of_comp_right ?_
    ((contMDiffAt_squareChart c u).mdifferentiableAt (by simp))
    ((contMDiff_squareMap c).mdifferentiableAt (by simp))
  exact (Manifold.Orientation.preservesAt_id _ u).congr_of_eventuallyEq
    (.of_forall fun v => (squareChart_apply c v).symm)

/-- A row within one half of the centre is a horizontal line of the chart. -/
theorem squareMap_mem_row_iff (c u : E2) {d : ℝ} (hd : |d| < 1 / 2) :
    squareMap c u ∈ range (row (c 1 + d)) ↔ u 1 = Real.tan (π * d) := by
  rw [squareMap, mem_range_row_iff]
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arctan_div_lt (u 1))
  obtain ⟨h3, h4⟩ := abs_lt.1 hd
  constructor
  · rintro ⟨n, hn⟩
    simp [squeeze] at hn
    have h0 := int_eq_zero (n := n) (x := Real.arctan (u 1) / π - d) (by linarith)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [show π * d = Real.arctan (u 1) by
      rw [← mul_div_cancel₀ (Real.arctan (u 1)) Real.pi_ne_zero]; congr 1; linarith,
      Real.tan_arctan]
  · intro h
    refine ⟨0, ?_⟩
    simp [squeeze, h]
    rw [Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    field_simp

/-- The opposite row misses the square. -/
theorem squareMap_notMem_row (c u : E2) {a : ℝ} (ha : ∃ n : ℤ, a = c 1 + 1 / 2 + n) :
    squareMap c u ∉ range (row a) := by
  rw [squareMap, mem_range_row_iff]
  rintro ⟨n, hn⟩
  obtain ⟨m, rfl⟩ := ha
  simp [squeeze] at hn
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arctan_div_lt (u 1))
  have h3 : ((m + n : ℤ) : ℝ) < 0 := by push_cast; linarith
  have h4 : ((-1 : ℤ) : ℝ) < ((m + n : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_lt] at h4
  norm_cast at h3
  omega

/-- A column through the centre is the vertical axis of the chart. -/
theorem squareMap_mem_col_iff (c u : E2) :
    squareMap c u ∈ range (col (c 0)) ↔ u 0 = 0 := by
  rw [squareMap, mem_range_col_iff]
  constructor
  · rintro ⟨n, hn⟩
    simp [squeeze] at hn
    have h0 := int_eq_zero (n := n) (x := Real.arctan (u 0) / π) (by linarith)
      ((abs_arctan_div_lt (u 0)).trans (by norm_num))
    simpa [Real.pi_ne_zero] using h0
  · intro h
    exact ⟨0, by simp [squeeze, h]⟩

/-- The opposite column misses the square. -/
theorem squareMap_notMem_col (c u : E2) {b : ℝ} (hb : ∃ n : ℤ, b = c 0 + 1 / 2 + n) :
    squareMap c u ∉ range (col b) := by
  rw [squareMap, mem_range_col_iff]
  rintro ⟨n, hn⟩
  obtain ⟨m, rfl⟩ := hb
  simp [squeeze] at hn
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arctan_div_lt (u 0))
  have h3 : ((m + n : ℤ) : ℝ) < 0 := by push_cast; linarith
  have h4 : ((-1 : ℤ) : ℝ) < ((m + n : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_lt] at h4
  norm_cast at h3
  omega

/-- The centre lies in the square. -/
theorem squareMap_zero (c : E2) : squareMap c 0 = FlatTorus.proj c := by
  refine congrArg FlatTorus.proj ?_
  ext i
  fin_cases i <;> simp [squeeze]

/-! ### Two opposite rows or columns -/

/-- The height over the two opposite circles `q j ∈ {0, 1/2}`: positive on one side of them,
negative on the other. -/
def side (j : Fin 2) (q : FlatTorus 2) : ℝ :=
  (![(Trisection.TorusCurves.coord q).1, (Trisection.TorusCurves.coord q).2] j : ℂ).im

/-- The side at a point of the plane is a sine. -/
theorem side_proj (j : Fin 2) (x : E2) :
    side j (FlatTorus.proj x) = Real.sin (2 * π * x j) := by
  rw [side, Trisection.TorusCurves.coord_proj]
  fin_cases j <;> simp [Circle.coe_exp, Complex.exp_im]

/-- The side is continuous. -/
theorem continuous_side (j : Fin 2) : Continuous (side j) := by
  fin_cases j
  · exact Complex.continuous_im.comp (continuous_subtype_val.comp
      Trisection.TorusCurves.continuous_coord.fst)
  · exact Complex.continuous_im.comp (continuous_subtype_val.comp
      Trisection.TorusCurves.continuous_coord.snd)

/-- The side vanishes exactly at the whole and half numbers. -/
theorem sin_two_pi_mul_eq_zero_iff (x : ℝ) :
    Real.sin (2 * π * x) = 0 ↔ ∃ n : ℤ, x = 0 + n ∨ x = 1 / 2 + n := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hx : x = m / 2 := by
      have h : (m : ℝ) = 2 * x := mul_right_cancel₀ Real.pi_ne_zero (by rw [hm]; ring)
      linarith
    obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m
    · exact ⟨n, Or.inl (by rw [hx]; push_cast; ring)⟩
    · exact ⟨n, Or.inr (by rw [hx]; push_cast; ring)⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact ⟨2 * n, by push_cast; ring⟩
    · exact ⟨2 * n + 1, by push_cast; ring⟩

/-- The two opposite rows are where the second side vanishes. -/
theorem circleSet_rows :
    Manifold3.circleSet ![row 0, row (1 / 2)] = {q | side 1 q = 0} := by
  ext q
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  simp only [Manifold3.circleSet, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_range_row_iff, mem_ofPred_eq, side_proj, sin_two_pi_mul_eq_zero_iff,
    exists_or]

/-- The two opposite columns are where the first side vanishes. -/
theorem circleSet_cols :
    Manifold3.circleSet ![col 0, col (1 / 2)] = {q | side 0 q = 0} := by
  ext q
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  simp only [Manifold3.circleSet, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_range_col_iff, mem_ofPred_eq, side_proj, sin_two_pi_mul_eq_zero_iff,
    exists_or]

/-- The half of the torus with coordinate `j` strictly between `a` and `a + 1/2` modulo one is
preconnected. -/
theorem isPreconnected_strip (j : Fin 2) (a : ℝ) :
    IsPreconnected (FlatTorus.proj '' {x : EuclideanSpace ℝ (Fin 2) | x j ∈ Ioo a (a + 1 / 2)}) :=
  ((convex_Ioo a (a + 1 / 2)).linear_preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) j : E2 →L[ℝ] ℝ) : E2 →ₗ[ℝ] ℝ)).isPreconnected.image _
      FlatTorus.continuous_proj.continuousOn

/-- Off one row, or one column, the torus is in one piece. -/
theorem mem_component_compl (j : Fin 2) {C : Set (FlatTorus 2)} {a b : E2}
    (ha : FlatTorus.proj a ∈ Cᶜ)
    (hC : ∀ q : E2, FlatTorus.proj q ∈ C ↔ ∃ n : ℤ, q j = 0 + n) (hb : ¬ ∃ n : ℤ, b j = 0 + n) :
    FlatTorus.proj b ∈ connectedComponentIn Cᶜ (FlatTorus.proj a) := by
  set P := {x : EuclideanSpace ℝ (Fin 2) | x j ∈ Ioo (0 : ℝ) 1}
  have hshift : ∀ q : E2, FlatTorus.proj q ∉ C → FlatTorus.proj q ∈ FlatTorus.proj '' P := by
    intro q hq
    refine ⟨q - ((⌊q j⌋ : ℝ)) • EuclideanSpace.single j (1 : ℝ), ?_,
      FlatTorus.proj_eq_proj_iff.2 fun i => ?_⟩
    · refine ⟨lt_of_le_of_ne ?_ fun h => hq ((hC q).2 ⟨⌊q j⌋, ?_⟩), ?_⟩
      · simp
      · simp at h
        rw [zero_add]
        exact sub_eq_zero.1 ((Int.self_sub_floor (q j)).trans h.symm)
      · simp [Int.fract_lt_one]
    · by_cases hij : i = j
      · exact ⟨⌊q j⌋, by subst hij; simp⟩
      · exact ⟨0, by simp [hij]⟩
  refine (((convex_Ioo (0 : ℝ) 1).linear_preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) j : E2 →L[ℝ] ℝ) : E2 →ₗ[ℝ] ℝ)).isPreconnected.image _
      FlatTorus.continuous_proj.continuousOn).subset_connectedComponentIn (hshift a ha) ?_
    (hshift b fun h => hb ((hC b).1 h))
  rintro _ ⟨x, hx, rfl⟩ h
  obtain ⟨n, hn⟩ := (hC x).1 h
  obtain ⟨h1, h2⟩ : x j ∈ Ioo (0 : ℝ) 1 := hx
  rw [hn, zero_add] at h1 h2
  norm_cast at h1 h2
  omega

/-- Off two opposite circles each piece contains exactly one of two points on different sides. -/
theorem existsUnique_mem_component (j : Fin 2) {w : Fin 2 → E2}
    (h0 : w 0 j ∈ Ioo (0 : ℝ) (1 / 2)) (h1 : w 1 j ∈ Ioo (1 / 2 : ℝ) 1) {q : FlatTorus 2}
    (hq : q ∈ {p | side j p = 0}ᶜ) :
    ∃! i, FlatTorus.proj (w i) ∈ connectedComponentIn {p | side j p = 0}ᶜ q := by
  have hsub : connectedComponentIn {p | side j p = 0}ᶜ q ⊆ {p | side j p = 0}ᶜ :=
    connectedComponentIn_subset _ _
  have hpos : ∀ x : ℝ, x ∈ Ioo (0 : ℝ) (1 / 2) → 0 < Real.sin (2 * π * x) := fun x hx =>
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hx.1, Real.pi_pos])
      (by nlinarith [hx.2, Real.pi_pos])
  have hneg : ∀ x : ℝ, x ∈ Ioo (1 / 2 : ℝ) 1 → Real.sin (2 * π * x) < 0 := fun x hx => by
    rw [show 2 * π * x = 2 * π * (x - 1 / 2) + π by ring, Real.sin_add_pi]
    linarith [hpos (x - 1 / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  -- a point with its `j`-th coordinate in a half lies in the component of that half
  have hin : ∀ (a : ℝ) (x z : E2), (∀ y : ℝ, y ∈ Ioo a (a + 1 / 2) → Real.sin (2 * π * y) ≠ 0) →
      x j ∈ Ioo a (a + 1 / 2) → z j ∈ Ioo a (a + 1 / 2) →
      FlatTorus.proj z ∈ connectedComponentIn {p | side j p = 0}ᶜ (FlatTorus.proj x) := by
    intro a x z ha hx hz
    refine (isPreconnected_strip j a).subset_connectedComponentIn (mem_image_of_mem _ hx) ?_
      (mem_image_of_mem _ hz)
    rintro _ ⟨y, hy, rfl⟩ h
    rw [mem_ofPred_eq, side_proj] at h
    exact ha _ hy h
  -- the sign of the side is constant on the component
  have hsign : ∀ i i' : Fin 2,
      FlatTorus.proj (w i) ∈ connectedComponentIn {p | side j p = 0}ᶜ q →
      FlatTorus.proj (w i') ∈ connectedComponentIn {p | side j p = 0}ᶜ q →
      0 < side j (FlatTorus.proj (w i)) → 0 < side j (FlatTorus.proj (w i')) := by
    intro i i' hi hi' hp
    by_contra hn
    obtain ⟨p, hpC, hp0⟩ := isPreconnected_connectedComponentIn.intermediate_value hi' hi
      (continuous_side j).continuousOn ⟨not_lt.1 hn, hp.le⟩
    exact hsub hpC hp0
  have hw0 : 0 < side j (FlatTorus.proj (w 0)) := by rw [side_proj]; exact hpos _ h0
  have hw1 : side j (FlatTorus.proj (w 1)) < 0 := by rw [side_proj]; exact hneg _ h1
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  set y := x - ((⌊x j⌋ : ℝ)) • EuclideanSpace.single j (1 : ℝ) with hy
  have hxy : FlatTorus.proj y = FlatTorus.proj x := FlatTorus.proj_eq_proj_iff.2 fun i => by
    by_cases hij : i = j
    · exact ⟨⌊x j⌋, by subst hij; simp [hy]⟩
    · exact ⟨0, by simp [hy, hij]⟩
  have hyj : y j = Int.fract (x j) := by simp [hy, Int.self_sub_floor]
  have hne : Real.sin (2 * π * y j) ≠ 0 := fun h => hq (by
    rw [mem_ofPred_eq, ← hxy, side_proj]; exact h)
  rw [← hxy]
  rcases lt_trichotomy (y j) (1 / 2) with h | h | h
  · have h' : y j ∈ Ioo (0 : ℝ) (0 + 1 / 2) := by
      refine ⟨lt_of_le_of_ne (hyj ▸ Int.fract_nonneg _) fun e => hne ?_, by linarith⟩
      rw [← e, mul_zero, Real.sin_zero]
    have h0' : w 0 j ∈ Ioo (0 : ℝ) (0 + 1 / 2) := ⟨h0.1, by linarith [h0.2]⟩
    have hmem := hin 0 y (w 0) (fun z hz => (hpos z ⟨hz.1, by linarith [hz.2]⟩).ne') h' h0'
    refine ⟨0, hmem, fun i hi => ?_⟩
    fin_cases i
    · rfl
    · exact absurd (hsign 0 1 (hxy ▸ hmem) (hxy ▸ hi) hw0) (not_lt.2 hw1.le)
  · exact absurd (by rw [h, show 2 * π * (1 / 2) = π by ring, Real.sin_pi]) hne
  · have h' : y j ∈ Ioo (1 / 2 : ℝ) (1 / 2 + 1 / 2) :=
      ⟨h, by rw [hyj]; linarith [Int.fract_lt_one (x j)]⟩
    have h1' : w 1 j ∈ Ioo (1 / 2 : ℝ) (1 / 2 + 1 / 2) := ⟨h1.1, by linarith [h1.2]⟩
    have hmem := hin (1 / 2) y (w 1)
      (fun z hz => (hneg z ⟨hz.1, by linarith [hz.2]⟩).ne) h' h1'
    refine ⟨1, hmem, fun i hi => ?_⟩
    fin_cases i
    · exact absurd (hsign 0 1 (hxy ▸ hi) (hxy ▸ hmem) hw0) (not_lt.2 hw1.le)
    · rfl

/-- Two opposite rows. -/
def rows : Fin 2 → Circle → FlatTorus 2 := ![row 0, row (1 / 2)]

/-- Two opposite columns. -/
def cols : Fin 2 → Circle → FlatTorus 2 := ![col 0, col (1 / 2)]

/-- Two points of the torus. -/
def points (a b : E2) : Fin 2 → FlatTorus 2 := fun i => FlatTorus.proj (![a, b] i)

/-- A whole number is no half of an odd number. -/
theorem zero_add_ne_half_add (n m : ℤ) : (0 : ℝ) + n ≠ 1 / 2 + m := fun h => by
  have h2 : ((2 * (n - m) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

/-- The two rows are disjoint. -/
theorem rows_disjoint : Pairwise fun i j => Disjoint (range (rows i)) (range (rows j)) := by
  have h : Disjoint (range (row 0)) (range (row (1 / 2))) := disjoint_left.2 fun q h h' => by
    obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
    obtain ⟨n, hn⟩ := (mem_range_row_iff 0 x).1 h
    obtain ⟨m, hm⟩ := (mem_range_row_iff (1 / 2) x).1 h'
    exact zero_add_ne_half_add n m (hn.symm.trans hm)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm

/-- The two columns are disjoint. -/
theorem cols_disjoint : Pairwise fun i j => Disjoint (range (cols i)) (range (cols j)) := by
  have h : Disjoint (range (col 0)) (range (col (1 / 2))) := disjoint_left.2 fun q h h' => by
    obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
    obtain ⟨n, hn⟩ := (mem_range_col_iff 0 x).1 h
    obtain ⟨m, hm⟩ := (mem_range_col_iff (1 / 2) x).1 h'
    exact zero_add_ne_half_add n m (hn.symm.trans hm)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm

/-- The two rows are smoothly embedded. -/
theorem isSmoothEmbedding_rows (i : Fin 2) : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (rows i) := by
  fin_cases i <;> exact isSmoothEmbedding_row _

/-- The two columns are smoothly embedded. -/
theorem isSmoothEmbedding_cols (i : Fin 2) : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (cols i) := by
  fin_cases i <;> exact isSmoothEmbedding_col _

/-- In a chart centred on one of two opposite circles, these are the line through the centre. -/
theorem side_squareMap_eq_zero_iff (j : Fin 2) (q u : E2) (h : side j (FlatTorus.proj q) = 0) :
    side j (squareMap q u) = 0 ↔ u j = 0 := by
  rw [side_proj] at h
  have hcos : Real.cos (2 * π * q j) ≠ 0 := fun hc => by
    have := Real.sin_sq_add_cos_sq (2 * π * q j)
    rw [h, hc] at this
    simp at this
  have hj : squeeze q u j = q j + Real.arctan (u j) / π := by fin_cases j <;> simp [squeeze]
  rw [squareMap, side_proj, hj,
    show 2 * π * (q j + Real.arctan (u j) / π) = 2 * π * q j + 2 * Real.arctan (u j) by field_simp,
    Real.sin_add, h, zero_mul, zero_add, mul_eq_zero, or_iff_right hcos]
  refine ⟨fun he => ?_, fun he => by simp [he]⟩
  rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.neg_pi_div_two_lt_arctan (u j)])
    (by linarith [Real.arctan_lt_pi_div_two (u j)])] at he
  exact Real.arctan_eq_zero_iff.1 (by linarith)

/-- The points a quarter and three quarters round are on neither opposite circle. -/
theorem side_quarters_ne (j : Fin 2) (q : E2) (h : q j = 1 / 4 ∨ q j = 3 / 4) :
    side j (FlatTorus.proj q) ≠ 0 := by
  rw [side_proj]
  rcases h with h | h <;> rw [h]
  · rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num

end Export.TorusSystem

end
