/-
The two tubes of the sum of the two oriented projective planes.
-/
import Canon.Bordism.GluckTwist
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubes
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.Kirby.ProjectivePlane

/-!
# The tubes of `CP² # CP̄²`

The sum at the point `[0 : 0 : 1]` of the projective plane with itself, the second copy with the
opposite orientation, is the union of two tubes: the lines through the point over the discs
`y ≠ 0` and `x ≠ 0` of lines, each completed by the exceptional point in the second summand.  The
gluing is the rotation of the sphere about its third axis.

## Main definitions

* `Kirby.ProjectivePlane.affinePoint i q z`: the point with affine coordinates `(q, z)`.
* `Kirby.ProjectivePlane.lineTube u₁ u₂ i`: the tube over the disc of lines in the chart `i`.

## Main results

* `BordismB.IsSumData.exists_isTwoTubeModel`: a sum of the two oriented planes at `[0 : 0 : 1]`
  has two tubes glued by the Gluck twist.
-/

open Set Function Metric Module Manifold.CircleSurgery
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Kirby.ProjectivePlane

/-- The complex number with given coordinates in the plane. -/
def planeNumber : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The complex number of a point of the plane, in coordinates. -/
theorem planeNumber_apply (q : EuclideanSpace ℝ (Fin 2)) : planeNumber q = ⟨q 0, q 1⟩ := by
  rw [planeNumber, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mk_eq_add_mul_I]

/-- The point of the chart `i` with the affine coordinates `(q, z)`. -/
def affinePoint (i : Fin 3) (q z : ℂ) : ProjectivePlane :=
  chartInv i (toR4 (q, z))

/-- The homogeneous coordinates of a point of a chart. -/
theorem affinePoint_eq_mk (i : Fin 3) (q z : ℂ) :
    affinePoint i q z = mk ⟨vec i (q, z), vec_ne_zero i _⟩ := by
  simp only [affinePoint, chartInv, ContinuousLinearEquiv.symm_apply_apply]

/-- The homogeneous coordinates in the chart `0`. -/
theorem vec_zero (q : ℂ × ℂ) : vec 0 q = ![1, q.1, q.2] := by
  funext k
  fin_cases k <;> rfl

/-- The homogeneous coordinates in the chart `1`. -/
theorem vec_one (q : ℂ × ℂ) : vec 1 q = ![q.1, 1, q.2] := by
  funext k
  fin_cases k <;> rfl

/-- The homogeneous coordinates in the chart `2`. -/
theorem vec_two (q : ℂ × ℂ) : vec 2 q = ![q.1, q.2, 1] := by
  funext k
  fin_cases k <;> rfl

/-- The last homogeneous coordinate in the first two charts is the second affine one. -/
theorem vec_last {i : Fin 3} (hi : i ≠ 2) (q : ℂ × ℂ) : vec i q 2 = q.2 := by
  fin_cases i
  · exact congrFun (vec_zero q) 2
  · exact congrFun (vec_one q) 2
  · exact absurd rfl hi

/-- In the coordinates of the chart `2` a point `(q, z)` of another chart is a vector `w` with
`|w|² = (1 + |q|²) / |z|²`; its inversion is `(q, z')` with `z' z̄ = 1 + |q|²`. -/
theorem exists_chartInv_two {i : Fin 3} (hi : i ≠ 2) {q z z' : ℂ} (hz : z ≠ 0)
    (h : z' * conj z = ((1 + ‖q‖ ^ 2 : ℝ) : ℂ)) :
    ∃ w : EuclideanSpace ℝ (Fin 4), w ≠ 0 ∧ chartInv 2 w = affinePoint i q z ∧
      chartInv 2 (EuclideanGeometry.inversion 0 1 w) = affinePoint i q z' := by
  let w : EuclideanSpace ℝ (Fin 4) := toR4 (vec i (q, z) 0 / z, vec i (q, z) 1 / z)
  have hs : Complex.normSq (vec i (q, z) 0) + Complex.normSq (vec i (q, z) 1) = 1 + ‖q‖ ^ 2 := by
    rw [Complex.sq_norm]
    fin_cases i
    · simp [vec_zero]
    · simp [vec_one]
      ring
    · exact absurd rfl hi
  have hw : ‖w‖ ^ 2 = (1 + ‖q‖ ^ 2) / ‖z‖ ^ 2 := by
    rw [norm_toR4_sq, norm_div, norm_div, div_pow, div_pow, ← add_div, Complex.sq_norm,
      Complex.sq_norm, hs]
  have hpos : (0 : ℝ) < (1 + ‖q‖ ^ 2) / ‖z‖ ^ 2 := by
    have := norm_pos_iff.2 hz
    positivity
  have hw0 : w ≠ 0 := fun e => by
    rw [e, norm_zero, zero_pow two_ne_zero] at hw
    exact hpos.ne hw
  refine ⟨w, hw0, ?_, ?_⟩
  · rw [affinePoint_eq_mk]
    refine mk_eq_mk_iff.2 ⟨z⁻¹, funext fun k => ?_⟩
    simp only [w, ContinuousLinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, vec_two]
    fin_cases k
    · simp [div_eq_inv_mul]
    · simp [div_eq_inv_mul]
    · simp [vec_last hi, inv_mul_cancel₀ hz]
  · rw [affinePoint_eq_mk, Manifold.inversion_eq_div_sq_smul]
    have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.sq_norm]
    have hcz : conj z ≠ 0 := fun e => hz (by simpa using congrArg conj e)
    have hne : ((1 + ‖q‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hz' : z' ≠ 0 := fun e => hne (by rw [← h, e, zero_mul])
    refine mk_eq_mk_iff.2 ⟨z'⁻¹, funext fun k => ?_⟩
    simp only [map_smul, div_pow, one_pow, hw, one_div_div]
    simp only [w, ContinuousLinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, vec_two,
      Prod.smul_mk, Complex.real_smul]
    have key : ((‖z‖ ^ 2 / (1 + ‖q‖ ^ 2) : ℝ) : ℂ) / z = z'⁻¹ := by
      rw [Complex.ofReal_div, ← hzz, ← h]
      field_simp
    have key' : ∀ u : ℂ, ((‖z‖ ^ 2 / (1 + ‖q‖ ^ 2) : ℝ) : ℂ) * (u / z) = z'⁻¹ * u := fun u => by
      rw [← key]
      ring
    have hlast : vec i (q, z') 2 = z' := vec_last hi _
    have h0 : vec i (q, z') 0 = vec i (q, z) 0 := by
      fin_cases i
      · simp [vec_zero]
      · simp [vec_one]
      · exact absurd rfl hi
    have h1 : vec i (q, z') 1 = vec i (q, z) 1 := by
      fin_cases i
      · simp [vec_zero]
      · simp [vec_one]
      · exact absurd rfl hi
    fin_cases k
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, key', h0]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, key', h1]
    · simp [hlast, inv_mul_cancel₀ hz']

/-- The centre of the chart `2` is in neither of the other charts. -/
theorem chartInv_two_zero_notMem {i : Fin 3} (hi : i ≠ 2) : chartInv 2 0 ∉ affine i := by
  rw [chartInv, mk_mem_affine]
  simp only [map_zero, vec_two, not_not]
  fin_cases i <;> first | rfl | exact absurd rfl hi

/-- A vector of the chart `2` and its inversion lie in the same charts. -/
theorem inversion_mem_affine_iff {i : Fin 3} (hi : i ≠ 2) {w : EuclideanSpace ℝ (Fin 4)}
    (hw : w ≠ 0) :
    chartInv 2 (EuclideanGeometry.inversion 0 1 w) ∈ affine i ↔ chartInv 2 w ∈ affine i := by
  simp only [chartInv, mk_mem_affine, Manifold.inversion_eq_div_sq_smul, map_smul, vec_two]
  fin_cases i
  · simp [hw]
  · simp [hw]
  · exact absurd rfl hi

/-- The plane of lines and the coordinate on a line. -/
def tubeCoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  toR4 (planeNumber p.2, √(1 + ‖p.2‖ ^ 2) • planeNumber p.1)

/-- The inverse of the coordinates of a tube. -/
def tubeCoordInv (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (planeNumber.symm ((√(1 + ‖(toR4.symm x).1‖ ^ 2))⁻¹ • (toR4.symm x).2),
    planeNumber.symm (toR4.symm x).1)

/-- The coordinates of a tube as a diffeomorphism. -/
def tubeCoordDiffeo : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), 𝓡 4⟯
      EuclideanSpace ℝ (Fin 4) where
  toFun := tubeCoord
  invFun := tubeCoordInv
  left_inv p := by
    have h : √(1 + ‖p.2‖ ^ 2) ≠ 0 := by positivity
    simp only [tubeCoord, tubeCoordInv, ContinuousLinearEquiv.symm_apply_apply,
      LinearIsometryEquiv.norm_map, smul_smul, inv_mul_cancel₀ h, one_smul,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv x := by
    have h : √(1 + ‖(toR4.symm x).1‖ ^ 2) ≠ 0 := by positivity
    simp only [tubeCoord, tubeCoordInv, LinearIsometryEquiv.norm_map, smul_smul,
      mul_inv_cancel₀ h, one_smul, LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta,
      ContinuousLinearEquiv.apply_symm_apply]
  contMDiff_toFun := by
    refine ContDiff.contMDiff ?_
    have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        planeNumber p.1 := planeNumber.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        planeNumber p.2 := planeNumber.contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        √(1 + ‖p.2‖ ^ 2) :=
      (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).sqrt fun p =>
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖p.2‖)).ne'
    exact toR4.contDiff.comp (h2.prodMk (h3.smul h1))
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => (toR4.symm x).1 :=
      contDiff_fst.comp toR4.symm.contDiff
    have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => (toR4.symm x).2 :=
      contDiff_snd.comp toR4.symm.contDiff
    have h3 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
        (√(1 + ‖(toR4.symm x).1‖ ^ 2))⁻¹ :=
      ((contDiff_const.add ((contDiff_norm_sq ℝ).comp h1)).sqrt fun x =>
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖(toR4.symm x).1‖)).ne').inv fun x =>
        (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖(toR4.symm x).1‖))).ne'
    exact (planeNumber.symm.contDiff.comp (h3.smul h2)).prodMk (planeNumber.symm.contDiff.comp h1)

/-- The coordinates of a tube are a local diffeomorphism. -/
theorem isLocalDiffeomorph_tubeCoord :
    IsLocalDiffeomorph ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (𝓡 4) ∞ tubeCoord := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact tubeCoordDiffeo.isLocalDiffeomorph

/-- The coordinates of a tube preserve orientation at the origin. -/
theorem preservesAt_tubeCoord :
    ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (Manifold.Orientation.euclidean 4) tubeCoord 0 := by
  let e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let e' : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (toR4 : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      (((planeNumber.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
          (ContinuousLinearMap.snd ℝ _ _)).prod
        ((planeNumber.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
          (ContinuousLinearMap.fst ℝ _ _)))
  have hL : HasFDerivAt tubeCoord L 0 := by
    have hr : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        √(1 + ‖p.2‖ ^ 2)) 0 :=
      ((differentiableAt_const (1 : ℝ)).add (differentiableAt_snd.norm_sq ℝ)).sqrt (by simp)
    have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        planeNumber p.1) ((planeNumber.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ _ _)) 0 :=
      planeNumber.toContinuousLinearEquiv.hasFDerivAt.comp _ hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        planeNumber p.2) ((planeNumber.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ _ _)) 0 :=
      planeNumber.toContinuousLinearEquiv.hasFDerivAt.comp _ hasFDerivAt_snd
    refine (toR4.hasFDerivAt.comp _ (h2.prodMk (hr.hasFDerivAt.smul h1))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [L]
  have hm : HasMFDerivAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (𝓡 4) tubeCoord (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) L := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hL.hasMFDerivAt
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 4 := by simp
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 4) h4 finrank_euclideanSpace_fin
    ((e.prod e).reindex finSumFinEquiv) e' ?_ (Basis.orientation_reindex _ _).symm ?_
  · refine Eq.trans ?_ (Orientation.prod_reindex_orientation
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      e e h4.symm)
    rw [Manifold.Orientation.prod_toFun]
    exact congrArg₂ _ (Basis.orientation_reindex _ _).symm (Basis.orientation_reindex _ _).symm
  · have hfam : (fun i => L (((e.prod e).reindex finSumFinEquiv) i)) =
        ![e' 2, e' 3, e' 0, e' 1] := by
      funext i
      fin_cases i <;> simp [L, e, e', finSumFinEquiv, Basis.prod_apply, planeNumber_apply,
        toR4_apply, Fin.addCases] <;>
        ext j <;> fin_cases j <;> simp
    have hdet : (0 : ℝ) < e'.det ![e' 2, e' 3, e' 0, e' 1] := by
      rw [Basis.det_apply, Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Basis.toMatrix_apply, e',
        Fin.succAbove]
    refine lt_of_lt_of_eq hdet (congrArg e'.det ?_)
    rw [← hfam, hm.mfderiv]
    rfl

/-- An affine chart as a partial diffeomorphism defined everywhere. -/
def chartDiffeo (i : Fin 3) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ProjectivePlane ∞ where
  toPartialEquiv := (chart i).symm.toPartialEquiv
  open_source := (chart i).symm.open_source
  open_target := (chart i).symm.open_target
  contMDiffOn_toFun := (contMDiff_chartInv i).contMDiffOn
  contMDiffOn_invFun _ hp := (contMDiffAt_chartFun hp).contMDiffWithinAt

/-- The affine parametrisations are local diffeomorphisms. -/
theorem isLocalDiffeomorph_chartInv (i : Fin 3) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (chartInv i) := fun x =>
  ⟨chartDiffeo i, mem_univ x, fun _ _ => rfl⟩

/-- Equal affine points of one chart have equal coordinates. -/
theorem affinePoint_inj {i : Fin 3} {q z q' z' : ℂ} (h : affinePoint i q z = affinePoint i q' z') :
    q = q' ∧ z = z' := by
  have h' := toR4.injective ((chartFun_chartInv i _).symm.trans
    ((congrArg (chartFun i) h).trans (chartFun_chartInv i _)))
  exact Prod.ext_iff.1 h'

/-- Affine points lie in their chart. -/
theorem affinePoint_mem (i : Fin 3) (q z : ℂ) : affinePoint i q z ∈ affine i :=
  chartInv_mem_affine i _

/-- Every point of a chart is an affine point. -/
theorem exists_affinePoint {i : Fin 3} {p : ProjectivePlane} (hp : p ∈ affine i) :
    ∃ q z, affinePoint i q z = p :=
  ⟨_, _, (congrArg (chartInv i) (toR4.apply_symm_apply _)).trans (chartInv_chartFun hp)⟩

open scoped Classical in
/-- The tube over the disc of lines in the chart `i`, glued from the two summands. -/
def lineTube {X : Type*} (u₁ u₂ : ProjectivePlane → X) (i : Fin 3)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) : X :=
  if (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 1 then u₂ (affinePoint i (planeNumber p.2) 0)
  else u₁ (chartInv i (tubeCoord (southCoord p.1, p.2)))

/-- The map `u₁` off the centre of the ball `i` and the map `u₂` off the centre of the chart `2`
glue the manifold `M` and the plane by inversion. -/
structure IsCentreGluing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (i : EuclideanSpace ℝ (Fin 4) → M) (u₁ : M → X) (u₂ : ProjectivePlane → X) : Prop where
  smooth₁ : ∀ p, p ≠ i 0 → IsLocalDiffeomorphAt I (𝓡∂ 4) ∞ u₁ p
  smooth₂ : ∀ p, p ≠ chartInv 2 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ u₂ p
  injOn₁ : InjOn u₁ {i 0}ᶜ
  injOn₂ : InjOn u₂ {chartInv 2 0}ᶜ
  glue : ∀ w, w ≠ 0 → u₁ (i w) = u₂ (chartInv 2 (EuclideanGeometry.inversion 0 1 w))
  eq_iff : ∀ a b, a ≠ i 0 → b ≠ chartInv 2 0 → u₁ a = u₂ b →
    ∃ w, w ≠ 0 ∧ a = i w ∧ b = chartInv 2 (EuclideanGeometry.inversion 0 1 w)
  cover : ∀ x, (∃ a, a ≠ i 0 ∧ u₁ a = x) ∨ ∃ b, b ≠ chartInv 2 0 ∧ u₂ b = x

section tube

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {u₁ u₂ : ProjectivePlane → X} {i : Fin 3}

/-- Points of the first two charts avoid the centre of the third. -/
theorem ne_centre_of_mem (hi : i ≠ 2) {p : ProjectivePlane} (hp : p ∈ affine i) :
    p ≠ chartInv 2 0 :=
  fun e => chartInv_two_zero_notMem hi (e ▸ hp)

/-- Points of the two summands with one image lie in the same of the first two charts. -/
theorem IsCentreGluing.mem_iff (h : IsCentreGluing (𝓡 4) (chartInv 2) u₁ u₂)
    (hi : i ≠ 2) {a b : ProjectivePlane}
    (ha : a ≠ chartInv 2 0) (hb : b ≠ chartInv 2 0) (e : u₁ a = u₂ b) :
    a ∈ affine i ↔ b ∈ affine i := by
  obtain ⟨w, hw, rfl, rfl⟩ := h.eq_iff a b ha hb e
  exact (inversion_mem_affine_iff hi hw).symm

/-- Off the south pole a tube is given in the second summand. -/
theorem IsCentreGluing.lineTube_eq (h : IsCentreGluing (𝓡 4) (chartInv 2) u₁ u₂) (hi : i ≠ 2)
    {s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hs : (s : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1) (q : EuclideanSpace ℝ (Fin 2)) :
    lineTube u₁ u₂ i (s, q) = u₂ (chartInv i (tubeCoord (planeConj (toPlane s), q))) := by
  unfold lineTube
  split_ifs with h1
  · have h0 : toPlane s = 0 := by
      have := norm_sq_toPlane hs
      rw [h1] at this
      simpa using this
    show u₂ (affinePoint i (planeNumber q) 0) = _
    simp [affinePoint, tubeCoord, h0]
  · have ha : toPlane s ≠ 0 := fun e => h1 (by
      rw [← toSphere_toPlane hs, e, coe_toSphere]
      simp)
    have hsc : southCoord s = planeConj ((‖toPlane s‖ ^ 2)⁻¹ • toPlane s) := by
      rw [← southCoord_toSphere ha, toSphere_toPlane hs]
    set a := toPlane s with hadef
    have hz : √(1 + ‖q‖ ^ 2) • planeNumber (southCoord s) ≠ 0 := by
      refine smul_ne_zero (by positivity) fun e => ?_
      rw [hsc] at e
      simp [ha] at e
    have hprod : (√(1 + ‖q‖ ^ 2) • planeNumber (planeConj a)) *
        conj (√(1 + ‖q‖ ^ 2) • planeNumber (southCoord s)) =
          ((1 + ‖planeNumber q‖ ^ 2 : ℝ) : ℂ) := by
      have hc : ∀ v, planeNumber (planeConj v) = conj (planeNumber v) := fun v => by
        simp [planeNumber_apply, planeConj_apply, Complex.ext_iff]
      have hn : conj (planeNumber a) * planeNumber a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, LinearIsometryEquiv.norm_map]
      have hs' : (√(1 + ‖q‖ ^ 2) : ℝ) * √(1 + ‖q‖ ^ 2) = 1 + ‖q‖ ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      rw [hsc, hc, hc, LinearIsometryEquiv.map_smul, Complex.real_smul, Complex.real_smul,
        Complex.real_smul, map_mul,
        Complex.conj_ofReal, Complex.conj_conj, LinearIsometryEquiv.norm_map,
        show ((1 + ‖q‖ ^ 2 : ℝ) : ℂ) = (√(1 + ‖q‖ ^ 2) : ℂ) * √(1 + ‖q‖ ^ 2) by
          rw [← Complex.ofReal_mul, hs']]
      have hna : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 ha))
      rw [Complex.ofReal_inv, ← hn]
      rw [← hn] at hna
      have h1' := left_ne_zero_of_mul hna
      have h2' := right_ne_zero_of_mul hna
      field_simp
    obtain ⟨w, hw, hw1, hw2⟩ := exists_chartInv_two hi hz hprod
    show u₁ (affinePoint i (planeNumber q) _) = u₂ (affinePoint i (planeNumber q) _)
    rw [← hw1, ← hw2, h.glue w hw]

/-- A tube is a local diffeomorphism. -/
theorem IsCentreGluing.isLocalDiffeomorph_lineTube (h : IsCentreGluing (𝓡 4) (chartInv 2) u₁ u₂)
    (hi : i ≠ 2) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓡∂ 4) ∞
      (lineTube u₁ u₂ i) := by
  intro p
  have hc : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      EuclideanSpace ℝ (Fin 2) => (p.1 : EuclideanSpace ℝ (Fin 3)) 2 :=
    (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst)
  have hne : ∀ x, chartInv i x ≠ chartInv 2 0 := fun x =>
    ne_centre_of_mem hi (chartInv_mem_affine i x)
  by_cases hp : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · have hps : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 := by rw [hp]; norm_num
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) =>
        u₂ (chartInv i (tubeCoord (planeConj (toPlane p.1), p.2)))) ?_ ?_
    · exact IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.prodMap
          (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_toPlane hps)
            (planeConj.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _))
          ((Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _ ∞).isLocalDiffeomorph p.2))
        (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_tubeCoord _)
          (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_chartInv i _)
            (h.smooth₂ _ (hne _))))
    · filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds hps] with y hy
      exact (h.lineTube_eq hi hy y.2).symm
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) =>
        u₁ (chartInv i (tubeCoord (southCoord p.1, p.2)))) ?_ ?_
    · exact IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.prodMap (isLocalDiffeomorphAt_southCoord hp)
          ((Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _ ∞).isLocalDiffeomorph p.2))
        (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_tubeCoord _)
          (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_chartInv i _)
            (h.smooth₁ _ (hne _))))
    · filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds hp] with y hy
      exact (if_neg hy).symm

/-- A tube is injective. -/
theorem IsCentreGluing.injective_lineTube (h : IsCentreGluing (𝓡 4) (chartInv 2) u₁ u₂)
    (hi : i ≠ 2) :
    Injective (lineTube u₁ u₂ i) := by
  have hne : ∀ x, chartInv i x ≠ chartInv 2 0 := fun x =>
    ne_centre_of_mem hi (chartInv_mem_affine i x)
  have hno : ∀ q x, u₁ (chartInv i x) ≠ u₂ (affinePoint i q 0) := fun q x e => by
    obtain ⟨w, -, -, hw⟩ := h.eq_iff _ _ (hne _) (hne _) e
    have := chartInv_mem_affine 2 (EuclideanGeometry.inversion 0 1 w)
    rw [← hw] at this
    simp only [chartInv, mk_mem_affine, ContinuousLinearEquiv.symm_apply_apply] at this
    exact this (vec_last hi _)
  rintro ⟨s, q⟩ ⟨s', q'⟩ e
  unfold lineTube at e
  split_ifs at e with h1 h2 h2
  · obtain ⟨e1, -⟩ := affinePoint_inj (h.injOn₂ (hne _) (hne _) e)
    refine Prod.ext ?_ (planeNumber.injective e1)
    have : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (v : EuclideanSpace ℝ (Fin 3)) 2 = 1 →
        v = toSphere 0 := fun v hv => by
      have hv' : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 := by rw [hv]; norm_num
      have h0 := norm_sq_toPlane hv'
      rw [hv] at h0
      rw [← toSphere_toPlane hv', show toPlane v = 0 by simpa using h0]
    exact (this s h1).trans (this s' h2).symm
  · exact absurd e.symm (hno _ _)
  · exact absurd e (hno _ _)
  · have e' := tubeCoordDiffeo.injective
      ((chartFun_chartInv i _).symm.trans ((congrArg (chartFun i)
        (h.injOn₁ (hne _) (hne _) e)).trans (chartFun_chartInv i _)))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
    exact Prod.ext ((southParam_southCoord h1).symm.trans ((congrArg southParam e1).trans
      (southParam_southCoord h2))) e2

/-- A tube covers the points of its chart in both summands. -/
theorem IsCentreGluing.exists_lineTube_eq (h : IsCentreGluing (𝓡 4) (chartInv 2) u₁ u₂)
    (hi : i ≠ 2) (q z : ℂ) :
    (∃ s, lineTube u₁ u₂ i (s, planeNumber.symm q) = u₁ (affinePoint i q z)) ∧
      ∃ s, lineTube u₁ u₂ i (s, planeNumber.symm q) = u₂ (affinePoint i q z) := by
  set a := planeNumber.symm ((√(1 + ‖q‖ ^ 2))⁻¹ • z)
  have ha : tubeCoord (a, planeNumber.symm q) = toR4 (q, z) := by
    have h0 : √(1 + ‖q‖ ^ 2) ≠ 0 := by positivity
    simp only [tubeCoord, a, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map,
      smul_smul, mul_inv_cancel₀ h0, one_smul]
  constructor
  · refine ⟨southParam a, (if_neg (southParam_third_ne a)).trans ?_⟩
    rw [southCoord_southParam, ha]
    rfl
  · refine ⟨toSphere (planeConj a), (h.lineTube_eq hi (toSphere_third_ne _) _).trans ?_⟩
    rw [toPlane_toSphere, show planeConj (planeConj a) = a from
      PiLp.ext fun j => by fin_cases j <;> simp [planeConj_apply], ha]
    rfl

/-- The image of a tube consists of the points of its chart in the two summands. -/
theorem IsCentreGluing.mem_range_lineTube_iff (h : IsCentreGluing (𝓡 4) (chartInv 2) u₁ u₂)
    (hi : i ≠ 2) (x : X) :
    x ∈ range (lineTube u₁ u₂ i) ↔ ∃ p ∈ affine i, u₁ p = x ∨ u₂ p = x := by
  constructor
  · rintro ⟨⟨s, q⟩, rfl⟩
    unfold lineTube
    split_ifs
    · exact ⟨_, affinePoint_mem i _ _, Or.inr rfl⟩
    · exact ⟨_, chartInv_mem_affine i _, Or.inl rfl⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨q, z, rfl⟩ := exists_affinePoint hp
    obtain ⟨⟨s, hs⟩, s', hs'⟩ := h.exists_lineTube_eq hi q z
    rcases hx with rfl | rfl
    · exact ⟨_, hs⟩
    · exact ⟨_, hs'⟩

/-- What one tube misses is the core of the other. -/
theorem IsCentreGluing.compl_range_lineTube (h : IsCentreGluing (𝓡 4) (chartInv 2) u₁ u₂)
    {k : Fin 3}
    (hi : i ≠ 2) (hk : k ≠ 2) (hik : i ≠ k) :
    (range (lineTube u₁ u₂ i))ᶜ = lineTube u₁ u₂ k '' (univ ×ˢ {0}) := by
  have hzero : ∀ q z, affinePoint k q z ∉ affine i ↔ q = 0 := fun q z => by
    rw [affinePoint_eq_mk, mk_mem_affine, not_not]
    fin_cases i <;> fin_cases k <;>
      first
        | exact absurd rfl hi
        | exact absurd rfl hk
        | exact absurd rfl hik
        | simp [vec_zero, vec_one]
  have hother : ∀ p, p ≠ chartInv 2 0 → p ∉ affine i → p ∈ affine k := fun p hp hpi => by
    by_contra hpk
    obtain ⟨j, hj⟩ := exists_mem_affine p
    have hj2 : j = 2 := by
      have : j ≠ i := fun e => hpi (e ▸ hj)
      have : j ≠ k := fun e => hpk (e ▸ hj)
      omega
    subst hj2
    obtain ⟨v, rfl⟩ := surjective_mk p
    rw [mk_mem_affine, not_not] at hpi hpk
    refine hp (mk_eq_mk_iff.2 ⟨v.1 2, funext fun l => ?_⟩)
    fin_cases i <;> fin_cases k <;>
      first
        | exact absurd rfl hi
        | exact absurd rfl hk
        | exact absurd rfl hik
        | (fin_cases l <;> simp_all [vec_two])
  ext x
  rw [mem_compl_iff, h.mem_range_lineTube_iff hi]
  constructor
  · intro hx
    obtain ⟨a, ha, hax⟩ : ∃ a, a ≠ chartInv 2 0 ∧ (u₁ a = x ∨ u₂ a = x) := by
      rcases h.cover x with ⟨a, ha, e⟩ | ⟨a, ha, e⟩
      · exact ⟨a, ha, Or.inl e⟩
      · exact ⟨a, ha, Or.inr e⟩
    obtain ⟨q, z, rfl⟩ := exists_affinePoint (hother a ha fun e => hx ⟨a, e, hax⟩)
    have hq : q = 0 := (hzero q z).1 fun e => hx ⟨_, e, hax⟩
    subst hq
    obtain ⟨⟨s, hs⟩, s', hs'⟩ := h.exists_lineTube_eq hk 0 z
    rw [map_zero] at hs hs'
    rcases hax with rfl | rfl
    · exact ⟨(s, 0), ⟨mem_univ _, rfl⟩, hs⟩
    · exact ⟨(s', 0), ⟨mem_univ _, rfl⟩, hs'⟩
  · rintro ⟨⟨s, q⟩, ⟨-, rfl : q = 0⟩, rfl⟩ ⟨p, hp, hpx⟩
    have hb : ∀ z, affinePoint k 0 z ≠ chartInv 2 0 ∧ affinePoint k 0 z ∉ affine i := fun z =>
      ⟨ne_centre_of_mem hk (affinePoint_mem k 0 z), (hzero 0 z).2 rfl⟩
    have hpc := ne_centre_of_mem hi hp
    unfold lineTube at hpx
    split_ifs at hpx with h1
    · simp only [map_zero] at hpx
      rcases hpx with e | e
      · exact (hb 0).2 ((h.mem_iff hi hpc (hb 0).1 e).1 hp)
      · exact (hb 0).2 (h.injOn₂ hpc (hb 0).1 e ▸ hp)
    · have hpt : chartInv k (tubeCoord (southCoord s, 0)) =
          affinePoint k 0 (√(1 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) •
            planeNumber (southCoord s)) := by
        simp [affinePoint, tubeCoord]
      rw [hpt] at hpx
      rcases hpx with e | e
      · exact (hb _).2 (h.injOn₁ hpc (hb _).1 e ▸ hp)
      · exact (hb _).2 ((h.mem_iff hi (hb _).1 hpc e.symm).2 hp)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] in
/-- The Gluck twist exchanges the two tubes. -/
theorem lineTube_gluckTwist (u₁ u₂ : ProjectivePlane → X)
    (s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ : Circle) {t : ℝ} (ht : 0 < t) :
    lineTube u₁ u₂ 0 ((BordismB.gluckTwist (s, θ)).1, t⁻¹ • circleVector θ⁻¹) =
      lineTube u₁ u₂ 1 (s, t • circleVector θ) := by
  have hcv : ∀ ψ : Circle, planeNumber (circleVector ψ) = (ψ : ℂ) := fun ψ =>
    Complex.orthonormalBasisOneI.repr.symm_apply_apply _
  have h3 : ((BordismB.gluckTwist (s, θ)).1 : EuclideanSpace ℝ (Fin 3)) 2 =
      (s : EuclideanSpace ℝ (Fin 3)) 2 := by simp [BordismB.gluckTwist, BordismB.axialRotation]
  have hrot : planeNumber (southCoord (BordismB.gluckTwist (s, θ)).1) =
      conj (θ : ℂ) * planeNumber (southCoord s) := by
    simp [planeNumber_apply, southCoord, planeConj_apply, toPlane, coe_flipSphere, negCoord_apply,
      BordismB.gluckTwist, BordismB.axialRotation, Complex.ext_iff]
    constructor <;> ring
  have hθ : (θ : ℂ) * conj (θ : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hθ0 : (θ : ℂ) ≠ 0 := Circle.coe_ne_zero θ
  have hn : ∀ (c : ℝ) (ψ : Circle), 0 ≤ c → ‖c • circleVector ψ‖ = c := fun c ψ hc => by
    rw [norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg hc]
  have hrho : t * √(1 + t⁻¹ ^ 2) = √(1 + t ^ 2) := by
    rw [show 1 + t ^ 2 = t ^ 2 * (1 + t⁻¹ ^ 2) by field_simp; ring, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht.le]
  unfold lineTube
  rw [h3]
  split_ifs
  · refine congrArg u₂ ?_
    rw [affinePoint_eq_mk, affinePoint_eq_mk]
    refine mk_eq_mk_iff.2 ⟨(t : ℂ)⁻¹ * conj (θ : ℂ), funext fun l => ?_⟩
    simp only [map_smul, hcv, Circle.coe_inv_eq_conj, Pi.smul_apply, smul_eq_mul, vec_zero,
      vec_one, Complex.real_smul, Complex.ofReal_inv]
    fin_cases l <;> simp
    field_simp
    linear_combination hθ
  · refine congrArg u₁ ?_
    show affinePoint 0 _ (√(1 + ‖_‖ ^ 2) • _) = affinePoint 1 _ (√(1 + ‖_‖ ^ 2) • _)
    rw [affinePoint_eq_mk, affinePoint_eq_mk, hrot, hn _ _ (inv_pos.2 ht).le, hn _ _ ht.le,
      ← hrho]
    refine mk_eq_mk_iff.2 ⟨(t : ℂ)⁻¹ * conj (θ : ℂ), funext fun l => ?_⟩
    simp only [map_smul, hcv, Circle.coe_inv_eq_conj, Pi.smul_apply, smul_eq_mul, vec_zero,
      vec_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
    fin_cases l <;> simp
    · field_simp
      linear_combination hθ
    · field_simp

/-- A tube preserves orientation. -/
theorem IsCentreGluing.preserves_lineTube [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) X} (h : IsCentreGluing (𝓡 4) (chartInv 2) u₁ u₂)
    (ho : ∀ p, p ≠ chartInv 2 0 → orientation.PreservesAt o u₁ p) (hi : i ≠ 2) :
    ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves o
      (lineTube u₁ u₂ i) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  refine Manifold.Orientation.preserves_of_connected (h.isLocalDiffeomorph_lineTube hi)
    (x₀ := (southParam 0, 0)) ?_
  let P : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    Prod.map southParam id
  have hPd : IsLocalDiffeomorph
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞ P := fun x =>
    IsLocalDiffeomorphAt.prodMap (isLocalDiffeomorph_southParam x.1)
      ((Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _ ∞).isLocalDiffeomorph x.2)
  have hP : ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) P 0 :=
    Manifold.Orientation.PreservesAt.prodMap (preserves_southParam _)
      (Manifold.Orientation.preservesAt_id _ _)
      ((isLocalDiffeomorph_southParam _).contMDiffAt.mdifferentiableAt (by simp))
      mdifferentiableAt_id
  have hne := ne_centre_of_mem hi (chartInv_mem_affine i (tubeCoord 0))
  have hT : ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      o (u₁ ∘ chartInv i ∘ tubeCoord) 0 :=
    Manifold.Orientation.PreservesAt.comp (ho _ hne)
      (Manifold.Orientation.PreservesAt.comp (preservesAt_chartInv i _) preservesAt_tubeCoord
        ((contMDiff_chartInv i).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_tubeCoord _).contMDiffAt.mdifferentiableAt (by simp)))
      ((h.smooth₁ _ hne).contMDiffAt.mdifferentiableAt (by simp))
      ((IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_tubeCoord _)
        (isLocalDiffeomorph_chartInv i _)).contMDiffAt.mdifferentiableAt (by simp))
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := P)
    (w := (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) hP ?_
    ((h.isLocalDiffeomorph_lineTube hi _).contMDiffAt.mdifferentiableAt (by simp))
    ((hPd _).contMDiffAt.mdifferentiableAt (by simp))
  have he : lineTube u₁ u₂ i ∘ P = u₁ ∘ chartInv i ∘ tubeCoord := funext fun x =>
    (if_neg (southParam_third_ne x.1)).trans (by simp [P, southCoord_southParam])
  rw [he]
  exact hT

/-- The two tubes of a gluing at the centre exhibit the Gluck twist. -/
theorem IsCentreGluing.isTwoTubeModel [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) X} (h : IsCentreGluing (𝓡 4) (chartInv 2) u₁ u₂)
    (ho : ∀ p, p ≠ chartInv 2 0 → orientation.PreservesAt o u₁ p) :
    Manifold.IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) o (lineTube u₁ u₂ 1)
      (lineTube u₁ u₂ 0) where
  smooth₁ := h.isLocalDiffeomorph_lineTube (by decide)
  smooth₂ := h.isLocalDiffeomorph_lineTube (by decide)
  injective₁ := h.injective_lineTube (by decide)
  injective₂ := h.injective_lineTube (by decide)
  preserves₁ := h.preserves_lineTube ho (by decide)
  preserves₂ := h.preserves_lineTube ho (by decide)
  compl₁ := h.compl_range_lineTube (by decide) (by decide) (by decide)
  compl₂ := h.compl_range_lineTube (by decide) (by decide) (by decide)
  glue s θ _ ht := lineTube_gluckTwist u₁ u₂ s θ ht

end tube

end Kirby.ProjectivePlane

namespace BordismB

open Kirby Kirby.ProjectivePlane

/-- Sum data at a ball read by `φ` and the centre of the chart `2` read by `ψ` glue along
inversion. -/
theorem IsSumData.isCentreGluing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {i : EuclideanSpace ℝ (Fin 4) → M}
    {A B : ClosedOrientedManifold 3} {W W' : BordismB A B}
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}
    (φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, I⟯ M) (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane)
    (h : IsSumData o S W W' (φ.symm ∘ i) (ψ.symm ∘ chartInv 2) j₁ j₂) :
    IsCentreGluing I i (j₁ ∘ φ.symm) (j₂ ∘ ψ.symm) := by
  have hne₁ : ∀ {p}, p ≠ i 0 → φ.symm p ≠ (φ.symm ∘ i) 0 := fun hp e =>
    hp (φ.symm.injective e)
  have hne₂ : ∀ {p}, p ≠ chartInv 2 0 → ψ.symm p ≠ (ψ.symm ∘ chartInv 2) 0 := fun hp e =>
    hp (ψ.symm.injective e)
  exact
    { smooth₁ := fun p hp => IsLocalDiffeomorphAt.comp _ _ (φ.symm.isLocalDiffeomorph p)
        (h.smooth₁ ⟨_, hne₁ hp⟩)
      smooth₂ := fun p hp => IsLocalDiffeomorphAt.comp _ _ (ψ.symm.isLocalDiffeomorph p)
        (h.smooth₂ ⟨_, hne₂ hp⟩)
      injOn₁ := fun p hp q hq e => φ.symm.injective (h.injOn₁ (hne₁ hp) (hne₁ hq) e)
      injOn₂ := fun p hp q hq e => ψ.symm.injective (h.injOn₂ (hne₂ hp) (hne₂ hq) e)
      glue := fun w hw => h.glue w hw
      eq_iff := fun a b ha hb e => by
        obtain ⟨w, hw, e1, e2⟩ := h.exists_of_eq (hne₁ ha) (hne₂ hb) e
        exact ⟨w, hw, φ.symm.injective e1, ψ.symm.injective e2⟩
      cover := fun x => by
        rcases h.cover.symm.subset (mem_univ x) with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Or.inl ⟨φ y, fun e => hy (by simp [← e]), by simp⟩
        · exact Or.inr ⟨ψ y, fun e => hy (by simp [← e]), by simp⟩ }

/-- The sum at `[0 : 0 : 1]` of the projective plane with a copy of it, read by diffeomorphisms
of which the first preserves orientation, consists of two tubes glued by the Gluck twist. -/
theorem IsSumData.exists_isTwoTubeModel {A B : ClosedOrientedManifold 3} {W W' : BordismB A B}
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}
    (ψ₁ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane)
    (ψ₂ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane)
    (hψ₁ : W.orientation.Preserves ProjectivePlane.orientation ψ₁)
    (h : IsSumData o S W W' (ψ₁.symm ∘ chartInv 2) (ψ₂.symm ∘ chartInv 2) j₁ j₂) :
    ∃ F₁ F₂, Manifold.IsTwoTubeModel (fun p => (gluckTwist p).1) W'.orientation F₁ F₂ := by
  have hne : ∀ {p}, p ≠ chartInv 2 0 → ψ₁.symm p ≠ (ψ₁.symm ∘ chartInv 2) 0 := fun hp e =>
    hp (ψ₁.symm.injective e)
  refine ⟨_, _, IsCentreGluing.isTwoTubeModel (h.isCentreGluing ψ₁ ψ₂) fun p hp => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (h.preserves₁ _ (hne hp))
    (hψ₁.diffeomorph_symm p)
    ((h.smooth₁ ⟨_, hne hp⟩).contMDiffAt.mdifferentiableAt (by simp))
    (ψ₁.symm.contMDiff.mdifferentiableAt (by simp))

end BordismB
