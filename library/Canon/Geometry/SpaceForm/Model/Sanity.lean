/-
Tests for the three model spaces of constant curvature.
-/
import Canon.Geometry.SpaceForm.Model
import Canon.Geometry.Hyperbolic.Model
import Canon.Geometry.Hyperbolic.ThickThin

/-!
# Tests for the model spaces of constant curvature

* Curvature: in every chart of its atlas, at every point and on every plane, the sectional
  curvature of the model space of sign `κ` is `κ`.
* Elliptic space: it is compact; the map from the unit sphere is onto, it is a quotient map, and
  two points of the sphere have the same image exactly when they are equal or antipodal, so that
  elliptic space is the quotient `EllipticSpace n` of the sphere by the antipodal map and not the
  sphere. The local lifts to the sphere are sections of this map; the metric is the pull-back of
  the inner product of `ℝⁿ⁺¹` under any of them, and in the affine chart `j` it is the pull-back
  under the parametrisation `y ↦ w / ‖w‖`, `w = (y₀, …, 1, …, yₙ₋₁)`, of the sphere, with the
  closed formula `⟨u, v⟩ / (1 + ‖y‖²) − ⟨y, u⟩ ⟨y, v⟩ / (1 + ‖y‖²)²`.
* Euclidean space: the metric is the inner product of `ℝⁿ`.
* Hyperbolic space: the upper sheet in coordinates; the point `(0, …, 0, 1)` lies on it, the
  point `(0, …, 0, -1)` of the other sheet and the origin do not; the last coordinate is at
  least `1` on it; the branch `(sinh t, cosh t)` of the hyperbola is the hyperbolic line, and
  its velocity has Lorentz square `1` whereas the position has Lorentz square `-1`, so the
  Lorentz form is indefinite on `ℝⁿ⁺¹`. The metric is the pull-back of the Lorentz form under
  the inclusion, the inclusion is smooth, and in the central projection the metric is
  `⟨u, v⟩ / (1 − ‖y‖²) + ⟨y, u⟩ ⟨y, v⟩ / (1 − ‖y‖²)²`, the metric of the projective model.
* Other conventions: with the coordinate of negative sign moved to the first place, the Lorentz
  form and the upper sheet are `SpaceForm.metricForm (-1) n` and `SpaceForm.quadricSheet (-1) n`,
  and `Hyperboloid.minkowskiForm` and `Hyperboloid.upperSheet`; `SpaceForm.quadricSheet 1 n` is
  the unit sphere, which covers elliptic space twice.
-/

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace Topology
open FinRealProjectiveSpace Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace SpaceForm

variable {n : ℕ}

/-! ### Curvature -/

/-- The model space of sign `κ` has all its sectional curvatures equal to `κ`: in every chart of
its atlas, at every point of the chart and on every pair of linearly independent vectors. -/
theorem sectionalCurvature_model (κ : SignType) (n : ℕ)
    {e : OpenPartialHomeomorph (model κ n).carrier (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (model κ n).carrier)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target) {u v : EuclideanSpace ℝ (Fin n)}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (chartMetric (model κ n).metric e) y u v = κ := by
  cases κ
  · exact sectionalCurvature_innerSL he hy huv
  · exact sectionalCurvature_hyperbolicMetric he hy huv
  · exact sectionalCurvature_ellipticMetric he hy huv

/-! ### Elliptic space -/

/-- Elliptic space is compact. -/
theorem compactSpace_model_one (n : ℕ) : CompactSpace (model SignType.pos n).carrier :=
  FinRealProjectiveSpace.instCompactSpace n

/-- Every point of elliptic space is the image of a point of the unit sphere. -/
theorem surjective_proj_model_one (n : ℕ) :
    Function.Surjective fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (proj n x : (model SignType.pos n).carrier) :=
  surjective_proj n

/-- Two points of the unit sphere have the same image in elliptic space exactly when they are
equal or antipodal. -/
theorem proj_eq_proj_iff {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    proj n x = proj n y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
    have hx : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hy : ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have habs : |a| = 1 := by
      have := congrArg norm ha
      rw [norm_smul, hx, hy, mul_one, Real.norm_eq_abs] at this
      exact this
    rcases (abs_eq zero_le_one).1 habs with rfl | rfl
    · exact Or.inl (Subtype.ext (by rw [← ha, one_smul]))
    · exact Or.inr (Subtype.ext (by rw [← ha, neg_one_smul, coe_neg_sphere]))
  · rintro (rfl | rfl)
    · rfl
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, by simp⟩

/-- Antipodal points of the sphere are different points with the same image: elliptic space is
not the sphere. -/
theorem proj_neg (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    proj n (-x) = proj n x ∧ -x ≠ x := by
  refine ⟨proj_eq_proj_iff.2 (Or.inr rfl), fun h => ?_⟩
  have h1 : -(x : EuclideanSpace ℝ (Fin (n + 1))) = x := by
    rw [← coe_neg_sphere, h]
  have h2 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact ne_zero_of_mem_unit_sphere x ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The map from the unit sphere to elliptic space is a quotient map. -/
theorem isQuotientMap_proj (n : ℕ) : Topology.IsQuotientMap (proj n) :=
  (continuous_proj n).isClosedMap.isQuotientMap (continuous_proj n) (surjective_proj n)

/-- Elliptic space is the quotient `EllipticSpace n` of the unit sphere by the relation that
identifies each point with its antipode. -/
theorem exists_homeomorph_ellipticSpace (n : ℕ) :
    ∃ h : EllipticSpace n ≃ₜ (model SignType.pos n).carrier,
      ∀ x, h (Quotient.mk (EllipticSpace.antipodalSetoid n) x) = proj n x := by
  have hwd : ∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (EllipticSpace.antipodalSetoid n).r x y → proj n x = proj n y := by
    rintro x y (h | h)
    · exact congrArg (proj n) (Subtype.ext h.symm)
    · refine proj_eq_proj_iff.2 (Or.inr (Subtype.ext ?_))
      rw [coe_neg_sphere, h, neg_neg]
  let f : EllipticSpace n → FinRealProjectiveSpace n := Quotient.lift (proj n) hwd
  have hf : Continuous f := (continuous_proj n).quotient_lift hwd
  have hinj : Function.Injective f := by
    rintro ⟨x⟩ ⟨y⟩ h
    refine Quotient.sound ?_
    rcases proj_eq_proj_iff.1 h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, coe_neg_sphere, neg_neg])
  have hsurj : Function.Surjective f := fun p => by
    obtain ⟨x, rfl⟩ := surjective_proj n p
    exact ⟨Quotient.mk _ x, rfl⟩
  have : CompactSpace (EllipticSpace n) :=
    inferInstanceAs (CompactSpace (Quotient (EllipticSpace.antipodalSetoid n)))
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun x => rfl⟩

/-- The local lifts take their values in the unit sphere. -/
theorem norm_sphereLift (j : Fin (n + 1)) (q : FinRealProjectiveSpace n) :
    ‖sphereLift j q‖ = 1 := by
  rw [sphereLift_apply, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (affineLift_ne_zero j _))

/-- The local lift `j` sends the image of a point of the sphere whose `j`-th coordinate is
positive back to the point. -/
theorem sphereLift_proj {j : Fin (n + 1)}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hx : 0 < (x : EuclideanSpace ℝ (Fin (n + 1))) j) : sphereLift j (proj n x) = x := by
  have h := sphereLift_mk_of_pos (ne_zero_of_mem_unit_sphere x) hx
  rw [mem_sphere_zero_iff_norm.1 x.2, inv_one, one_smul] at h
  exact h

/-- The local lift `j` sends the image of a point of the sphere whose `j`-th coordinate is
negative to the antipode of the point. -/
theorem sphereLift_proj_of_neg {j : Fin (n + 1)}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) j < 0) : sphereLift j (proj n x) = -x := by
  have h := sphereLift_mk_of_neg (ne_zero_of_mem_unit_sphere x) hx
  rw [mem_sphere_zero_iff_norm.1 x.2, inv_one, one_smul] at h
  exact h

/-- A local lift is a section of the map from the sphere to elliptic space, on its domain. -/
theorem proj_sphereLift {j : Fin (n + 1)} {q : FinRealProjectiveSpace n}
    (hq : q ∈ affineDomain n j) :
    proj n ⟨sphereLift j q, mem_sphere_zero_iff_norm.2 (norm_sphereLift j q)⟩ = q := by
  refine Eq.trans ?_ (affineInv_affineCoord j hq)
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨‖affineLift j (affineCoord j q)‖⁻¹, rfl⟩

/-- The pull-back of a bilinear form under a map, on two tangent vectors. -/
theorem pullbackForm_apply {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (f : M → EuclideanSpace ℝ (Fin (n + 1))) (p : M) (u v : EuclideanSpace ℝ (Fin n)) :
    pullbackForm B f p u v =
      B (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f p u)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f p v) :=
  rfl

/-- The metric of elliptic space is inherited from the sphere: at a point it is the pull-back of
the inner product of `ℝⁿ⁺¹` under any local lift to the sphere defined at the point. -/
theorem metric_model_one {j : Fin (n + 1)} {p : (model SignType.pos n).carrier}
    (hp : p ∈ affineDomain n j) :
    (model SignType.pos n).metric p = pullbackForm (innerSL ℝ) (sphereLift j) p :=
  ellipticMetric_eq_pullbackForm hp

/-- In the affine chart `j` the metric of elliptic space is the pull-back of the inner product of
`ℝⁿ⁺¹` under the parametrisation `y ↦ w / ‖w‖`, `w = (y₀, …, 1, …, yₙ₋₁)`, of the sphere. -/
theorem chartMetric_model_one_eq_inner (j : Fin (n + 1)) (y u v : EuclideanSpace ℝ (Fin n)) :
    chartMetric (model SignType.pos n).metric (affineChart j) y u v =
      ⟪fderiv ℝ (fun z => ‖affineLift j z‖⁻¹ • affineLift j z) y u,
        fderiv ℝ (fun z => ‖affineLift j z‖⁻¹ • affineLift j z) y v⟫ := by
  have h : chartMetric (model SignType.pos n).metric (affineChart j) y = centralMetric 1 y :=
    chartMetric_ellipticMetric (Set.mem_range_self j) (Set.mem_univ y)
  rw [h, funext (norm_inv_smul_affineLift j), inner_fderiv_centralParam]

/-- In the affine chart `j` the metric of elliptic space is
`⟨u, v⟩ / (1 + ‖y‖²) − ⟨y, u⟩ ⟨y, v⟩ / (1 + ‖y‖²)²`. -/
theorem chartMetric_model_one (j : Fin (n + 1)) (y u v : EuclideanSpace ℝ (Fin n)) :
    chartMetric (model SignType.pos n).metric (affineChart j) y u v =
      ⟪u, v⟫ / (1 + ‖y‖ ^ 2) - ⟪y, u⟫ * ⟪y, v⟫ / (1 + ‖y‖ ^ 2) ^ 2 := by
  have h : chartMetric (model SignType.pos n).metric (affineChart j) y = centralMetric 1 y :=
    chartMetric_ellipticMetric (Set.mem_range_self j) (Set.mem_univ y)
  rw [h, centralMetric_apply]
  have h0 : (1 : ℝ) + ‖y‖ ^ 2 ≠ 0 := by positivity
  rw [one_mul]
  field_simp

/-! ### Euclidean space -/

/-- The metric of Euclidean space is the inner product of `ℝⁿ` at every point. -/
theorem metric_model_zero (p u v : EuclideanSpace ℝ (Fin n)) :
    (model SignType.zero n).metric p u v = ⟪u, v⟫ :=
  rfl

/-! ### Hyperbolic space -/

/-- The upper sheet in coordinates: `x₁² + ⋯ + xₙ² − xₙ₊₁² = −1` and `xₙ₊₁ > 0`. -/
theorem mem_upperSheet_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ upperSheet n ↔
      ∑ i : Fin n, x i.castSucc ^ 2 - x (Fin.last n) ^ 2 = -1 ∧ 0 < x (Fin.last n) := by
  have h : lorentzForm n x x = ∑ i : Fin n, x i.castSucc ^ 2 - x (Fin.last n) ^ 2 := by
    rw [lorentzForm_apply, ← sq]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => (sq _).symm)
  show lorentzForm n x x = -1 ∧ _ ↔ _
  rw [h]

/-- The point `(0, …, 0, 1)` lies on the upper sheet. -/
theorem single_mem_upperSheet (n : ℕ) :
    EuclideanSpace.single (Fin.last n) (1 : ℝ) ∈ upperSheet n := by
  rw [mem_upperSheet_iff]
  simp [Fin.castSucc_ne_last]

/-- The point `(0, …, 0, -1)` lies on the hyperboloid, but on its other sheet. -/
theorem neg_single_notMem_upperSheet (n : ℕ) :
    lorentzForm n (-EuclideanSpace.single (Fin.last n) (1 : ℝ))
        (-EuclideanSpace.single (Fin.last n) (1 : ℝ)) = -1 ∧
      -EuclideanSpace.single (Fin.last n) (1 : ℝ) ∉ upperSheet n := by
  refine ⟨?_, fun h => ?_⟩
  · rw [lorentzForm_apply]
    simp [Fin.castSucc_ne_last]
  · have h1 := h.2
    simp at h1
    linarith

/-- The origin is not on the upper sheet. -/
theorem zero_notMem_upperSheet (n : ℕ) : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∉ upperSheet n :=
  fun h => lt_irrefl _ h.2

/-- On the upper sheet the last coordinate is at least `1`. -/
theorem one_le_last {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ upperSheet n) :
    1 ≤ x (Fin.last n) := by
  have h := sum_sq_of_mem hx
  have h0 : 0 ≤ ∑ i : Fin n, x i.castSucc ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [hx.2]

/-- The branch `(sinh t, cosh t)` of the hyperbola is the upper sheet in dimension `1`, the
hyperbolic line. -/
theorem sinh_cosh_mem_upperSheet (t : ℝ) :
    (WithLp.toLp 2 ![Real.sinh t, Real.cosh t] : EuclideanSpace ℝ (Fin (1 + 1))) ∈
      upperSheet 1 := by
  rw [mem_upperSheet_iff]
  refine ⟨?_, Real.cosh_pos t⟩
  have h := Real.cosh_sq t
  simp [Fin.last]
  linarith

/-- The velocity `(cosh t, sinh t)` of the curve `t ↦ (sinh t, cosh t)` has Lorentz square `1`:
the curve has speed one, and the Lorentz form, negative on the positions, is positive on the
tangent vectors of the sheet. -/
theorem lorentzForm_cosh_sinh (t : ℝ) :
    lorentzForm 1 (WithLp.toLp 2 ![Real.cosh t, Real.sinh t])
      (WithLp.toLp 2 ![Real.cosh t, Real.sinh t]) = 1 := by
  have h := Real.cosh_sq t
  rw [lorentzForm_apply]
  simp [Fin.last]
  linarith

/-- The metric of hyperbolic space is the restriction of the Lorentz form: on two tangent
vectors at a point of the sheet it is the Lorentz form of their images under the derivative of
the inclusion of the sheet in `ℝⁿ⁺¹`. -/
theorem metric_model_neg_one (p : upperSheet n) (u v : EuclideanSpace ℝ (Fin n)) :
    (model SignType.neg n).metric p u v =
      lorentzForm n
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (Subtype.val : upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) p u)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (Subtype.val : upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) p v) :=
  rfl

/-- The inclusion of hyperbolic space in `ℝⁿ⁺¹` is smooth. -/
theorem contMDiff_val (n : ℕ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (Subtype.val : (model SignType.neg n).carrier → EuclideanSpace ℝ (Fin (n + 1))) := by
  intro p
  have h1 : (Subtype.val : upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) =
      sheetParam ∘ centralChart n := funext fun q => (sheetParam_centralProj q.2).symm
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (centralChart n) p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      (mem_chart_source (EuclideanSpace ℝ (Fin n)) p)
  have hy : ‖centralChart n p‖ < 1 := norm_centralProj_lt p.2
  have h0 : (1 : ℝ) - ‖centralChart n p‖ ^ 2 ≠ 0 := by
    nlinarith [norm_nonneg (centralChart n p)]
  have h3 : ContDiffAt ℝ ∞ (sheetParam (n := n)) (centralChart n p) :=
    (((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h0).inv
      (Real.sqrt_ne_zero'.2 (by nlinarith [norm_nonneg (centralChart n p)]))).smul
      (contDiff_affineLift _).contDiffAt
  show ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
    (Subtype.val : upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) p
  rw [h1]
  exact h3.contMDiffAt.comp p h2

/-- In the central projection the metric of hyperbolic space is
`⟨u, v⟩ / (1 − ‖y‖²) + ⟨y, u⟩ ⟨y, v⟩ / (1 − ‖y‖²)²`, the metric of the projective model. -/
theorem chartMetric_model_neg_one {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1)
    (u v : EuclideanSpace ℝ (Fin n)) :
    chartMetric (model SignType.neg n).metric (centralChart n) y u v =
      ⟪u, v⟫ / (1 - ‖y‖ ^ 2) + ⟪y, u⟫ * ⟪y, v⟫ / (1 - ‖y‖ ^ 2) ^ 2 := by
  have h : chartMetric (model SignType.neg n).metric (centralChart n) y = centralMetric (-1) y :=
    chartMetric_hyperbolicMetric hy
  rw [h, centralMetric_apply]
  have h0 : (1 : ℝ) - ‖y‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg y]
  have h1 : (1 : ℝ) + -1 * ‖y‖ ^ 2 = 1 - ‖y‖ ^ 2 := by ring
  rw [h1]
  field_simp
  ring

/-- In the central projection the metric of hyperbolic space is the pull-back of the Lorentz form
under the inverse `y ↦ (y, 1) / √(1 − ‖y‖²)` of the projection. -/
theorem chartMetric_model_neg_one_eq_lorentzForm {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1)
    (u v : EuclideanSpace ℝ (Fin n)) :
    chartMetric (model SignType.neg n).metric (centralChart n) y u v =
      lorentzForm n (fderiv ℝ sheetParam y u) (fderiv ℝ sheetParam y v) := by
  have h : chartMetric (model SignType.neg n).metric (centralChart n) y = centralMetric (-1) y :=
    chartMetric_hyperbolicMetric hy
  rw [h, lorentzForm_fderiv_sheetParam hy]

/-! ### Other conventions for the hyperboloid -/

/-- With the coordinate of negative sign in the first place, the Lorentz form is the quadratic
form `SpaceForm.metricForm (-1) n`. -/
theorem metricForm_neg_one (x : EuclideanSpace ℝ (Fin (n + 1))) :
    metricForm (-1) n (Fin.cons (x (Fin.last n)) fun i => x i.castSucc) = lorentzForm n x x := by
  rw [lorentzForm_apply, metricForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]
  ring

/-- With the coordinate of negative sign in the first place, the upper sheet is the set
`SpaceForm.quadricSheet (-1) n`. -/
theorem mem_quadricSheet_neg_one (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (Fin.cons (x (Fin.last n)) fun i => x i.castSucc : Fin (n + 1) → ℝ) ∈ quadricSheet (-1) n ↔
      x ∈ upperSheet n := by
  rw [mem_upperSheet_iff]
  simp only [quadricSheet, Set.mem_ofPred_eq, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2 (by decide)⟩
    simp at h1
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun _ => h2⟩
    simp
    linarith

/-- With the coordinate of negative sign in the first place, the Lorentz form is
`Hyperboloid.minkowskiForm`. -/
theorem minkowskiForm_cons (x x' : EuclideanSpace ℝ (Fin (n + 1))) :
    Hyperboloid.minkowskiForm (Fin.cons (x (Fin.last n)) fun i => x i.castSucc)
        (Fin.cons (x' (Fin.last n)) fun i => x' i.castSucc) = lorentzForm n x x' := by
  rw [lorentzForm_apply, Hyperboloid.minkowskiForm]
  simp
  ring

/-- With the coordinate of negative sign in the first place, the upper sheet is
`Hyperboloid.upperSheet n`. -/
theorem mem_hyperboloid_upperSheet (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (Fin.cons (x (Fin.last n)) fun i => x i.castSucc : Fin (n + 1) → ℝ) ∈
        Hyperboloid.upperSheet n ↔ x ∈ upperSheet n := by
  show Hyperboloid.minkowskiForm _ _ = -1 ∧ _ ↔ lorentzForm n x x = -1 ∧ _
  rw [minkowskiForm_cons]
  simp

/-- The set `SpaceForm.quadricSheet 1 n` is the unit sphere of `ℝⁿ⁺¹`, which covers elliptic space
twice. -/
theorem mem_quadricSheet_one (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (WithLp.ofLp x : Fin (n + 1) → ℝ) ∈ quadricSheet 1 n ↔ x ∈ Metric.sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖x‖ ^ 2 = x 0 ^ 2 + ∑ i : Fin n, x i.succ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [quadricSheet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, -⟩
    have h2 : ‖x‖ ^ 2 = 1 := by
      rw [h]
      simpa using h1
    nlinarith [norm_nonneg x]
  · intro h1
    refine ⟨?_, fun h => absurd rfl h⟩
    rw [h1] at h
    simpa using h.symm

end SpaceForm

end
