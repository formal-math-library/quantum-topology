/-
Tests of oriented and product charts of a four-manifold with boundary.
-/
import Canon.Gauge.NahmPole.Chart
import Canon.Lemmas.FurtherTheory.Gauge.CurvedHalfSpace
import Canon.Lemmas.FurtherTheory.Gauge.IntervalProduct
import Canon.Lemmas.FurtherTheory.Gauge.ProductChartCollar
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceChart
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.Manifold.HalfSpaceKink
import Canon.Lemmas.Manifold.HalfSpaceWeightedMetric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Tests for oriented and product charts

On the half-space the identity chart, with coordinates `(x⁰, x¹, x², y) = (p₁, p₂, p₃, p₀)`, is
positive for the orientation opposite to the standard one of `(p₀, p₁, p₂, p₃)`.  The sign is
asked at every point, so it passes to restrictions and is felt away from the boundary.  Restrictions
of product charts are product charts, also away from the boundary.  Coordinates
with a kink are neither an oriented nor a product chart.  The identity chart is a product
chart for the flat metric, and is none for a dilated, a sheared or a warped one; for the first two
it is none away from the boundary either.  The warped metric `dy² + e^y dx²` has a boundary that is
not totally geodesic, so it is no product near the boundary in any charts.

For every Riemannian three-manifold `(X, h)` the product `X × I` with `h + dt²` is a product near
its boundary, so is the round `S³ × I`, and so is a product with a curved factor that is flat in
no chart.  Product charts agree on `y` and on the foot of their normal lines near the boundary,
so on a compact manifold they make up one collar.  The condition is one near the boundary alone:
a metric that is flat for `y < 1` and varies with `y` further in is a product near the boundary.
-/

noncomputable section

namespace KapustinWitten.Sanity

open Set Module HalfSpace
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology Matrix

/-- The coordinate vectors: `∂₀` is the second unit vector of the model space and `∂_y` is the
first, the inward normal. -/
theorem frame_values {z : Coord} (hz : z ∈ domain chart) :
    (frame chart z 0 : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 1 1 ∧
      (frame chart z 3 : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 1 := by
  have h : ∀ u : Coord, ∀ μ, reorder u (finRotate 4 μ) = u μ := fun u μ =>
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) (finRotate 4) u μ
  constructor <;>
    refine Eq.trans (α := EuclideanSpace ℝ (Fin 4)) (frame_chart (nonneg_of_mem_domain hz) _) ?_ <;>
    ext j <;>
    obtain ⟨μ, rfl⟩ := (finRotate 4).surjective j <;>
    rw [h] <;>
    fin_cases μ <;> simp

/-- The identity chart is oriented by `(∂₀, ∂₁, ∂₂, ∂_y)`. -/
theorem isOrientedChart_halfSpace : IsOrientedChart orientation chart :=
  isOrientedChart_chart

/-- It is not an oriented chart for the reversed orientation. -/
theorem not_isOrientedChart_neg : ¬ IsOrientedChart (-orientation) chart := by
  intro h
  obtain ⟨b, hb, ho⟩ := h.2 0 (mem_domain_chart.2 le_rfl)
  obtain ⟨b', hb', ho'⟩ := isOrientedChart_chart.2 0 (mem_domain_chart.2 le_rfl)
  have : b = b' := Basis.eq_of_apply_eq fun i => (hb i).trans (hb' i).symm
  rw [this, ho'] at ho
  exact Module.Ray.ne_neg_self _ ho

/-- Restricting a chart to an open set keeps its frame where it is still defined. -/
theorem frame_restr {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {s : Set W} (hs : IsOpen s) {z : Coord}
    (hz : z ∈ domain (φ.restr s)) :
    z ∈ domain φ ∧ ∀ μ, frame (φ.restr s) z μ = frame φ z μ := by
  have hdom : domain (φ.restr s) = domain φ ∩ param φ ⁻¹' s := by
    ext w
    simp [domain, param, OpenPartialHomeomorph.extend, hs.interior_eq, and_assoc]
  rw [hdom] at hz
  refine ⟨hz.1, fun μ => ?_⟩
  have he : (domain φ ∩ param φ ⁻¹' s : Set Coord) =ᶠ[𝓝 z] (domain φ : Set Coord) := by
    have h := ((contMDiffOn_param hφ).continuousOn z hz.1).preimage_mem_nhdsWithin
      (hs.mem_nhds hz.2)
    filter_upwards [eventually_nhdsWithin_iff.1 h] with w hw
    exact propext ⟨fun h => h.1, fun h => ⟨h, hw h⟩⟩
  show mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain (φ.restr s)) z _ = _
  rw [hdom, mfderivWithin_congr_set he]
  rfl

/-- Being oriented is local: the restriction of an oriented chart to an open set is oriented, so
the sign is asked at every point and not only at one. -/
theorem isOrientedChart_restr {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (h : IsOrientedChart o φ) {s : Set W} (hs : IsOpen s) : IsOrientedChart o (φ.restr s) := by
  refine ⟨restr_mem_maximalAtlas _ h.1 hs, fun z hz => ?_⟩
  obtain ⟨hz', hf⟩ := frame_restr h.1 hs hz
  obtain ⟨b, hb, ho⟩ := h.2 z hz'
  exact ⟨b, fun μ => (hb μ).trans (hf _).symm, ho⟩

/-- The sign is asked at interior points too: for the reversed orientation no restriction of the
identity chart to a non-empty open set is oriented, such as one that misses the boundary. -/
theorem not_isOrientedChart_neg_restr {s : Set (EuclideanHalfSpace 4)} (hs : IsOpen s)
    (hne : s.Nonempty) : ¬ IsOrientedChart (-orientation) (chart.restr s) := by
  intro h
  obtain ⟨p, hp⟩ := hne
  have hp' : p ∈ (chart.restr s).source := by simp [chart, hs.interior_eq, hp]
  have hz : coords (chart.restr s) p ∈ domain (chart.restr s) := by
    simpa [domain, coords] using ((chart.restr s).extend (𝓡∂ 4)).map_source
      (by simpa using hp')
  obtain ⟨hz', hf⟩ := frame_restr chart_mem_maximalAtlas hs hz
  obtain ⟨b, hb, ho⟩ := h.2 _ hz
  obtain ⟨b', hb', ho'⟩ := isOrientedChart_chart.2 _ hz'
  have : b = b' := Basis.eq_of_apply_eq fun i => ((hb i).trans (hf _)).trans (hb' i).symm
  rw [this] at ho
  exact Module.Ray.ne_neg_self _ (ho'.symm.trans ho)

/-- A positive chart orients `(∂₀, ∂₁, ∂₂, ∂_y)`, which is negative for the standard basis
`(p₀, p₁, p₂, p₃)`: with the standard orientation the identity chart is not oriented. -/
theorem not_isOrientedChart_standard :
    ¬ IsOrientedChart (Manifold.Orientation.ofModel (𝓡∂ 4)
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation) chart := by
  intro h
  obtain ⟨b, hb, ho⟩ := h.2 0 (mem_domain_chart.2 le_rfl)
  obtain ⟨b', hb', ho'⟩ := isOrientedChart_chart.2 0 (mem_domain_chart.2 le_rfl)
  have hbb : b = b' := Basis.eq_of_apply_eq fun i => (hb i).trans (hb' i).symm
  set s : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  rw [hbb, ho'] at ho
  have hpos : 0 < s.det basis :=
    (Basis.orientation_eq_iff_det_pos s basis).1 (show basis.orientation = s.orientation
      from ho).symm
  have hM : s.toMatrix basis =
      ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix (finRotate 4).symm id).submatrix
        (finCongr finrank_euclideanSpace_fin) (finCongr finrank_euclideanSpace_fin) := by
    ext i j
    have hr : ∀ (u : Coord) (k : Fin 4), reorder u k = u ((finRotate 4).symm k) := fun u k => by
      obtain ⟨μ, rfl⟩ := (finRotate 4).surjective k
      rw [Equiv.symm_apply_apply]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) (finRotate 4) u μ
    simp only [s, basis, Basis.toMatrix_apply, Basis.reindex_apply, Basis.map_apply,
      Basis.repr_reindex_apply, Pi.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, Matrix.submatrix_apply]
    refine (hr _ _).trans ?_
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [Basis.det_apply, hM, Matrix.det_submatrix_equiv_self, Matrix.det_permute, Equiv.Perm.sign_symm,
    sign_finRotate, Matrix.det_one] at hpos
  norm_num at hpos

/-- A homeomorphism of the half-space with a positive frame at every point is no oriented chart if
a coordinate has a kink, `t + t |t|`, so that it is not smooth. -/
theorem not_isOrientedChart_kinkChart : ¬ IsOrientedChart orientation Manifold.kinkChart :=
  fun h => Manifold.kinkChart_notMem_maximalAtlas h.1

/-- The identity chart is a product chart for the flat metric. -/
theorem isProductChart_halfSpace : IsProductChart (Manifold.halfSpaceFlatMetric 4) chart :=
  isProductChart_chart

/-- Restricting a chart to an open set keeps the Gram matrix where it is still defined. -/
theorem gram_restr {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {s : Set W} (hs : IsOpen s) {z : Coord}
    (hz : z ∈ domain (φ.restr s)) : gram g (φ.restr s) z = gram g φ z := by
  ext μ ν
  rw [gram, (frame_restr hφ hs hz).2, (frame_restr hφ hs hz).2]
  rfl

/-- The restriction of a product chart to an open set is one, also to a set that misses the
boundary: the metrics are compared at the points of the chart alone. -/
theorem isProductChart_restr {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (h : IsProductChart g φ) {s : Set W} (hs : IsOpen s) : IsProductChart g (φ.restr s) := by
  refine ⟨restr_mem_maximalAtlas _ h.1 hs, fun z hz => ?_, fun z hz z' hz' e => ?_⟩
  · rw [gram_restr g h.1 hs hz]
    exact h.2.1 z (frame_restr h.1 hs hz).1
  · rw [gram_restr g h.1 hs hz, gram_restr g h.1 hs hz']
    exact h.2.2 z (frame_restr h.1 hs hz).1 z' (frame_restr h.1 hs hz').1 e

/-- The coordinates with a kink in a tangential direction are no product chart, though the flat
metric has the form `h(x) + dy²` in them. -/
theorem not_isProductChart_kinkChart :
    ¬ IsProductChart (Manifold.halfSpaceFlatMetric 4) Manifold.kinkChart :=
  fun h => Manifold.kinkChart_notMem_maximalAtlas h.1

/-- The flat half-space is a product near its boundary. -/
theorem isProductNearBoundary_halfSpace :
    IsProductNearBoundary (Manifold.halfSpaceFlatMetric 4) :=
  fun x _ => ⟨chart, mem_source_chart x, isProductChart_chart⟩

/-- The dilated metric `4 (dx² + dy²)`, for which `y` is half the distance to the boundary. -/
def dilatedMetric :=
  Manifold.halfSpaceWeightedMetric (n := 4) (B := Manifold.euclideanForm 4) (f := fun _ => 3)
    one_pos (fun v w => by
      rw [Manifold.euclideanForm_apply, Manifold.euclideanForm_apply, real_inner_comm])
    (fun v => by rw [Manifold.euclideanForm_apply]; exact real_inner_self_nonneg)
    (fun _ => by norm_num) contMDiff_const

/-- A chart in which `y` is not the distance is no product chart. -/
theorem not_isProductChart_dilated : ¬ IsProductChart dilatedMetric chart := by
  intro h
  have hz : (0 : Coord) ∈ domain chart := mem_domain_chart.2 le_rfl
  have h33 := (h.2.1 0 hz).1
  rw [dilatedMetric, gram_chart_apply _ (nonneg_of_mem_domain hz), Manifold.halfSpaceWeightedMetric_inner] at h33
  rw [Manifold.euclideanForm_apply, inner_reorder] at h33
  norm_num [Pi.single_apply] at h33

/-- The length of `∂_y` is asked at interior points too: for the dilated metric no restriction of
the identity chart to a non-empty open set is a product chart, such as one that misses the
boundary. -/
theorem not_isProductChart_dilated_restr {s : Set (EuclideanHalfSpace 4)} (hs : IsOpen s)
    (hne : s.Nonempty) : ¬ IsProductChart dilatedMetric (chart.restr s) := by
  intro h
  obtain ⟨p, hp⟩ := hne
  have hz : coords (chart.restr s) p ∈ domain (chart.restr s) :=
    coords_mem_domain (by simp [chart, hs.interior_eq, hp])
  have h33 := (h.2.1 _ hz).1
  rw [gram_restr _ chart_mem_maximalAtlas hs hz, dilatedMetric,
    gram_chart_apply _ (nonneg_of_mem_domain hz), Manifold.halfSpaceWeightedMetric_inner,
    Manifold.euclideanForm_apply, inner_reorder] at h33
  norm_num [Pi.single_apply] at h33

/-- The form `(v₀ + v₁) (w₀ + w₁) / 2`, half the square of `dy + dx⁰`. -/
def shearForm : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  ((1 / 2 : ℝ) • (EuclideanSpace.proj (0 : Fin 4) + EuclideanSpace.proj (1 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)).smulRight
    (EuclideanSpace.proj (0 : Fin 4) + EuclideanSpace.proj (1 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)

/-- Its values. -/
theorem shearForm_apply (v w : EuclideanSpace ℝ (Fin 4)) :
    shearForm v w = (1 / 2) * (v 0 + v 1) * (w 0 + w 1) := rfl

/-- The sheared metric, of unit normal vector but with `g(∂₀, ∂_y) = 1/2`. -/
def shearedMetric :=
  Manifold.halfSpaceWeightedMetric (n := 4) (B := shearForm) (f := fun _ => 1) one_half_pos
    (fun v w => by rw [shearForm_apply, shearForm_apply]; ring)
    (fun v => by rw [shearForm_apply, mul_assoc]; exact mul_nonneg (by norm_num) (mul_self_nonneg _))
    (fun _ => zero_le_one) contMDiff_const

/-- In the sheared metric `∂_y` has length one and the product `1/2` with `∂₀`. -/
theorem gram_sheared {z : Coord} (hz : z ∈ domain chart) :
    gram shearedMetric chart z 3 3 = 1 ∧ gram shearedMetric chart z 0 3 = 1 / 2 := by
  obtain ⟨h0, h3⟩ := frame_values hz
  rw [frame_chart (nonneg_of_mem_domain hz)] at h0 h3
  constructor <;>
    rw [shearedMetric, gram_chart_apply _ (nonneg_of_mem_domain hz),
      Manifold.halfSpaceWeightedMetric_inner, h3, shearForm_apply]
  · simp
    norm_num
  · rw [h0]
    simp [EuclideanSpace.inner_single_left]

/-- A chart whose normal lines are not orthogonal to the boundary is no product chart. -/
theorem not_isProductChart_sheared :
    gram shearedMetric chart 0 3 3 = 1 ∧ ¬ IsProductChart shearedMetric chart := by
  have hz : (0 : Coord) ∈ domain chart := mem_domain_chart.2 le_rfl
  refine ⟨(gram_sheared hz).1, fun h => ?_⟩
  have h03 := (gram_sheared hz).2.symm.trans ((h.2.1 0 hz).2 0)
  norm_num at h03

/-- The normal lines are orthogonal to all slices: for the sheared metric no restriction of the
identity chart to a non-empty open set is a product chart. -/
theorem not_isProductChart_sheared_restr {s : Set (EuclideanHalfSpace 4)} (hs : IsOpen s)
    (hne : s.Nonempty) : ¬ IsProductChart shearedMetric (chart.restr s) := by
  intro h
  obtain ⟨p, hp⟩ := hne
  have hz : coords (chart.restr s) p ∈ domain (chart.restr s) :=
    coords_mem_domain (by simp [chart, hs.interior_eq, hp])
  have h03 := (h.2.1 _ hz).2 0
  rw [gram_restr _ chart_mem_maximalAtlas hs hz] at h03
  have := (gram_sheared (frame_restr chart_mem_maximalAtlas hs hz).1).2.symm.trans h03
  norm_num at this

/-- The warped metric `dy² + e^y dx²`. -/
def warpedMetric :=
  Manifold.halfSpaceWeightedMetric (n := 4) (B := Manifold.tangentialForm 4) one_pos
    Manifold.tangentialForm_symm_nonneg.1 Manifold.tangentialForm_symm_nonneg.2
    Manifold.exp_sub_one_props.1 Manifold.exp_sub_one_props.2

/-- The warped metric in coordinates. -/
theorem warpedMetric_inner (x : EuclideanHalfSpace 4) (v w : Coord) :
    warpedMetric.inner x (reorder v) (reorder w) =
      v 3 * w 3 + Real.exp (x.1 0) * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) := by
  rw [warpedMetric, Manifold.halfSpaceWeightedMetric_inner]
  rw [Manifold.tangentialForm_apply, inner_reorder, reorder_apply_zero, reorder_apply_zero,
    Fin.sum_univ_four]
  ring

/-- In the warped metric the Gram matrix has unit normal entry and no mixed ones, and depends on
`y`. -/
theorem gram_warped {z : Coord} (hz : z ∈ domain chart) :
    gram warpedMetric chart z 3 3 = 1 ∧
      (∀ a : Fin 3, gram warpedMetric chart z a.castSucc 3 = 0) ∧
      gram warpedMetric chart z 0 0 = Real.exp (z 3) := by
  refine ⟨?_, fun a => ?_, ?_⟩ <;>
    rw [gram_chart_apply _ (nonneg_of_mem_domain hz), warpedMetric_inner]
  · simp
  · fin_cases a <;> simp
  · simp [← coords_chart_three, coords_param hz]

/-- A chart in which the metric of the slices varies with `y` is no product chart. -/
theorem not_isProductChart_warped : ¬ IsProductChart warpedMetric chart := by
  intro h
  have hz : (0 : Coord) ∈ domain chart := mem_domain_chart.2 le_rfl
  have hz1 : (Pi.single 3 1 : Coord) ∈ domain chart := mem_domain_chart.2 (by simp)
  have he := h.2.2 0 hz (Pi.single 3 1) hz1 (funext fun a => by
    fin_cases a <;> simp [Fin.init])
  have := congrFun (congrFun he 0) 0
  rw [(gram_warped hz).2.2, (gram_warped hz1).2.2] at this
  simp [eq_comm (a := (1 : ℝ)), Real.exp_eq_one_iff] at this

/-! ### A metric that is no product near the boundary -/

private theorem eq_zero_of_sq_add {a b c : ℝ} (h : a * a + b * b + c * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

variable {ψ : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4)}

/-- The change of coordinates from a chart to the standard one is smooth up to the boundary. -/
theorem contDiffOn_change (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4)) :
    ContDiffOn ℝ ∞ (coords chart ∘ param ψ) (domain ψ) :=
  (contDiffOn_coords_param hψ chart_mem_maximalAtlas).mono fun w hw =>
    ⟨hw, mem_source_chart (param ψ w)⟩

/-- A function constant on the boundary part of a chart has no derivative along it. -/
theorem fderivWithin_tangential_eq_zero {F : Coord → ℝ} {c : ℝ} {z : Coord}
    (hF : DifferentiableWithinAt ℝ F (domain ψ) z) (hc : ∀ w ∈ domain ψ, w 3 = 0 → F w = c)
    (hz : z ∈ domain ψ) (h3 : z 3 = 0) (a : Fin 3) :
    fderivWithin ℝ F (domain ψ) z (Pi.single a.castSucc 1) = 0 := by
  obtain ⟨U, hU, hDU⟩ := exists_isOpen_domain_eq ψ
  set line : ℝ → Coord := fun r => z + r • (Pi.single a.castSucc 1 : Coord) with hline
  have hl3 : ∀ r, line r 3 = 0 := fun r => by
    simp [hline, h3, Pi.single_eq_of_ne (show (3 : Fin 4) ≠ a.castSucc from
      (Fin.castSucc_lt_last a).ne')]
  have hl : HasDerivAt line (Pi.single a.castSucc 1) 0 := by
    simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single a.castSucc 1 : Coord)).const_add z
  have hlz : line 0 = z := by simp [hline]
  have hzU : z ∈ U := by rw [hDU] at hz; exact hz.1
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), line r ∈ domain ψ := by
    filter_upwards [hl.continuousAt.preimage_mem_nhds (hU.mem_nhds (hlz ▸ hzU))] with r hr
    rw [hDU]
    exact ⟨hr, (hl3 r).ge⟩
  have hFl : HasFDerivWithinAt F (fderivWithin ℝ F (domain ψ) z) (domain ψ) (line 0) := by
    rw [hlz]; exact hF.hasFDerivWithinAt
  have h1 := hFl.comp_hasDerivAt (0 : ℝ) hl hev
  have h2 : (F ∘ line) =ᶠ[𝓝 0] fun _ => c := hev.mono fun r hr => hc _ hr (hl3 r)
  exact h1.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq h2)

/-- The derivative of a change of coordinates is bijective. -/
theorem bijective_fderivWithin_change
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4)) {z : Coord}
    (hz : z ∈ domain ψ) :
    Function.Bijective (fderivWithin ℝ (coords chart ∘ param ψ) (domain ψ) z) := by
  have hmaps : MapsTo (coords chart ∘ param ψ) (domain ψ)
      (domain chart ∩ param chart ⁻¹' ψ.source) := fun w hw =>
    ⟨coords_mem_domain (mem_source_chart (param ψ w)),
      show param chart (coords chart (param ψ w)) ∈ ψ.source by
        rw [param_coords (mem_source_chart (param ψ w))]; exact param_mem_source hw⟩
  have hT := ((contDiffOn_coords_param chart_mem_maximalAtlas hψ) _ (hmaps hz)).differentiableWithinAt
    (by simp)
  have hid : ∀ w ∈ domain ψ,
      ((coords ψ ∘ param chart) ∘ (coords chart ∘ param ψ)) w = w := fun w hw => by
    simp only [Function.comp_apply, param_coords (mem_source_chart (param ψ w))]
    exact coords_param hw
  have hc := hT.hasFDerivWithinAt.comp z
    (((contDiffOn_change hψ) z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt hmaps
  have heq := (uniqueDiffOn_domain ψ z hz).eq
    (hc.congr (fun w hw => (hid w hw).symm) (hid z hz).symm) (hasFDerivWithinAt_id z _)
  have hinj : Function.Injective (fderivWithin ℝ (coords chart ∘ param ψ) (domain ψ) z) := by
    intro v w hvw
    have hv := congrArg (fun A : Coord →L[ℝ] Coord => A v) heq
    have hw := congrArg (fun A : Coord →L[ℝ] Coord => A w) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
    rw [← hv, ← hw, hvw]
  exact ⟨hinj, LinearMap.surjective_of_injective
    (f := (fderivWithin ℝ (coords chart ∘ param ψ) (domain ψ) z).toLinearMap) hinj⟩

/-- The warped metric in a chart, through the change to standard coordinates. -/
theorem gram_warped_eq (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4))
    {z : Coord} (hz : z ∈ domain ψ) (μ ν : Fin 4) :
    let L := fderivWithin ℝ (coords chart ∘ param ψ) (domain ψ) z
    gram warpedMetric ψ z μ ν =
      L (Pi.single μ 1) 3 * L (Pi.single ν 1) 3 +
        Real.exp (coords chart (param ψ z) 3) *
          (L (Pi.single μ 1) 0 * L (Pi.single ν 1) 0 + L (Pi.single μ 1) 1 * L (Pi.single ν 1) 1 +
            L (Pi.single μ 1) 2 * L (Pi.single ν 1) 2) := by
  intro L
  have hD : domain ψ ∩ param ψ ⁻¹' chart.source = domain ψ :=
    inter_eq_left.2 fun w _ => mem_source_chart (param ψ w)
  have hf : ∀ κ, (frame ψ z κ : EuclideanSpace ℝ (Fin 4)) = reorder (L (Pi.single κ 1)) := by
    intro κ
    rw [frame_eq_sum hψ chart_mem_maximalAtlas hz (mem_source_chart _) κ, hD]
    conv_rhs => rw [pi_eq_sum_univ' (L (Pi.single κ 1)), map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul]
    exact congrArg _ (frame_chart (nonneg_of_mem_domain <| coords_mem_domain (mem_source_chart _)) l)
  refine (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 4) => warpedMetric.inner (param ψ z) v w)
    (hf μ) (hf ν)).trans ?_
  rw [warpedMetric_inner, coords_chart_three]

/-- In a product chart of the warped metric the normal vector at the boundary is the standard
one up to sign, and the other coordinate vectors are tangent to the boundary. -/
theorem normal_of_isProductChart (hψ : IsProductChart warpedMetric ψ) {z : Coord}
    (hz : z ∈ domain ψ) (h3 : z 3 = 0) :
    let L := fderivWithin ℝ (coords chart ∘ param ψ) (domain ψ) z
    coords chart (param ψ z) 3 = 0 ∧ (∀ a : Fin 3, L (Pi.single a.castSucc 1) 3 = 0) ∧
      (∀ k : Fin 3, L (Pi.single 3 1) k.castSucc = 0) ∧
      L (Pi.single 3 1) 3 * L (Pi.single 3 1) 3 = 1 := by
  intro L
  have hS3 : ∀ w ∈ domain ψ, w 3 = 0 → coords chart (param ψ w) 3 = 0 := fun w hw hw3 =>
    le_antisymm (le_of_not_gt fun hlt => by
      have := (coords_param_pos_iff hψ.1 chart_mem_maximalAtlas hw (mem_source_chart _)).1 hlt
      rw [hw3] at this; exact lt_irrefl 0 this)
      (nonneg_of_mem_domain (coords_mem_domain (mem_source_chart _)))
  have hd := ((contDiffOn_change hψ.1) z hz).differentiableWithinAt (by simp)
  have hLa : ∀ a : Fin 3, L (Pi.single a.castSucc 1) 3 = 0 := fun a => by
    have h := fderivWithin_tangential_eq_zero (differentiableWithinAt_pi.1 hd 3) hS3 hz h3 a
    rwa [(hasFDerivWithinAt_pi'.1 hd.hasFDerivWithinAt 3).fderivWithin
      (uniqueDiffOn_domain ψ z hz)] at h
  refine ⟨hS3 z hz h3, hLa, ?_⟩
  have he : Real.exp (coords chart (param ψ z) 3) = 1 := by rw [hS3 z hz h3, Real.exp_zero]
  have h33 := (hψ.2.1 z hz).1
  rw [gram_warped_eq hψ.1 hz, he, one_mul] at h33
  obtain ⟨w, hw⟩ := (bijective_fderivWithin_change hψ.1 hz).2 (Pi.single 3 1)
  have hexp : ∀ i, (Pi.single 3 1 : Coord) i = w 0 * L (Pi.single 0 1) i +
      w 1 * L (Pi.single 1 1) i + w 2 * L (Pi.single 2 1) i + w 3 * L (Pi.single 3 1) i :=
    fun i => by
      refine (congrFun hw i).symm.trans ?_
      conv_lhs => rw [pi_eq_sum_univ' w, map_sum, Fin.sum_univ_four]
      simp [L]
  have hor : ∀ a : Fin 3, L (Pi.single a.castSucc 1) 0 * L (Pi.single 3 1) 0 +
      L (Pi.single a.castSucc 1) 1 * L (Pi.single 3 1) 1 +
        L (Pi.single a.castSucc 1) 2 * L (Pi.single 3 1) 2 = 0 := fun a => by
    have := (hψ.2.1 z hz).2 a
    rw [gram_warped_eq hψ.1 hz, he, one_mul, hLa a, zero_mul, zero_add] at this
    exact this
  have a0 : L (Pi.single 0 1) 3 = 0 := hLa 0
  have a1 : L (Pi.single 1 1) 3 = 0 := hLa 1
  have a2 : L (Pi.single 2 1) 3 = 0 := hLa 2
  have o0 : L (Pi.single 0 1) 0 * L (Pi.single 3 1) 0 + L (Pi.single 0 1) 1 * L (Pi.single 3 1) 1 +
      L (Pi.single 0 1) 2 * L (Pi.single 3 1) 2 = 0 := hor 0
  have o1 : L (Pi.single 1 1) 0 * L (Pi.single 3 1) 0 + L (Pi.single 1 1) 1 * L (Pi.single 3 1) 1 +
      L (Pi.single 1 1) 2 * L (Pi.single 3 1) 2 = 0 := hor 1
  have o2 : L (Pi.single 2 1) 0 * L (Pi.single 3 1) 0 + L (Pi.single 2 1) 1 * L (Pi.single 3 1) 1 +
      L (Pi.single 2 1) 2 * L (Pi.single 3 1) 2 = 0 := hor 2
  have e3 := hexp 3
  have k0 := hexp 0
  have k1 := hexp 1
  have k2 := hexp 2
  simp only [Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne,
    a0, a1, a2, mul_zero, zero_add] at e3 k0 k1 k2
  set p0 := L (Pi.single 3 1) 0
  set p1 := L (Pi.single 3 1) 1
  set p2 := L (Pi.single 3 1) 2
  set p3 := L (Pi.single 3 1) 3
  obtain ⟨z0, z1, z2⟩ := eq_zero_of_sq_add (show p0 * p0 + p1 * p1 + p2 * p2 = 0 by
    linear_combination (p0 * p0 + p1 * p1 + p2 * p2) * e3 - p3 * (p0 * k0 + p1 * k1 + p2 * k2) -
      p3 * (w 0 * o0 + w 1 * o1 + w 2 * o2))
  refine ⟨fun k => by fin_cases k <;> assumption, ?_⟩
  rw [z0, z1, z2] at h33
  linarith

/-- The warped metric is no product near the boundary: in a product chart the normal derivative
of the metric of the slices would vanish on the boundary. -/
theorem not_isProductNearBoundary_warped : ¬ IsProductNearBoundary warpedMetric := by
  intro h
  obtain ⟨ψ, hψs, hψ⟩ := h _ param_zero_mem_boundary
  set z₀ := coords ψ (param chart 0)
  have hz₀ : z₀ ∈ domain ψ := coords_mem_domain hψs
  have h30 : z₀ 3 = 0 := by
    refine le_antisymm (le_of_not_gt fun hlt => ?_) (nonneg_of_mem_domain hz₀)
    have hp := (param_mem_interior_iff hψ.1 hz₀).2 hlt
    rw [param_coords hψs, param_mem_interior_iff chart_mem_maximalAtlas (mem_domain_chart.2 le_rfl)] at hp
    exact lt_irrefl (0 : ℝ) hp
  have hS := contDiffOn_change hψ.1
  have hu := uniqueDiffOn_domain ψ
  set S := coords chart ∘ param ψ with hSdef
  set L : Coord → Coord →L[ℝ] Coord := fderivWithin ℝ S (domain ψ) with hLdef
  obtain ⟨hS0, hLa, hLs, hLn⟩ := normal_of_isProductChart hψ hz₀ h30
  have hne3 : L z₀ (Pi.single 3 1) 3 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hLn; exact zero_ne_one hLn
  have hL : ContDiffWithinAt ℝ 1 L (domain ψ) z₀ := hS.fderivWithin hu (by exact WithTop.coe_le_coe.2 le_top) z₀ hz₀
  have hLd : ∀ v, HasFDerivWithinAt (fun z => L z v) _ (domain ψ) z₀ := fun v =>
    ((hL.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.clm_apply
      (hasFDerivWithinAt_const v z₀ (domain ψ)))
  have hLdi : ∀ v i, DifferentiableWithinAt ℝ (fun z => L z v i) (domain ψ) z₀ := fun v i =>
    differentiableWithinAt_pi.1 (hLd v).differentiableWithinAt i
  have hsnd : ∀ v w i, fderivWithin ℝ (fun z => L z v i) (domain ψ) z₀ w =
      fderivWithin ℝ L (domain ψ) z₀ w v i := by
    intro v w i
    rw [(hasFDerivWithinAt_pi'.1 (hLd v) i).fderivWithin (hu z₀ hz₀)]
    simp
  obtain ⟨U, hU, hDU⟩ := exists_isOpen_domain_eq ψ
  have hzU : z₀ ∈ U := by
    have := hz₀; rw [hDU] at this; exact this.1
  have hcl : z₀ ∈ closure (interior (domain ψ)) := by
    refine closure_mono ((isOpen_domain_inter_pos ψ).subset_interior_iff.2 inter_subset_left) ?_
    rw [hDU, mem_closure_iff]
    intro O hO hzO
    have hc : ContinuousAt (fun r : ℝ => z₀ + r • (Pi.single 3 1 : Coord)) 0 := by fun_prop
    have hmem : ∀ᶠ r in 𝓝[>] (0 : ℝ), z₀ + r • (Pi.single 3 1 : Coord) ∈ O ∩ U :=
      nhdsWithin_le_nhds (hc.preimage_mem_nhds
        (by simpa using (hO.inter hU).mem_nhds ⟨hzO, hzU⟩))
    obtain ⟨r, hr, hr'⟩ := (hmem.and self_mem_nhdsWithin).exists
    replace hr' : 0 < r := hr'
    refine ⟨_, hr.1, ⟨hr.2, ?_⟩, ?_⟩
    · simp [h30, hr'.le]
    · simp [h30, hr']
  have hmix : ∀ i, fderivWithin ℝ (fun z => L z (Pi.single 0 1) i) (domain ψ) z₀
      (Pi.single 3 1) = 0 := by
    intro i
    rw [hsnd, (hS z₀ hz₀).isSymmSndFDerivWithinAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
      hu hcl hz₀, ← hsnd]
    induction i using Fin.lastCases with
    | last =>
      have h1 := (hLdi (Pi.single 3 1) 3).hasFDerivWithinAt
      have h2 := fderivWithin_tangential_eq_zero ((hLdi (Pi.single 3 1) 3).mul
        (hLdi (Pi.single 3 1) 3)) (fun z hz h3 => (normal_of_isProductChart hψ hz h3).2.2.2)
        hz₀ h30 0
      rw [(h1.mul h1).fderivWithin (hu z₀ hz₀)] at h2
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← two_mul] at h2
      exact ((mul_eq_zero.1 h2).resolve_left two_ne_zero |> mul_eq_zero.1).resolve_left hne3
    | cast k =>
      exact fderivWithin_tangential_eq_zero (hLdi _ _)
        (fun z hz h3 => (normal_of_isProductChart hψ hz h3).2.2.1 k) hz₀ h30 0
  -- the length of `∂S/∂x⁰` does not depend on `y`
  set line : ℝ → Coord := fun r => z₀ + r • (Pi.single 3 1 : Coord) with hline
  have hl : HasDerivAt line (Pi.single 3 1) 0 := by
    simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single 3 1 : Coord)).const_add z₀
  have hlz : line 0 = z₀ := by simp [hline]
  have hev : ∀ᶠ r in 𝓝[Ici 0] (0 : ℝ), line r ∈ domain ψ := by
    filter_upwards [nhdsWithin_le_nhds (hl.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hlz ▸ hzU))), self_mem_nhdsWithin] with r hr hr'
    rw [hDU]
    exact ⟨hr, by simp [hline, h30, mem_Ici.1 hr']⟩
  have hd : ∀ i, HasFDerivWithinAt (fun z => L z (Pi.single 0 1) i)
      (fderivWithin ℝ (fun z => L z (Pi.single 0 1) i) (domain ψ) z₀) (domain ψ) z₀ :=
    fun i => (hLdi _ i).hasFDerivWithinAt
  have hS3 := hasFDerivWithinAt_pi'.1
    ((hS z₀ hz₀).differentiableWithinAt (by simp)).hasFDerivWithinAt 3
  have hA := ((hd 3).mul (hd 3)).add (hS3.exp.mul
    ((((hd 0).mul (hd 0)).add ((hd 1).mul (hd 1))).add ((hd 2).mul (hd 2))))
  have hΦ := hA.congr (f₁ := fun z => gram warpedMetric ψ z 0 0)
    (fun z hz => gram_warped_eq hψ.1 hz 0 0) (gram_warped_eq hψ.1 hz₀ 0 0)
  rw [← hlz] at hΦ
  have h1 := (hΦ.comp_hasDerivWithinAt (0 : ℝ) (s := line ⁻¹' domain ψ) hl.hasDerivWithinAt
    fun _ hr => hr).mono_of_mem_nhdsWithin hev
  have h2 : HasDerivWithinAt ((fun z => gram warpedMetric ψ z 0 0) ∘ line) 0 (Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (gram warpedMetric ψ z₀ 0 0)).congr_of_eventuallyEq
      ?_ (by simp [hlz])
    filter_upwards [hev] with r hr
    refine congrFun (congrFun (hψ.2.2 _ hr z₀ hz₀ (funext fun a => ?_)) 0) 0
    simp [hline, Fin.init, Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from
      (Fin.castSucc_lt_last a).ne)]
  have hzero := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
  rw [hlz] at hzero
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hmix, mul_zero, add_zero, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Function.comp_apply, S, hS0,
    Real.exp_zero, one_mul] at hzero
  have hpos : L z₀ (Pi.single 0 1) 0 * L z₀ (Pi.single 0 1) 0 +
      L z₀ (Pi.single 0 1) 1 * L z₀ (Pi.single 0 1) 1 +
      L z₀ (Pi.single 0 1) 2 * L z₀ (Pi.single 0 1) 2 ≠ 0 := fun hle => by
    obtain ⟨q0, q1, q2⟩ := eq_zero_of_sq_add hle
    have h0 : L z₀ (Pi.single 0 1) = 0 := by
      funext i
      fin_cases i
      exacts [q0, q1, q2, hLa 0]
    simpa using (bijective_fderivWithin_change hψ.1 hz₀).1 (h0.trans (map_zero _).symm)
  rcases mul_eq_zero.1 hzero with h0 | h0
  · exact hpos h0
  · exact hne3 h0

/-! ### A product near the boundary alone -/

/-- `exp (-1/(y - 1))` for `y > 1`, and `0` otherwise, is smooth on the half-space. -/
theorem contMDiff_step :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 4 => expNegInvGlue (x.1 0 - 1) :=
  (expNegInvGlue.contDiff.comp
    ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 4))).sub contDiff_const)).contMDiff.comp
      (𝓡∂ 4).contMDiff

/-- The metric `dy² + (1 + f(y - 1)) dx²`, with `f(t) = exp (-1/t)` for `t > 0` and `0` otherwise:
flat for `y < 1`, with slices that grow beyond. -/
def steppedMetric :=
  Manifold.halfSpaceWeightedMetric (n := 4) (B := Manifold.tangentialForm 4)
    (f := fun x : EuclideanHalfSpace 4 => expNegInvGlue (x.1 0 - 1)) one_pos
    Manifold.tangentialForm_symm_nonneg.1 Manifold.tangentialForm_symm_nonneg.2
    (fun _ => expNegInvGlue.nonneg _)
    contMDiff_step

/-- The stepped metric in coordinates. -/
theorem steppedMetric_inner (x : EuclideanHalfSpace 4) (v w : Coord) :
    steppedMetric.inner x (reorder v) (reorder w) =
      (v 3 * w 3 + v 0 * w 0 + v 1 * w 1 + v 2 * w 2) +
        expNegInvGlue (x.1 0 - 1) * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) := by
  rw [steppedMetric, Manifold.halfSpaceWeightedMetric_inner]
  rw [Manifold.tangentialForm_apply, inner_reorder, reorder_apply_zero, reorder_apply_zero,
    Fin.sum_univ_four]
  ring

/-- The slices of the stepped metric change with `y`, so the identity chart is no product chart. -/
theorem not_isProductChart_stepped : ¬ IsProductChart steppedMetric chart := by
  intro h
  have hz : (0 : Coord) ∈ domain chart := mem_domain_chart.2 le_rfl
  have hz2 : (Pi.single 3 2 : Coord) ∈ domain chart := mem_domain_chart.2 (by simp)
  have he := congrFun (congrFun (h.2.2 0 hz (Pi.single 3 2) hz2 (funext fun a => by
    fin_cases a <;> simp [Fin.init])) 0) 0
  rw [gram_chart_apply _ (nonneg_of_mem_domain hz), gram_chart_apply _ (nonneg_of_mem_domain hz2),
    steppedMetric_inner, steppedMetric_inner, ← coords_chart_three, ← coords_chart_three,
    coords_param hz, coords_param hz2] at he
  norm_num [expNegInvGlue.zero_of_nonpos, Pi.single_apply, Fin.ext_iff] at he

/-- The stepped metric is nevertheless a product near the boundary. -/
theorem isProductNearBoundary_stepped : IsProductNearBoundary steppedMetric := by
  intro x hx
  have hO : IsOpen {p : EuclideanHalfSpace 4 | p.1 0 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hψ := restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 4)) chart_mem_maximalAtlas hO
  have hsrc : (chart.restr {p : EuclideanHalfSpace 4 | p.1 0 < 1}).source =
      {p | p.1 0 < 1} := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hO]
    exact univ_inter _
  refine ⟨_, ?_, hψ, ?_⟩
  · have h0 : (0 : ℝ) = x.1 0 := by
      have h := (𝓡∂ 4).isBoundaryPoint_iff.1 hx
      rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
      exact (show x.1 0 = 0 by simpa [chartAt_self_eq] using h.symm).symm
    rw [hsrc]
    show x.1 0 < 1
    rw [← h0]
    exact one_pos
  set ψ := chart.restr {p : EuclideanHalfSpace 4 | p.1 0 < 1}
  have hp : param ψ = param chart := rfl
  have hD : domain ψ = domain chart ∩ {z : Coord | z 3 < 1} := by
    ext z
    constructor
    · intro hz
      have h1 := param_mem_source hz
      rw [hsrc] at h1
      have h3 : 0 ≤ z 3 := nonneg_of_mem_domain hz
      refine ⟨mem_domain_chart.2 h3, ?_⟩
      have h2 : (param chart z).1 0 < 1 := by rw [← hp]; exact h1
      rwa [← coords_chart_three, coords_param (mem_domain_chart.2 h3)] at h2
    · rintro ⟨hz, hz1⟩
      have h1 : param chart z ∈ ψ.source := by
        rw [hsrc]
        show (param chart z).1 0 < 1
        rwa [← coords_chart_three, coords_param hz]
      have h2 := coords_mem_domain h1
      rwa [show coords ψ (param chart z) = coords chart (param chart z) from rfl,
        coords_param hz] at h2
  have hg : ∀ z ∈ domain ψ, gram steppedMetric ψ z = 1 := by
    intro z hz
    obtain ⟨hzc, hz1⟩ := hD.subset hz
    have hf : ∀ μ, (frame ψ z μ : EuclideanSpace ℝ (Fin 4)) = frame chart z μ := fun μ => by
      simp only [frame, hD]
      rw [mfderivWithin_inter ((isOpen_lt (continuous_apply 3) continuous_const).mem_nhds hz1)]
      rfl
    ext μ ν
    refine (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 4) =>
      steppedMetric.inner (param chart z) v w)
        ((hf μ).trans (frame_chart (nonneg_of_mem_domain hzc) μ))
        ((hf ν).trans (frame_chart (nonneg_of_mem_domain hzc) ν))).trans ?_
    rw [steppedMetric_inner, ← coords_chart_three, coords_param hzc,
      expNegInvGlue.zero_of_nonpos (by linarith [show z 3 < 1 from hz1]), zero_mul, add_zero,
      Matrix.one_apply]
    fin_cases μ <;> fin_cases ν <;> simp
  exact ⟨fun z hz => by rw [hg z hz]; exact ⟨Matrix.one_apply_eq 3,
      fun a => Matrix.one_apply_ne (Fin.castSucc_lt_last a).ne⟩,
    fun z hz z' hz' _ => by rw [hg z hz, hg z' hz']⟩

/-! ### Products that are not flat -/

open FurtherTheory

/-- The identity chart is a product chart of the curved product metric
`(dx⁰)² + (1 + (x⁰)⁴) (dx¹)² + (dx²)² + dy²`. -/
theorem isProductChart_curved : IsProductChart CurvedHalfSpace.curvedMetric chart := by
  have h0 : ∀ u : Coord, reorder u 1 = u 0 ∧ reorder u 2 = u 1 := fun u =>
    ⟨Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) (finRotate 4) u 0,
      Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) (finRotate 4) u 1⟩
  have hg : ∀ z ∈ domain chart, ∀ μ ν, gram CurvedHalfSpace.curvedMetric chart z μ ν =
      ∑ k, (Pi.single μ 1 : Coord) k * (Pi.single ν 1 : Coord) k +
        z 0 ^ 4 * ((Pi.single μ 1 : Coord) 1 * (Pi.single ν 1 : Coord) 1) := by
    intro z hz μ ν
    have hp : (param chart z).1 1 = z 0 :=
      (congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 1)
        (coe_param_chart (mem_domain_chart.1 hz))).trans (h0 z).1
    rw [gram_chart_apply _ (mem_domain_chart.1 hz), CurvedHalfSpace.curvedMetric_inner,
      inner_reorder, hp, (h0 _).2, (h0 _).2]
  refine ⟨chart_mem_maximalAtlas, fun z hz => ⟨?_, fun a => ?_⟩, fun z hz z' hz' he => ?_⟩
  · rw [hg z hz]; simp [Fin.sum_univ_four]
  · rw [hg z hz]; fin_cases a <;> simp [Fin.sum_univ_four]
  · ext μ ν
    rw [hg z hz, hg z' hz', show z 0 = z' 0 from congrFun he 0]

/-- The curved product is a product near its boundary. -/
theorem isProductNearBoundary_curved : IsProductNearBoundary CurvedHalfSpace.curvedMetric :=
  fun x _ => ⟨chart, mem_source_chart x, isProductChart_curved⟩

/-- It is flat near no boundary point: in no chart are its coefficients constant. -/
theorem not_flat_curved {φ : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4))
    (hne : φ.source.Nonempty) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ¬ ∀ z ∈ domain φ, gram CurvedHalfSpace.curvedMetric φ z = M :=
  fun h => CurvedHalfSpace.not_constant_gram reorder hφ hne M
    fun z hz μ ν => congrFun (congrFun (h z hz) μ) ν

/-- For every Riemannian three-manifold `(X, h)` the product `X × I` with the metric `h + dt²` is
a product near its boundary. -/
theorem isProductNearBoundary_prod {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    (h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : X => TangentSpace (𝓡 3) x)) :
    IsProductNearBoundary (IntervalProduct.metric h) :=
  IntervalProduct.isProductNearBoundary h

/-- The round `S³ × [0, 1]` is a compact product near its boundary, which is not empty. -/
theorem isProductNearBoundary_sphere :
    IsProductNearBoundary (IntervalProduct.metric Manifold.roundMetric) ∧
      CompactSpace (IntervalProduct.Space Manifold.RoundThree) ∧
      ((𝓡∂ 4).boundary (IntervalProduct.Space Manifold.RoundThree)).Nonempty := by
  obtain ⟨p⟩ : Nonempty Manifold.RoundThree :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact ⟨isProductNearBoundary_prod _, inferInstance,
    ⟨_, IntervalProduct.mem_boundary p (t := ⟨0, by norm_num⟩) (Or.inl rfl)⟩⟩

/-! ### Product charts glue to a collar -/

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}

/-- Near a boundary point two product charts have the same `y`, and their tangential coordinates
change by a map of the tangential coordinates alone. -/
theorem change_of_productCharts {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : IsProductChart g φ) (hψ : IsProductChart g ψ) {z₀ : Coord}
    (h₀ : z₀ ∈ domain φ ∩ param φ ⁻¹' ψ.source) (h3 : z₀ 3 = 0) :
    ∃ ε > 0, ∀ z : Coord, 0 ≤ z 3 → dist z z₀ < ε →
      z ∈ domain φ ∩ param φ ⁻¹' ψ.source ∧
        coords ψ (param φ z) =
          Function.update (coords ψ (param φ (Function.update z 3 0))) 3 (z 3) :=
  NahmPole.exists_change_eq hφ hψ h₀ h3

/-- On a compact manifold that is a product near its boundary `Y` the normal lines of product
charts make up a collar `Y × [0, δ)`, open in the manifold, on which the metric is `h + dt²`. -/
theorem exists_collar [CompactSpace W] [T2Space W] (h : IsProductNearBoundary g) :
    ∃ δ > (0 : ℝ), ∃ c : W → ℝ → W, (∀ q ∈ (𝓡∂ 4).boundary W, c q 0 = q) ∧
      InjOn (Function.uncurry c) ((𝓡∂ 4).boundary W ×ˢ Ico 0 δ) ∧
      IsOpen (Function.uncurry c '' ((𝓡∂ 4).boundary W ×ˢ Ico 0 δ)) ∧
      ∀ p ∈ (𝓡∂ 4).boundary W, ∃ φ, IsProductChart g φ ∧ ∃ U, IsOpen U ∧ p ∈ U ∧
        U ⊆ φ.source ∧ ∀ q ∈ (𝓡∂ 4).boundary W ∩ U, ∀ t ∈ Ico 0 δ,
          Function.update (coords φ q) 3 t ∈ domain φ ∧
            c q t = param φ (Function.update (coords φ q) 3 t) :=
  NahmPole.exists_collar h

end KapustinWitten.Sanity

end
