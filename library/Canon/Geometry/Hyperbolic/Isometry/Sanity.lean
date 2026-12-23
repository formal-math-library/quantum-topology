import Canon.Geometry.Hyperbolic.Isometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Interval.Set.Infinite

noncomputable section

open scoped MatrixGroups ENNReal NNReal Topology
open Filter Set Metric Complex Matrix.SpecialLinearGroup

namespace HyperbolicIsometry.Sanity

attribute [local instance] IsometryEquiv.applyMulAction

/-- `[0, 1]` and `[1, 2]` share the point `1`, so their distance is `0`, though the sets
differ (the Hausdorff distance is `1`). -/
theorem infEDistSet_Icc_touching : infEDistSet (Icc (0 : ℝ) 1) (Icc 1 2) = 0 := by
  refine le_antisymm ?_ bot_le
  calc infEDistSet (Icc (0 : ℝ) 1) (Icc 1 2) ≤ infEDist (1 : ℝ) (Icc 1 2) :=
        iInf₂_le (1 : ℝ) ⟨zero_le_one, le_rfl⟩
    _ ≤ edist (1 : ℝ) 1 := infEDist_le_edist_of_mem ⟨le_rfl, one_le_two⟩
    _ = 0 := edist_self _

/-- Degenerate: the distance from, or to, the empty set is `⊤`. -/
theorem infEDistSet_empty {α : Type*} [PseudoEMetricSpace α] (U : Set α) :
    infEDistSet (∅ : Set α) U = ⊤ ∧ infEDistSet U (∅ : Set α) = ⊤ := by
  simp [infEDistSet, infEDist_empty]

/-- `[0, 1]` and `[2, 3]` are at distance `1`, the gap between them (not the Hausdorff distance
`2`, nor the largest distance `3`). -/
theorem infEDistSet_Icc_gap : infEDistSet (Icc (0 : ℝ) 1) (Icc 2 3) = 1 := by
  refine le_antisymm ?_ ?_
  · calc infEDistSet (Icc (0 : ℝ) 1) (Icc 2 3) ≤ infEDist (1 : ℝ) (Icc 2 3) :=
          iInf₂_le (1 : ℝ) ⟨zero_le_one, le_rfl⟩
      _ ≤ edist (1 : ℝ) 2 := infEDist_le_edist_of_mem ⟨le_rfl, by norm_num⟩
      _ = 1 := by rw [edist_dist, Real.dist_eq]; norm_num
  · refine le_iInf₂ fun x hx => le_infEDist.2 fun y hy => ?_
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2, hy.1])]
    linarith [hx.2, hy.1]

/-- The point `3 + 4i` of the upper half-plane `H²`. -/
def pt34 : UpperHalfPlane := ⟨3 + 4 * I, by norm_num⟩

/-- The point `5i` of `H²`, the foot of the perpendicular from `3 + 4i` to the axis `iℝ₊`. -/
def pt5 : UpperHalfPlane := ⟨5 * I, by norm_num⟩

theorem cosh_log_two : Real.cosh (Real.log 2) = 5 / 4 := by
  rw [Real.cosh_log two_pos]; norm_num

/-- Test (`B_r` of a geodesic is the closed solid tube about it), in `H²`: the point `3 + 4i`
lies in the closed `r`-neighbourhood of the geodesic `iℝ₊` exactly when `r ≥ log 2`, its distance
to the axis (attained at `5i`); in particular the boundary of the tube belongs to it. -/
theorem mem_cthickening_imagAxis_iff (r : ℝ) :
    pt34 ∈ cthickening r {w : UpperHalfPlane | w.re = 0} ↔ Real.log 2 ≤ r := by
  have h34 : (pt34 : ℂ) = 3 + 4 * I := rfl
  have him : pt34.im = 4 := by rw [← UpperHalfPlane.coe_im, h34]; norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd : infEDist pt34 {w : UpperHalfPlane | w.re = 0} = ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ((infEDist_le_edist_of_mem (y := pt5) ?_).trans ?_) ?_
    · show (pt5 : ℂ).re = 0
      simp [pt5]
    · rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : (pt5 : ℂ) = 5 * I := rfl
      have him5 : pt5.im = 5 := by rw [← UpperHalfPlane.coe_im, h5]; norm_num
      have hc : Real.cosh (dist pt34 pt5) = Real.cosh (Real.log 2) := by
        rw [UpperHalfPlane.cosh_dist, Complex.dist_eq_re_im, Real.sq_sqrt (by positivity), him,
          him5, h34, h5, cosh_log_two]
        norm_num
      have := Real.cosh_le_cosh.1 hc.le
      rwa [abs_of_nonneg dist_nonneg, abs_of_pos hlog] at this
    · refine le_infEDist.2 fun w hw => ?_
      have hw' : (w : ℂ).re = 0 := hw
      have ht : 0 < w.im := w.im_pos
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have key : Real.cosh (Real.log 2) ≤ Real.cosh (dist pt34 w) := by
        rw [UpperHalfPlane.cosh_dist, Complex.dist_eq_re_im, Real.sq_sqrt (by positivity), him,
          h34, hw', ← UpperHalfPlane.coe_im, cosh_log_two]
        have ht' : 0 < (w : ℂ).im := ht
        rw [← sub_nonneg]
        have e : 1 + (((3 + 4 * I : ℂ).re - 0) ^ 2 + ((3 + 4 * I : ℂ).im - (w : ℂ).im) ^ 2) /
            (2 * 4 * (w : ℂ).im) - 5 / 4 = ((w : ℂ).im - 5) ^ 2 / (8 * (w : ℂ).im) := by
          norm_num
          field_simp
          ring
        rw [e]
        positivity
      have := Real.cosh_le_cosh.1 key
      rwa [abs_of_nonneg dist_nonneg, abs_of_pos hlog] at this
  rw [mem_cthickening_iff, hd, ENNReal.ofReal_le_ofReal_iff']
  exact ⟨fun h => h.elim id fun h' => absurd h' (not_le.2 hlog), Or.inl⟩

/-- Degenerate: the `r`-neighbourhood of the empty subset of `H²` is empty, for every `r` (the
distance to `∅` is `⊤`, not `0`). -/
theorem cthickening_empty_upperHalfPlane (r : ℝ) :
    cthickening r (∅ : Set UpperHalfPlane) = ∅ :=
  cthickening_empty r

/-- Degenerate: the `r`-neighbourhood (`r ≥ 0`) of a single point `p` of `H²` is the closed
hyperbolic ball `closedBall p r`, not the open one; for `r = 0` it is `{p}`. -/
theorem cthickening_singleton_upperHalfPlane (p : UpperHalfPlane) {r : ℝ} (hr : 0 ≤ r) :
    cthickening r {p} = closedBall p r :=
  cthickening_singleton p hr

/-- Agreement: for `r ≥ 0` and nonempty `S`, Mathlib's `Metric.cthickening r S` is
the source's `B_r(S) = {x : d(x, S) ≤ r}`, with `d(x, S) = inf_{y ∈ S} d(x, y)` the real infimum.
Catalogue: qt-def-metric-r-neighborhood. -/
theorem cthickening_eq_setOf_iInf_dist_le {α : Type*} [PseudoMetricSpace α] {r : ℝ}
    (hr : 0 ≤ r) {S : Set α} (hS : S.Nonempty) :
    Metric.cthickening r S = {x | ⨅ y : S, dist x (y : α) ≤ r} := by
  ext x
  rw [Set.mem_ofPred_eq, mem_cthickening_iff, ← infDist_eq_iInf, infDist,
    ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hS) hr]

/-- Agreement, every `S` (the empty set included): `x ∈ B_r(S)` iff the module's distance between
the sets `{x}` and `S` is at most `r`; for `S = ∅` both sides fail (`d({x}, ∅) = ⊤`).
Catalogue: qt-def-metric-r-neighborhood. -/
theorem mem_cthickening_iff_infEDistSet_le {α : Type*} [PseudoEMetricSpace α] (r : ℝ)
    (S : Set α) (x : α) :
    x ∈ Metric.cthickening r S ↔ infEDistSet {x} S ≤ ENNReal.ofReal r := by
  simp [infEDistSet, mem_cthickening_iff]

/-- Degenerate: in a simply connected space (`Hⁿ`, `ℝⁿ`, a point) every loop is trivial, so the
injectivity radius is `⊤` at every point. -/
theorem injectivityRadius_eq_top {X : Type*} [PseudoMetricSpace X] [SimplyConnectedSpace X]
    (x : X) : injectivityRadius x = ⊤ := by
  have h : ∀ γ : Path x x, γ.Homotopic (Path.refl x) := fun γ =>
    SimplyConnectedSpace.paths_homotopic _ _
  simp [injectivityRadius, h, ENNReal.top_div]

/-- Characterisation (thin part): a non-trivial loop of length `≤ ε` at `x` forces
`inj(x) ≤ ε / 2`. -/
theorem injectivityRadius_le_of_mem_thinPart {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {x : X}
    (hx : x ∈ thinPart X ε) : injectivityRadius x ≤ ENNReal.ofReal ε / 2 := by
  obtain ⟨γ, hγ, hlen⟩ := hx
  exact ENNReal.div_le_div_right ((iInf₂_le γ hγ).trans hlen) 2

/-- Characterisation (converse): `inj(x) < ε / 2` gives a non-trivial loop at `x` of length
`< ε`, so `x` lies in the `ε`-thin part. -/
theorem mem_thinPart_of_injectivityRadius_lt {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {x : X}
    (h : injectivityRadius x < ENNReal.ofReal ε / 2) : x ∈ thinPart X ε := by
  have h' : (⨅ (γ : Path x x) (_ : ¬γ.Homotopic (Path.refl x)), eVariationOn γ Set.univ) <
      ENNReal.ofReal ε := by
    by_contra hc
    exact absurd h (not_lt.2 (ENNReal.div_le_div_right (not_lt.1 hc) 2))
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h'
  obtain ⟨hnt, hlt⟩ := iInf_lt_iff.1 hγ
  exact ⟨γ, hnt, hlt.le⟩

theorem trace_conj_screwMotion (h : SL(2, ℂ)) (μ : ℂˣ) :
    ((h * screwMotion μ * h⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (μ : ℂ) + (μ : ℂ)⁻¹ := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul,
    show ((screwMotion μ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(μ : ℂ), 0; 0, ((μ⁻¹ : ℂˣ) : ℂ)] from rfl, Matrix.trace_fin_two_of,
    Units.val_inv_eq_inv_val]

/-- Characterisation: the screw motion `h · diag(μ, μ⁻¹) · h⁻¹` (translation by `2 log |μ|` along
its axis, any twist) has translation length `2 |log |μ||`, whatever the twist `arg μ`. -/
theorem translationLength_conj_screwMotion (h : SL(2, ℂ)) (μ : ℂˣ) :
    translationLength (h * screwMotion μ * h⁻¹) = 2 * |Real.log ‖(μ : ℂ)‖| := by
  unfold translationLength
  rw [trace_conj_screwMotion]
  have hm : (μ : ℂ) ≠ 0 := μ.ne_zero
  have hr : 0 < ‖(μ : ℂ)‖ := norm_pos_iff.2 hm
  have h1 : (μ : ℂ) + (μ : ℂ)⁻¹ - 2 = ((μ : ℂ) - 1) ^ 2 / μ := by field_simp; ring
  have h2 : (μ : ℂ) + (μ : ℂ)⁻¹ + 2 = ((μ : ℂ) + 1) ^ 2 / μ := by field_simp; ring
  have hpar : ‖(μ : ℂ) - 1‖ ^ 2 + ‖(μ : ℂ) + 1‖ ^ 2 = 2 * ‖(μ : ℂ)‖ ^ 2 + 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hkey : (‖(μ : ℂ) + (μ : ℂ)⁻¹ - 2‖ + ‖(μ : ℂ) + (μ : ℂ)⁻¹ + 2‖) / 4 =
      Real.cosh |Real.log ‖(μ : ℂ)‖| := by
    rw [Real.cosh_abs, Real.cosh_log hr, h1, h2, norm_div, norm_div, norm_pow, norm_pow,
      ← add_div, hpar]
    field_simp
    ring
  rw [hkey, Real.arcosh_cosh (abs_nonneg _)]

/-- Degenerate: a parabolic translation `q ↦ q + w` (trace `2`; `w = 0` is the identity) moves no
geodesic: translation length `0`. -/
theorem translationLength_parabolicTranslation (w : ℂ) :
    translationLength (parabolicTranslation w) = 0 := by
  have ht : ((parabolicTranslation w : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    rw [show ((parabolicTranslation w : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, w; 0, 1]
      from rfl, Matrix.trace_fin_two_of]
    norm_num
  have h4 : ‖(2 : ℂ) + 2‖ = 4 := by
    rw [show (2 : ℂ) + 2 = ((4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]; norm_num
  rw [translationLength, ht, sub_self, norm_zero, h4, zero_add, div_self (by norm_num : (4:ℝ) ≠ 0)]
  simp [Real.arcosh]

/-- The stretch `x + iy ↦ 2x + iy` of `ℂ`, a homeomorphism that is not conformal. -/
def stretch : ℂ ≃ₜ ℂ where
  toFun z := z + (z.re : ℂ)
  invFun z := z - ((z.re / 2 : ℝ) : ℂ)
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by apply Complex.ext <;> simp; ring
  continuous_toFun := continuous_id.add (continuous_ofReal.comp continuous_re)
  continuous_invFun := continuous_id.sub (continuous_ofReal.comp (continuous_re.div_const 2))

theorem stretch_apply (z : ℂ) : stretch z = z + (z.re : ℂ) := rfl

/-- A conformal linear map `z ↦ c z` (`c ≠ 0`) of `ℂ` is `1`-quasi-conformal. With
`c = 2` it is a dilation, doubling every diameter: the ratio, not the size, is measured. -/
theorem isQuasiconformalWith_one_mulLeft (c : ℂ) (hc : c ≠ 0) :
    (Homeomorph.mulLeft₀ c hc).IsQuasiconformalWith 1 := by
  intro z
  rw [ENNReal.coe_one]
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun r => ?_)
  have hpair : ∀ x y : ℂ, dist x y = diam (sphere z r) →
      edist (Homeomorph.mulLeft₀ c hc x) (Homeomorph.mulLeft₀ c hc y) =
        ENNReal.ofReal (‖c‖ * diam (sphere z r)) := by
    intro x y hxy
    rw [edist_dist, ← hxy]
    congr 1
    show dist (c * x) (c * y) = ‖c‖ * dist x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
  unfold Homeomorph.diametralDistortion
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact (iSup₂_le fun x _ => iSup₂_le fun y _ => iSup_le fun hxy => (hpair x y hxy).le).trans
    (le_iInf₂ fun x _ => le_iInf₂ fun y _ => le_iInf fun hxy => (hpair x y hxy).ge)

theorem norm_ofReal_of_nonneg {a : ℝ} (ha : 0 ≤ a) : ‖(a : ℂ)‖ = a := by
  rw [Complex.norm_real, Real.norm_of_nonneg ha]

theorem norm_ofReal_mul_I {a : ℝ} (ha : 0 ≤ a) : ‖(a : ℂ) * I‖ = a := by
  rw [norm_mul, norm_ofReal_of_nonneg ha]; simp

/-- Non-instance: the stretch `x + iy ↦ 2x + iy` is not `1`-quasi-conformal: on every circle about
`0` it doubles the horizontal diameter and keeps the vertical one, so the distortion is `≥ 2`. -/
theorem not_isQuasiconformalWith_one_stretch : ¬ stretch.IsQuasiconformalWith 1 := by
  intro h
  have h2 : ∀ r : ℝ, 0 < r → (2 : ℝ≥0∞) ≤ stretch.diametralDistortion 0 r := by
    intro r hr
    have hx1 : (r : ℂ) ∈ sphere (0 : ℂ) r :=
      mem_sphere_zero_iff_norm.2 (norm_ofReal_of_nonneg hr.le)
    have hy1 : -(r : ℂ) ∈ sphere (0 : ℂ) r :=
      mem_sphere_zero_iff_norm.2 (by rw [norm_neg, norm_ofReal_of_nonneg hr.le])
    have hx2 : (r : ℂ) * I ∈ sphere (0 : ℂ) r :=
      mem_sphere_zero_iff_norm.2 (norm_ofReal_mul_I hr.le)
    have hy2 : -((r : ℂ) * I) ∈ sphere (0 : ℂ) r :=
      mem_sphere_zero_iff_norm.2 (by rw [norm_neg, norm_ofReal_mul_I hr.le])
    have hd1 : dist (r : ℂ) (-(r : ℂ)) = diam (sphere (0 : ℂ) r) := by
      rw [diam_sphere_eq 0 hr.le, dist_eq_norm,
        show (r : ℂ) - -(r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; ring,
        norm_ofReal_of_nonneg (by linarith)]
    have hd2 : dist ((r : ℂ) * I) (-((r : ℂ) * I)) = diam (sphere (0 : ℂ) r) := by
      rw [diam_sphere_eq 0 hr.le, dist_eq_norm,
        show (r : ℂ) * I - -((r : ℂ) * I) = ((2 * r : ℝ) : ℂ) * I by push_cast; ring,
        norm_ofReal_mul_I (by linarith)]
    have he1 : edist (stretch (r : ℂ)) (stretch (-(r : ℂ))) = ENNReal.ofReal (4 * r) := by
      rw [edist_dist, dist_eq_norm, stretch_apply, stretch_apply,
        show (r : ℂ) + ((r : ℂ).re : ℂ) - (-(r : ℂ) + ((-(r : ℂ)).re : ℂ)) = ((4 * r : ℝ) : ℂ) by
          (apply Complex.ext <;> simp); ring,
        norm_ofReal_of_nonneg (by linarith)]
    have he2 : edist (stretch ((r : ℂ) * I)) (stretch (-((r : ℂ) * I))) =
        ENNReal.ofReal (2 * r) := by
      rw [edist_dist, dist_eq_norm, stretch_apply, stretch_apply,
        show (r : ℂ) * I + (((r : ℂ) * I).re : ℂ) - (-((r : ℂ) * I) + ((-((r : ℂ) * I)).re : ℂ))
          = ((2 * r : ℝ) : ℂ) * I by (apply Complex.ext <;> simp); ring,
        norm_ofReal_mul_I (by linarith)]
    have hS : ENNReal.ofReal (4 * r) ≤ ⨆ (x ∈ sphere (0 : ℂ) r) (y ∈ sphere (0 : ℂ) r)
        (_ : dist x y = diam (sphere (0 : ℂ) r)), edist (stretch x) (stretch y) :=
      le_iSup₂_of_le (r : ℂ) hx1 (le_iSup₂_of_le (-(r : ℂ)) hy1 (le_iSup_of_le hd1 he1.ge))
    have hI : (⨅ (x ∈ sphere (0 : ℂ) r) (y ∈ sphere (0 : ℂ) r)
        (_ : dist x y = diam (sphere (0 : ℂ) r)), edist (stretch x) (stretch y)) ≤
          ENNReal.ofReal (2 * r) :=
      iInf₂_le_of_le ((r : ℂ) * I) hx2 (iInf₂_le_of_le (-((r : ℂ) * I)) hy2
        (iInf_le_of_le hd2 he2.le))
    have hq : ENNReal.ofReal (4 * r) / ENNReal.ofReal (2 * r) = 2 := by
      rw [← ENNReal.ofReal_div_of_pos (by linarith),
        show 4 * r / (2 * r) = 2 by field_simp; ring, ENNReal.ofReal_ofNat]
    rw [← hq]
    exact ENNReal.div_le_div hS hI
  have hlim : (2 : ℝ≥0∞) ≤ limsup (fun r => stretch.diametralDistortion 0 r) (𝓝[>] 0) :=
    le_limsup_of_frequently_le
      (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) (a := 0)
        fun r hr => h2 r hr).frequently
  have := hlim.trans (h 0)
  norm_num at this

/-- The identity of a metric space has diametral distortion `1` on `S_r(z)` as soon as some pair of
`S_r(z)` realises its diameter and that diameter is positive. -/
theorem diametralDistortion_refl_eq_one {X : Type*} [MetricSpace X] {z : X} {r : ℝ} {x y : X}
    (hx : x ∈ sphere z r) (hy : y ∈ sphere z r) (hxy : dist x y = diam (sphere z r))
    (hpos : 0 < dist x y) : (Homeomorph.refl X).diametralDistortion z r = 1 := by
  have hall : ∀ u v : X, dist u v = diam (sphere z r) →
      edist (Homeomorph.refl X u) (Homeomorph.refl X v) = ENNReal.ofReal (dist x y) := by
    intro u v huv
    rw [Homeomorph.refl_apply, id, id, edist_dist, huv, hxy]
  unfold Homeomorph.diametralDistortion
  have hS : (⨆ (u ∈ sphere z r) (v ∈ sphere z r) (_ : dist u v = diam (sphere z r)),
      edist (Homeomorph.refl X u) (Homeomorph.refl X v)) = ENNReal.ofReal (dist x y) :=
    le_antisymm (iSup₂_le fun u _ => iSup₂_le fun v _ => iSup_le fun h => (hall u v h).le)
      (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy (hall x y hxy).ge)))
  have hI : (⨅ (u ∈ sphere z r) (v ∈ sphere z r) (_ : dist u v = diam (sphere z r)),
      edist (Homeomorph.refl X u) (Homeomorph.refl X v)) = ENNReal.ofReal (dist x y) :=
    le_antisymm
      (iInf₂_le_of_le x hx (iInf₂_le_of_le y hy (iInf_le_of_le hxy (hall x y hxy).le)))
      (le_iInf₂ fun u _ => le_iInf₂ fun v _ => le_iInf fun h => (hall u v h).ge)
  rw [hS, hI, ENNReal.div_self (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top]

/-- On the unit sphere of a real inner product space, with its chordal (subspace) metric, let
`z ⊥ w`. For `0 < r < 2` the points `c z ± ρ w` (`c = 1 - r² / 2`, `ρ = √(1 - c²)`) lie on
`S_r(z)` and realise its diameter `2ρ > 0`, although no pair of `S_r(z)` is at distance `2r`. -/
theorem exists_diametral_pair_unitSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z w : sphere (0 : E) 1) (hzw : inner ℝ (z : E) (w : E) = 0)
    {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    ∃ x ∈ sphere z r, ∃ y ∈ sphere z r, dist x y = diam (sphere z r) ∧ 0 < dist x y := by
  have hz : ‖(z : E)‖ = 1 := norm_eq_of_mem_sphere z
  have hw : ‖(w : E)‖ = 1 := norm_eq_of_mem_sphere w
  set c : ℝ := 1 - r ^ 2 / 2 with hc_def
  have hc : 0 < 1 - c ^ 2 := by
    have h4 : 0 < 4 - r ^ 2 := by nlinarith
    have e : 1 - c ^ 2 = r ^ 2 * (4 - r ^ 2) / 4 := by rw [hc_def]; ring
    rw [e]; positivity
  set ρ : ℝ := √(1 - c ^ 2) with hρ_def
  have hρ : ρ ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc.le
  have hρpos : 0 < ρ := Real.sqrt_pos.2 hc
  have hA : ∀ u : sphere (0 : E) 1, u ∈ sphere z r → ‖(u : E) - c • (z : E)‖ = ρ := by
    intro u hu
    have hu1 : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    have hur : ‖(u : E) - z‖ = r := by rw [← dist_eq_norm]; exact hu
    have hinner : inner ℝ (u : E) (z : E) = c := by
      have := norm_sub_sq_real (u : E) z
      rw [hur, hu1, hz] at this
      rw [hc_def]; linarith
    have hsq : ‖(u : E) - c • (z : E)‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hinner, norm_smul, hu1, hz,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hB : ∀ s : ℝ, s ^ 2 = 1 - c ^ 2 →
      ‖c • (z : E) + s • (w : E)‖ = 1 ∧ ‖c • (z : E) + s • (w : E) - z‖ = r := by
    intro s hs
    have hn : ‖c • (z : E) + s • (w : E)‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hzw, norm_smul,
        norm_smul, hz, hw, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
        hs]
      ring
    have hi : inner ℝ (c • (z : E) + s • (w : E)) (z : E) = c := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hz, real_inner_comm, hzw]
      ring
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg _), hn, Real.sqrt_one]
    · have hd : ‖c • (z : E) + s • (w : E) - z‖ ^ 2 = r ^ 2 := by
        rw [norm_sub_sq_real, hn, hi, hz, hc_def]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hd, Real.sqrt_sq hr.le]
  obtain ⟨hx1, hxr⟩ := hB ρ hρ
  obtain ⟨hy1, hyr⟩ := hB (-ρ) (by rw [neg_sq, hρ])
  let x : sphere (0 : E) 1 := ⟨c • (z : E) + ρ • (w : E), mem_sphere_zero_iff_norm.2 hx1⟩
  let y : sphere (0 : E) 1 := ⟨c • (z : E) + (-ρ) • (w : E), mem_sphere_zero_iff_norm.2 hy1⟩
  have hx : x ∈ sphere z r := by
    rw [mem_sphere, Subtype.dist_eq, dist_eq_norm]; exact hxr
  have hy : y ∈ sphere z r := by
    rw [mem_sphere, Subtype.dist_eq, dist_eq_norm]; exact hyr
  have hdxy : dist x y = 2 * ρ := by
    rw [Subtype.dist_eq, dist_eq_norm,
      show c • (z : E) + ρ • (w : E) - (c • (z : E) + (-ρ) • (w : E)) = (2 * ρ) • (w : E) by
        rw [neg_smul, two_mul, add_smul]; abel,
      norm_smul, hw, mul_one, Real.norm_of_nonneg (by positivity)]
  have hdiam : diam (sphere z r) = 2 * ρ := by
    refine le_antisymm (diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_) ?_
    · rw [Subtype.dist_eq, dist_eq_norm]
      calc ‖(u : E) - v‖ ≤ ‖(u : E) - c • (z : E)‖ + ‖c • (z : E) - v‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = 2 * ρ := by rw [norm_sub_rev (c • (z : E)), hA u hu, hA v hv]; ring
    · rw [← hdxy]; exact dist_le_diam_of_mem isBounded_sphere hx hy
  exact ⟨x, hx, y, hy, hdxy.trans hdiam.symm, by rw [hdxy]; positivity⟩

/-- Non-instance (round sphere): the identity of the unit sphere `S²` of `ℝ³`, with its chordal
metric, is not `0`-quasi-conformal: on every small sphere `S_r(z)` the antipodal pairs realise the
diameter and the distortion is `1`. Fails for the encoding `d(x, y) = 2r`, under which no pair of
`S_r(z)` is opposite and every homeomorphism of `S²` is `0`-quasi-conformal. -/
theorem not_isQuasiconformalWith_zero_refl_sphere :
    ¬ (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).IsQuasiconformalWith 0 := by
  intro h
  let z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hzw : inner ℝ (z : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [z, w, EuclideanSpace.inner_single_left]
  have h1 : ∀ r ∈ Ioo (0 : ℝ) 2, (1 : ℝ≥0∞) ≤ (Homeomorph.refl _).diametralDistortion z r := by
    rintro r ⟨hr, hr2⟩
    obtain ⟨x, hx, y, hy, hxy, hpos⟩ := exists_diametral_pair_unitSphere z w hzw hr hr2
    rw [diametralDistortion_refl_eq_one hx hy hxy hpos]
  have hlim : (1 : ℝ≥0∞) ≤
      limsup (fun r => (Homeomorph.refl _).diametralDistortion z r) (𝓝[>] (0 : ℝ)) :=
    le_limsup_of_frequently_le
      (Eventually.frequently (mem_of_superset (Ioo_mem_nhdsGT two_pos) h1))
  have := hlim.trans (h z)
  norm_num at this

/-- Degenerate (no opposite pairs): in `ℤ` the spheres of radius `r ∈ (0, 1)` are empty, so no
pair is diametrically opposite, the distortion is `0 / ⊤ = 0`, and every homeomorphism of `ℤ`
(every permutation) is `0`-quasi-conformal: such points impose nothing. -/
theorem isQuasiconformalWith_zero_int (f : ℤ ≃ₜ ℤ) : f.IsQuasiconformalWith 0 := by
  intro z
  have h0 : ∀ r ∈ Ioo (0 : ℝ) 1, f.diametralDistortion z r = 0 := by
    rintro r ⟨hr, hr1⟩
    have hempty : sphere z r = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have hxz : x ≠ z := by
        rintro rfl; rw [mem_sphere, dist_self] at hx; exact hr.ne hx
      have : 1 ≤ dist x z := Int.pairwise_one_le_dist hxz
      rw [mem_sphere.1 hx] at this
      exact absurd hr1 (not_lt.2 this)
    unfold Homeomorph.diametralDistortion
    simp [hempty]
  rw [ENNReal.coe_zero]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  rw [h0 r hr]

/-- The translation `x ↦ x + 1` of `ℝ`, as an isometry. -/
def tau : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight 1

theorem tau_apply (x : ℝ) : tau x = x + 1 := rfl

theorem tau_inv_apply (x : ℝ) : (tau⁻¹) x = x - 1 := by
  have h : tau (x - 1) = x := by rw [tau_apply]; ring
  calc (tau⁻¹) x = (tau⁻¹ * tau) (x - 1) := by rw [IsometryEquiv.mul_apply, h]
    _ = x - 1 := by rw [inv_mul_cancel]; rfl

theorem tau_zpow_apply (n : ℤ) : ∀ x : ℝ, (tau ^ n) x = x + n := by
  refine Int.induction_on n ?_ ?_ ?_
  · intro x
    rw [zpow_zero]
    show x = x + ((0 : ℤ) : ℝ)
    simp
  · intro k ih x
    rw [zpow_add_one, IsometryEquiv.mul_apply, ih, tau_apply]
    push_cast; ring
  · intro k ih x
    rw [zpow_sub_one, IsometryEquiv.mul_apply, ih, tau_inv_apply]
    push_cast; ring

/-- The group of all translations of `ℝ`, as isometries. -/
def allTranslations : Subgroup (ℝ ≃ᵢ ℝ) :=
  Subgroup.closure (Set.range (IsometryEquiv.addRight : ℝ → ℝ ≃ᵢ ℝ))

/-- The integer translations `ℤ` of `ℝ` act discretely: near `x` only the identity moves `x` less
than `1/2`. Fails for a definition asking finiteness for every neighbourhood (`ℤ · x` is
infinite). -/
theorem isDiscrete_zpowers_tau : MulAction.IsDiscrete (Subgroup.zpowers tau) ℝ := by
  intro x
  refine ⟨ball x (1 / 2), ball_mem_nhds x (by norm_num),
    (Set.finite_singleton (1 : Subgroup.zpowers tau)).subset ?_⟩
  rintro ⟨g, hg⟩ hgx
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have hx : (tau ^ n) x ∈ ball x (1 / 2) := hgx
  rw [tau_zpow_apply, mem_ball, Real.dist_eq, add_sub_cancel_left] at hx
  have hn : n = 0 := by
    rw [← Int.abs_lt_one_iff]
    have h : |(n : ℝ)| < 1 := by linarith
    exact_mod_cast h
  subst hn
  exact Set.mem_singleton_iff.2 (Subtype.ext (zpow_zero tau))

/-- Non-instance: the group of all translations of `ℝ` is not discrete. -/
theorem not_isDiscrete_allTranslations : ¬ MulAction.IsDiscrete allTranslations ℝ := by
  intro h
  obtain ⟨U, hU, hfin⟩ := h 0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hinf : (Set.Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  have : Infinite (Set.Ioo (-ε) ε) := hinf.to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : Set.Ioo (-ε) ε =>
      (⟨IsometryEquiv.addRight (t : ℝ), Subgroup.subset_closure ⟨t, rfl⟩⟩ : allTranslations))
    ?_ ?_ hfin
  · intro t s hts
    have e := congrArg (fun g : allTranslations => (g : ℝ ≃ᵢ ℝ) 0) hts
    have e' : (0 : ℝ) + t = 0 + s := e
    exact Subtype.ext (by linarith)
  · intro t
    apply hball
    show (0 : ℝ) + t ∈ ball (0 : ℝ) ε
    rw [mem_ball, Real.dist_eq, sub_zero, zero_add, abs_lt]
    exact t.2

/-- Non-instance: an infinite group fixing a point is not discrete (group elements are counted,
not orbit points): `ℤ` acting trivially on a point. -/
theorem not_isDiscrete_trivial : ¬ MulAction.IsDiscrete (Multiplicative ℤ) Unit := by
  intro h
  obtain ⟨U, hU, hfin⟩ := h ()
  have hmem : () ∈ U := mem_of_mem_nhds hU
  exact Set.infinite_univ (α := Multiplicative ℤ) (hfin.subset fun g _ => hmem)

/-- The integer translations of `ℝ` (`ℤᵏ` acting on `ℝᵏ`, `k = 1`) form a Bieberbach
group. -/
theorem isBieberbachGroup_zpowers_tau : IsBieberbachGroup (Subgroup.zpowers tau) := by
  refine ⟨isDiscrete_zpowers_tau, ⊤, ?_, inferInstance⟩
  rintro ⟨a, ha⟩ - ⟨b, hb⟩ -
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
  exact Subtype.ext (zpow_mul_comm tau m n)

/-- Degenerate: the trivial group of isometries of `ℝ` is a Bieberbach group (cocompactness is not
required, as in the source's usage for cusp groups). -/
theorem isBieberbachGroup_bot : IsBieberbachGroup (⊥ : Subgroup (ℝ ≃ᵢ ℝ)) := by
  refine ⟨fun x => ⟨univ, univ_mem, Set.toFinite _⟩, ⊤, ?_, inferInstance⟩
  intro a _ b _
  exact Subsingleton.elim _ _

/-- Non-instance: the (abelian) group of all translations of `ℝ` is not a Bieberbach group. -/
theorem not_isBieberbachGroup_allTranslations : ¬ IsBieberbachGroup allTranslations :=
  fun h => not_isDiscrete_allTranslations h.1

theorem isCoveringMap_id (X : Type*) [TopologicalSpace X] : IsCoveringMap (id : X → X) := by
  intro x
  have : Unique (id ⁻¹' {x} : Set X) := Set.uniqueSingleton x
  exact ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
    (Homeomorph.prodUnique (Set.univ : Set X) (id ⁻¹' {x} : Set X)).symm, fun _ => rfl⟩

/-- Every manifold is commensurable with itself (the identity covers). -/
theorem commensurable_refl (M : Type*) [TopologicalSpace M] : Manifold.Commensurable M M :=
  ⟨M, M, inferInstance, inferInstance, id, id, ⟨isCoveringMap_id M, Function.surjective_id⟩,
    fun x => by simp, ⟨isCoveringMap_id M, Function.surjective_id⟩, fun x => by simp,
    ⟨Homeomorph.refl M⟩⟩

/-- Non-instance: a point is not commensurable with the empty manifold (covers are surjective; the
empty space would otherwise cover both). -/
theorem not_commensurable_unit_empty : ¬ Manifold.Commensurable Unit Empty := by
  rintro ⟨N₁, N₂, _, _, p₁, p₂, h₁, -, -, -, ⟨e⟩⟩
  obtain ⟨n, -⟩ := h₁.surjective ()
  exact (p₂ (e n)).elim

/-- Non-instance: a point is not commensurable with the discrete space `ℤ` (covers are
finite-sheeted; `ℤ → pt` is an infinite-sheeted cover). -/
theorem not_commensurable_unit_int : ¬ Manifold.Commensurable Unit ℤ := by
  rintro ⟨N₁, N₂, _, _, p₁, p₂, -, hf₁, h₂, -, ⟨e⟩⟩
  have hu : p₁ ⁻¹' {()} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Set.mem_singleton_iff.2 (Subsingleton.elim _ _)
  have : Finite N₁ := Set.finite_univ_iff.1 (hu ▸ hf₁ ())
  have : Finite N₂ := Finite.of_equiv N₁ e.toEquiv
  have : Infinite N₂ := Infinite.of_surjective p₂ h₂.surjective
  exact not_finite N₂

/-- One direction only: a `k`-quasi-isometry in the bi-Lipschitz sense of §11,
`(1/k) d(f x, f y) ≤ d(x, y) ≤ k d(f x, f y)` together with `d(f x, f y) ≤ k d(x, y)`, is a
pseudo-isometry (`c₁ = k`, `c₂ = 0`). The converse fails: `IsPseudoIsometry` allows an additive
constant and may collapse a bounded set, so it is not this notion.
Catalogue: qt-def-quasi-isometry-2. -/
theorem isPseudoIsometry_of_lipschitzWith_antilipschitzWith {X : Type*} [PseudoMetricSpace X]
    {k : ℝ≥0} (hk : 0 < k) {f : X → X} (hL : LipschitzWith k f) (hA : AntilipschitzWith k f) :
    IsPseudoIsometry f :=
  ⟨k, 0, NNReal.coe_pos.2 hk, fun x y =>
    ⟨by simpa using hA.mul_le_dist x y, hL.dist_le_mul x y⟩⟩

end HyperbolicIsometry.Sanity
