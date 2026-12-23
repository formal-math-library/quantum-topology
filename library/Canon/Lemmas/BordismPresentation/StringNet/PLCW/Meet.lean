/-
Two polygons on the left of one path meet.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.Selection
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.RimGerm

/-!
# Two polygons on the left of one path

Two polygons of an oriented surface whose rims run along one path in the same direction meet inside,
close to a point of that path.

## Main results

* `BordismPresentation.StringNets.exists_meet`: the points where they meet.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

/-- An affine map of positive determinant that keeps an interval of the real line with its direction
keeps the upper half-plane. -/
theorem im_pos_of_real {B : ℂ →ᵃ[ℝ] ℂ} (hB : 0 < LinearMap.det B.linear) {x h : ℝ} (hh : 0 < h)
    {y y' : ℝ} (hy : B x = y) (hy' : B (x + h : ℝ) = y') (hyy : y < y') {t : ℝ} (ht : 0 < t) :
    0 < (B (x + t * Complex.I)).im := by
  have h1 : h • B.linear 1 = ((y' - y : ℝ) : ℂ) := by
    have := B.map_vadd (x : ℂ) (h • (1 : ℂ))
    rw [map_smul, vadd_eq_add, vadd_eq_add, hy] at this
    rw [show (h • (1 : ℂ) + x) = ((x + h : ℝ) : ℂ) by simp; ring, hy'] at this
    rw [Complex.ofReal_sub, this]
    ring
  have h2 : B.linear 1 = (((y' - y) / h : ℝ) : ℂ) := by
    rw [Complex.real_smul] at h1
    rw [Complex.ofReal_div, ← h1, mul_div_cancel_left₀ _ (by exact_mod_cast hh.ne')]
  have h3 : (B (x + t * Complex.I)).im = t * (B.linear Complex.I).im := by
    have := B.map_vadd (x : ℂ) (t • Complex.I)
    rw [map_smul, vadd_eq_add, vadd_eq_add, hy] at this
    rw [show (x : ℂ) + t * Complex.I = t • Complex.I + x by simp; ring, this]
    simp
  rw [det_eq_cross, h2] at hB
  simp only [cross, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hB
  rw [h3]
  exact mul_pos ht (pos_of_mul_pos_right hB (div_pos (sub_pos.2 hyy) hh).le)

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **Two polygons on the left of one path** meet inside, close to a point of the path. -/
theorem exists_meet {g g' : ℂ → S} (hg : PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict g))
    (hpos : ∀ z ∈ openUnitSquare, σ.IsPositiveAt g z)
    (hg' : PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict g'))
    (hpos' : ∀ z ∈ openUnitSquare, σ.IsPositiveAt g' z) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) {ψ : ℝ → ℝ} (hψ : StrictMonoOn ψ (Ioo a b)) (hψc : ContinuousOn ψ (Ioo a b))
    (hψm : MapsTo ψ (Ioo a b) (Icc 0 1)) (h : ∀ x ∈ Ioo a b, g' (rim x) = g (rim (ψ x))) :
    ∃ x ∈ Ioo a b, ∀ ε > 0, ∃ z ∈ openUnitSquare, ∃ z' ∈ openUnitSquare,
      dist z (rim (ψ x)) < ε ∧ dist z' (rim x) < ε ∧ g z = g' z' := by
  -- a chart around a point of the path
  set m := (a + b) / 2 with hm
  have hmI : m ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨e, he, hme⟩ := σ.exists_chart (g' (rim m))
  obtain ⟨η, hη, hηa, hηb, hηe⟩ : ∃ η > 0, a < m - η ∧ m + η < b ∧ ∀ t ∈ Icc (m - η) (m + η),
      g' (rim t) ∈ e.source := by
    have hc : ContinuousOn (fun t => g' (rim t)) (Icc 0 1) :=
      (continuousOn_iff_continuous_domRestrict.2 hg'.1).comp continuous_rim.continuousOn
        fun t ht => (rim_mem ht).1
    have := hc.continuousAt (x := m) (Icc_mem_nhds (by linarith [hmI.1]) (by linarith [hmI.2]))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
      (this.eventually (e.open_source.mem_nhds hme))
    refine ⟨min (η / 2) ((b - a) / 4), lt_min (by linarith) (by linarith), ?_, ?_,
      fun t ht => hball ?_⟩
    · linarith [min_le_right (η / 2) ((b - a) / 4)]
    · linarith [min_le_right (η / 2) ((b - a) / 4)]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (η / 2) ((b - a) / 4)]
  have h1 : m - η ∈ Ioo a b := ⟨hηa, by linarith⟩
  have h2 : m + η ∈ Ioo a b := ⟨by linarith, hηb⟩
  have hsub : Icc (m - η) (m + η) ⊆ Ioo a b := fun t ht =>
    ⟨hηa.trans_le ht.1, ht.2.trans_lt hηb⟩
  have hivt : ∀ y ∈ Ioo (ψ (m - η)) (ψ (m + η)), ∃ v ∈ Ioo (m - η) (m + η), ψ v = y := fun y hy =>
    intermediate_value_Ioo (by linarith) (hψc.mono hsub) hy
  -- the first polygon
  obtain ⟨x, hx, r, hr, R, T, -, hT, hR, hRT⟩ := exists_rim_germ hg hpos he (hψm h1).1
    (hψ h1 h2 (by linarith)) (hψm h2).2 fun y hy => by
      obtain ⟨v, hv, rfl⟩ := hivt y hy
      rw [← h v (hsub (Ioo_subset_Icc_self hv))]
      exact hηe v (Ioo_subset_Icc_self hv)
  obtain ⟨v, hv, rfl⟩ := hivt x hx
  have hvI : v ∈ Ioo a b := hsub (Ioo_subset_Icc_self hv)
  obtain ⟨ζ, hζ, hζa, hζb, hζr⟩ : ∃ ζ > 0, a ≤ v - ζ ∧ v + ζ ≤ b ∧ ∀ t ∈ Ioo (v - ζ) (v + ζ),
      |ψ t - ψ v| < r := by
    obtain ⟨ζ, hζ, hball⟩ := Metric.eventually_nhds_iff.1
      ((hψc.continuousAt (Ioo_mem_nhds hvI.1 hvI.2)).eventually (Metric.ball_mem_nhds _ hr))
    refine ⟨min ζ (min (v - a) (b - v)),
      lt_min hζ (lt_min (by linarith [hvI.1]) (by linarith [hvI.2])), ?_, ?_, fun t ht => ?_⟩
    · linarith [(min_le_right ζ (min (v - a) (b - v))).trans (min_le_left _ _)]
    · linarith [(min_le_right ζ (min (v - a) (b - v))).trans (min_le_right _ _)]
    · have := hball (y := t) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2, min_le_left ζ (min (v - a) (b - v))])
      rwa [Real.dist_eq] at this
  have hreal : ∀ y : ℝ, |y - ψ v| < r → g (rim y) ∈ e.source ∧ e (g (rim y)) = T y :=
    fun y hy => by
      have h1 := (hR y hy).2
      have h2 := (hRT y (by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hy) (by simp)).2.2
      rwa [h1] at h2
  -- the second polygon
  obtain ⟨x', hx', r', hr', R', T', -, hT', hR', hRT'⟩ := exists_rim_germ hg' hpos' he
    (ha.trans hζa) (by linarith : v - ζ < v + ζ) (hζb.trans hb) fun t ht => by
      rw [h t ⟨hζa.trans_lt ht.1, ht.2.trans_le hζb⟩]
      exact (hreal _ (hζr t ht)).1
  have hsub' : Ioo (v - ζ) (v + ζ) ⊆ Ioo a b := Ioo_subset_Ioo hζa hζb
  -- the change between the two readings keeps the upper half-plane
  obtain ⟨B, hB, hBdet⟩ := exists_affine_inverse hT
  obtain ⟨B', hB', -⟩ := exists_affine_inverse hBdet
  have hTB : ∀ w, T (B w) = w := fun w => by rw [← hB' (T (B w)), hB, hB']
  have key : ∀ y : ℝ, |y - x'| < r' → y ∈ Ioo (v - ζ) (v + ζ) ∧ B (T' y) = ψ y := fun y hy => by
    obtain ⟨hy1, hy2⟩ := hR' y hy
    refine ⟨hy1, ?_⟩
    have h1 := (hRT' y (by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hy)
      (by simp)).2.2.2
    rw [← h1, hy2, h y (hsub' hy1), (hreal _ (hζr y hy1)).2, hB]
  have hdet : 0 < LinearMap.det (B.comp T').linear := by
    rw [AffineMap.comp_linear, LinearMap.det_comp]
    positivity
  obtain ⟨hx₀, hBx₀⟩ := key x' (by simpa using hr')
  obtain ⟨hx₁, hBx₁⟩ := key (x' + r' / 2) (by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hr')]; linarith)
  have him : ∀ t : ℝ, 0 < t → 0 < (B (T' (x' + t * Complex.I))).im := fun t ht =>
    im_pos_of_real hdet (half_pos hr') hBx₀ hBx₁ (hψ (hsub' hx₀) (hsub' hx₁) (by linarith)) ht
  have hc : Continuous fun t : ℝ => B (T' (x' + t * Complex.I)) :=
    (AffineMap.continuous_of_finiteDimensional B).comp
      ((AffineMap.continuous_of_finiteDimensional T').comp (by fun_prop))
  refine ⟨x', hsub' hx₀, fun ε hε => ?_⟩
  have h3 : ∀ᶠ t : ℝ in 𝓝 0, ‖B (T' (x' + t * Complex.I)) - ψ v‖ < r := by
    have : Continuous fun t : ℝ => ‖B (T' (x' + t * Complex.I)) - ψ v‖ :=
      (hc.sub continuous_const).norm
    refine this.continuousAt.eventually (Iio_mem_nhds ?_)
    beta_reduce
    rw [Complex.ofReal_zero, zero_mul, add_zero, hBx₀, ← Complex.ofReal_sub, Complex.norm_real]
    exact hζr x' hx₀
  have h4 : ∀ᶠ t : ℝ in 𝓝 0, dist (R (B (T' (x' + t * Complex.I)))) (rim (ψ x')) < ε := by
    have : Continuous fun t : ℝ => R (B (T' (x' + t * Complex.I))) :=
      (AffineMap.continuous_of_finiteDimensional R).comp hc
    refine (this.dist continuous_const).continuousAt.eventually (Iio_mem_nhds ?_)
    beta_reduce
    rwa [Complex.ofReal_zero, zero_mul, add_zero, hBx₀, (hR _ (hζr x' hx₀)).2, dist_self]
  have h5 : ∀ᶠ t : ℝ in 𝓝 0, dist (R' (x' + t * Complex.I)) (rim x') < ε := by
    have : Continuous fun t : ℝ => R' (x' + t * Complex.I) :=
      (AffineMap.continuous_of_finiteDimensional R').comp (by fun_prop)
    refine (this.dist continuous_const).continuousAt.eventually (Iio_mem_nhds ?_)
    beta_reduce
    rwa [Complex.ofReal_zero, zero_mul, add_zero, (hR' x' (by simpa using hr')).2, dist_self]
  obtain ⟨t, ⟨h3, h4, h5, h6⟩, h0⟩ := (((h3.and (h4.and (h5.and
    (Iio_mem_nhds hr')))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h0 : 0 < t := h0
  have h7 := hRT' (x' + t * Complex.I) (by simpa [abs_of_pos h0] using h6) (by simp [h0.le])
  have h8 := hRT _ h3 (him t h0).le
  exact ⟨_, h8.2.1 (him t h0), _, h7.2.1 (by simp [h0]), h4, h5,
    e.injOn h8.2.2.1 h7.2.2.1 (by rw [h7.2.2.2, h8.2.2.2, hTB])⟩

end BordismPresentation.StringNets
