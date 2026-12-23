/-
Structures on the plane as families for the compactness theory of strips.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FloerAnalysis.TRI.PunctureRetraction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Almost complex structures on the plane

A surface curve read in a chart is a map into the plane, with the boundary curve on the real line.
The compactness theory of strips applies to it with the plane as target, the real line on one
edge and nothing on the other, as soon as the coefficients of the structures are cut off outside
a compact box.  Positivity of a structure on the plane bounds its Euclidean length by its area.

## Main results

* `BorderedFloer.CurveBootstrap.norm_sq_le_area`: `‖v‖² ≤ ‖J‖ ω(v, J v)`.
* `BorderedFloer.CurveBootstrap.isStripTarget_plane`: the plane with the real line is a target.
* `BorderedFloer.CurveBootstrap.exists_planarFamily`: coefficients on a box extend to a family
  for compactness.
-/

open Set Metric FloerAnalysis
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace BorderedFloer.CurveBootstrap

/-- The oriented area of the parallelogram on `v` and `w`. -/
def area (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

/-- The square of a value of the area is at most the product of the squared lengths. -/
theorem area_sq_le (v w : ℂ) : area v w ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  unfold area
  nlinarith [sq_nonneg (v.re * w.re + v.im * w.im)]

/-- **Taming.**  For a complex structure of the plane that is non-negative for the area, the
squared length of a vector is at most the norm of the structure times the area it spans with its
image. -/
theorem norm_sq_le_area {J : ℂ →L[ℝ] ℂ} (hJ : ∀ w, J (J w) = -w) {v : ℂ}
    (hv : 0 ≤ area v (J v)) : ‖v‖ ^ 2 ≤ ‖J‖ * area v (J v) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [area]
  set n : ℝ := ‖v‖ ^ 2 with hn
  have hn0 : 0 < n := pow_pos (norm_pos_iff.2 hv0) 2
  have hns : n = v.re * v.re + v.im * v.im := by
    rw [hn, Complex.sq_norm, Complex.normSq_apply]
  set a : ℝ := v.re * (J v).re + v.im * (J v).im with ha
  set b : ℝ := area v (J v) with hb
  have hJv : n • J v = a • v + b • (Complex.I * v) := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul, ha, hb, area,
        hns] <;>
      ring
  have hJIv : b • J (Complex.I * v) = (-n) • v - a • J v := by
    have := congrArg J hJv
    rw [map_smul, map_add, map_smul, map_smul, hJ, smul_neg, ← neg_smul] at this
    exact eq_sub_of_add_eq (by rw [add_comm]; exact this.symm)
  have hkey : (n * b) • J (Complex.I * v) =
      ((-(n ^ 2 + a ^ 2) : ℝ)) • v - (a * b) • (Complex.I * v) := by
    rw [mul_smul, hJIv, smul_sub, smul_smul, smul_comm n a (J v), hJv, smul_add, smul_smul,
      smul_smul]
    module
  have hnorm : (n ^ 2 + a ^ 2) * ‖v‖ ≤ ‖(n * b) • J (Complex.I * v)‖ := by
    rw [hkey, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← sub_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, abs_neg]
    exact le_abs_self _
  have hle : ‖(n * b) • J (Complex.I * v)‖ ≤ (n * b * ‖J‖) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn0.le hv), mul_assoc (n * b)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hn0.le hv)
    exact (J.le_opNorm _).trans_eq (by simp)
  have := le_of_mul_le_mul_right (hnorm.trans hle) (norm_pos_iff.2 hv0)
  refine le_of_mul_le_mul_left ?_ hn0
  nlinarith [sq_nonneg a]

/-- The real line in the plane. -/
def realLine : Submodule ℝ ℂ := LinearMap.ker Complex.imLm

/-- Membership in the real line. -/
theorem mem_realLine {z : ℂ} : z ∈ realLine ↔ z.im = 0 := LinearMap.mem_ker

/-- The translation of the plane by `-x`, as a chart. -/
def translationChart (x : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.addRight (-x)).toOpenPartialHomeomorph

/-- A translation is a chart of the plane. -/
theorem translationChart_mem (x : ℂ) :
    translationChart x ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ :=
  (translationChart x).mem_maximalAtlas_of_contMDiffOn
    (contMDiffOn_iff_contDiffOn.2 (by simpa [translationChart] using
      (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun z : ℂ => z + -x).contDiffOn))
    (contMDiffOn_iff_contDiffOn.2 ((contDiff_id.add contDiff_const :
      ContDiff ℝ ∞ fun z : ℂ => z + - -x).contDiffOn.congr fun z _ => rfl))

/-- **The target.**  The plane, with the real line on the first edge and nothing on the second,
satisfies the hypotheses of compactness. -/
theorem isStripTarget_plane :
    IsStripTarget (E := ℂ) {z : ℂ | z.im = 0} (∅ : Set ℂ) (id : ℂ → ℂ) where
  contMDiff := contMDiff_id
  isClosedEmbedding := Topology.IsClosedEmbedding.id
  injective_mfderiv x := by
    rw [mfderiv_id]
    exact Function.injective_id
  isClosed_zero := isClosed_eq Complex.continuous_im continuous_const
  isClosed_one := isClosed_empty
  finite_inter := by simp
  straight_zero x hx := ⟨translationChart x, realLine, trivial,
    by simp [translationChart], translationChart_mem x, fun y _ => by
      simp only [mem_ofPred_eq] at hx
      simp [translationChart, mem_realLine, hx]⟩
  straight_one x hx := absurd hx (notMem_empty x)
  straight_inter x hx := absurd hx.2 (notMem_empty x)

/-- Two vectors of a subspace that straightens the real line and contains a point of the chart are
dependent. -/
theorem exists_smul_eq_of_straightened {φ : OpenPartialHomeomorph ℂ ℂ} {L : Submodule ℝ ℂ}
    (h : IsStraightened φ L {z : ℂ | z.im = 0}) {y : ℂ} (hy : y ∈ φ.target) {v w : ℂ}
    (hv : v ∈ L) (hw : w ∈ L) (hv0 : v ≠ 0) : ∃ a : ℝ, w = a • v := by
  by_contra hne
  push Not at hne
  have htop : L = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hdet : area v w ≠ 0 := fun hd => by
      have hn : (0 : ℝ) < v.re * v.re + v.im * v.im := by
        have := Complex.normSq_pos.2 hv0
        rwa [Complex.normSq_apply] at this
      refine hne ((v.re * w.re + v.im * w.im) / (v.re * v.re + v.im * v.im)) ?_
      simp only [area] at hd
      apply Complex.ext <;>
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
        rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
      · linear_combination (-v.im) * hd
      · linear_combination v.re * hd
    have hu : u = (area u w / area v w) • v + (area v u / area v w) • w := by
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul] <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet] <;>
        simp only [area] <;> ring
    rw [hu]
    exact L.add_mem (L.smul_mem _ hv) (L.smul_mem _ hw)
  have hsub : φ.source ⊆ {z : ℂ | z.im = 0} := fun z hz =>
    (h.2 z hz).2 (htop ▸ Submodule.mem_top)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_source _ (φ.map_target hy)
  have h1 : (φ.symm y).im = 0 := hsub (φ.map_target hy)
  have h2 : (φ.symm y + (r / 2 : ℝ) * Complex.I).im = 0 := hsub (hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith))
  simp [h1, hr.ne'] at h2

/-- A straightened line is totally real for a bounded complex structure, uniformly in the
bound. -/
theorem norm_le_mul_norm_sub {J : ℂ →L[ℝ] ℂ} (hJ : ∀ w, J (J w) = -w) {N : ℝ} (hN : ‖J‖ ≤ N)
    (v : ℂ) (a : ℝ) : ‖v‖ ≤ (N + 1) * ‖J v - a • v‖ := by
  have h : (-(1 + a ^ 2)) • v = J (J v - a • v) + a • (J v - a • v) := by
    rw [map_sub, map_smul, hJ, smul_sub, smul_smul]
    module
  have h' : (1 + a ^ 2) * ‖v‖ ≤ (‖J‖ + |a|) * ‖J v - a • v‖ := by
    calc (1 + a ^ 2) * ‖v‖ = ‖(-(1 + a ^ 2)) • v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      _ = ‖J (J v - a • v) + a • (J v - a • v)‖ := by rw [h]
      _ ≤ ‖J (J v - a • v)‖ + ‖a • (J v - a • v)‖ := norm_add_le _ _
      _ ≤ ‖J‖ * ‖J v - a • v‖ + |a| * ‖J v - a • v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (J.le_opNorm _) le_rfl
      _ = _ := by ring
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hb : ‖J‖ + |a| ≤ (N + 1) * (1 + a ^ 2) := by
    have : |a| ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (|a| - 1), sq_abs a]
    nlinarith [mul_nonneg hN0 (sq_nonneg a)]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 1 + a ^ 2 by positivity)
  calc (1 + a ^ 2) * ‖v‖ ≤ (‖J‖ + |a|) * ‖J v - a • v‖ := h'
    _ ≤ ((N + 1) * (1 + a ^ 2)) * ‖J v - a • v‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = (1 + a ^ 2) * ((N + 1) * ‖J v - a • v‖) := by ring

/-- The closed box on which coefficients are given: a rectangle of the strip times a disc. -/
def box (T R : ℝ) : Set ((ℝ × ℝ) × ℂ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T) ×ˢ closedBall 0 R

/-- A box is a set of unique differentiability. -/
theorem uniqueDiffOn_box {T R : ℝ} (hT : 0 < T) (hR : 0 < R) : UniqueDiffOn ℝ (box T R) :=
  ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by linarith))).prod
    (uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self hR)⟩)

/-- A smooth retraction of the plane into a disc that is the identity on a smaller disc and keeps
the real line. -/
theorem exists_planeRetraction {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ (∀ y, χ y ∈ closedBall 0 R) ∧
      ∀ y ∈ closedBall (0 : ℂ) (R / 2), χ y = y := by
  let b : ContDiffBump (0 : ℂ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  refine ⟨fun y => b y • y, b.contDiff.smul contDiff_id, fun y => ?_, fun y hy => by
    simp only [b.one_of_mem_closedBall hy, one_smul]⟩
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
  by_cases hy : ‖y‖ ≤ R
  · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans hy
  · rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hy).le), zero_mul]
    exact hR.le

variable {ι : Type*} {A : ι → (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ}

/-- **Extension to a family.**  Complex structures given on a box with bounded derivatives agree,
on a smaller box, with a family of structures for compactness on the whole strip and plane. -/
theorem exists_planarFamily {R : ℝ} (hR : 0 < R) (hA : HasUniformDerivBounds ⊤ A (box 6 R))
    (hsq : ∀ i, ∀ q ∈ box 6 R, ∀ w, A i q (A i q w) = -w)
    (hpos : ∀ i, ∀ q ∈ box 6 R, ∀ w, 0 ≤ area w (A i q w)) :
    ∃ (A' : ι → (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ) (N : ℝ), 0 ≤ N ∧
      IsStructureFamily {z : ℂ | z.im = 0} ∅
        (fun i z (x : ℂ) => (A' i (z, x) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)) ∧
      (∀ i, ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℂ), ‖A' i q‖ ≤ N ∧
        ∀ w, A' i q (A' i q w) = -w ∧ 0 ≤ area w (A' i q w)) ∧
      (∀ i, ContinuousOn (A' i) ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ univ)) ∧
      ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : ℂ) (R / 2),
        A' i (z, x) = A i (z, x) := by
  classical
  obtain ⟨χ, hχ, hχR, hχid⟩ := exists_planeRetraction hR
  obtain ⟨c, hc, hcb, hcid, -, -⟩ := exists_timeClamp ι (a := 1) zero_le_one
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_closedStrip
  set Φ : (ℝ × ℝ) × ℂ → (ℝ × ℝ) × ℂ := fun q => ((q.1.1, c q.1.2), χ q.2) with hΦ
  have hmaps : ∀ q ∈ S ×ˢ (univ : Set ℂ), Φ q ∈ box 6 R := fun q hq => by
    have := abs_le.1 (hcb q.1.2)
    exact ⟨⟨hq.1.1, by constructor <;> linarith⟩, hχR _⟩
  obtain ⟨N, hN0, hN⟩ := hA.exists_norm_le
  let J : ι → ℝ × ℝ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
    fun i z x => A i (Φ (z, x))
  refine ⟨fun i q => A i (Φ q), N, hN0, ⟨fun i z hz x v => hsq i _ (hmaps (z, x) ⟨hz, trivial⟩) v,
    fun φ hφ y r hr hsub => ?_, fun φ L hL K hK hKc => ?_, fun φ L hL K hK hKc => ?_⟩,
    fun i q hq => ⟨hN i _ (hmaps q hq), fun w => ⟨hsq i _ (hmaps q hq) w,
      hpos i _ (hmaps q hq) w⟩⟩, fun i => ?_, fun i z hz x hx => ?_⟩
  · -- bounds in a chart
    set ψ : OpenPartialHomeomorph ℂ ℂ := chartAt ℂ (0 : ℂ) with hψdef
    have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ := IsManifold.chart_mem_maximalAtlas 0
    have hov : closedBall y r ⊆ chartOverlap φ ψ := fun q hq =>
      ⟨hsub hq, by simp [hψdef, chartAt_self_eq]⟩
    set B := closedBall y r
    have hBc : IsCompact B := isCompact_closedBall y r
    have hBu : UniqueDiffOn ℝ B := uniqueDiffOn_convex (convex_closedBall y r)
      ⟨y, ball_subset_interior_closedBall (mem_ball_self hr)⟩
    have hQu : UniqueDiffOn ℝ (S ×ˢ B) := hSu.prod hBu
    have hfst : UniqueDiffOn ℝ (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ ⁻¹' S) := by
      simpa [← prod_univ] using hSu.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℂ))
    have hsnd : UniqueDiffOn ℝ (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ ⁻¹' B) := by
      rw [show ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ ⁻¹' B = (univ : Set (ℝ × ℝ)) ×ˢ B by
        ext q; simp]
      exact uniqueDiffOn_univ.prod hBu
    -- the two components of the retraction, read in the chart
    have hs : HasUniformDerivBounds ⊤ (fun _ : ι => fun z : ℝ × ℝ => (z.1, c z.2)) S := by
      refine HasUniformDerivBounds.prodMk ?_ (hc.comp_clm uniqueDiffOn_univ
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (by simp) hSu (by simp)) hSu
      exact ((HasUniformDerivBounds.of_clm (ContinuousLinearMap.id ℝ ℝ)
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded (uniqueDiffOn_Icc zero_lt_one)).comp_clm
          (uniqueDiffOn_Icc zero_lt_one) (ContinuousLinearMap.fst ℝ ℝ ℝ)
          (by simpa [← prod_univ] using hSu) hSu fun z hz => hz.1)
    have hg : HasUniformDerivBounds ⊤ (fun _ : ι => χ ∘ φ.symm) B :=
      HasUniformDerivBounds.of_contDiffOn_isCompact (hχ.comp_contDiffOn
        (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)))
        φ.open_target.uniqueDiffOn hBc hsub subset_rfl hBu
    have hconj : HasUniformDerivBounds ⊤ (fun _ : ι => chartConjugation φ ψ) B :=
      HasUniformDerivBounds.of_contDiffOn_isCompact (contDiffOn_chartConjugation hφ hψ)
        (isOpen_chartOverlap φ ψ).uniqueDiffOn hBc hov subset_rfl hBu
    refine ((hconj.comp_clm hBu _ hsnd hQu fun q hq => hq.2).clm_apply
      (hA.comp ((hs.comp_clm hSu _ hfst hQu fun q hq => hq.1).prodMk
        (hg.comp_clm hBu _ hsnd hQu fun q hq => hq.2) hQu) (uniqueDiffOn_box (by norm_num) hR)
        hQu fun i q hq => hmaps (q.1, φ.symm q.2) ⟨hq.1, trivial⟩) hQu).congr fun i q hq => ?_
    show chartCoeff φ (J i) (q.1, q.2) = _
    rw [chartCoeff_change hφ hψ _ _ (hov hq.2)]
    congr 1
    simp [chartCoeff, hψdef, chartAt_self_eq, J, Φ]
    rfl
  · -- the real line is uniformly totally real
    set ψ : OpenPartialHomeomorph ℂ ℂ := chartAt ℂ (0 : ℂ) with hψdef
    have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ := IsManifold.chart_mem_maximalAtlas 0
    have hov : K ⊆ chartOverlap φ ψ := fun q hq => ⟨hK hq, by simp [hψdef, chartAt_self_eq]⟩
    obtain ⟨C, hC⟩ := hKc.bddAbove_image
      ((continuous_norm (E := (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] ℂ)).comp_continuousOn
        ((contDiffOn_chartConjugation hL.1 hψ).continuousOn.mono hov))
    refine ⟨max C 0 * N + 1, fun i t y hy hyL v hv w hw => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · simp only [norm_zero]
      positivity
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_straightened hL (hK hy) hv hw hv0
    refine norm_le_mul_norm_sub (J := chartCoeff φ (J i) ((0, t), y))
      (fun u => chartCoeff_sq hL.1 (hK hy)
        (fun u' => hsq i _ (hmaps ((0, t), _) ⟨⟨⟨le_rfl, zero_le_one⟩, trivial⟩, trivial⟩) u') u)
      ?_ v a
    rw [chartCoeff_change hL.1 hψ _ _ (hov hy)]
    refine ((chartConjugation φ ψ y).le_opNorm _).trans
      (mul_le_mul ((hC (mem_image_of_mem _ hy)).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _))
    refine le_of_eq_of_le ?_ (hN i _ (hmaps ((0, t), φ.symm y)
      ⟨⟨⟨le_rfl, zero_le_one⟩, trivial⟩, trivial⟩))
    simp [chartCoeff, hψdef, chartAt_self_eq, J, Φ]
    rfl
  · -- nothing on the second edge
    refine ⟨0, fun i t y hy hyL => absurd ((hL.2 _ (φ.map_target (hK hy))).2 ?_) (notMem_empty _)⟩
    rwa [φ.right_inv (hK hy)]
  · have hΦc : ContinuousOn Φ (S ×ˢ (univ : Set ℂ)) := by
      have h1 : Continuous c := (contDiffOn_univ.1 (hc.1 i)).continuous
      have h2 : Continuous χ := hχ.continuous
      fun_prop
    exact (hA.1 i).continuousOn.comp hΦc hmaps
  · show A i (Φ (z, x)) = _
    rw [hΦ]
    simp only [hcid z.2 (abs_le.2 hz.2), hχid x hx]

end BorderedFloer.CurveBootstrap
