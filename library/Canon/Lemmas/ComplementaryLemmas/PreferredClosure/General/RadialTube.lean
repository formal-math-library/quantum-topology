/-
Turning a tube so that a Seifert surface meets it in the positive radii.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.NormalFunction
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Twisted.TubeRotation
import Canon.Lemmas.Knot.FrameTwist
import Canon.Lemmas.Knot.TubeUnique
import Canon.Sutured.KnotExterior

/-!
# Tubes that a Seifert surface meets in the positive radii

A Seifert surface that meets the solid torus of a tube in one radius of each disc is smooth up to
the knot, so the angle of the radius is a smooth function of the point of the knot.  Turning the
discs by this angle gives a tube with the same solid torus that the surface meets in the positive
radii.

## Main results

* `ComplementaryLemmas.PreferredClosure.exists_tube_of_meetsTubeInRadii`: the tube.
-/

open Set Function Filter Metric
open Supplements.SeifertMap (fderiv_eq_zero_of_eventually)
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

/-- If a smooth function on the solid torus vanishes on a radius of each disc and is regular on the
core, then the angle of the radius is a smooth function. -/
theorem exists_angle_of_radius {U : ℝ × ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hper : ∀ t w, U (t + 2 * π, w) = U (t, w)) {σ : ℝ → Circle} (hσ : Continuous σ)
    (h0 : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, U (t, r * σ t) = 0) (hd : ∀ t, fderiv ℝ U (t, 0) ≠ 0) :
    ∃ (G : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ G ∧ (∀ t, G (t + 2 * π) = G t + k * (2 * π)) ∧
      ∀ t, (σ t : ℂ) = Complex.exp (G t * Complex.I) := by
  have hUd : ∀ p, DifferentiableAt ℝ U p := fun p => hU.differentiable (by simp) p
  have h1 : ∀ t, fderiv ℝ U (t, 0) (1, 0) = 0 := fun t =>
    fderiv_eq_zero_of_eventually (hUd _) (.of_forall fun r => by simpa using h0 (t + r) 0 (by simp))
  have h2 : ∀ t, fderiv ℝ U (t, 0) (0, σ t) = 0 := fun t => by
    refine fderiv_eq_zero_of_eventually (hUd _) ?_
    filter_upwards [Icc_mem_nhdsGE one_pos] with r hr
    simpa using h0 t r hr
  have h3 : ∀ t (z : ℂ), fderiv ℝ U (t, 0) (0, z) = z.re * fderiv ℝ U (t, 0) (0, 1) +
      z.im * fderiv ℝ U (t, 0) (0, Complex.I) := fun t z => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  -- the direction in which the function does not change
  set q : ℝ → ℂ := fun t => fderiv ℝ U (t, 0) (0, Complex.I) - fderiv ℝ U (t, 0) (0, 1) * Complex.I
    with hqdef
  have hqs : ContDiff ℝ ∞ q := by
    have h : ∀ v : ℝ × ℂ, ContDiff ℝ ∞ fun t : ℝ => ((fderiv ℝ U (t, 0) v : ℝ) : ℂ) := fun v =>
      Complex.ofRealCLM.contDiff.comp (((hU.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const)
    exact (h _).sub ((h _).mul contDiff_const)
  have hqp : ∀ t, q (t + 2 * π) = q t := fun t => by
    have h := ThinTube.fderiv_add_int_mul hper t 1 0
    rw [Int.cast_one, one_mul] at h
    simp only [hqdef, h]
  have hq0 : ∀ t, q t ≠ 0 := fun t h => hd t <| by
    have h4 : fderiv ℝ U (t, 0) (0, Complex.I) = 0 := by simpa [hqdef] using congrArg Complex.re h
    have h5 : fderiv ℝ U (t, 0) (0, 1) = 0 := by simpa [hqdef] using congrArg Complex.im h
    refine ContinuousLinearMap.ext fun ⟨x, z⟩ => ?_
    rw [show ((x, z) : ℝ × ℂ) = x • (1, 0) + (0, z) by simp, map_add, map_smul, h1, h3, h4, h5]
    simp
  -- it is that of the radius, up to a constant sign
  have hn : ∀ t, (σ t : ℂ).re ^ 2 + (σ t : ℂ).im ^ 2 = 1 := fun t => by
    have h := Circle.normSq_coe (σ t)
    rwa [Complex.normSq_apply, ← sq, ← sq] at h
  set r : ℝ → ℝ := fun t => (conj (σ t : ℂ) * q t).re with hrdef
  have hr : ∀ t, q t = r t * σ t := fun t => by
    have h4 := h3 t (σ t)
    rw [h2] at h4
    have h5 := hn t
    apply Complex.ext
    · simp [hrdef, hqdef]
      linear_combination (-fderiv ℝ U (t, 0) (0, Complex.I)) * h5 - (σ t : ℂ).im * h4
    · simp [hrdef, hqdef]
      linear_combination (fderiv ℝ U (t, 0) (0, 1)) * h5 + (σ t : ℂ).re * h4
  have hrc : Continuous r := by
    have h : Continuous q := hqs.continuous
    fun_prop
  have hr0 : ∀ t, r t ≠ 0 := fun t h => hq0 t <| by rw [hr, h, Complex.ofReal_zero, zero_mul]
  obtain ⟨ε, hpos⟩ : ∃ ε : ℝ, ∀ t, 0 < ε * r t := by
    refine ⟨r 0, fun t => ?_⟩
    by_contra! h
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (continuous_const.mul hrc) ⟨t, h⟩
      ⟨0, mul_self_nonneg (r 0)⟩
    exact mul_ne_zero (hr0 0) (hr0 s) hs
  obtain ⟨k, g, hg, hgp, hgq⟩ := Knot.exists_periodic_log (a := fun t => ε * q t)
    (contDiff_const.mul hqs) (fun t => mul_ne_zero (Complex.ofReal_ne_zero.2
      (left_ne_zero_of_mul (hpos 0).ne')) (hq0 t)) fun t => by simp only [hqp]
  refine ⟨fun t => (g t).im + k * t, k, (Complex.imCLM.contDiff.comp hg).add
    (contDiff_const.mul contDiff_id), fun t => by simp only [hgp]; ring, fun t => ?_⟩
  have h4 := hgq t
  rw [hr, ← mul_assoc, ← Complex.ofReal_mul] at h4
  have h5 : ε * r t = Real.exp (g t).re := by
    have h := congrArg norm h4
    rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (hpos t).le, norm_mul,
      Complex.norm_exp, show (k * t * Complex.I : ℂ) = (k * t : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one] at h
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hpos t).ne') (h4.trans ?_)
  rw [h5, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- **Straight surfaces**: a positive tube that a Seifert surface meets in radii can be turned about
the knot so that these are the positive radii. -/
theorem exists_tube_of_meetsTubeInRadii [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} {F : Set M} (hF : Knot.IsSeifertSurface K F)
    {T : Knot.Tube K} (hT : T.PreservesOrientation o)
    (h : Sutured.SuturedManifold.MeetsTubeInRadii T F) :
    ∃ T' : Knot.Tube K, T'.PreservesOrientation o ∧ T'.exterior = T.exterior ∧
      ∀ t w, ‖w‖ ≤ 1 → (T' 0 (t, w) ∈ F ↔ w = ‖w‖) := by
  obtain ⟨u, hu, huF⟩ := Supplements.SeifertMap.exists_surfaceFunction o hF
  obtain ⟨σ, hσ, -, hσF⟩ := h
  have hrF : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, T 0 (t, r * σ t) ∈ F := fun t r hr => by
    have hn : ‖(r * σ t : ℂ)‖ = r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.1]
    exact (hσF t _ (hn.trans_le hr.2)).2 (by rw [hn])
  obtain ⟨G, k, hG, hGp, hGσ⟩ := exists_angle_of_radius (hu.comp (T.contMDiff_self 0)).contDiff
    (fun t w => congrArg u (T.periodic 0 t w)) hσ (fun t r hr => (huF _ (hrF t r hr)).1) fun t =>
      (fderiv_comp_tube_ne_zero T (hu.mdifferentiableAt (by simp))).2
        (huF _ (by simpa using hrF t 0 (by simp))).2
  obtain ⟨T', hT', hval, hcl, hbd, -⟩ :=
    FloerTheory.NegativeDefinite.exists_rotatedTube T hT hG hGp
  refine ⟨T', hT', ?_, fun t w hw => ?_⟩
  · have h : ⋃ i, T'.boundaryTorus i = ⋃ i, T.boundaryTorus i :=
      iUnion_congr fun i => by rw [Subsingleton.elim i 0, hbd]
    rw [Knot.Tube.exterior, T'.openTube_eq_diff, hcl, h, ← T.openTube_eq_diff, Knot.Tube.exterior]
  · have hn : ‖Complex.exp (G t * Complex.I) * w‖ = ‖w‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hval, hσF t _ (hn.trans_le hw), hn, hGσ, mul_comm (‖w‖ : ℂ)]
    exact mul_right_inj' (Complex.exp_ne_zero _)

end ComplementaryLemmas.PreferredClosure
