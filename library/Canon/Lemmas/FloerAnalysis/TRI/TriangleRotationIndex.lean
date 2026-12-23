/-
Trivialisations, boundary angles and multiplicities of rotated triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli
import Canon.Lemmas.HeegaardFloer.MaslovTransport
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant

/-!
# The index data of a rotated triangle

The automorphism of the disc that permutes the vertices carries the edge from `-i` to `i` to that
from `i` to `-1`, that one to the edge from `-1` to `-i`, and that one back to the first, each in
the positive direction.  So a trivialisation and the angles along the edges of a triangle give
those of the rotated triangle, and as the automorphism keeps orientations it keeps the
intersection numbers with the divisors.

## Main results

* `FloerAnalysis.isTrivialization_rotateTriangle`: the rotated trivialisation.
* `FloerAnalysis.exists_rotate_arc`: the edges with their parameters.
* `FloerAnalysis.exists_isBoundaryAngle_rotateTriangle`: the rotated angles.
* `FloerAnalysis.hasMultiplicity_rotateTriangle`: the multiplicities.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The automorphism is continuous on the closed disc. -/
theorem continuousOn_vertexShiftFun : ContinuousOn vertexShiftFun (closedBall (0 : ℂ) 1) :=
  fun _ hz => (hasDerivAt_vertexShiftFun
    (mem_closedBall_zero_iff.1 hz)).continuousAt.continuousWithinAt

/-- The automorphism carries the closed disc into itself. -/
theorem mapsTo_vertexShiftFun :
    MapsTo vertexShiftFun (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
  fun _ hz => mem_closedBall_zero_iff.2 (norm_vertexShiftFun_le (mem_closedBall_zero_iff.1 hz))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A trivialisation along a triangle gives one along the rotated triangle. -/
theorem isTrivialization_rotateTriangle {u : C(closedBall (0 : ℂ) 1, X)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (h : IsTrivialization u Ψ) :
    IsTrivialization (rotateTriangle u) fun z => Ψ (vertexShiftFun z) := by
  intro z₀ hz₀
  obtain ⟨h1, h2⟩ := h _ (mapsTo_vertexShiftFun hz₀)
  refine ⟨h1, ?_⟩
  rw [diskExtension_rotateTriangle u hz₀]
  refine ((h2.comp (f := vertexShiftFun) (continuousOn_vertexShiftFun z₀ hz₀)
    mapsTo_vertexShiftFun).congr (fun z hz => ?_) ?_)
  · show _ = _
    rw [diskExtension_rotateTriangle u hz]
    rfl
  · show _ = _
    rw [diskExtension_rotateTriangle u hz₀]
    rfl

/-- The angle along an arc of a rotated triangle is the angle along the arc to which the
automorphism carries it. -/
theorem isBoundaryAngle_rotateTriangle {c : Fin d → Set S} {u : C(closedBall (0 : ℂ) 1, X)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ r₀ r₁ : ℝ} {ϑ θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc t₀ t₁)) (hmaps : MapsTo θ (Icc t₀ t₁) (Icc r₀ r₁))
    (hexp : ∀ t ∈ Icc t₀ t₁,
      vertexShiftFun (Complex.exp (t * I)) = Complex.exp ((θ t : ℝ) * I))
    (h : IsBoundaryAngle q c u Ψ r₀ r₁ ϑ) :
    IsBoundaryAngle q c (rotateTriangle u) (fun z => Ψ (vertexShiftFun z)) t₀ t₁ (ϑ ∘ θ) := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  refine ⟨hc.comp hθ hmaps, P ∘ θ, τ ∘ θ, D ∘ θ, fun t ht => ?_⟩
  have hz : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := by simp [norm_exp_ofReal_mul_I]
  simp only [Function.comp_apply, diskExtension_rotateTriangle u hz, hexp t ht]
  exact hD _ (hmaps ht)

/-- A point of the unit circle has the angle of its opposite, moved by half a turn. -/
theorem exp_arg_neg_add_pi {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp (((Complex.arg (-w) + π : ℝ) : ℂ) * I) = w := by
  have h := Complex.norm_mul_exp_arg_mul_I (-w)
  rw [norm_neg, hw, Complex.ofReal_one, one_mul] at h
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, h, Complex.exp_pi_mul_I, mul_neg_one, neg_neg]

/-- A point of the unit circle has its angle. -/
theorem exp_arg_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp ((Complex.arg w : ℂ) * I) = w := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rwa [hw, Complex.ofReal_one, one_mul] at h

/-- A point of the unit circle with non-negative real part is off the negative half line. -/
theorem mem_slitPlane_of_re_nonneg {w : ℂ} (hw : ‖w‖ = 1) (hre : 0 ≤ w.re) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  refine hre.lt_or_eq.imp id fun h0 him => ?_
  have : w = 0 := Complex.ext h0.symm him
  simp [this] at hw

/-- **The edge from `-i` to `i` goes in the positive direction to that from `i` to `-1`, this one
to that from `-1` to `-i`, and this one to the first.** -/
theorem exists_rotate_arc :
    (∃ θ : ℝ → ℝ, ContinuousOn θ (Icc (-(π / 2)) (π / 2)) ∧
      MapsTo θ (Icc (-(π / 2)) (π / 2)) (Icc (π / 2) π) ∧
      θ (-(π / 2)) = π / 2 ∧ θ (π / 2) = π ∧ ∀ t ∈ Icc (-(π / 2)) (π / 2),
        vertexShiftFun (Complex.exp (t * I)) = Complex.exp ((θ t : ℝ) * I)) ∧
    (∃ θ : ℝ → ℝ, ContinuousOn θ (Icc (π / 2) π) ∧
      MapsTo θ (Icc (π / 2) π) (Icc π (3 * π / 2)) ∧
      θ (π / 2) = π ∧ θ π = 3 * π / 2 ∧ ∀ t ∈ Icc (π / 2) π,
        vertexShiftFun (Complex.exp (t * I)) = Complex.exp ((θ t : ℝ) * I)) ∧
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc π (3 * π / 2)) ∧
      MapsTo θ (Icc π (3 * π / 2)) (Icc (-(π / 2)) (π / 2)) ∧
      θ π = -(π / 2) ∧ θ (3 * π / 2) = π / 2 ∧ ∀ t ∈ Icc π (3 * π / 2),
        vertexShiftFun (Complex.exp (t * I)) = Complex.exp ((θ t : ℝ) * I) := by
  set w : ℝ → ℂ := fun t => vertexShiftFun (Complex.exp (t * I)) with hw
  have hn : ∀ t : ℝ, ‖Complex.exp (t * I)‖ = 1 := fun t => norm_exp_ofReal_mul_I t
  have hw1 : ∀ t, ‖w t‖ = 1 := fun t => (vertexShiftFun_circle (hn t)).1
  have hwc : Continuous w := continuousOn_vertexShiftFun.comp_continuous (by fun_prop)
    fun t => mem_closedBall_zero_iff.2 (hn t).le
  have hwI : w (π / 2) = -1 := by
    rw [hw]
    simp [Complex.exp_mul_I, vertexShiftFun_vertices.1]
  have hwpi : w π = -I := by
    rw [hw]
    simp [vertexShiftFun_vertices.2.1]
  have h3 : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * I = π * I + (π / 2 : ℂ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    simp [Complex.exp_mul_I]
  have hw3 : w (3 * π / 2) = I := by
    simp only [hw, h3, vertexShiftFun_vertices.2.2]
  have h4 : Complex.exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hwneg : w (-(π / 2)) = I := by
    simp only [hw, h4, vertexShiftFun_vertices.2.2]
  have harg : ∀ t, (w t).re ≤ 0 →
      ContinuousWithinAt (fun s => Complex.arg (-w s) + π) univ t := fun t ht =>
    ((Complex.continuousAt_arg (mem_slitPlane_of_re_nonneg (by rw [norm_neg, hw1])
      (by simpa using ht))).comp (f := fun s => -w s) hwc.neg.continuousAt).add
      continuousAt_const |>.continuousWithinAt
  refine ⟨⟨fun t => Complex.arg (-w t) + π, ?_, ?_, ?_, ?_, fun t _ => ?_⟩,
    ⟨fun t => Complex.arg (-w t) + π, ?_, ?_, ?_, ?_, fun t _ => ?_⟩,
    ⟨fun t => Complex.arg (w t), ?_, ?_, ?_, ?_, fun t _ => ?_⟩⟩
  · intro t ht
    refine (harg t ((vertexShiftFun_arcs (hn t)).1 ?_).1).mono (subset_univ _)
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ht
  · intro t ht
    have h := (vertexShiftFun_arcs (hn t)).1 (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht)
    have h1 := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2
      (show 0 ≤ (-w t).re by simpa using h.1))
    have h2 : Complex.arg (-w t) ≤ 0 := by
      rcases (show (-w t).im ≤ 0 by simpa using h.2).lt_or_eq with hlt | heq
      · exact (Complex.arg_neg_iff.2 hlt).le
      · exact le_of_eq (Complex.arg_eq_zero_iff.2 ⟨by simpa using h.1, heq⟩)
    exact ⟨by linarith [h1.1], by linarith⟩
  · simp only [hwneg, Complex.arg_neg_I]
    ring
  · simp only [hwI, neg_neg, Complex.arg_one, zero_add]
  · exact (exp_arg_neg_add_pi (hw1 t)).symm
  · intro t ht
    refine (harg t ((vertexShiftFun_arcs (hn t)).2.2 ?_ ?_).1).mono (subset_univ _)
    · rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])
    · rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2
  · intro t ht
    have h := (vertexShiftFun_arcs (hn t)).2.2 (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos]))
      (by
        rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2)
    have h1 := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2
      (show 0 ≤ (-w t).re by simpa using h.1))
    have h2 : 0 ≤ Complex.arg (-w t) := Complex.arg_nonneg_iff.2 (by simpa using h.2)
    exact ⟨by linarith, by linarith [h1.2]⟩
  · simp only [hwI, neg_neg, Complex.arg_one, zero_add]
  · simp only [hwpi, neg_neg, Complex.arg_I]
    ring
  · exact (exp_arg_neg_add_pi (hw1 t)).symm
  · intro t ht
    refine (ContinuousAt.comp (g := Complex.arg) (f := w) ?_ hwc.continuousAt).continuousWithinAt
    refine Complex.continuousAt_arg (mem_slitPlane_of_re_nonneg (hw1 t) ?_)
    refine (vertexShiftFun_arcs (hn t)).2.1 ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2])
    · rw [Complex.exp_ofReal_mul_I_im, ← sub_add_cancel t π, Real.sin_add_pi, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos])
  · intro t ht
    refine abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 ((vertexShiftFun_arcs (hn t)).2.1 ?_ ?_))
    · rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2])
    · rw [Complex.exp_ofReal_mul_I_im, ← sub_add_cancel t π, Real.sin_add_pi, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos])
  · simp only [hwpi, Complex.arg_neg_I]
  · simp only [hw3, Complex.arg_I]
  · exact (exp_arg_of_norm_eq_one (hw1 t)).symm

/-- **The angles along the edges of the rotated triangle**, with the same increases. -/
theorem exists_isBoundaryAngle_rotateTriangle {a b c : Fin d → Set S}
    {u : C(closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {ϑa ϑb ϑc : ℝ → ℝ} (ha : IsBoundaryAngle q a u Ψ (-(π / 2)) (π / 2) ϑa)
    (hc : IsBoundaryAngle q c u Ψ (π / 2) π ϑc)
    (hb : IsBoundaryAngle q b u Ψ π (3 * π / 2) ϑb) :
    (∃ ϑ, IsBoundaryAngle q c (rotateTriangle u) (fun z => Ψ (vertexShiftFun z))
        (-(π / 2)) (π / 2) ϑ ∧ ϑ (π / 2) - ϑ (-(π / 2)) = ϑc π - ϑc (π / 2)) ∧
    (∃ ϑ, IsBoundaryAngle q b (rotateTriangle u) (fun z => Ψ (vertexShiftFun z))
        (π / 2) π ϑ ∧ ϑ π - ϑ (π / 2) = ϑb (3 * π / 2) - ϑb π) ∧
    ∃ ϑ, IsBoundaryAngle q a (rotateTriangle u) (fun z => Ψ (vertexShiftFun z))
        π (3 * π / 2) ϑ ∧ ϑ (3 * π / 2) - ϑ π = ϑa (π / 2) - ϑa (-(π / 2)) := by
  obtain ⟨⟨θ, h1, h2, h3, h4, h5⟩, ⟨θ', h1', h2', h3', h4', h5'⟩,
    ⟨θ'', h1'', h2'', h3'', h4'', h5''⟩⟩ := exists_rotate_arc
  exact ⟨⟨_, isBoundaryAngle_rotateTriangle h1 h2 h5 hc, by simp [h3, h4]⟩,
    ⟨_, isBoundaryAngle_rotateTriangle h1' h2' h5' hb, by simp [h3', h4']⟩,
    ⟨_, isBoundaryAngle_rotateTriangle h1'' h2'' h5'' ha, by simp [h3'', h4'']⟩⟩

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A rotated triangle has the same intersection number with every divisor. -/
theorem hasMultiplicity_rotateTriangle {p : S} {u : C(closedBall (0 : ℂ) 1, X)} {n : ℤ}
    (h : HasMultiplicity q p u n) : HasMultiplicity q p (rotateTriangle u) n := by
  classical
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  have hle : ∀ z ∈ Z, ‖z‖ ≤ 1 := fun z hz => (hcr z hz).1.le
  have h3 : ∀ z ∈ Z, vertexShiftFun (vertexShiftFun (vertexShiftFun z)) = z := fun z hz =>
    vertexShiftFun_iterate_three (hle z hz)
  refine ⟨Z.image fun z => vertexShiftFun (vertexShiftFun z), fun z => ε (vertexShiftFun z),
    fun z hz => ?_, fun z₀ hz₀ => ?_, ?_⟩
  · rw [diskExtension_rotateTriangle u hz, hZ _ (mapsTo_vertexShiftFun hz), Finset.mem_image]
    refine ⟨fun h1 => ⟨_, h1, vertexShiftFun_iterate_three (mem_closedBall_zero_iff.1 hz)⟩, ?_⟩
    rintro ⟨z', hz', rfl⟩
    rwa [h3 z' hz']
  · obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz₀
    obtain ⟨hlt, huniq, r, L, hr0, hrc, hev, hd, hε, hdet⟩ := hcr z' hz'
    set z₀ := vertexShiftFun (vertexShiftFun z') with hz₀def
    have hlt₀ : ‖z₀‖ < 1 := norm_vertexShiftFun_lt (norm_vertexShiftFun_lt hlt)
    have hz₀' : vertexShiftFun z₀ = z' := h3 z' hz'
    have hder := hasDerivAt_vertexShiftFun hlt₀.le
    set κ : ℂ := 4 / (1 - 2 * I - I * z₀) ^ 2
    have hκ : κ ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ (vertexShift_den_ne_zero hlt₀.le))
    set M : ℂ →L[ℝ] ℂ := κ • (1 : ℂ →L[ℝ] ℂ) with hM
    have hfd : HasFDerivAt vertexShiftFun M z₀ := hder.complexToReal_fderiv
    have hext : ∀ᶠ z in 𝓝 z₀, diskExtension (rotateTriangle u) z =
        diskExtension u (vertexShiftFun z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt₀)] with z hz
      exact diskExtension_rotateTriangle u (ball_subset_closedBall hz)
    refine ⟨hlt₀, ?_, r ∘ vertexShiftFun, L.comp M, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      rw [hext.self_of_nhds, hz₀'] at hp'
      exact huniq p' hp'
    · rw [Function.comp_apply, hz₀', hr0]
    · exact hrc.comp_of_eq hfd.continuousAt hz₀'
    · have hev' : ∀ᶠ z in 𝓝 z₀, ∃ p', q p' = diskExtension u (vertexShiftFun z) ∧
          ∃ k, p' k = r (vertexShiftFun z) :=
        Filter.Tendsto.eventually (f := vertexShiftFun)
          (hfd.continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 hz₀'))) hev
      filter_upwards [hev', hext] with z hz hzx
      rw [hzx]
      exact hz
    · exact (hz₀'.symm ▸ hd).comp z₀ hfd
    · beta_reduce
      rw [hz₀']
      exact hε
    · have hdet2 : M.det = Complex.normSq κ := by
        rw [hM]
        simp only [ContinuousLinearMap.det]
        rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
          Complex.normSq_apply]
      have hdet3 : (L.comp M).det = L.det * M.det := by
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
          LinearMap.det_comp]
      beta_reduce
      rw [hz₀', hdet3, hdet2, ← mul_assoc]
      exact mul_pos hdet (Complex.normSq_pos.2 hκ)
  · rw [Finset.sum_image fun a ha b hb hab => by
      rw [← h3 a ha, ← h3 b hb]
      exact congrArg vertexShiftFun hab]
    exact Finset.sum_congr rfl fun z hz => by rw [h3 z hz]

end FloerAnalysis
