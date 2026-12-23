/-
Smoothings made equal near the circle.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.BarNatan.EmbeddedLocal.PlanarIsotopy
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarShear
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Wall

/-!
# Smoothings made equal near the circle

Near the circle a smoothing consists of short strands, one for each of its end points, on which the
angle is a function of the radius.  A flow that rotates the circles about the origin makes two
smoothings with the same end points equal there.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_isDiscIsotopy_collar`: the isotopy.
-/

open Set Metric Function Manifold Topology BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
  ComparisonTheorems.WehrliEmbedded
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The flow of a field that is tangent to the circles about the origin and vanishes on the unit
circle is an isotopy of the disc. -/
theorem exists_isDiscIsotopy_rotation {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (h1 : ∀ z, ‖z‖ = 1 → a z = 0) :
    ∃ Θ, IsDiscIsotopy Θ ∧ (∀ t z, ‖Θ t z‖ = ‖z‖) ∧
      ∀ γ : ℝ → ℂ, (∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ ≤ 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (a (γ s) • (Complex.I * γ s)) s) → Θ 1 (γ 0) = γ 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  set X : ℂ → ℂ := fun z => (b z * a z) • (Complex.I * z)
  have hX : ContDiff ℝ ∞ X := (b.contDiff.mul ha).smul (contDiff_const.mul contDiff_id)
  have hXc : HasCompactSupport X := (b.hasCompactSupport.mul_right).smul_right
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hX hXc
  obtain ⟨K, C, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hX.of_le (by simp)) hXc
  refine ⟨Θ, ⟨⟨hΘ, h0, ⟨fun t => Θ (-t), hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd),
    fun t z => ⟨(hadd _ _ _).symm.trans (by rw [neg_add_cancel, h0]),
      (hadd _ _ _).symm.trans (by rw [add_neg_cancel, h0])⟩⟩, tsupport X, hXc, subset_univ _,
    fun t z hz => hfix t z (image_eq_zero_of_notMem_tsupport hz)⟩, fun t z hz => hfix t z ?_⟩,
    fun t z => ?_, fun γ hγ hγd => ?_⟩
  · simp only [X, h1 z hz, mul_zero, zero_smul]
  · have h2 : ∀ s, HasDerivAt (fun s => ‖Θ s z‖ ^ 2) 0 s := fun s => by
      have h3 : inner ℝ (Θ s z) (Complex.I * Θ s z) = 0 := by simp [Complex.inner, mul_comm]
      refine (hd s z).norm_sq.congr_deriv ?_
      rw [inner_smul_right, h3, mul_zero, mul_zero]
    have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv)
      t 0
    rw [h0] at h3
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  · have h2 := ODE_solution_unique (v := fun _ => X) (a := 0) (b := 1) (f := fun s => Θ s (γ 0))
      (g := γ) (fun _ => hK) (fun s _ => (hd s _).continuousAt.continuousWithinAt)
      (fun s _ => (hd s _).hasDerivWithinAt)
      (fun s hs => (hγd s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) (h0 _)
    · exact h2 ⟨zero_le_one, le_rfl⟩
    · have h3 := Ico_subset_Icc_self hs
      have h4 := (hγd s h3).hasDerivWithinAt (s := Ici s)
      have h5 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hγ s h3))
      simpa only [X, h5, one_mul] using h4

/-- **Two smoothings with the same end points are made equal near the circle** by an isotopy of the
disc. -/
theorem exists_isDiscIsotopy_collar {B S S' : Set ℂ} (hS : IsSmoothing B S)
    (hS' : IsSmoothing B S') :
    ∃ (Θ : ℝ → ℂ → ℂ) (ρ : ℝ), IsDiscIsotopy Θ ∧ ρ < 1 ∧
      Θ 1 '' S \ closedBall 0 ρ = S' \ closedBall 0 ρ := by
  obtain ⟨hBf, -, hsub, -, hB⟩ := id hS
  have hBn : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  obtain ⟨ε, hε, hangle⟩ := exists_angle hBf hBn
  obtain ⟨δ₁, f, hδ₁, hδ₁1, hf, hf1, hfb, hfC⟩ :=
    exists_wall_graphs (isCobordism_curtain hS) (half_pos hε)
  obtain ⟨δ₂, f', hδ₂, hδ₂1, hf', hf1', hfb', hfC'⟩ :=
    exists_wall_graphs (isCobordism_curtain hS') (half_pos hε)
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt hδ₁1
  have hr₁ : ∀ {r : ℝ}, r ∈ Icc (1 - δ) 1 → r ∈ Icc (1 - δ₁) 1 := fun {r} hr =>
    ⟨by linarith [hr.1, min_le_left δ₁ δ₂], hr.2⟩
  have hr₂ : ∀ {r : ℝ}, r ∈ Icc (1 - δ) 1 → r ∈ Icc (1 - δ₂) 1 := fun {r} hr =>
    ⟨by linarith [hr.1, min_le_right δ₁ δ₂], hr.2⟩
  let χ : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 - δ)) / (δ / 2))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ0 : ∀ r, r ≤ 1 - δ → χ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 : ∀ r, 1 - δ / 2 ≤ r → χ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδ)).2 (by linarith))
  obtain ⟨a, ha, -, -, ha0, has⟩ := hangle δ (fun p x => χ x.1 * (f' p (x.1, 0) - f p (x.1, 0))) hδ1
    (fun p hp => (hχ.comp contDiff_fst).mul
      (((hf' p hp).comp (contDiff_fst.prodMk contDiff_const)).sub
        ((hf p hp).comp (contDiff_fst.prodMk contDiff_const))))
    (fun p _ r t hr => by simp only [hχ0 r hr, zero_mul]) fun p hp r hr t ht => by
      have h1 := hfb p hp r (hr₁ hr) 0 hI
      have h2 := hfb' p hp r (hr₂ hr) 0 hI
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
      exact (abs_sub _ _).trans (by linarith)
  obtain ⟨Θ, hΘ, hn, hΘγ⟩ := exists_isDiscIsotopy_rotation (a := fun z => a (z, 0))
    (ha.comp (contDiff_id.prodMk contDiff_const)) fun z hz => ha0 _ fun p hp => by
      simp only [hz, hf1 p hp 0 hI, hf1' p hp 0 hI, sub_self, mul_zero]
  -- the strands
  have key : ∀ p ∈ B, ∀ r ∈ Icc (1 - δ / 2) 1,
      Θ 1 (r * (p * Complex.exp (f p (r, 0) * Complex.I))) =
        r * (p * Complex.exp (f' p (r, 0) * Complex.I)) := fun p hp r hr => by
    have hr' : r ∈ Icc (1 - δ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hr0 : 0 ≤ r := by linarith [hr'.1]
    let w : ℝ → ℝ := fun s => f p (r, 0) + s * (f' p (r, 0) - f p (r, 0))
    have hw : ∀ s, HasDerivAt w (f' p (r, 0) - f p (r, 0)) s := fun s =>
      (((hasDerivAt_id s).mul_const _).const_add _).congr_deriv (one_mul _)
    have h1 := hΘγ (fun s => r * (p * Complex.exp (w s * Complex.I))) (fun s _ => by
      rw [norm_mul, norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr0]
      exact hr.2) fun s hs => by
        have h2 : |w s| ≤ ε := by
          have h3 : w s ∈ Ioo (-(ε / 2)) (ε / 2) :=
            (convex_Ioo _ _).add_smul_sub_mem (abs_lt.1 (hfb p hp r (hr₁ hr') 0 hI))
              (abs_lt.1 (hfb' p hp r (hr₂ hr') 0 hI)) hs
          exact (abs_lt.2 h3).le.trans (by linarith)
        rw [has p hp r hr' 0 _ h2]
        refine ((((hw s).ofReal_comp.mul_const Complex.I).cexp.const_mul p).const_mul
          (r : ℂ)).congr_deriv ?_
        simp only [hχ1 r hr.1, one_mul, Complex.real_smul]
        ring
    simpa [w] using h1
  refine ⟨Θ, 1 - δ / 2, hΘ, by linarith, ?_⟩
  -- points near the circle
  have hpt : ∀ z : ℂ, 1 - δ / 2 < ‖z‖ → ‖z‖ ≤ 1 → ∃ r ∈ Icc (1 - δ / 2) 1, ∃ w : ℂ,
      ‖w‖ = 1 ∧ z = r * w := fun z h h' => by
    have hz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    exact ⟨‖z‖, ⟨h.le, h'⟩, z / ‖z‖, by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)], by field_simp⟩
  have hu : ∀ p ∈ B, ∀ u : ℝ, ‖p * Complex.exp (u * Complex.I)‖ = 1 := fun p hp u => by
    rw [norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hδδ : ∀ {r : ℝ}, r ∈ Icc (1 - δ / 2) 1 → r ∈ Icc (1 - δ) 1 := fun hr =>
    ⟨by linarith [hr.1], hr.2⟩
  ext z
  rw [mem_sdiff, mem_sdiff, mem_closedBall_zero_iff, not_le]
  refine and_congr_left fun hz => ⟨?_, fun hzS => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hn] at hz
    obtain ⟨r, hr, w, hw, rfl⟩ := hpt x hz (mem_closedBall_zero_iff.1 (hsub hx))
    obtain ⟨p, hp, rfl⟩ := (hfC r (hr₁ (hδδ hr)) 0 hI w hw).1 ⟨hx, hI⟩
    rw [key p hp r hr]
    exact ((hfC' r (hr₂ (hδδ hr)) 0 hI _ (hu p hp _)).2 ⟨p, hp, rfl⟩).1
  · obtain ⟨r, hr, w, hw, rfl⟩ := hpt z hz (mem_closedBall_zero_iff.1 (hS'.2.2.1 hzS))
    obtain ⟨p, hp, rfl⟩ := (hfC' r (hr₂ (hδδ hr)) 0 hI w hw).1 ⟨hzS, hI⟩
    exact ⟨_, ((hfC r (hr₁ (hδδ hr)) 0 hI _ (hu p hp _)).2 ⟨p, hp, rfl⟩).1, key p hp r hr⟩

end RefinedNotions.EmbeddedLocal
