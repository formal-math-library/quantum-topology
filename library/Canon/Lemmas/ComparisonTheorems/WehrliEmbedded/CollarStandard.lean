/-
The standard collar of a cobordism in the solid cylinder.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarShear
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.WallVertical

/-!
# The standard collar of a cobordism

A cobordism which is vertical near the two discs becomes radial near the side wall when the circles
about the axis are rotated by suitable angles.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_standardCollar`: the map that does it.
-/

open Set Metric BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- **The standard collar of a cobordism.**  Let `C` be a cobordism that is vertical near the two
discs.  There is a smooth map `Ψ` of the solid cylinder onto itself, with bijective differentials,
which keeps the radii and the levels, such that the preimage of `C` is vertical near the two discs
and consists near the side wall of the radial strips over the end points of the curves. -/
theorem exists_standardCollar {B T₀ T₁ : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism B T₀ T₁ C)
    (hv : IsVertical C) :
    ∃ (Ψ : ℂ × ℝ → ℂ × ℝ) (ε : ℝ), 0 < ε ∧ ε < 1 ∧ ContDiff ℝ ∞ Ψ ∧
      BijOn Ψ solidCylinder solidCylinder ∧ (∀ q, ‖(Ψ q).1‖ = ‖q.1‖ ∧ (Ψ q).2 = q.2) ∧
      (∀ q ∈ solidCylinder, Function.Bijective (fderiv ℝ Ψ q)) ∧
      (∀ (z : ℂ) (t : ℝ), ‖z‖ ≤ 1 →
        (0 ≤ t → t ≤ ε → (Ψ (z, t) ∈ C ↔ Ψ (z, 0) ∈ C)) ∧
          (1 - ε ≤ t → t ≤ 1 → (Ψ (z, t) ∈ C ↔ Ψ (z, 1) ∈ C))) ∧
      ∀ (z : ℂ) (t : ℝ), 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → t ∈ Icc (0 : ℝ) 1 →
        (Ψ (z, t) ∈ C ↔ z / ‖z‖ ∈ B) := by
  obtain ⟨hBf, -, -, -, hB⟩ := id hC.1
  have hBn : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  obtain ⟨ε₀, hε₀, hangle⟩ := exists_angle hBf hBn
  obtain ⟨δ, f, hδ, hδ1, hf, -, hfb, ⟨η, hη, hfη⟩, hfC⟩ :=
    exists_wall_graphs_of_isVertical hC hv hε₀
  obtain ⟨θ, hθ, hvC⟩ := id hv
  let χ : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 - δ)) / (δ / 2))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ1 : ∀ r, 1 - δ / 2 ≤ r → χ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδ)).2 (by linarith))
  let g : ℂ → ℝ × ℝ → ℝ := fun p x => χ x.1 * f p x
  have hg0 : ∀ p r t, r ≤ 1 - δ → g p (r, t) = 0 := fun p r t hr => by
    have h1 : χ r = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp only [g, h1, zero_mul]
  obtain ⟨a, ha, hslow, hat, -, has⟩ := hangle δ g hδ1
    (fun p hp => (hχ.comp contDiff_fst).mul (hf p hp)) (fun p _ r t hr => hg0 p r t hr)
    fun p hp r hr t ht => by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
        (hfb p hp r hr t ht).le
  set ε : ℝ := min (min (η / 2) (θ / 2)) (min (δ / 2) (1 / 2)) with hε
  have hεη : ε ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεθ : ε ≤ θ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεδ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε0 : 0 < ε :=
    lt_min (lt_min (half_pos hη) (half_pos hθ)) (lt_min (half_pos hδ) one_half_pos)
  refine ⟨rotate a, ε, hε0, by linarith, contDiff_rotate ha, bijOn_rotate hslow,
    fun q => ⟨norm_rotate a q, rfl⟩, fun q hq => bijective_fderiv_rotate ha hslow hq,
    fun z t hz => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩, fun z t hz hz1 ht => ?_⟩
  · have h2 : a (z, t) = a (z, 0) := hat z t 0 fun p hp => by
      rcases le_total ‖z‖ (1 - δ) with h3 | h3
      · rw [hg0 p _ _ h3, hg0 p _ _ h3]
      · simp only [g, (hfη p hp ‖z‖ ⟨h3, hz⟩).1 t h0 (by linarith)]
    simp only [rotate, h2]
    exact (hvC _ t).1 h0 (by linarith)
  · have h2 : a (z, t) = a (z, 1) := hat z t 1 fun p hp => by
      rcases le_total ‖z‖ (1 - δ) with h3 | h3
      · rw [hg0 p _ _ h3, hg0 p _ _ h3]
      · simp only [g, (hfη p hp ‖z‖ ⟨h3, hz⟩).2 t (by linarith) h1]
    simp only [rotate, h2]
    exact (hvC _ t).2 (by linarith) h1
  · have hr : ‖z‖ ∈ Icc (1 - δ) 1 := ⟨by linarith, hz1⟩
    have hz0 : 0 < ‖z‖ := by linarith
    have hz0' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz0.ne'
    -- the radial strips
    have key : ∀ p ∈ B, rotate a (‖z‖ * p, t) =
        (‖z‖ * (p * Complex.exp (f p (‖z‖, t) * Complex.I)), t) := fun p hp => by
      have h1 := has p hp ‖z‖ hr t 0 (by rw [abs_zero]; exact hε₀.le)
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1
      simp only [rotate, h1, g, hχ1 ‖z‖ (by linarith), one_mul, mul_assoc]
    have hmem : ∀ p ∈ B, rotate a (‖z‖ * p, t) ∈ C := fun p hp => by
      rw [key p hp]
      refine (hfC ‖z‖ hr t ht _ ?_).2 ⟨p, hp, rfl⟩
      rw [norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, one_mul]
    constructor
    · intro h
      have h1 : (‖z‖ : ℂ) * ((rotate a (z, t)).1 / ‖z‖) = (rotate a (z, t)).1 :=
        mul_div_cancel₀ _ hz0'
      obtain ⟨p, hp, h2⟩ := (hfC ‖z‖ hr t ht ((rotate a (z, t)).1 / ‖z‖) (by
        rw [norm_div, norm_rotate, Complex.norm_real, norm_norm, div_self hz0.ne'])).1 (by
          rwa [h1])
      have h3 : rotate a (z, t) = rotate a (‖z‖ * p, t) := by
        rw [key p hp, ← h2, h1]
        rfl
      have h4 := (bijOn_rotate hslow).injOn ⟨mem_closedBall_zero_iff.2 hz1, ht⟩
        ⟨mem_closedBall_zero_iff.2 (by
          rw [norm_mul, Complex.norm_real, norm_norm, hBn p hp, mul_one]
          exact hz1), ht⟩ h3
      have h5 : z / ‖z‖ = p := by
        rw [div_eq_iff hz0', mul_comm]
        exact (Prod.mk.inj h4).1
      rwa [h5]
    · intro h
      have h1 := hmem _ h
      rwa [mul_div_cancel₀ _ hz0'] at h1

end ComparisonTheorems.WehrliEmbedded
