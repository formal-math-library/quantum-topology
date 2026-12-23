/-
The uniform bounds for the pairs in a long neck, with one radius.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckScale
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusBlend

/-!
# The range of the pairs in a neck

One radius `ε` serves all the estimates on the pairs of a neck whose sum keeps the distance two
from the periods: where a point is nearer than `ε` to the centre the blend is injective and close
to the identity, and otherwise the coordinate is bounded.  A neck of size `l` with a cut-off at
the radius `r` is in this range when `l / r` is small against `ε`.

## Main results

* `FloerAnalysis.PairBlend.IsPairRange`, `FloerAnalysis.PairBlend.exists_isPairRange`.
* `FloerAnalysis.PairBlend.IsPairScale`: a neck in the range.
-/

open Filter Topology Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.PairBlend

open FloerAnalysis.Stab FloerAnalysis.PairFunction

/-- A radius at which the estimates on the pairs hold, with a bound for the coordinate. -/
structure IsPairRange (B ε M : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < ε
  /-- It is at most a quarter. -/
  le_quarter : ε ≤ 1 / 4
  /-- The bound is not negative. -/
  bound_nonneg : 0 ≤ M
  /-- The blend is injective. -/
  injOn : ∀ (l : ℝ) (β : ℂ → ℝ), 0 < l → (∀ z, β z ∈ Icc (0 : ℝ) 1) →
    (∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ β z ∧ ‖fderiv ℝ β z‖ * ‖z‖ ≤ B) →
    InjOn (torusBlend l β)
      {q | q.1 ≠ 0 ∧ l ≤ ε * ‖q.1‖ ∧ centredLift q.2 ∈ offLattice torusPeriods 1}
  /-- It is close to the identity with its derivative. -/
  close : ∀ (l : ℝ) (β : ℂ → ℝ) (ζ e : ℂ), 0 < l → ζ ≠ 0 → l ≤ ε * ‖ζ‖ →
    e ∈ offLattice torusPeriods 1 → β ζ ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ β ζ →
    ‖fderiv ℝ β ζ‖ * ‖ζ‖ ≤ B →
    ‖(blend torusPeriods l β (ζ, e)).1 - ζ‖ ≤ l ∧
      ‖(blend torusPeriods l β (ζ, e)).2 - e‖ ≤ l / ‖ζ‖ ∧
      ∃ D : ℂ × ℂ →L[ℝ] ℂ × ℂ,
        HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (torusBlend l β)
          (ζ, centredProj e) (ContinuousLinearMap.id ℝ (ℂ × ℂ) + D) ∧
        HasFDerivAt (blend torusPeriods l β) (ContinuousLinearMap.id ℝ (ℂ × ℂ) + D) (ζ, e) ∧
        ∀ v, scaledNorm ‖ζ‖ (D v) ≤ 1 / 8 * scaledNorm ‖ζ‖ v
  /-- The remainder is analytic near the pole. -/
  analyticAt : ∀ s ∈ offLattice torusPeriods (1 / 2), ∀ η : ℂ, ‖η‖ ≤ ε →
    AnalyticAt ℂ (fun q : ℂ × ℂ => remainder torusPeriods q.1 q.2) (s, η)
  /-- The values of the coordinate on the pairs off the poles. -/
  values : ∀ (l r : ℝ), 0 < l → 0 < r → l / r ≤ ε → ∀ s ∈ offLattice torusPeriods 2,
    (∀ η, η ∈ offLattice torusPeriods (l / r) → η - s ∈ offLattice torusPeriods (l / r) →
      ‖(l : ℂ) * coordinate torusPeriods s η‖ ≤ r + M * l) ∧
    ∀ G : ℂ, ‖G‖ < r - M * l →
      ∃ η, η ∈ offLattice torusPeriods (l / r) ∧ η - s ∈ offLattice torusPeriods (l / r) ∧
        (l : ℂ) * coordinate torusPeriods s η = G

/-- **The range exists.** -/
theorem exists_isPairRange {B : ℝ} (hB : 0 ≤ B) : ∃ ε M : ℝ, IsPairRange B ε M := by
  obtain ⟨ε₁, hε₁, hinj⟩ := exists_torusBlend_injective (δ := 1) one_pos hB
  obtain ⟨ε₂, hε₂, K₂, hK₂, hclose⟩ := exists_blend_close (L := torusPeriods) one_pos hB
  obtain ⟨ε₃, hε₃, K₃, hK₃, hD⟩ := exists_torusBlend_close one_pos hB
  obtain ⟨ρ, hρ, -, -, C, -, hR⟩ :=
    exists_bound_remainder (L := torusPeriods) (δ := 1 / 2) (by norm_num)
  obtain ⟨ρ', hρ', M, hM, hval⟩ := exists_pair_values (L := torusPeriods) (δ := 2) two_pos
  set ε := min (min ε₁ (min ε₂ ε₃)) (min (min ρ ρ') (min (1 / 4) (1 / (8 * (K₂ + K₃ + 1)))))
    with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₁ (lt_min hε₂ hε₃))
    (lt_min (lt_min hρ hρ') (lt_min (by norm_num) (by positivity)))
  have h₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : ε ≤ ε₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : ε ≤ ε₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h₄ : ε ≤ ρ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₅ : ε ≤ ρ' := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₆ : ε ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₇ : ε * (8 * (K₂ + K₃ + 1)) ≤ 1 := by
    have := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) (a := ε)
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨ε, M, hε, h₆, hM, fun l β hl hβ hβd => (hinj l β hl hβ hβd).mono ?_,
    fun l β ζ e hl hζ hlζ he hβ hβd hβB => ?_, fun s hs η hη => (hR s hs η (hη.trans h₄)).1,
    fun l r hl hr hlr s hs => ?_⟩
  · exact fun q hq => ⟨hq.1, hq.2.1.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)), hq.2.2⟩
  · have hq : l / ‖ζ‖ ≤ ε := (div_le_iff₀ (norm_pos_iff.2 hζ)).2 hlζ
    have hq0 : 0 ≤ l / ‖ζ‖ := by positivity
    obtain ⟨ha, hb, -⟩ := hclose l β (ζ, e) hl hζ
      (hlζ.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) he hβ hβd hβB
    obtain ⟨D, hD₁, hD₂, hD₃⟩ := hD l β ζ e hl hζ
      (hlζ.trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))) he hβ hβd hβB
    refine ⟨ha.trans (mul_le_of_le_one_left hl.le ?_), hb, D, hD₁, hD₂,
      fun v => (hD₃ v).trans (mul_le_mul_of_nonneg_right ?_ (le_max_of_le_right (norm_nonneg _)))⟩
    · calc K₂ * (l / ‖ζ‖) ≤ K₂ * ε := by gcongr
        _ ≤ 1 := by nlinarith
    · calc K₃ * (l / ‖ζ‖) ≤ K₃ * ε := by gcongr
        _ ≤ 1 / 8 := by nlinarith
  · obtain ⟨hup, hon⟩ := hval l r hl hr (hlr.trans h₅) s hs
    refine ⟨hup, fun G hG => ?_⟩
    obtain ⟨η, ha, hb, hc, -⟩ := hon G hG
    exact ⟨η, ha, hb, hc⟩

/-- A neck of size `l` with a cut-off at the radius `r` that is in the range. -/
structure IsPairScale (B ε M l r : ℝ) (β : ℂ → ℝ) : Prop where
  /-- The range. -/
  range : IsPairRange B ε M
  /-- The size is positive. -/
  pos : 0 < l
  /-- The cut-off. -/
  cutoff : IsNeckCutoff β B r
  /-- The size is small against the radius. -/
  small : 4 * (ε⁻¹ + M + 1) * l ≤ r
  /-- The radius is small. -/
  le_eighth : r ≤ 1 / 8

namespace IsPairScale

variable {B ε M l r : ℝ} {β : ℂ → ℝ} (h : IsPairScale B ε M l r β)
include h

/-- The radius is positive. -/
theorem r_pos : 0 < r := h.cutoff.pos

/-- The quotient is small against the radius of the range. -/
theorem div_le : l / r ≤ ε / 4 := by
  have h1 : 4 * (ε⁻¹ * l) ≤ r := by nlinarith [h.small, h.pos, h.range.bound_nonneg]
  rw [div_le_iff₀ h.r_pos]
  have h2 : ε / 4 * (4 * (ε⁻¹ * l)) ≤ ε / 4 * r :=
    mul_le_mul_of_nonneg_left h1 (by linarith [h.range.pos])
  rwa [show ε / 4 * (4 * (ε⁻¹ * l)) = l by field_simp [h.range.pos.ne']] at h2

/-- The constants against the radius. -/
theorem add_mul_le : (ε⁻¹ + M + 1) * l ≤ r / 4 := by linarith [h.small]

/-- The size is small. -/
theorem lt_small : l < r / 4 := by
  have h1 : 4 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) h.range.pos]
    linarith [h.range.le_quarter]
  nlinarith [h.add_mul_le, h.pos, h.range.bound_nonneg]

/-- The bound of the cut-off at a point. -/
theorem differentiableAt_cutoff (z : ℂ) :
    DifferentiableAt ℝ β z ∧ ‖fderiv ℝ β z‖ * ‖z‖ ≤ B :=
  ⟨h.cutoff.contDiff.differentiable (by simp) z, h.cutoff.norm_fderiv_le z⟩

end IsPairScale

end FloerAnalysis.PairBlend
