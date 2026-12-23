/-
Solutions of equations on a punctured surface that are near in `L²_1` are near with their
derivatives.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.CoordinateTerm
import Canon.Lemmas.EmbeddedContact.Nearby.UniformDiscs
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJet

/-!
# Solutions that are near in `L²_1`

On a punctured surface with a vector field `Y` without zeros we consider the equations
`df(Y) + i df(i Y) = R (z, f(z), df(Y), df(i Y))`.  The functions `R` depend only a little on the
derivatives.  Two solutions of class `L²_1` that are near in this norm are near at each point, with
their derivatives.

## Main results

* `EmbeddedContact.eLpNorm_turnJet_le`: square integrals in a coordinate.
* `EmbeddedContact.exists_forall_norm_fieldJet_sub_le`: solutions that are near.
-/

universe u

open Complex FarFloer.Taubes FloerAnalysis Filter MeasureTheory Metric Set
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)
  {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ}

/-- The square of a norm in `L²`. -/
private theorem eLpNorm_two_sq {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} (f : X → V) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

/-- Square integrals of jets in a coordinate. -/
theorem eLpNorm_turnJet_le (h : IsCoordinate v Y Ψ b Ω) (hΨ : InjOn Ψ Ω) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ ζ ∈ Ω, ‖b ζ‖ ≤ K ∧ ‖(b ζ)⁻¹‖ ≤ K) (J : v.Domain → ℂ × ℂ × ℂ) :
    eLpNorm (fun ζ => turnJet (conj (b ζ)) (J (Ψ ζ))) 2 (MeasureTheory.volume.restrict Ω) ≤
      ENNReal.ofReal ((1 + 2 * K) * K) *
        eLpNorm (fun z : surface v => J z) 2 (surfaceMetric hY).volume := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_two_sq, eLpNorm_two_sq]
  have h1 := h.setLIntegral_image hY h.isOpen.measurableSet subset_rfl hΨ fun z => ‖J z‖ₑ ^ 2
  have h2 (ζ : ℂ) (hζ : ζ ∈ Ω) : ‖turnJet (conj (b ζ)) (J (Ψ ζ))‖ₑ ^ 2 ≤
      ENNReal.ofReal ((1 + 2 * K) * K) ^ 2 * (‖b ζ‖ₑ ^ 2 * ‖J (Ψ ζ)‖ₑ ^ 2) := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left' ?_ 2
    obtain ⟨h3, h4⟩ := hb ζ hζ
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((norm_turnJet_le _ _).trans ?_)
    rw [RCLike.norm_conj]
    have h5 : 1 ≤ K * ‖b ζ‖ := by
      rw [norm_inv] at h4
      have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (b ζ))
      rwa [inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.ne_zero hζ))] at this
    calc (1 + 2 * ‖b ζ‖) * ‖J (Ψ ζ)‖ ≤ (1 + 2 * K) * ‖J (Ψ ζ)‖ := by gcongr
      _ ≤ (1 + 2 * K) * ‖J (Ψ ζ)‖ * (K * ‖b ζ‖) := le_mul_of_one_le_right (by positivity) h5
      _ = _ := by ring
  refine (setLIntegral_mono' h.isOpen.measurableSet h2).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), ← h1]
  gcongr
  exact Measure.restrict_le_self

/-- A Hölder continuous function with a small square integral is small. -/
theorem exists_forall_norm_le_of_eLpNorm_le {V : Type*} [NormedAddCommGroup V] (C : ℝ) {ρ κ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) : ∃ δ > 0, ∀ D : ℂ → V,
      (∀ ζ ∈ ball 0 ρ, ‖D 0 - D ζ‖ ≤ C * ‖ζ‖ ^ (1 / 3 : ℝ)) →
      eLpNorm D 2 (MeasureTheory.volume.restrict (ball 0 ρ)) ≤ ENNReal.ofReal δ → ‖D 0‖ ≤ κ := by
  obtain ⟨s, hs, hsρ, hsC⟩ := exists_forall_mul_rpow_le C hρ (half_pos hκ)
  set μ := (MeasureTheory.volume : Measure ℂ).restrict (ball 0 s)
  set A := eLpNorm (fun _ : ℂ => κ / 2) 2 μ with hA
  have hμ : μ univ = MeasureTheory.volume (ball (0 : ℂ) s) := by simp [μ]
  have hA' : A = ‖κ / 2‖ₑ * μ univ ^ (1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_const' _ two_ne_zero (by simp)
  have hA0 : A ≠ 0 := by
    rw [hA', hμ]
    exact mul_ne_zero (by simp [hκ.ne']) (ENNReal.rpow_pos (measure_ball_pos _ _ hs)
      measure_ball_lt_top.ne).ne'
  have hA1 : A ≠ ⊤ := by
    rw [hA', hμ]
    exact ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_nonneg (by simp) measure_ball_lt_top.ne)
  have hA2 := ENNReal.toReal_pos hA0 hA1
  refine ⟨A.toReal / 2, by positivity, fun D hD hDδ => ?_⟩
  by_contra! h
  have h1 : A ≤ eLpNorm D 2 μ := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    have h2 := hsC ‖ζ‖ ⟨norm_nonneg _, mem_ball_zero_iff.1 hζ⟩
    have h3 := hD ζ (ball_subset_ball hsρ hζ)
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [norm_le_norm_add_norm_sub' (D 0) (D ζ)]
  have h2 := h1.trans ((eLpNorm_mono_measure _
    (Measure.restrict_mono (ball_subset_ball hsρ) le_rfl)).trans hDδ)
  have h3 : ENNReal.ofReal A.toReal ≤ ENNReal.ofReal (A.toReal / 2) := by
    rwa [ENNReal.ofReal_toReal hA1]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  linarith

/-- **Solutions that are near in `L²_1` are near with their derivatives.** -/
theorem exists_forall_norm_fieldJet_sub_le [CompactSpace v.Domain] :
    ∃ ε > 0, ∀ K N : ℝ, ∀ κ > 0, ∃ δ > 0, ∀ (R : Fin 2 → v.Domain → ℂ × ℂ × ℂ → ℂ)
      (f : Fin 2 → v.Domain → ℂ) (k : Fin 2 → SobolevField hY),
      (∀ i, IsFullTerm v Y K ε (R i) ∧ (∀ z ∈ v.interior, ‖R i z 0‖ ≤ K) ∧
        IsTermSolution v Y (R i) (f i) ∧ ‖k i‖ ≤ N ∧
        ∀ᵐ z : surface v ∂(surfaceMetric hY).volume, weakJet hY (k i) z = fieldJet Y (f i) z) →
      ‖k 0 - k 1‖ ≤ δ → ∀ z ∈ v.interior, ‖fieldJet Y (f 0) z - fieldJet Y (f 1) z‖ ≤ κ := by
  obtain ⟨ρ, K₁, hρ, hd⟩ := exists_forall_isCoordinate_ball hY
  obtain ⟨ε, hε, h⟩ := exists_forall_norm_discJet_comp_le Y
  refine ⟨ε, hε, fun K N κ hκ => ?_⟩
  obtain ⟨C, hC, h⟩ := h K K₁ ρ hρ
  set A := 2 * ((1 + 2 * |K₁|) * |K₁|) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨δ, hδ, h'⟩ := exists_forall_norm_le_of_eLpNorm_le (V := ℂ × ℂ × ℂ)
    (2 * (C * (1 + A * |N|))) (by positivity : 0 < ρ / 4)
    (by positivity : 0 < κ / (1 + 2 * |K₁|))
  refine ⟨δ / (A + 1), by positivity, fun R f k hk hδk z hz => ?_⟩
  obtain ⟨Ψ, b, hΨ, rfl, hi, hb⟩ := hd z hz
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hb 0 h0).1
  have hN : 0 ≤ N := (norm_nonneg _).trans (hk 0).2.2.2.1
  rw [abs_of_nonneg hN, abs_of_nonneg hK₁] at h'
  rw [abs_of_nonneg hK₁] at hA
  have hb' (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) : ‖b ζ‖ ≤ K₁ ∧ ‖(b ζ)⁻¹‖ ≤ K₁ :=
    ⟨(hb ζ hζ).1, (hb ζ hζ).2.1⟩
  have hJ (i : Fin 2) (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) :
      discJet (f i ∘ Ψ) ζ = turnJet (conj (b ζ)) (fieldJet Y (f i) (Ψ ζ)) :=
    discJet_comp hΨ hζ (((hk i).2.2.1.contMDiffOn.contMDiffAt
      (isOpen_punctured.mem_nhds (hΨ.mem_interior hζ))).mdifferentiableAt (by simp))
  have hL (J : v.Domain → ℂ × ℂ × ℂ) (k : SobolevField hY)
      (hJk : weakJet hY k =ᵐ[(surfaceMetric hY).volume] fun z => J z) :
      eLpNorm (fun ζ => turnJet (conj (b ζ)) (J (Ψ ζ))) 2
        (MeasureTheory.volume.restrict (ball 0 ρ)) ≤ ENNReal.ofReal (A * ‖k‖) := by
    refine (eLpNorm_turnJet_le hY hΨ hi hK₁ hb' J).trans ?_
    rw [← eLpNorm_congr_ae hJk]
    refine (mul_le_mul_right (eLpNorm_weakJet_le_two_mul k) _).trans_eq ?_
    rw [show A * ‖k‖ = (1 + 2 * K₁) * K₁ * (2 * ‖k‖) by rw [hA]; ring,
      ENNReal.ofReal_mul (p := (1 + 2 * K₁) * K₁) (by positivity), ENNReal.ofReal_mul two_pos.le,
      ofReal_norm, ENNReal.ofReal_ofNat]
  have hD (i : Fin 2) := h hΨ hb (hk i).1 le_rfl (fun ζ hζ => (hk i).2.1 _ (hΨ.mem_interior hζ))
    (hk i).2.2.1 (N := A * N) (by positivity) (by
      refine ((eLpNorm_congr_ae ?_).trans_le (hL _ _ (hk i).2.2.2.2)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hk i).2.2.2.1 hA0))
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      exact hJ i ζ hζ)
  have h4 : ball (0 : ℂ) (ρ / 4) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have key := h' (fun ζ => discJet (f 0 ∘ Ψ) ζ - discJet (f 1 ∘ Ψ) ζ) (fun ζ hζ => ?_) ?_
  · rw [hJ 0 0 h0, hJ 1 0 h0, ← turnJet_sub] at key
    set q := fieldJet Y (f 0) (Ψ 0) - fieldJet Y (f 1) (Ψ 0)
    have k1 : q = turnJet (conj (b 0))⁻¹ (turnJet (conj (b 0)) q) := by
      rw [turnJet_turnJet, inv_mul_cancel₀ ((map_ne_zero conj).2 (hΨ.ne_zero h0)), turnJet_one]
    rw [k1]
    refine (norm_turnJet_le _ _).trans ?_
    rw [norm_inv, RCLike.norm_conj, ← norm_inv]
    calc _ ≤ (1 + 2 * K₁) * (κ / (1 + 2 * K₁)) := by
          gcongr
          exact (hb' 0 h0).2
      _ = κ := mul_div_cancel₀ _ (by positivity)
  · have k1 := (hD 0 0 (mem_ball_self (by positivity))).2 ζ hζ
    have k2 := (hD 1 0 (mem_ball_self (by positivity))).2 ζ hζ
    rw [zero_sub, norm_neg] at k1 k2
    have k3 : discJet (f 0 ∘ Ψ) 0 - discJet (f 1 ∘ Ψ) 0 -
        (discJet (f 0 ∘ Ψ) ζ - discJet (f 1 ∘ Ψ) ζ) =
        (discJet (f 0 ∘ Ψ) 0 - discJet (f 0 ∘ Ψ) ζ) -
          (discJet (f 1 ∘ Ψ) 0 - discJet (f 1 ∘ Ψ) ζ) := by abel
    rw [k3]
    exact (norm_sub_le _ _).trans (by linarith)
  · have k1 := hL (fun z => fieldJet Y (f 0) z - fieldJet Y (f 1) z) (k 0 - k 1) (by
      filter_upwards [weakJet_sub_ae (k 0) (k 1), (hk 0).2.2.2.2, (hk 1).2.2.2.2] with z h1 h2 h3
      rw [h1, h2, h3])
    refine ((eLpNorm_mono_measure _ (Measure.restrict_mono h4 le_rfl)).trans
      ((eLpNorm_congr_ae ?_).trans_le k1)).trans (ENNReal.ofReal_le_ofReal ?_)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      rw [hJ 0 ζ hζ, hJ 1 ζ hζ, turnJet_sub]
    · calc A * ‖k 0 - k 1‖ ≤ (A + 1) * (δ / (A + 1)) := by gcongr; linarith
        _ = δ := mul_div_cancel₀ _ (by positivity)

end EmbeddedContact
