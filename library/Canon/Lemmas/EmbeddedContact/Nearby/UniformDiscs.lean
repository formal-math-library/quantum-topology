/-
Coordinate discs of one size on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.LocalSolution

/-!
# Coordinate discs of one size

On a punctured surface with a vector field without zeros that is standard at the ends, every point
is the centre of a coordinate disc of one size, with one bound for the field.

## Main results

* `EmbeddedContact.exists_forall_isCoordinate_ball`: coordinate discs of one size.
-/

universe u

open Complex FarFloer.Taubes Filter Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ}

/-- The point `z` is the centre of a coordinate disc of the size `ρ` with the bound `K`. -/
private def IsCentre (v : Parametrisation M) (Y : v.Domain → ℂ) (ρ K : ℝ) (z : v.Domain) : Prop :=
  ∃ (Ψ : ℂ → v.Domain) (b : ℂ → ℂ), IsCoordinate v Y Ψ b (ball 0 ρ) ∧ Ψ 0 = z ∧
    InjOn Ψ (ball 0 ρ) ∧ ∀ ζ ∈ ball (0 : ℂ) ρ, ‖b ζ‖ ≤ K ∧ ‖(b ζ)⁻¹‖ ≤ K ∧ ‖fderiv ℝ b ζ‖ ≤ K

/-- Smaller discs and larger bounds. -/
private theorem IsCentre.mono {ρ ρ' K K' : ℝ} {z : v.Domain} (h : IsCentre v Y ρ K z)
    (hρ : ρ' ≤ ρ) (hK : K ≤ K') : IsCentre v Y ρ' K' z := by
  obtain ⟨Ψ, b, h1, h2, h3, h4⟩ := h
  have h0 : ball (0 : ℂ) ρ' ⊆ ball 0 ρ := ball_subset_ball hρ
  exact ⟨Ψ, b, h1.mono isOpen_ball h0, h2, h3.mono h0, fun ζ hζ =>
    ⟨(h4 ζ (h0 hζ)).1.trans hK, (h4 ζ (h0 hζ)).2.1.trans hK, (h4 ζ (h0 hζ)).2.2.trans hK⟩⟩

/-- A disc in a coordinate. -/
private theorem isCentre_of_ball {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ}
    (h : IsCoordinate v Y Ψ b Ω) {w : ℂ} {ρ K : ℝ} (hw : ball w ρ ⊆ Ω) (hi : InjOn Ψ (ball w ρ))
    (hK : ∀ ζ ∈ ball w ρ, ‖b ζ‖ ≤ K ∧ ‖(b ζ)⁻¹‖ ≤ K ∧ ‖fderiv ℝ b ζ‖ ≤ K) :
    IsCentre v Y ρ K (Ψ w) := by
  have h0 : MapsTo (fun ζ => w + ζ) (ball 0 ρ) (ball w ρ) := fun ζ hζ => by simpa using hζ
  have h1 (ζ : ℂ) : deriv (fun ζ => w + ζ) ζ = 1 := by simp
  refine ⟨Ψ ∘ fun ζ => w + ζ, fun ζ => b (w + ζ), (h.comp isOpen_ball (E := fun ζ => w + ζ)
    (by fun_prop) (fun ζ _ => by simp) fun ζ hζ => hw (h0 hζ)).congr fun ζ _ => by simp,
    by simp, fun ζ hζ ζ' hζ' e => add_left_cancel (hi (h0 hζ) (h0 hζ') e), fun ζ hζ => ?_⟩
  rw [fderiv_comp_add_left]
  exact hK _ (h0 hζ)

/-- Points near a given point are centres. -/
private theorem exists_forall_isCentre [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hY : IsSurfaceField v σ l Y) (z₀ : v.Domain) :
    ∃ U ∈ 𝓝 z₀, ∃ ρ K : ℝ, 0 < ρ ∧ ∀ z ∈ U, z ∈ v.interior → IsCentre v Y ρ K z := by
  by_cases hz₀ : z₀ ∈ v.interior
  · have h := isCoordinate_chart hY z₀
    set b := fun w => (conj (fieldInChart v Y z₀ w))⁻¹ with hb
    set Ω := (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior with hΩ
    have h0 : chartAt ℂ z₀ z₀ ∈ Ω := ⟨mem_chart_target ℂ z₀, by simpa using hz₀⟩
    have h1 : ContinuousOn (fun w => ‖b w‖ + ‖(b w)⁻¹‖ + ‖fderiv ℝ b w‖) Ω :=
      (h.contDiffOn.continuousOn.norm.add (h.contDiffOn.continuousOn.inv₀
        fun w hw => h.ne_zero hw).norm).add
          (h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen (by simp)).norm
    obtain ⟨K, hK⟩ := exists_gt (‖b (chartAt ℂ z₀ z₀)‖ + ‖(b (chartAt ℂ z₀ z₀))⁻¹‖ +
      ‖fderiv ℝ b (chartAt ℂ z₀ z₀)‖)
    obtain ⟨ρ, hρ, h2⟩ := eventually_nhds_iff_ball.1 ((h.isOpen.eventually_mem h0).and
      ((h1.continuousAt (h.isOpen.mem_nhds h0)).eventually_lt_const hK))
    refine ⟨(chartAt ℂ z₀).source ∩ chartAt ℂ z₀ ⁻¹' ball (chartAt ℂ z₀ z₀) (ρ / 2),
      ((chartAt ℂ z₀).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ z₀, mem_ball_self (half_pos hρ)⟩, ρ / 2, K, half_pos hρ,
      fun z hz _ => ?_⟩
    have h3 : ball (chartAt ℂ z₀ z) (ρ / 2) ⊆ ball (chartAt ℂ z₀ z₀) ρ :=
      ball_subset_ball' (by linarith [mem_ball.1 hz.2])
    have h4 := isCentre_of_ball h (w := chartAt ℂ z₀ z) (ρ := ρ / 2) (K := K)
      (fun w hw => (h2 w (h3 hw)).1)
      ((chartAt ℂ z₀).symm.injOn.mono fun w hw => (h2 w (h3 hw)).1.1) fun w hw => by
        have h4 := (h2 w (h3 hw)).2
        have h5 := norm_nonneg (b w)
        have h6 := norm_nonneg (b w)⁻¹
        have h7 := norm_nonneg (fderiv ℝ b w)
        exact ⟨by linarith, by linarith, by linarith⟩
    rwa [(chartAt ℂ z₀).left_inv hz.1] at h4
  · have hp : z₀ ∈ v.punctures := by
      by_contra h
      exact hz₀ h
    obtain ⟨R₀, hR₀⟩ := exists_endMap (σ z₀) (p := z₀) (P := fun _ => True) (by simp)
    obtain ⟨R₁, h, -⟩ := exists_isCoordinate_end hY hp (P := fun _ => True) (by simp)
    obtain ⟨R, hR, hR'⟩ : ∃ R, R₀ ≤ R ∧ R₁ ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
    refine ⟨{z | z ≠ z₀ → z ∈ (chartAt ℂ z₀).source ∧
      R + 1 < σ z₀ * (endCoordinate v z₀ (σ z₀) z).re}, ?_, 1 / 2, 1 + 2 * Real.pi * |l z₀|,
      by norm_num, fun z hz hzi => ?_⟩
    · have h1 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ (chartAt ℂ z₀).source :=
        nhdsWithin_le_nhds ((chartAt ℂ z₀).open_source.mem_nhds (mem_chart_source ℂ z₀))
      exact eventually_nhdsWithin_iff.1
        (h1.and ((tendsto_re_endCoordinate z₀ (σ z₀)).eventually_gt_atTop (R + 1)))
    have hzz : z ≠ z₀ := fun h => hz₀ (h ▸ hzi)
    obtain ⟨h1, h2⟩ := hz hzz
    have hs : |((σ z₀ : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (σ z₀).isUnit, Int.cast_one]
    have h3 (w : ℂ) (hw : w ∈ ball (endCoordinate v z₀ (σ z₀) z) (1 / 2)) :
        R < σ z₀ * w.re := by
      have h3 := (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hw)
      have h4 : |(σ z₀ : ℝ) * w.re - σ z₀ * (endCoordinate v z₀ (σ z₀) z).re| < 1 / 2 := by
        rwa [← mul_sub, abs_mul, hs, one_mul, ← sub_re]
      linarith [(abs_lt.1 h4).1]
    have h4 := isCentre_of_ball h (w := endCoordinate v z₀ (σ z₀) z) (ρ := 1 / 2)
      (K := 1 + 2 * Real.pi * |l z₀|) (fun w hw => hR'.trans_lt (h3 w hw)) (fun w hw w' hw' e => ?_)
      fun w _ => ?_
    · rwa [endMap_endCoordinate (σ z₀) h1 hzz] at h4
    · obtain ⟨n, hn⟩ := exists_endCoordinate_endMap (hR₀ w (hR.trans_lt (h3 w hw))).1
      obtain ⟨n', hn'⟩ := exists_endCoordinate_endMap (hR₀ w' (hR.trans_lt (h3 w' hw'))).1
      rw [e, hn'] at hn
      have h5 : w - w' = ((n - n' : ℤ) : ℂ) * I := by
        push_cast
        linear_combination -hn
      have h6 : ‖w - w'‖ < 1 := by
        have h6 := dist_triangle_right w w' (endCoordinate v z₀ (σ z₀) z)
        rw [dist_eq_norm] at h6
        linarith [mem_ball.1 hw, mem_ball.1 hw']
      have h7 : n - n' = 0 := by
        rw [h5, norm_mul, norm_I, mul_one, norm_intCast] at h6
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
      rw [h7, Int.cast_zero, zero_mul, sub_eq_zero] at h5
      exact h5
    · have h5 : 0 ≤ 2 * Real.pi * ((|l z₀| : ℤ) : ℝ) := by positivity
      rw [norm_inv, norm_turn, inv_one]
      refine ⟨by linarith, by linarith, (norm_fderiv_le_of_lip' ℝ h5
        (.of_forall fun w' => (norm_turn_sub_le (l z₀) _ _).trans ?_)).trans (by linarith)⟩
      rw [← sub_im]
      exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) h5

variable [CompactSpace v.Domain] [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]

/-- **Coordinate discs of one size.** -/
theorem exists_forall_isCoordinate_ball (hY : IsSurfaceField v σ l Y) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ z ∈ v.interior,
      ∃ (Ψ : ℂ → v.Domain) (b : ℂ → ℂ), IsCoordinate v Y Ψ b (ball 0 ρ) ∧ Ψ 0 = z ∧
        InjOn Ψ (ball 0 ρ) ∧
          ∀ ζ ∈ ball (0 : ℂ) ρ, ‖b ζ‖ ≤ K ∧ ‖(b ζ)⁻¹‖ ≤ K ∧ ‖fderiv ℝ b ζ‖ ≤ K := by
  have key : ∃ ρ K : ℝ, 0 < ρ ∧ ∀ z ∈ univ, z ∈ v.interior → IsCentre v Y ρ K z := by
    refine isCompact_univ.induction_on (p := fun s => ∃ ρ K : ℝ, 0 < ρ ∧ ∀ z ∈ s, z ∈ v.interior →
      IsCentre v Y ρ K z) ⟨1, 1, one_pos, by simp⟩ ?_ ?_ fun z₀ _ => ?_
    · rintro s t hst ⟨ρ, K, hρ, h⟩
      exact ⟨ρ, K, hρ, fun z hz => h z (hst hz)⟩
    · rintro s t ⟨ρ, K, hρ, h⟩ ⟨ρ', K', hρ', h'⟩
      exact ⟨min ρ ρ', max K K', lt_min hρ hρ', fun z hz hzi => hz.elim
        (fun hz => (h z hz hzi).mono (min_le_left _ _) (le_max_left _ _))
        fun hz => (h' z hz hzi).mono (min_le_right _ _) (le_max_right _ _)⟩
    · obtain ⟨U, hU, h⟩ := exists_forall_isCentre hY z₀
      exact ⟨U, nhdsWithin_le_nhds hU, h⟩
  obtain ⟨ρ, K, hρ, h⟩ := key
  exact ⟨ρ, K, hρ, fun z hz => h z (mem_univ z) hz⟩

end EmbeddedContact
