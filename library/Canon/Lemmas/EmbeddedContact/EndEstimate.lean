/-
Behaviour of a curve near its punctures, and functions on it that attain their maximum.
-/
import Canon.EmbeddedContact.Current

/-!
# Curves near their punctures

Near a positive puncture the height of a curve is large and near a negative one very small, and a
continuous function of the point is close to its values on the orbit there.  A continuous function
on the punctured surface that is smaller near every puncture than at some point attains its maximum.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.eventually_height`, `eventually_near_orbit`.
* `EmbeddedContact.Parametrisation.exists_forall_le`.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact.Parametrisation

variable {M : Type u} {v : Parametrisation M} {p : v.Domain}

/-- What holds on all small circles round a puncture holds near it, except at it. -/
theorem eventually_of_endPoint {P : v.Domain → Prop} (σ : ℤˣ)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ, P (v.endPoint p σ (r, t))) :
    ∀ᶠ z in 𝓝 p, z ≠ p → P z := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  set φ := chartAt ℂ p
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  filter_upwards [φ.open_source.mem_nhds hps,
    (φ.continuousAt hps).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)] with z hz hzd hzp
  set d := φ z - φ p with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 fun e => hzp (φ.injOn hz hps e)
  have hpt := hsub ⟨norm_pos_iff.2 hd0, by simpa [dist_eq_norm] using hzd⟩
    (-((σ : ℤ) : ℝ) * Complex.arg d / (2 * Real.pi))
  have he : v.endPoint p σ (‖d‖, -((σ : ℤ) : ℝ) * Complex.arg d / (2 * Real.pi)) = z := by
    show φ.symm (φ p + _) = z
    have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have e : -((σ : ℤ) : ℂ) * (2 * Real.pi * (-((σ : ℤ) : ℝ) * Complex.arg d / (2 * Real.pi)) : ℝ) =
        (Complex.arg d : ℂ) := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      push_cast
      have hσ' : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by exact_mod_cast hσ
      linear_combination (Complex.arg d : ℂ) * hσ'
    have : φ p + (‖d‖ : ℂ) * Complex.exp (-((σ : ℤ) : ℂ) *
        (2 * Real.pi * (-((σ : ℤ) : ℝ) * Complex.arg d / (2 * Real.pi)) : ℝ) * Complex.I) =
        φ z := by
      rw [e, Complex.norm_mul_exp_arg_mul_I, hd, add_sub_cancel]
    rw [this, φ.left_inv hz]
  rwa [he] at hpt

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {σ : ℤˣ}
  {C : Set M} {m : ℕ}

/-- The height tends to infinity with the sign of the end. -/
theorem IsEnd.eventually_height (h : v.IsEnd α p σ C m) (R : ℝ) :
    ∀ᶠ z in 𝓝 p, z ≠ p → R < ((σ : ℤ) : ℝ) * (v.map z).1 := by
  obtain ⟨-, -, -, -, -, -, ht, -⟩ := h
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (ht.eventually (eventually_gt_atTop R))
  exact eventually_of_endPoint σ
    (hP.mono fun r hr t => hPQ hr (show Q t from eventually_top.1 hQ t))

/-- A continuous function that vanishes on the orbit of an end is small near the end. -/
theorem IsEnd.eventually_near_orbit (h : v.IsEnd α p σ C m) {φ : M → ℝ} (hφ : Continuous φ)
    (h0 : ∀ x ∈ C, φ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 p, z ≠ p → |φ (v.map z).2| < ε := by
  obtain ⟨-, γ, T, c, -, hC, -, hW⟩ := h
  have hopen : IsOpen {q : M × M | |φ q.1 - φ q.2| < ε} :=
    isOpen_lt ((hφ.comp continuous_fst).sub (hφ.comp continuous_snd)).abs continuous_const
  have hdiag : {q : M × M | |φ q.1 - φ q.2| < ε} ∈ 𝓝ˢ (diagonal M) :=
    hopen.mem_nhdsSet.2 fun q (hq : q.1 = q.2) => by simp [hq, hε]
  refine eventually_of_endPoint σ ((hW _ hdiag).mono fun r hr t => ?_)
  have h' := hr t
  simp only [mem_ofPred_eq, h0 (γ (c + m * T * t)) (hC ▸ mem_range_self _), sub_zero] at h'
  exact h'

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A continuous function that is smaller near the punctures than at a point attains its
maximum. -/
theorem exists_forall_le [CompactSpace v.Domain] [T1Space v.Domain] {G : v.Domain → ℝ}
    (hG : ContinuousOn G v.interior) {z₁ : v.Domain} (hz₁ : z₁ ∈ v.interior)
    (hsmall : ∀ q ∈ v.punctures, ∀ᶠ z in 𝓝 q, z ≠ q → G z < G z₁) :
    ∃ z₀ ∈ v.interior, ∀ z ∈ v.interior, G z ≤ G z₀ := by
  have hO : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  set K := {z | z ∈ v.interior ∧ G z₁ ≤ G z}
  have hKc : IsClosed K := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun z hz => by
    by_cases hzi : z ∈ v.interior
    · have hlt : G z < G z₁ := lt_of_not_ge fun e => hz ⟨hzi, e⟩
      filter_upwards [(hG.continuousAt (hO.mem_nhds hzi)).preimage_mem_nhds (Iio_mem_nhds hlt)]
        with y hy hyK
      exact absurd hy (not_lt.2 hyK.2)
    · filter_upwards [hsmall z (not_not.1 hzi)] with y hy hyK
      exact absurd (hy fun e => hzi (e ▸ hyK.1)) (not_lt.2 hyK.2)
  obtain ⟨z₀, hz₀, hmax⟩ := hKc.isCompact.exists_isMaxOn ⟨z₁, hz₁, le_rfl⟩
    (hG.mono fun z hz => hz.1)
  refine ⟨z₀, hz₀.1, fun z hz => ?_⟩
  by_cases hle : G z₁ ≤ G z
  · exact hmax ⟨hz, hle⟩
  · exact (not_le.1 hle).le.trans (hmax ⟨hz₁, le_rfl⟩)

end EmbeddedContact.Parametrisation

end
