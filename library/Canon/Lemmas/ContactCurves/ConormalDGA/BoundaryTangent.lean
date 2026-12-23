/-
A differentiable path on the image of a knot moves along its tangent lines.
-/
import Canon.KnotContact.Conormal

/-!
# Paths on a knot

* `ContactCurves.ConormalDGA.eventually_small_parameter`: points of the knot near a given one
  have parameters near the given one.
* `ContactCurves.ConormalDGA.inner_deriv_eq_zero`: the velocity of a path on the knot is
  orthogonal to the vectors orthogonal to the tangent of the knot.
-/

open Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

/-- Points of the knot near `K 0 σ` have parameters near `σ`. -/
theorem eventually_small_parameter (K : SpaceKnot) (σ : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ q in 𝓝[range (K 0)] (K 0 σ), ∃ τ, |τ - σ| < e ∧ K 0 τ = q := by
  by_cases hπ : Real.pi < e
  · filter_upwards [self_mem_nhdsWithin] with q hq
    obtain ⟨τ, hτ, rfl⟩ := hq
    obtain ⟨τ', hτ', hτ''⟩ := (K.periodic 0).exists_mem_Ico (by positivity) τ (σ - Real.pi)
    exact ⟨τ', by rw [abs_lt]; constructor <;> linarith [hτ'.1, hτ'.2], hτ''.symm⟩
  push Not at hπ
  have hC : IsClosed (K 0 '' Icc (σ + e) (σ + 2 * Real.pi - e)) :=
    (isCompact_Icc.image (K.contDiff 0).continuous).isClosed
  have hn : K 0 σ ∉ K 0 '' Icc (σ + e) (σ + 2 * Real.pi - e) := by
    rintro ⟨τ, hτ, h⟩
    obtain ⟨-, k, hk⟩ := K.injective h
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have h0 : (0 : ℝ) < k := by
      by_contra h'
      push Not at h'
      nlinarith [hτ.1]
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (0 : ℤ) < k from by exact_mod_cast h0)
    nlinarith [hτ.2]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds hn)]
    with q hq hq'
  obtain ⟨τ, rfl⟩ := hq
  obtain ⟨τ', hτ', hτ''⟩ := (K.periodic 0).exists_mem_Ico (by positivity) τ (σ - e)
  refine ⟨τ', ?_, hτ''.symm⟩
  by_cases h : τ' < σ + e
  · rcases hτ'.1.eq_or_lt with h' | h'
    · refine absurd ⟨τ' + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩ hq'
      rw [K.periodic 0 τ', hτ'']
    · rw [abs_lt]
      constructor <;> linarith
  · exact absurd ⟨τ', ⟨not_lt.1 h, by linarith [hτ'.2]⟩, hτ''.symm⟩ hq'

/-- A path on the knot moves orthogonally to each vector orthogonal to the tangent of the knot. -/
theorem inner_deriv_eq_zero (K : SpaceKnot) {σ : ℝ} {p : Space}
    (hp : ⟪p, deriv (K 0) σ⟫ = 0) {γ : ℝ → Space} {γ' : Space} {s : ℝ} (hs : γ s = K 0 σ)
    (hγ : HasDerivAt γ γ' s) (hrange : ∀ᶠ h in 𝓝 s, γ h ∈ range (K 0)) : ⟪p, γ'⟫ = 0 := by
  set v := deriv (K 0) σ
  have hK : HasDerivAt (K 0) v σ := ((K.contDiff 0).differentiable (by simp) σ).hasDerivAt
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (K.deriv_ne_zero 0 σ)
  have hψ : HasDerivAt (fun τ => ⟪p, K 0 τ⟫) 0 σ := by
    simpa [Function.comp_def, hp] using (innerSL ℝ p).hasFDerivAt.comp_hasDerivAt σ hK
  have hsmall : (fun h => ⟪p, γ h⟫ - ⟪p, γ s⟫) =o[𝓝 s] fun h => γ h - γ s := by
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    have h1 := (hasDerivAt_iff_isLittleO.1 hψ).def (mul_pos hη (half_pos hv))
    have h2 := (hasDerivAt_iff_isLittleO.1 hK).def (half_pos hv)
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    have hsmallσ := (eventually_small_parameter K σ he)
    rw [← hs] at hsmallσ
    have ht : Tendsto γ (𝓝 s) (𝓝[range (K 0)] (γ s)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt, hrange⟩
    filter_upwards [ht.eventually hsmallσ] with h ⟨τ, hτ, hq⟩
    obtain ⟨ha, hb⟩ := hball (y := τ) (by rwa [Real.dist_eq])
    simp only [smul_zero, sub_zero] at ha
    rw [← hq, hs]
    have hlow : ‖v‖ / 2 * ‖τ - σ‖ ≤ ‖K 0 τ - K 0 σ‖ := by
      have hr := norm_sub_norm_le ((τ - σ) • v) (K 0 τ - K 0 σ)
      rw [norm_sub_rev (K 0 τ - K 0 σ) ((τ - σ) • v)] at hb
      rw [norm_smul] at hr
      nlinarith [hb]
    nlinarith [ha, hη.le]
  have hbig := hsmall.trans_isBigO hγ.isBigO_sub
  have hzero : HasDerivAt (fun h => ⟪p, γ h⟫) 0 s := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using hbig
  exact (((innerSL ℝ p).hasFDerivAt.comp_hasDerivAt s hγ).unique hzero)

end ContactCurves.ConormalDGA

end
