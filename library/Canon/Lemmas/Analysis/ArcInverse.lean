/-
A smooth embedded arc in a finite-dimensional real normed space has a smooth left inverse.
-/
import Mathlib.Analysis.Normed.Module.HahnBanach
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# A smooth embedded arc has a smooth left inverse

A smooth curve `c : ℝ → E` into a finite-dimensional real normed space that is injective on
`[0, 1]` with nonvanishing velocity there admits a smooth function `σ : E → ℝ` with
`σ (c t) = t` for all `t ∈ [0, 1]` (`ArcInverse.exists_contDiff_leftInverse`).  So two smooth
parametrisations of one embedded arc differ by the smooth change of parameter `σ ∘ c'`.

Near a point `c t₀` a left inverse is `ψ ∘ l`, where `l` is a linear functional that does not
vanish on the velocity at `t₀` and `ψ` is a local inverse of `l ∘ c`
(`ArcInverse.exists_local_leftInverse`).  The condition `σ (c t) = t` is convex in the value of
`σ` at each point, so these local left inverses are glued by a smooth partition of unity.
-/

open scoped ContDiff Topology

namespace ArcInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near a point `c t₀` of a smooth arc that is injective on `[0, 1]`, with `t₀ ∈ [0, 1]` and
nonzero velocity at `t₀`, there is a function that is smooth on a neighbourhood `U` of `c t₀`
and sends `c t` to `t` for every `t ∈ [0, 1]` with `c t ∈ U`. -/
theorem exists_local_leftInverse {c : ℝ → E} (hc : ContDiff ℝ ∞ c)
    (hinj : Set.InjOn c (Set.Icc 0 1)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hd : deriv c t₀ ≠ 0) :
    ∃ U ∈ 𝓝 (c t₀), ∃ σ : E → ℝ, ContDiffOn ℝ ∞ σ U ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∈ U → σ (c t) = t := by
  obtain ⟨l, -, hl⟩ := exists_dual_vector ℝ (deriv c t₀) (norm_ne_zero_iff.2 hd)
  have hg : ContDiff ℝ ∞ fun t => l (c t) := l.contDiff.comp hc
  have hderiv : deriv (fun t => l (c t)) t₀ = l (deriv c t₀) :=
    (l.hasFDerivAt.comp_hasDerivAt t₀ (hc.differentiable (by simp) t₀).hasDerivAt).deriv
  have hne : deriv (fun t => l (c t)) t₀ ≠ 0 := by
    rw [hderiv, hl]
    simpa using hd
  obtain ⟨ε, hε, V, hV, ψ, hψ, hinv⟩ :=
    IsotopyExtension.exists_local_inverse_of_deriv_ne_zero hg hne
  have hK : IsClosed (c '' (Set.Icc 0 1 \ Metric.ball t₀ ε)) :=
    ((isCompact_Icc.diff Metric.isOpen_ball).image hc.continuous).isClosed
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∉ c '' (Set.Icc 0 1 \ Metric.ball t₀ ε) →
      |t - t₀| < ε := by
    intro t ht hnot
    by_contra hlt
    exact hnot ⟨t, ⟨ht, by rwa [Metric.mem_ball, Real.dist_eq]⟩, rfl⟩
  refine ⟨l ⁻¹' V ∩ (c '' (Set.Icc 0 1 \ Metric.ball t₀ ε))ᶜ, ?_, fun x => ψ (l x), ?_, ?_⟩
  · refine ((hV.preimage l.continuous).inter hK.isOpen_compl).mem_nhds ⟨?_, ?_⟩
    · exact (hinv t₀ (by simpa using hε)).1
    · rintro ⟨τ, ⟨hτ, hτball⟩, hτc⟩
      rw [hinj hτ ht₀ hτc] at hτball
      exact hτball (Metric.mem_ball_self hε)
  · exact hψ.comp l.contDiff.contDiffOn fun x hx => hx.1
  · intro t ht htU
    exact (hinv t (hmem t ht htU.2)).2

/-- A smooth curve that is injective on `[0, 1]` and has nonvanishing velocity there has a smooth
left inverse: a smooth real function on the space whose value at `c t` is `t` for all
`t ∈ [0, 1]`. -/
theorem exists_contDiff_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {c : ℝ → E} (hc : ContDiff ℝ ∞ c) (hinj : Set.InjOn c (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv c t ≠ 0) :
    ∃ σ : E → ℝ, ContDiff ℝ ∞ σ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, σ (c t) = t := by
  have hT : ∀ y : E, Convex ℝ {s : ℝ | ∀ τ ∈ Set.Icc (0 : ℝ) 1, c τ = y → s = τ} := by
    intro y s₁ h₁ s₂ h₂ a b _ _ hab τ hτ hy
    rw [h₁ τ hτ hy, h₂ τ hτ hy, ← add_smul, hab, one_smul]
  obtain ⟨σ, hσ, hσc⟩ := IsotopyExtension.exists_contDiff_forall_mem_convex_of_local hT
    (fun x => by
      by_cases hx : x ∈ c '' Set.Icc 0 1
      · obtain ⟨t₀, ht₀, rfl⟩ := hx
        obtain ⟨U, hU, σ, hσ, hσc⟩ := exists_local_leftInverse hc hinj ht₀ (hd t₀ ht₀)
        refine ⟨U, hU, σ, hσ, fun y hy τ hτ hτy => ?_⟩
        subst hτy
        exact hσc τ hτ hy
      · exact ⟨(c '' Set.Icc 0 1)ᶜ,
          ((isCompact_Icc.image hc.continuous).isClosed.isOpen_compl).mem_nhds hx,
          fun _ => 0, contDiffOn_const, fun y hy τ hτ hτy => absurd ⟨τ, hτ, hτy⟩ hy⟩)
  exact ⟨σ, hσ, fun t ht => hσc (c t) t ht rfl⟩

end ArcInverse
