/-
Isotopy extension for arcs that move inside a ball.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Isotopy extension for arcs moving inside a ball

A smooth family of embedded arcs in space, whose points outside a smaller concentric ball do not
move, is followed by a family of diffeomorphisms supported in the open ball.
-/

noncomputable section

open scoped ContDiff NNReal Topology
open Set Filter Function Metric

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An embedded arc has near each of its points only parameters near the given one. -/
lemma exists_nhds_forall_dist_lt {γ : ℝ → E} (hγ : Continuous γ) {a b : ℝ}
    (hinj : InjOn γ (Icc a b)) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (γ t₁), ∀ t ∈ Icc a b, γ t ∈ U → |t - t₁| < ε := by
  refine ⟨(γ '' (Icc a b \ ball t₁ ε))ᶜ, ?_, fun t ht hU => ?_⟩
  · refine ((isCompact_Icc.diff isOpen_ball).image hγ).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨t, ⟨ht, hne⟩, e⟩
    rw [hinj ht ht₁ e] at hne
    exact hne (mem_ball_self hε)
  · by_contra h
    exact hU ⟨t, ⟨ht, fun hb => h (by rwa [mem_ball, Real.dist_eq] at hb)⟩, rfl⟩

/-- **Isotopy extension for arcs.** A smooth family of regular embedded arcs, whose points at
distance at least `ρ` from the origin do not move, is followed by a family of diffeomorphisms
supported in the ball of every larger radius. -/
theorem exists_supportedFamily_of_arcs {c : ℝ → ℝ → E} (hc : ContDiff ℝ ∞ (uncurry c))
    {a b : ℝ} (hd : ∀ s, ∀ t ∈ Icc a b, deriv (c s) t ≠ 0)
    (hinj : ∀ s, InjOn (c s) (Icc a b)) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hstat : ∀ s s', ∀ t ∈ Icc a b, ρ ≤ ‖c s t‖ → c s' t = c s t) (u : ℝ) :
    ∃ Θ : ℝ → E → E, Manifold.IsSupportedFamily (ball 0 R) Θ ∧
      ∀ t ∈ Icc a b, Θ 1 (c 0 t) = c u t := by
  let Rel : ℝ → ℝ → Prop := fun s s' => ∃ Θ : ℝ → E → E,
    Manifold.IsSupportedFamily (ball 0 R) Θ ∧ ∀ t ∈ Icc a b, Θ 1 (c s t) = c s' t
  have hsymm : ∀ s s', Rel s s' → Rel s' s := by
    rintro s s' ⟨Θ, hΘ, h1⟩
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    exact ⟨Θ', hΘ', fun t ht => by rw [← h1 t ht, (hinv 1 _).1]⟩
  have htrans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'' := by
    rintro s s' s'' ⟨Θ₁, h₁, e₁⟩ ⟨Θ₂, h₂, e₂⟩
    exact ⟨_, h₂.comp h₁, fun t ht => by rw [e₁ t ht, e₂ t ht]⟩
  let χ : ContDiffBump (0 : E) := ⟨ρ, (ρ + R) / 2, hρ, by linarith⟩
  have hlocal : ∀ s₀, ∀ᶠ s' in 𝓝 s₀, Rel s₀ s' := by
    intro s₀
    have hcs : ContDiff ℝ ∞ (c s₀) := hc.comp (contDiff_const.prodMk contDiff_id)
    obtain ⟨g, hg, hg0, -, hgc, -, -⟩ := IsotopyExtension.exists_displacement_field (I := Unit)
      (∅ : Set E) (fun _ => Icc a b) (fun _ => c) s₀ (fun _ => hc)
      (by rw [iUnion_const]; exact isCompact_Icc.image hcs.continuous)
      (fun _ t₁ ht₁ ε hε => by
        obtain ⟨U, hU, hU'⟩ := exists_nhds_forall_dist_lt hcs.continuous (hinj s₀) ht₁ hε
        exact ⟨U, hU, fun _ t ht h => ⟨t, hU' t ht h, fun _ => rfl⟩⟩)
      (fun _ t₁ ht₁ => Or.inl ⟨hd s₀ t₁ ht₁, by simp⟩)
    set g' : ℝ × E → E := fun p => χ p.2 • g p with hg'
    have hg's : ContDiff ℝ ∞ g' := (χ.contDiff.comp contDiff_snd).smul hg
    have hout : ∀ s x, (ρ + R) / 2 ≤ ‖x‖ → g' (s, x) = 0 := fun s x hx => by
      simp [hg', χ.zero_of_le_dist (x := x) (by simpa [dist_eq_norm] using hx)]
    obtain ⟨δ, hδ, hsmall⟩ := IsotopyExtension.exists_forall_nnnorm_fderiv_le hg's
      (s₀ := s₀) (fun x => by simp [hg', hg0]) hout (η := 1 / 2) (by norm_num)
    filter_upwards [ball_mem_nhds s₀ hδ] with s' hs'
    rw [mem_ball, Real.dist_eq] at hs'
    obtain ⟨T, U, hT, hU, hUT, hTU, h0, h1, hfix⟩ := exists_isotopy_of_small
      (X := fun x => g' (s', x)) (hg's.comp (contDiff_const.prodMk contDiff_id)) (hsmall s' hs')
    refine ⟨T, ⟨hT, h0, ⟨U, hU, fun τ x => ⟨hUT τ x, hTU τ x⟩⟩, closedBall 0 ((ρ + R) / 2),
      isCompact_closedBall _ _, closedBall_subset_ball (by linarith), fun τ x hx => ?_⟩,
      fun t ht => ?_⟩
    · exact hfix τ x (hout s' x (le_of_lt (by simpa using hx)))
    · rw [h1]
      have he := hgc s' () t ht
      rcases le_or_gt ρ ‖c s₀ t‖ with h | h
      · simp [hg', he, hstat s₀ s' t ht h]
      · simp [hg', he, χ.one_of_mem_closedBall (x := c s₀ t) (by simpa using h.le)]
  have hopen : IsOpen {s | Rel 0 s} := isOpen_iff_mem_nhds.2 fun s₀ h₀ =>
    (hlocal s₀).mono fun s hs => htrans 0 s₀ s h₀ hs
  have hclosed : IsClosed {s | Rel 0 s} := by
    rw [← isOpen_compl_iff]
    exact isOpen_iff_mem_nhds.2 fun s₀ h₀ =>
      (hlocal s₀).mono fun s hs hcon => h₀ (htrans 0 s s₀ hcon (hsymm s₀ s hs))
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨(0 : ℝ), ⟨_, Manifold.IsSupportedFamily.refl _, fun _ _ => rfl⟩⟩
  exact (huniv ▸ mem_univ u : u ∈ {s | Rel 0 s})

end Canon
