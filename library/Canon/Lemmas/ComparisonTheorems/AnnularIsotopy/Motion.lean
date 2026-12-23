/-
Isotopy extension for a motion of a compact curve that is given as a set.
-/
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# Motions of curves given as sets

`IsotopyExtension.exists_isAmbientIsotopyRel_of_family` moves a family of parametrised curves by an
ambient isotopy. Here the curve is a compact set `T`, and the point `p` of it is at the place
`Φ σ p` at the time `σ` between `0` and `1`. Near every point the moving set is covered by a smooth
family of curves.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_isAmbientIsotopyRel_of_motion`: the motion extends to an
  ambient isotopy relative to a closed set.
* `ComparisonTheorems.AnnularIsotopy.exists_isAmbientIsotopyRel_of_segments`: the case in which every
  point moves on a straight segment.
-/

open Set Function IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Isotopy extension for a motion of a set.** The points `p` of a compact set `T` move, from
`Φ 0 p = p` on, so that they are at different places at every time. Near `p` the moving set lies on
a smooth family `c` of curves, with the same parameter at all times. At every time the curve has
non-zero velocity at `p` and `p` is off the frontier of `B`, or `p` does not move at all and the
curve is transverse to the frontier there. Then an ambient isotopy relative to `B` carries every
point of `T` to its final position. -/
theorem exists_isAmbientIsotopyRel_of_motion [FiniteDimensional ℝ E] {B T : Set E}
    (hB : IsClosed B) (hT : IsCompact T) {Φ : ℝ → E → E} (h0 : ∀ p ∈ T, Φ 0 p = p)
    (hinj : ∀ σ ∈ Icc (0 : ℝ) 1, InjOn (Φ σ) T)
    (hloc : ∀ p ∈ T, ∃ c : ℝ → ℝ → E, ContDiff ℝ ∞ (fun q : ℝ × ℝ => c q.1 q.2) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, c σ 0 = Φ σ p) ∧
      (∀ ε > 0, ∀ᶠ q in 𝓝 p, q ∈ T → ∃ t, |t| < ε ∧ ∀ σ ∈ Icc (0 : ℝ) 1, c σ t = Φ σ q) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, (deriv (c σ) 0 ≠ 0 ∧ Φ σ p ∉ frontier B) ∨
        ((∀ σ' ∈ Icc (0 : ℝ) 1, Φ σ' p = p) ∧ ∃ ℓ : E →L[ℝ] ℝ, ℓ (deriv (c σ) 0) ≠ 0 ∧
          ∀ᶠ x in 𝓝 p, x ∈ frontier B → ℓ x = ℓ p)) :
    ∃ H : ℝ → E → E, IsAmbientIsotopyRel B H ∧ ∀ p ∈ T, H 1 p = Φ 1 p := by
  choose! c hc hc0 hcov hreg using hloc
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  -- at every time the position is continuous on the set
  have hΦ : ∀ σ ∈ Icc (0 : ℝ) 1, ContinuousOn (Φ σ) T := by
    intro σ hσ p hp
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcσ : Continuous (c p σ) := (hc p hp).continuous.comp (Continuous.prodMk_right σ)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hcσ.continuousAt (x := 0)) ε hε
    obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff.1 (hcov p hp δ hδ)
    refine ⟨δ', hδ', fun {q} hq hd => ?_⟩
    obtain ⟨t, ht, h2⟩ := hball' hd hq
    rw [← h2 σ hσ, ← hc0 p hp σ hσ]
    exact hball (by simpa [Real.dist_eq] using ht)
  let d : T → ℝ → ℝ → E := fun p s t => c p (τ s) t
  have hd0 : ∀ (p : T) s, d p s 0 = Φ (τ s) p := fun p s => hc0 p p.2 _ (hτI s)
  have hcompact : ∀ s, IsCompact (⋃ p : T, d p s '' {0}) := fun s => by
    have h : (⋃ p : T, d p s '' {0}) = Φ (τ s) '' T := by
      ext x
      simp only [image_singleton, mem_iUnion, mem_singleton_iff, hd0, Subtype.exists, mem_image]
      exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩⟩
    rw [h]
    exact hT.image_of_continuousOn (hΦ _ (hτI s))
  obtain ⟨H, hH, h1⟩ := exists_isAmbientIsotopyRel_of_family hB (fun _ : T => ({0} : Set ℝ)) d
    (fun p => (hc p p.2).comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)) hcompact
    (by
      rintro s p t₁ ht₁ ε hε
      obtain rfl : t₁ = 0 := ht₁
      obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 (hcov p p.2 ε hε)
      have hK : IsCompact (T \ N) := hT.diff hNo
      have hcl : IsClosed (Φ (τ s) '' (T \ N)) :=
        (hK.image_of_continuousOn ((hΦ _ (hτI s)).mono sdiff_subset)).isClosed
      refine ⟨(Φ (τ s) '' (T \ N))ᶜ, hcl.isOpen_compl.mem_nhds ?_, ?_⟩
      · rw [hd0]
        rintro ⟨q, ⟨hq, hqN⟩, h⟩
        exact hqN (hinj (τ s) (hτI s) hq p.2 h ▸ hpN)
      · rintro q t' ht' hq
        obtain rfl : t' = 0 := ht'
        rw [hd0] at hq
        have hqN : (q : E) ∈ N := by
          by_contra h
          exact hq ⟨q, ⟨q.2, h⟩, rfl⟩
        obtain ⟨t, ht, h1⟩ := hN q hqN q.2
        refine ⟨t, by simpa using ht, fun s' => ?_⟩
        rw [hd0]
        exact (h1 _ (hτI s')).symm)
    (by
      rintro s p t₁ ht₁
      obtain rfl : t₁ = 0 := ht₁
      rw [hd0]
      rcases hreg p p.2 (τ s) (hτI s) with h | ⟨hfix, ℓ, hℓ, hev⟩
      · exact Or.inl h
      · refine Or.inr ⟨ℓ, hℓ, ?_, fun s' => ?_⟩
        · rw [hfix _ (hτI s)]
          exact hev
        · rw [hd0, hfix _ (hτI s), hfix _ (hτI s')])
  refine ⟨H, hH, fun p hp => ?_⟩
  have h := h1 ⟨p, hp⟩ 0 rfl
  rw [hd0, hd0] at h
  simpa [τ, Real.smoothTransition.zero, Real.smoothTransition.one, h0 p hp] using h

/-- The velocity of a curve that moves on straight segments. -/
theorem deriv_add_smul_sub {γ η : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hη : ContDiff ℝ ∞ η) (σ t : ℝ) :
    deriv (fun u => γ u + σ • (η u - γ u)) t = deriv γ t + σ • (deriv η t - deriv γ t) := by
  have h1 := ((hγ.differentiable (by simp)) t).hasDerivAt
  have h2 := ((hη.differentiable (by simp)) t).hasDerivAt
  exact (h1.add ((h2.sub h1).const_smul σ)).deriv

/-- **Isotopy extension for a motion on straight segments.** Let `F p` be the final position of the
point `p` of a compact set `T`. At every time the points of `T` are at different places. Near `p`
the set `T` lies on a smooth curve `γ` and its final position, with the same parameter, on a smooth
curve `η`; at every time the moving curve has non-zero velocity at `p` and `p` is off the frontier
of `B`, or `p` is fixed and the moving curve is transverse to the frontier there. Then an ambient
isotopy relative to `B` carries every point of `T` to its final position. -/
theorem exists_isAmbientIsotopyRel_of_segments [FiniteDimensional ℝ E] {B T : Set E}
    (hB : IsClosed B) (hT : IsCompact T) {F : E → E}
    (hinj : ∀ σ ∈ Icc (0 : ℝ) 1, InjOn (fun p => p + σ • (F p - p)) T)
    (hloc : ∀ p ∈ T, ∃ γ η : ℝ → E, ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ η ∧ γ 0 = p ∧ η 0 = F p ∧
      (∀ ε > 0, ∀ᶠ q in 𝓝 p, q ∈ T → ∃ t, |t| < ε ∧ γ t = q ∧ η t = F q) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1,
        (deriv γ 0 + σ • (deriv η 0 - deriv γ 0) ≠ 0 ∧ p + σ • (F p - p) ∉ frontier B) ∨
        (F p = p ∧ ∃ ℓ : E →L[ℝ] ℝ, ℓ (deriv γ 0 + σ • (deriv η 0 - deriv γ 0)) ≠ 0 ∧
          ∀ᶠ x in 𝓝 p, x ∈ frontier B → ℓ x = ℓ p)) :
    ∃ H : ℝ → E → E, IsAmbientIsotopyRel B H ∧ ∀ p ∈ T, H 1 p = F p := by
  obtain ⟨H, hH, h⟩ := exists_isAmbientIsotopyRel_of_motion hB hT
    (Φ := fun σ p => p + σ • (F p - p)) (fun p _ => by simp) hinj (fun p hp => by
      obtain ⟨γ, η, hγ, hη, hγ0, hη0, hcov, hreg⟩ := hloc p hp
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.2 := hγ.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => η q.2 := hη.comp contDiff_snd
      refine ⟨fun σ t => γ t + σ • (η t - γ t), h1.add (contDiff_fst.smul (h2.sub h1)),
        fun σ _ => by simp only [hγ0, hη0], fun ε hε => ?_, fun σ hσ => ?_⟩
      · filter_upwards [hcov ε hε] with q hq hqT
        obtain ⟨t, ht, h3, h4⟩ := hq hqT
        exact ⟨t, ht, fun σ _ => by simp only [h3, h4]⟩
      · rw [deriv_add_smul_sub hγ hη]
        rcases hreg σ hσ with h | ⟨hF, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨fun σ' _ => by simp [hF], h⟩)
  exact ⟨H, hH, fun p hp => by rw [h p hp]; simp⟩

end ComparisonTheorems.AnnularIsotopy
