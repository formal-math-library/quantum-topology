/-
Paths of almost complex structures to the structure of a tube exist.
-/
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Brane.Parameter
import Canon.Lemmas.BareCurves.Brane.TubeRadius
import Canon.Lemmas.BareCurves.Brane.Volume
import Canon.Lemmas.BareCurves.Path.PathVolume
import Canon.Lemmas.BareCurves.Path.PhasePath
import Canon.Lemmas.BareCurves.Path.TubeStructure
import Canon.Lemmas.BareCurves.TubePath

/-!
# The path to the structure of a tube

The path of almost complex structures in the cotangent bundle of three-space may end at the
structure of a tube around a knot, with scaled fibres.

## Main result

* `BareCurves.exists_isTubePath`: the path.
-/

open KnotContact Set

namespace BareCurves

/-- **There are paths to the structure of a tube.** -/
theorem exists_isTubePath : ∃ c > (0 : ℝ), ∀ {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space}
    {β r κ h A : ℝ}, IsConormalFrame K b g N N' → IsParameter K b φ K₁ β → (∀ t, ‖K 0 t‖ < r) →
    0 < h → 0 < κ → A * κ ≤ c * h → (∀ q ∈ knotConormal K b, 4 * h ≤ ‖q.2‖) →
      ∃ s δ J V, IsTubePath K b g N N' φ K₁ β r κ h A s δ J V := by
  obtain ⟨c, hc, hpath⟩ := exists_phasePath
  refine ⟨c, hc, fun {K K₁ b g φ N N' β r κ h A} hK hφ hr hh hκ hA hb => ?_⟩
  have hN := hφ.isSpaceFrame hK.toIsSpaceFrame
  obtain ⟨P, U, δ₁, hδ₁, rfl, -, -, hP, hP', hPz⟩ := exists_tubeStructure hN one_pos
  obtain ⟨δ₀, hδ₀, hrad⟩ := exists_isTubeRadius hN
  obtain ⟨-, -, -, -, -, -, -, -, hK₁⟩ := exists_tubePoint hN one_pos
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₀ hδ₁)
  obtain ⟨hδ₀, hδ₁⟩ := lt_min_iff.1 hδ'
  have hrad := hrad δ ⟨hδ, hδ₀⟩
  have hsub : tubeDomain δ ⊆ {z | z 0 ≠ 0 ∧ |(z 1).re| < δ₁ ∧ |(z 2).re| < δ₁} := fun z hz =>
    ⟨hz.1, hz.2.1.trans hδ₁, hz.2.2.trans hδ₁⟩
  have hU := image_mono (f := tubePoint K₁ (N ∘ φ) (N' ∘ φ) 1) hsub
  obtain ⟨R₀, hR₀⟩ := (Function.Periodic.compact_of_continuous (c := 2 * Real.pi)
    (f := fun t => 4 * β / ‖deriv (K₁ 0) t‖)
    (fun t => by simp only [Knot.Link.deriv_periodic_of_periodic (K₁.periodic 0) t]) (by positivity)
    (continuous_const.div ((K₁.contDiff 0).continuous_deriv (by simp)).norm fun t =>
      norm_ne_zero_iff.2 (K₁.deriv_ne_zero 0 t))).bddAbove
  obtain ⟨hLag, hrange, hclosed⟩ := isLagrangianEmbedding_phaseBrane hK
  obtain ⟨J, s, ε, K₀, C, V, hs, hε, hJ, hJσ, ⟨f, hf, hf0, hJf⟩, hJ0, hV, hJV, hKV, hK₀, -, hCV,
    hconf⟩ := hpath (K := K₁) (b := fun _ => β) (r := r) (R₀ := R₀) (P := P)
      (fun t => hφ.apply_eq t ▸ hr _) contDiff_const (fun _ => rfl) hh hκ hA
      (hφ.knotConormal_eq ▸ hb) (hrad.isOpen_image _ subset_rfl (isOpen_tubeDomain δ))
      (fun t => ⟨_, ⟨Complex.exp_ne_zero _, by simpa using hδ⟩, hK₁ t⟩) (hP.mono hU)
      fun q hq => hP' q (hU hq)
  obtain ⟨Ω₀, hΩ₀⟩ := exists_isRealVolumeForm_phaseBrane hK hf hf0
  rw [← funext hJf] at hΩ₀
  obtain ⟨Ω, -, hΩ⟩ := exists_isRealVolumeForm hJ hJσ (fun _ => hLag) hclosed hΩ₀
  rw [hφ.knotConormal_eq, ← hrange] at hconf
  exact ⟨s, δ, J, V, hJ, hJσ, ⟨Ω, hΩ⟩, hJ0, hs, hrad, hV, isTubeStructure_of_eq hs hrad rfl
    (fun z hz => hPz z (hsub hz).1 (hsub hz).2.1 (hsub hz).2.2) hJV,
    fun t y hy => hKV t y (hy.trans (hR₀ (mem_range_self t))), K₀, hK₀, ε, hε,
    fun t ht u J' hw hu hA p =>
      (hconf t ht u J' hw hu hA p).imp_right (And.imp_right fun h h1 => hCV (h h1))⟩

end BareCurves
