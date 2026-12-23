/-
An orientation-preserving homeomorphism onto a lens space and a diffeomorphism with equal
exponents.
-/
import Canon.Knot.DoublyPrimitive.Proofs.OrientedClass

/-!
# A diffeomorphism with the exponents of a homeomorphism

A homeomorphism of closed three-manifolds is homotopic to a diffeomorphism, which then preserves
the orientations that the homeomorphism preserves and gives every loop the same exponent in a
lens space.

## Main results

* `FloerLinks.Greene.exists_diffeomorph_hasExponent`.
-/

open Metric Set Topology
open scoped Manifold ContDiff Real

noncomputable section

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

namespace FloerLinks.Greene

open Manifold3

/-- **An orientation-preserving homeomorphism onto a lens space gives a diffeomorphism which
preserves orientation and gives every loop the same exponent.** -/
theorem exists_diffeomorph_hasExponent {p : ℕ} (hp : 0 < p) {q : ℤ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}
    {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → L}
    (hf : IsLensSpaceProjection (𝓡 3) p q f) {h : M ≃ₜ L} (hh : oM.HomeomorphPreserves oL h) :
    ∃ D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ L, oM.Preserves oL D ∧
      ∀ γ : ℝ → M, Continuous γ → γ (2 * π) = γ 0 → ∀ a : ℤ,
        HasExponent f p q (fun t => h (γ t)) a → HasExponent f p q (fun t => D (γ t)) a := by
  have : T2Space L := hf.t2Space hp
  have := hf.compactSpace
  have := hf.connectedSpace
  have : T2Space M := h.symm.t2Space
  have : CompactSpace M := h.symm.compactSpace
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  obtain ⟨Φ, -, hΦ⟩ := SmoothUniqueness.exists_diffeomorph_eqOn_homotopic
    h isClosed_empty (empty_subset _)
  refine ⟨Φ, (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves Φ).2
    (hh.of_homotopic (m := 2) one_le_two hΦ.symm), fun γ hγ hper a ha => ?_⟩
  have hfib := hf.eq_iff_exists_zpow
  obtain ⟨b, hb⟩ := exists_hasExponent hf.isQuotientMap hp (hf.isCoprime hp) hfib
    (γ := fun t => Φ (γ t)) (Φ.continuous.comp hγ) (congrArg Φ hper)
  obtain ⟨F⟩ := hΦ
  have e0 : (fun t => F (0, γ t)) = fun t => Φ (γ t) := funext fun t => F.apply_zero _
  have e1 : (fun t => F (1, γ t)) = fun t => h (γ t) := funext fun t => F.apply_one _
  refine hb.congr (HasExponent.modEq_of_homotopy hf.isQuotientMap hp (hf.isCoprime hp) hfib
    (fun x => F (x.1, γ x.2)) (F.continuous.comp
      (continuous_fst.prodMk (hγ.comp continuous_snd)))
    (fun s => by simp only [hper]) ?_ ?_)
  · rwa [e0]
  · rwa [e1]

end FloerLinks.Greene

end
