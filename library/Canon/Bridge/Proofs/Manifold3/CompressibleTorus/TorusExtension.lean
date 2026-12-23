/-
A homeomorphism of the torus that keeps the class of the meridian extends over the solid torus.
-/
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Extending a homeomorphism of the torus over the solid torus

A homeomorphism of the torus is isotopic to a diffeomorphism, so the extension theorem for
diffeomorphisms holds for homeomorphisms: the meridian only has to keep degree zero around the
core.  Hence a Dehn filling depends on the class of its slope alone.

## Main results

* `Manifold3.CompressibleTorus.exists_diffeomorph_isotopic_torus`
* `Manifold3.CompressibleTorus.exists_homeomorph_extension_of_degree_eq_zero`
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Set Metric Topology SolidTorusExtension

namespace Manifold3.CompressibleTorus

/-- A homeomorphism of the torus is isotopic to a diffeomorphism. -/
theorem exists_diffeomorph_isotopic_torus (g : Circle × Circle ≃ₜ Circle × Circle) :
    ∃ (h : (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
      (F : C(I × (Circle × Circle), Circle × Circle)),
      (∀ t, Function.Bijective fun x => F (t, x)) ∧ (∀ x, F (0, x) = h x) ∧
        ∀ x, F (1, x) = g x := by
  obtain ⟨e⟩ := Canon.exists_diffeomorph_surface_one
  obtain ⟨Φ, F, hF1, hF0, hFΦ⟩ := Canon.exists_diffeomorph_areIsotopic
    ((e.symm.toHomeomorph.trans g).trans e.toHomeomorph)
  refine ⟨(e.trans Φ).trans e.symm,
    ⟨fun p => e.symm (F (σ p.1, e p.2)).2, e.symm.continuous.comp (continuous_snd.comp
      (F.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (e.continuous.comp continuous_snd))))⟩, fun t => ?_, fun x => ?_, fun x => ?_⟩
  · refine e.symm.bijective.comp
      ⟨fun x y h => e.injective (congrArg Prod.snd (F.injective (Prod.ext
        ((hF1 (σ t, e x)).trans (hF1 (σ t, e y)).symm) h))), fun y => ?_⟩
    obtain ⟨⟨s, z⟩, hz⟩ := F.surjective (σ t, y)
    obtain ⟨x, rfl⟩ := e.surjective z
    obtain rfl : s = σ t := (hF1 (s, e x)).symm.trans (congrArg Prod.fst hz)
    exact ⟨x, congrArg Prod.snd hz⟩
  · simp [hFΦ]
  · simp [hF0]

/-- **A homeomorphism of the torus extends over the solid torus** as soon as the image of the
meridian has degree zero around the core. -/
theorem exists_homeomorph_extension_of_degree_eq_zero (g : Circle × Circle ≃ₜ Circle × Circle)
    (h0 : Circle.degree
      (ContinuousMap.snd.comp ((g : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst)) = 0) :
    ∃ τ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ u v : Circle,
      τ (circleToDisc u, v) = (circleToDisc (g (u, v)).1, (g (u, v)).2) := by
  obtain ⟨h, F, hbij, hF0, hF1⟩ := exists_diffeomorph_isotopic_torus g
  have hhom : (h.toHomeomorph : C(Circle × Circle, Circle × Circle)).Homotopic
      (g : C(Circle × Circle, Circle × Circle)) :=
    ⟨{ toContinuousMap := F, map_zero_left := hF0, map_one_left := hF1 }⟩
  have hdeg : Circle.degree (ContinuousMap.snd.comp
      ((h.toHomeomorph : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst)) = 0 := by
    rw [← h0]
    exact Circle.degree_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl _).comp (hhom.comp (.refl _)))
  obtain ⟨τ₁, hτ₁⟩ := exists_homeomorph_of_degree_eq_zero h.toHomeomorph h.contMDiff
    h.symm.contMDiff hdeg
  obtain ⟨τ₀, -, hτ₀⟩ := exists_homeomorph_of_isotopy (fun p => h.symm (F p))
    (h.symm.continuous.comp F.continuous)
    (fun t => h.symm.bijective.comp (hbij t)) (fun x => by simp [hF0])
  refine ⟨τ₀.trans τ₁, fun u v => ?_⟩
  rw [Homeomorph.trans_apply, hτ₀, hτ₁]
  simp [hF1]

end Manifold3.CompressibleTorus
