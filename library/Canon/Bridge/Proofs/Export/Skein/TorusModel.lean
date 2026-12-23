/-
A closed oriented surface of genus one and the standard torus.
-/
import Canon.Bridge.Proofs.Surface.ModelOther
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.TorusCentre
import Canon.Bridge.Proofs.TuraevViro.ToriDimension
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The torus as the model of genus one

The older theorem carries a closed oriented surface of genus one to its torus; the two torus
orientations differ at most by a sign, which exchanging the factors absorbs.

## Main results

* `Export.exists_diffeomorph_torusOrientation`
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Export

/-- Any orientation of the connected torus is the image of the older one under a self-map. -/
theorem exists_torus_selfDiffeomorph
    (o' : Canon.ManifoldOrientation ((𝓡 1).prod (𝓡 1)) Canon.Torus) :
    ∃ g : Canon.Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Canon.Torus,
      Canon.IsOrientationPreserving Canon.Skein.Torus.orientation o' g := by
  let e : Canon.Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Canon.Torus :=
    Diffeomorph.refl _ _ _
  have hb : ∀ z, Function.Bijective
      (Canon.differential ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) e z) := fun z =>
    (e.mfderivToContinuousLinearEquiv (by simp) z).bijective
  have main : ∀ o'', Canon.PreservesOrientationAt Canon.Skein.Torus.orientation o'' e 1 →
      Canon.IsOrientationPreserving Canon.Skein.Torus.orientation o'' e := fun o'' h y =>
    Canon.PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => e.contMDiff.contMDiffAt.of_le (by simp)) (fun z _ => hb z) (mem_univ 1) h
      (mem_univ y)
  rcases Canon.preservesOrientationAt_or_neg (o := Canon.Skein.Torus.orientation) (o' := o')
    (hb 1) with h | h
  · exact ⟨e, main _ h⟩
  · refine ⟨Canon.Skein.Torus.swapCircles.trans e, ?_⟩
    have h' : Canon.IsOrientationPreserving (-Canon.Skein.Torus.orientation) o' e := fun z =>
      Canon.preservesOrientationAt_neg_left_iff.2 (main _ h z)
    have hs : Canon.IsOrientationPreserving Canon.Skein.Torus.orientation
        (-Canon.Skein.Torus.orientation) Canon.Skein.Torus.swapCircles := fun z =>
      Canon.preservesOrientationAt_neg_left_iff.1
        (Canon.Skein.Torus.isOrientationPreserving_swapCircles z)
    exact h'.comp hs (e.mdifferentiable (by simp))
      (Canon.Skein.Torus.swapCircles.mdifferentiable (by simp))

/-- An oriented surface of genus one without boundary is the standard torus by an orientation
preserving diffeomorphism. -/
theorem exists_diffeomorph_torusOrientation {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    (Sg : Surface.ClosedOriented S 1) :
    ∃ d : S ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle),
      Sg.orientation.Preserves Surface.torusOrientation d := by
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  obtain ⟨d, hd⟩ := Canon.QuantumRep.exists_diffeomorph_torus hT
  obtain ⟨g, hg⟩ := exists_torus_selfDiffeomorph Surface.torusOrientation.toOther
  refine ⟨Φ.trans (d.trans g), ?_⟩
  rw [← Manifold.Orientation.preserves_toOther_iff]
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_ofOther] at hΦ
  exact (hg.comp hd (g.mdifferentiable (by simp)) (d.mdifferentiable (by simp))).comp hΦ
    ((d.trans g).mdifferentiable (by simp)) (Φ.mdifferentiable (by simp))

end Export
