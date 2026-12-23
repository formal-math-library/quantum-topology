/-
Existence of the relative first Chern number.
-/
import Canon.Lemmas.EmbeddedContact.ChernNumber
import Canon.Lemmas.EmbeddedContact.ZeroCount.Generic

/-!
# Existence of the relative first Chern number

A smooth field in the contact planes gives a section along each surface that it frames at the ends.
Changed in a compact set, this section has finitely many zeros, all transverse.

## Main results

* `EmbeddedContact.existsUnique_hasRelativeChernNumber`: a framed surface has exactly one relative
  first Chern number.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The relative first Chern number exists and is unique**: a surface framed by a smooth field in
the contact planes has exactly one. -/
theorem existsUnique_hasRelativeChernNumber [T2Space M] (hα : Manifold3.IsContactForm o α)
    {ψ : (x : M) → TangentSpace (𝓡 3) x} {u : Parametrisation M}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hu : IsFramedSurface α ψ u) :
    ∃! c, HasRelativeChernNumber α ψ u c := by
  have ⟨_, _, _, hus, _⟩ := hu
  obtain ⟨K, hKu, hK, hψK⟩ := hu.exists_isCompact
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (u.map z).2) u.interior :=
    contMDiff_snd.comp_contMDiffOn hus
  obtain ⟨s, Z, hs, L, hLu, hL, hsL⟩ := exists_isTransverseSection (f := fun z => (u.map z).2)
    (s := fun z => ψ (u.map z).2) hα Parametrisation.isOpen_compl_punctures (fun z hz =>
      ⟨(hψ.comp_contMDiffOn hf).contMDiffAt (Parametrisation.isOpen_compl_punctures.mem_nhds hz),
        (GaugeAnalysis.covector_apply _ _).trans (hψα _)⟩) hK hKu hψK
  refine existsUnique_of_exists_of_unique ⟨_, hu, s, L, hL, hLu, fun z hz =>
    ContMDiffAt.contMDiffWithinAt (hs.smooth z hz), fun z hz => ?_, fun z hz => hsL z hz.2, Z, ?_,
    hs.zeroSign_ne_zero, rfl⟩ fun c c' h h' => h.eq hα h'
  · exact (GaugeAnalysis.covector_apply _ _).symm.trans (hs.apply_eq_zero z hz)
  · ext z
    exact hs.mem_iff z

end EmbeddedContact
