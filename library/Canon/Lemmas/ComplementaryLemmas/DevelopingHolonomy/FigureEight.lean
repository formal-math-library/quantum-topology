/-
The regular shapes of the figure-eight triangulation develop with the geometric holonomy.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Holonomy
import Canon.Lemmas.FurtherNotions.RegularGluing.Structure

/-!
# The complete structure of the figure-eight triangulation

Six tetrahedra lie around each of the two edges.  So regular ideal tetrahedra give the space off the
cusp torus a complete hyperbolic structure of finite volume, and they develop with its holonomy.

## Main result

* `ComplementaryLemmas.DevelopingHolonomy.exists_isHolonomy_figureEight`
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealExamples Hyperbolic

namespace ComplementaryLemmas.DevelopingHolonomy

/-- Six tetrahedra lie around each edge of the figure-eight triangulation. -/
theorem isRegular_figureEight : FurtherNotions.RegularGluing.IsRegular figureEight where
  oriented := FigureEightCusp.isOrientedIdeal_figureEight
  six := by
    unfold FurtherNotions.RegularGluing.cross neighbourSide gluingPerm
    decide +kernel
  two := by
    unfold FurtherNotions.RegularGluing.cross neighbourSide gluingPerm
    decide +kernel
  three := by
    unfold FurtherNotions.RegularGluing.cross neighbourSide gluingPerm
    decide +kernel

/-- **The regular shapes develop with the geometric holonomy**, that of a complete hyperbolic
structure of finite volume. -/
theorem exists_isHolonomy_figureEight :
    ∃ (S : CompleteStructure ↥(⋃ h, figureEight.cuspTorus h)ᶜ)
      (x₀ : ↥(⋃ h, figureEight.cuspTorus h)ᶜ)
      (ρ : FundamentalGroup _ x₀.1 →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.volume < ⊤ ∧
        S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
        figureEight.HasDevelopingHolonomy (fun _ => FigureEightCusp.ω) ρ := by
  obtain ⟨S, G, hvol, hD⟩ := isRegular_figureEight.exists_isDevelopment false fun t => by
    cases t
    · exact ⟨_, .refl⟩
    · exact ⟨_, .step .refl 0⟩
  obtain ⟨x₀, ρ, hρ, hdev⟩ :=
    hD.exists_hasDevelopingHolonomy FigureEightCusp.isOrientedIdeal_figureEight.2
  exact ⟨S, x₀, ρ, hvol, hρ, hdev⟩

end ComplementaryLemmas.DevelopingHolonomy

end
