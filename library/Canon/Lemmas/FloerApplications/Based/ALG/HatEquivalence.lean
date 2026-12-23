/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence

/-!
# Equivalence of hat complexes, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff

namespace FarFloer.Based

open FloerAnalysis

open HeegaardFloer GridConcordance

variable {D D' D'' : BasedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
  {J'' : ℝ → ∀ x : SymmetricProductSpace D''.Surface D''.d,
    TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x}
  {z : Finset D.Surface} {z' : Finset D'.Surface} {z'' : Finset D''.Surface}

/-- Equivalence of hat complexes is symmetric. -/
theorem AreHatEquivalent.symm (h : AreHatEquivalent D J z D' J' z') : AreHatEquivalent D' J' z' D J
    z :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Levels have partners through a middle diagram. -/
theorem HasFilteredPartners.trans (h : HasFilteredPartners D J z D' J' z')
    (h' : HasFilteredPartners D' J' z' D'' J'' z'') :
    HasFilteredPartners D J z D'' J'' z'' := fun hD => ⟨(h' (h hD).1).1, (h hD).2.1, fun A hA => by
  obtain ⟨A', hA', e⟩ := (h hD).2.2 A hA
  obtain ⟨A'', hA'', e'⟩ := (h' (h hD).1).2.2 A' hA'
  exact ⟨A'', hA'', e.trans e'⟩⟩

/-- Equivalence of hat complexes is transitive. -/
theorem AreHatEquivalent.trans (h : AreHatEquivalent D J z D' J' z')
    (h' : AreHatEquivalent D' J' z' D'' J'' z'') :
    AreHatEquivalent D J z D'' J'' z'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩

end FarFloer.Based
