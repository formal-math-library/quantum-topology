/-
Progressive string diagrams up to progressive isotopy are sequences of steps.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Existence
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Invariance
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Isotopy

/-!
# Progressive string diagrams and sequences of steps

The 2-morphisms of the free pre-2-category on a family of generators are the progressive string
diagrams up to progressive isotopy. They are the same as the sequences of steps. The generators can
be the lines of a defect theory, or its lines and bends, the tip of a bend being a vertex.

* `StringDiagram.exists_reading_bijective_stepSequence`
-/

open Function
open scoped unitInterval

universe u

namespace DefectTQFT.StringDiagram

/-- **String diagrams up to progressive isotopy are sequences of steps.** Every progressive string
diagram from `f` to `g` has a reading, the sequence of its vertices from the right to the left;
every sequence of steps is the reading of a diagram; and two diagrams have the same reading if and
only if they are progressively isotopic. -/
theorem exists_reading_bijective_stepSequence {D : DefectData₃.{u}} {a b : D.D3}
    {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u} (f g : SurfaceWord D a b) :
    ∃ r : {φ : (Fin 2 → I) → StratumLabel G // IsStringDiagram f g φ} → StepSequence G f g,
      (∀ φ, IsReading (r φ) φ.1) ∧ Surjective r ∧
      ∀ φ ψ, r φ = r ψ ↔ IsProgressiveIsotopic f g φ.1 ψ.1 := by
  have h : ∀ φ : {φ : (Fin 2 → I) → StratumLabel G // IsStringDiagram f g φ},
      ∃ X : StepSequence G f g, IsReading X φ.1 := fun ⟨φ, hφ⟩ => by
    obtain ⟨P, hP, rfl⟩ := hφ.exists_isSweep
    exact hP.exists_isReading
  choose r hr using h
  refine ⟨r, hr, fun X => ?_, fun φ ψ => ⟨fun h => ?_, fun h => h.reading_eq (hr φ) (hr ψ)⟩⟩
  · obtain ⟨P, hP, hX⟩ := exists_isSweep X
    exact ⟨⟨_, hP.isStringDiagram⟩, (hr _).unique hX⟩
  · exact (hr φ).isProgressiveIsotopic φ.2 ψ.2 (h ▸ hr ψ)

end DefectTQFT.StringDiagram
