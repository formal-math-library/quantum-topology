/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.CONT.ClassRanks

/-!
# The homology of the classes of generators, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.ClassRanks`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

/-- The hat complexes of two paths of one diagram have isomorphic homology on every value of every
label that is constant along the classes avoiding the basepoints. -/
def HaveIsomorphicClasses (D : BasedDiagram) (J J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) : Prop :=
  ∀ {α : Type} (lab : D.Generator → α),
    (∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → lab y = lab x) →
    ∀ l : α, Nonempty (differentialHomology (levelComponent lab lab {l} (D.hatDifferential J))
      ≃ₗ[ZMod 2] differentialHomology (levelComponent lab lab {l} (D.hatDifferential J')))

variable {D : BasedDiagram}
  {J J' J'' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

namespace BasedDiagram

/-- A label that is constant along the classes avoiding the basepoints is kept by the hat
differential. -/
theorem label_eq_of_hatDifferential_ne_zero {α : Type*} {lab : D.Generator → α}
    (hlab : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d)
      (y : SymmetricProductSpace D.Surface D.d)),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → lab y = lab x)
    {x y : D.Generator} (h : D.hatDifferential J (Finsupp.single x 1) y ≠ 0) :
    lab y = lab x := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  obtain ⟨φ, -, ⟨-, hw⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne h)
  exact hlab x y φ hw

end BasedDiagram

end FarFloer.Based
