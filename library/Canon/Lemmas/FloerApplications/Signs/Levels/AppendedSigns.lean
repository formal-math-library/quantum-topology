/-
Lemmas only: one sign for a polygon and the polygon with a new crossing appended.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.BP.FingerModel
import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential

/-!
# Signs with a crossing appended

At the complex structures the disc of a polygon of a diagram and the disc of the same polygon of
the diagram with an added pair of circles, a common point of the pair appended, are compared.

## Main definitions

* `FarFloer.Signs.HasAppendedSigns`: some systems of orientations give the two discs one sign.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- For all data of the two diagrams some systems of orientations give, at the complex
structures, every disc of a polygon and every disc of the polygon with `u` appended one sign. -/
def HasAppendedSigns {D : PointedDiagram} (P : PairData D) (u : ↥(range P.a ∩ range P.b)) :
    Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData P.addPair),
    ∃ (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)))
      (o' : CoherentOrientation {J | A'.IsPath J} (torus (range ∘ P.addPair.lower))
        (torus (range ∘ P.addPair.upper))),
      ∀ (t t' : D.Generator) (g : D.Surface → ℤ), IsPolygonClass D t t' g →
        ∀ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (t : SymmetricProductSpace D.Surface D.d) t')
          (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (ε : ℤ),
        IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g →
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (t : SymmetricProductSpace D.Surface D.d) t' ψ →
        o.HasDiskSign (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          ψ O ε →
        ∀ (ψ' : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
            (P.generatorEquiv (t, u) : SymmetricProductSpace P.addPair.Surface P.addPair.d)
            (P.generatorEquiv (t', u)))
          (O' : Set C(closedBall (0 : ℂ) 1,
            SymmetricProductSpace P.addPair.Surface P.addPair.d)),
        IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) ψ' g →
        O' ∈ unparametrizedModuli 𝓘(ℝ, Fin P.addPair.d → ℂ)
          (complexStructurePath (d := P.addPair.d)
            (SymmetricProductSpace P.addPair.Surface P.addPair.d))
          (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
          (P.generatorEquiv (t, u) : SymmetricProductSpace P.addPair.Surface P.addPair.d)
          (P.generatorEquiv (t', u)) ψ' →
        o'.HasDiskSign (x := P.generatorEquiv (t, u)) (y := P.generatorEquiv (t', u))
          (complexStructurePath (d := P.addPair.d)
            (SymmetricProductSpace P.addPair.Surface P.addPair.d)) ψ' O' ε

end FarFloer.Signs

end
