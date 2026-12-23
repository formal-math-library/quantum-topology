/-
One regular orbit at the complex structure for the domain of a polygon.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.RegularDiscs
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.FloerAnalysis.Domain

/-!
# One regular orbit

If at the complex structure the translates of one disc are the only orbit over all classes with
one domain, and the disc has a family of variations, then the orbit is one and all its discs are
regular.

## Main result

* `FloerAnalysis.NICE.ncard_eq_one_and_isRegularDisc`.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

namespace FloerAnalysis.NICE

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **One regular orbit.** -/
theorem ncard_eq_one_and_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p) {x y : D.Generator} {f : D.Surface → ℤ}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hone : (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) StandardDisk.smulI
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ) = {{v | IsTranslate u v}})
    {W : ℂ → (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    (hW : IsVariationFamily (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u W) :
    (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 ∧
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
        ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
            (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ,
          TR.IsRegularDisc p
            (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v := by
  refine ⟨?_, fun ψ hψ v hv => ?_⟩
  · exact (congrArg ncard hone).trans (ncard_singleton _)
  have horb : {w | IsTranslate v w} ∈ ({{w | IsTranslate u w}} : Set (Set _)) :=
    hone ▸ mem_iUnion₂.2 ⟨ψ, hψ, v, hv, rfl⟩
  obtain ⟨hdisc, -⟩ := (TR.mem_moduliSpace_iff_isDisc
    (J := (⟨_, A.isPath_complexStructurePath⟩ : A.PathsOf))).1 hv
  have hvv : v ∈ {w | IsTranslate v w} := by
    simpa [translate_eq_comp_diskShift, diskShift_zero] using
      GLUB.isTranslate_translate 0 v
  obtain ⟨W', hW'⟩ := hW.exists_of_isTranslate
    (show v ∈ {w | IsTranslate u w} from (mem_singleton_iff.1 horb) ▸ hvv)
  exact isRegularDisc_complexStructure A hp hp' hindex hdisc hW'

end FloerAnalysis.NICE
