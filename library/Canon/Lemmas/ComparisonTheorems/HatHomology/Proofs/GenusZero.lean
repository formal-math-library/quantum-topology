/-
Lemmas only: the homology of a knot read on a diagram without circles.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.OneComponent
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.SignedSquare
import Canon.FurtherNotions.KnotFloer.LinkHatHomology

/-!
# Diagrams without circles

A diagram of genus zero of a knot in the three-sphere has one generator, in Maslov and Alexander
grading zero however the gradings are normalised.  So the homology read on it is the one of the grid
diagrams of the knot.

## Main results

* `ComparisonTheorems.HatHomology.holdsForGenericPath_nonempty_hatHomology`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer KnotFloer

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}

/-- **Diagrams without circles.**  The homology of a knot in the three-sphere on a diagram of genus
zero is the one of the grid diagrams of the knot. -/
theorem holdsForGenericPath_nonempty_hatHomology {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K)
    (S : Grid.SignAssignment n) (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (hg : D.genus = 0) (hK : IsHatHomology.IsDiagramOf D z K) (or : D.Orientations) :
    D.HoldsForGenericPath fun J => ∀ M A : D.Generator → ℤ,
      IsLinkHatHomology.IsGrading SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint z J M A →
        ∀ e i : ℤ, Nonempty (IsHatHomology.piece (bothDifferential ℤ or J z) M A e i ≃ₗ[ℤ]
          hatHomology G S u e i) := by
  have := subsingleton_generator hg
  refine AnalyticDiagram.holdsForGenericPath_mono ((isHatHomology_hatHomology hG S u).2 D z hK or)
    ?_
  rintro J ⟨⟨M', A', δ, C, F, hF⟩, hJ⟩ M A ⟨-, hw, hz⟩ e i
  have h0 := eq_zero_of_isKnotFilteredComplex hF
  obtain ⟨x, hx⟩ := exists_eq_of_mem_classDegrees hw.1
  obtain ⟨y, hy⟩ := exists_eq_of_mem_classDegrees hz.1
  have hall (p : D.Generator) : p = x := Subsingleton.elim p x
  have hM : M = M' := funext fun p => by rw [hall p, hx, (h0 x).1]
  have hA : A = A' := funext fun p => by
    rw [hall y, hx] at hy
    rw [hall p, (h0 x).2]
    omega
  subst hM hA
  exact ⟨(hJ M A δ C F hF e i).some.symm⟩

end ComparisonTheorems.HatHomology

end
