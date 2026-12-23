/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.NICE.CellsNiceDomain
import Canon.Lemmas.FloerAnalysis.NICE.CellsIndex

/-!
# CellsIndex on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.NICE.CellsIndex`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FarFloer.Based.Cells

open FloerAnalysis FloerAnalysis.Cells

variable {D : BasedDiagram} {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {f : D.Surface → ℤ}
  (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)

include hf in
/-- A class whose domain is zero at all corners has equal ends. -/
theorem eq_of_dartValue_eq_zero (h0 : (cellPair D).dartValue f = 0) : x = y := by
  classical
  refine Subtype.ext (SymmetricProductSpace.ext (Multiset.ext' fun p => ?_))
  by_cases hp : p ∈ (cellPair D).crossings
  · have h := CurvePair.dartValue_defect (P := cellPair D) hf ⟨p, hp⟩
    simp only [h0, Pi.zero_apply, add_zero, sub_zero] at h
    have h' : ((SymmetricProductSpace.points y.1).count p : ℤ) -
        (SymmetricProductSpace.points x.1).count p = 0 := h.symm
    omega
  · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem] <;>
      exact fun h => hp (CurvePair.mem_crossings_of_mem_points (P := cellPair D) (by
        first | exact x.2 | exact y.2) h)

/-- *No flat domains below* `g`: the same for the domains with values at most those of `g`. -/
def HasNoFlatDomainsBelow (D : BasedDiagram) (g : D.Surface → ℤ) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (f : D.Surface → ℤ) (μ : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    (∀ m, f (D.w m) = 0) → (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) →
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ g q) →
    (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 →
    μ ≤ 0 → (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) ∧ x = y

end FarFloer.Based.Cells

