/-
The relative degree of a function with the corners of two generators.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.HS.RegionTable
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula

/-!
# Degrees from functions on the regions

On a diagram with one basepoint a function on the regions that vanishes at the basepoint and has
the corners of two generators gives a relative degree between them, the sum of its Euler measure
and of its two point measures.  With one circle in each family such a function is only up to a
constant the domain of a class, and a constant `c` raises index and twice the multiplicity alike
by `2 c`.

## Main results

* `FloerAnalysis.PointedDiagram.exists_hasDegreeDifference_measures`: the degree.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.PointedDiagram

variable {D : PointedDiagram}

/-- **The degree of a function with corners.** -/
theorem exists_hasDegreeDifference_measures (hk : D.k = 1) (x y : D.Generator)
    {f : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p)
    (hK : DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) f x.1 y.1)
    (hw : ∀ i, f (D.w i) = 0) :
    ∃ m : ℤ, D.HasDegreeDifference x y m ∧
      (m : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨φ, c, hφ⟩ : ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1) (c : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => f p + c := by
    rcases Nat.lt_or_ge D.d 2 with h | h
    · refine exists_isDomain_add_of_hasCorners (by have := D.d_pos; omega) x.2 y.2 ?_ hK
      intro z hz v hv
      exact hf z hz v hv
    · obtain ⟨φ, hφ⟩ := exists_isDomain_of_hasCorners h x y hf hK
      exact ⟨φ, 0, by simpa using hφ⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  refine ⟨μ - 2 * c, ⟨φ, μ, fun _ => c, hμ, fun i => ?_, ?_⟩, ?_⟩
  · have h := (hφ (D.w i) (D.w_notMem i) (f (D.w i) + c)).2 rfl
    rwa [hw i, zero_add] at h
  · simp [maslovDifference, hk]
  · have h := D.maslovIndex_eq_measures x y hμ hφ
    have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ R,
        f s = regionValue f R := fun R hR s hs => RegionTable.apply_eq_regionValue hf hR hs
    rw [FloerAnalysis.eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
        D.contMDiff_lower D.contMDiff_upper hreg,
      D.isOfType.eulerCharacteristic_eq_of_punctured,
      pointMeasure_add_const _ c fun p => D.isCrossing_of_mem_points x,
      pointMeasure_add_const _ c fun p => D.isCrossing_of_mem_points y] at h
    have hd : (D.d : ℚ) + 1 = D.genus + D.k := by exact_mod_cast D.d_add_one
    rw [hk, Nat.cast_one] at hd
    push_cast at h ⊢
    linear_combination h + 2 * (c : ℚ) * hd

end FloerAnalysis.PointedDiagram

end
