/-
Charts of the three-torus that are too wide for instanton homology.
-/
import Canon.Lemmas.Disproofs.Proofs.KnotHomology.WideSurface

/-!
# Charts that lose a bundle

In the atlas of all positive charts of the three-torus, with its flat metric and a unit field, the
odd curve of the closure of the great circle marks no connection, since one of the charts contains
the surface that the curve meets once.  There would be no generators, although the great circle
bounds a disc and is fibred.  That chart has a domain which is not convex, so
`InstantonFloer.Admissible.FloerData` excludes the atlas.

## Main results

* `Disproofs.WideTorus.exists_isEmpty_markedConnection`: positive charts, a metric and a unit
  field of the three-torus without a marked connection.
* `Disproofs.WideTorus.not_isPositiveAtlas`: the data exclude this atlas.
-/

open scoped Manifold ContDiff
open Set
open InstantonWeb InstantonFloer.Admissible InstantonFloer.Admissible.KnotTorusModel

namespace Disproofs.WideTorus

/-- **Positive charts alone may lose the bundle.** -/
theorem exists_isEmpty_markedConnection :
    ∃ (A : BifoldAtlas 3 (𝓡 3) Torus (∅ : Set Torus)) (g : BifoldMetric A),
      (∀ i, ∀ x ∈ A.domain i, Manifold.frameSign (torusOrientation.toFun (A.chart i x))
        (fun k => mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1) ∧
      A.IsOriented ∧ Nonempty (UnitField g) ∧ IsEmpty (MarkedConnection A univ (range loop)) := by
  obtain ⟨s, hs, hpos⟩ := exists_isPositiveAtlas
  exact ⟨atlas hs, metric hs, fun c _ hx => frameSign_chart hs hpos c hx, isOriented_atlas hs,
    ⟨field hs⟩, isEmpty_markedConnection hs⟩

/-- The chart round the surface has a domain that is not convex. -/
theorem not_isPositiveAtlas {s : ℝ} (hs : |s| = 1) :
    ¬ IsPositiveAtlas torusOrientation (atlas hs) := by
  intro h
  have hc : Convex ℝ {x : Coord 3 | 0 < axisSq x ∧ 0 < ringSq x} := (h (widePiece hs)).1
  have hm : ∀ c : ℝ, c ^ 2 = 1 → WithLp.toLp 2 ![c, 0, 1] ∈
      {x : Coord 3 | 0 < axisSq x ∧ 0 < ringSq x} := fun c h1 => by
    constructor <;> simp [axisSq, ringSq, h1]
  have h0 := hc (hm 1 (by norm_num)) (hm (-1) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa [axisSq] using h0.1

end Disproofs.WideTorus

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
