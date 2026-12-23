/-
Paths of simple inscribed polygons between knots with ambient isotopic images.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Lemmas.Knot.InscribedPaths

/-!
# Inscribed polygons of knots with ambient isotopic images

The inscribed polygons of two smooth knots whose images in the 3-sphere are ambient isotopic are
joined by a path of simple closed polygons, up to the direction in which the second one is run
through: such knots are isotopic up to the direction.

## Main results

* `Knot.Link.exists_inscribed_path_of_ambientIsotopic`: the path.
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Knot.Link

/-- For large `n` the polygons with `n + 1` vertices inscribed in two knots of `ℝ³` whose images
in the 3-sphere are ambient isotopic are joined by a path of simple closed polygons, the last one
being run through in one of the two directions. -/
theorem exists_inscribed_path_of_ambientIsotopic {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : AmbientIsotopic k.toSphere.carrier k'.toSphere.carrier) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ γ : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 3), Continuous γ ∧
      (∀ u ∈ Icc (0 : ℝ) 1, InjOn (polygonPath (γ u)) (univ ×ˢ Ico (0 : ℝ) 1)) ∧
      γ 0 = (fun i : Fin (n + 1) => k 0 ((i : ℕ) * (2 * Real.pi / (n + 1 : ℕ)))) ∧
      polygonPath (γ 1) '' (univ ×ˢ Ico (0 : ℝ) 1) =
        polygonPath (fun i : Fin (n + 1) => k' 0 ((i : ℕ) * (2 * Real.pi / (n + 1 : ℕ)))) ''
          (univ ×ˢ Ico (0 : ℝ) 1) :=
  exists_inscribed_path_of_isotopicB_or_reverse
    (isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere h)

end Knot.Link
