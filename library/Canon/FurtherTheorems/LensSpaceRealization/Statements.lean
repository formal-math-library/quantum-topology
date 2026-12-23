/-
Greene's theorem on the knots with a lens space surgery, with Berge's list: statement.
-/
import Canon.Grid.Link
import Canon.Knot.DoublyPrimitive
import Canon.Knot.Framing
import Canon.KnotFloer.HatHomology
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.LensSpace
import Canon.Manifold3.OrientedSurgery
import Canon.FurtherTheorems.BergeKnots

/-!
# Lens space surgeries and the knots that Berge enumerated

The surgery `S³_p(K)` is the oriented Dehn surgery with coefficient `p / 1` along a zero-framed
tube of `K`.

## Main statement

* `FurtherTheorems.LensSpaceRealization.isBergeKnot_and_exists_surgery`: every doubly primitive knot
  is on Berge's list, and a positive lens space surgery is realised by a knot on the list with the
  same knot Floer homology.
-/

open scoped Manifold ContDiff

namespace FurtherTheorems.LensSpaceRealization

open BergeKnots

/-- **Greene's theorem on Berge's list.** Every doubly primitive knot in the 3-sphere is one of the
knots that Berge enumerated.  If `K` is a knot in the 3-sphere, `p` is a positive integer and
`S³_p(K)` is a lens space, then there is a knot `B` on Berge's list such that `S³_p(B)` is
orientation-preservingly homeomorphic to `S³_p(K)` and the hat knot Floer homology of `B` is that
of `K` in every Maslov grading `d` and Alexander grading `s`.

Catalogue: qt-thm-w-part-lens-space-realization-greene-1
Convention: the lens spaces are the manifolds `L(n, q)` with `n ≥ 1` and `q` coprime to `n`, the sphere included; knot Floer homology has integer coefficients and is read from grid diagrams, which both knots have, and the isomorphisms hold for all grid diagrams of the two knots, sign assignments and columns. -/
theorem isBergeKnot_and_exists_surgery :
    (∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoublyPrimitive K → IsBergeKnot K) ∧
    ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
      (p : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
      T.IsZeroFramed → 0 < p →
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM →
      (∃ (n : ℕ) (q : ℤ), 1 ≤ n ∧ IsCoprime (n : ℤ) q ∧
        Nonempty (M ≃ₜ Manifold3.LensSpace n q)) →
      ∃ (B : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T' : Knot.Tube B)
        (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
        (_ : IsManifold (𝓡 3) ∞ M') (oM' : Manifold.Orientation (𝓡 3) M') (h : M' ≃ₜ M),
        IsBergeKnot B ∧ T'.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(p : ℤ)] ![1] oM' ∧
          oM'.HomeomorphPreserves oM h ∧
          (∃ (a : ℕ) (G : Grid.Diagram a), G.Presents K ∧ Nonempty (Grid.SignAssignment a)) ∧
          (∃ (b : ℕ) (G' : Grid.Diagram b), G'.Presents B ∧ Nonempty (Grid.SignAssignment b)) ∧
          ∀ (a b : ℕ) (G : Grid.Diagram a) (G' : Grid.Diagram b), G.Presents K → G'.Presents B →
            ∀ (S : Grid.SignAssignment a) (S' : Grid.SignAssignment b)
              (u : {u : G.Component → Fin a // ∀ c, G.comp (u c) = c})
              (u' : {u : G'.Component → Fin b // ∀ c, G'.comp (u c) = c}) (d s : ℤ),
              Nonempty (KnotFloer.hatHomology G S u d s ≃ₗ[ℤ] KnotFloer.hatHomology G' S' u' d s) :=
  sorry

end FurtherTheorems.LensSpaceRealization
