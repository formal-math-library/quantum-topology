/-
Every integral homology sphere has a Rokhlin invariant, computed by an even surgery presentation.
-/
import Canon.Kirby.Surgery
import Canon.Manifold3.IntegralHomologySphere
import Canon.Manifold3.Rokhlin

/-!
# Existence of the Rokhlin invariant
-/

open scoped Manifold ContDiff
open Metric

namespace Export

/-- An oriented integral homology 3-sphere `M` has a Rokhlin invariant `μ` in `ℤ/2`: `M` is the
oriented boundary of a compact smooth oriented 4-manifold with even intersection form, and `μ` is
one eighth of its signature modulo 2.  Moreover `M` is surgery on some even-framed link `L` in the
3-sphere; the intersection matrix of the trace of this surgery, the linking matrix of `L`, is
unimodular and even, its signature is `8 * k`, and `μ` is the class of `k`.

Catalogue: qt-thm-w-export-exists-isrokhlininvariant
Convention: the bounding 4-manifold is connected and spin, as in `Manifold3.IsRokhlinInvariantMod2`, which gives it an even form; the trace of the surgery enters through its intersection form, the linking matrix of the link, whose signature is that of the real matrix; manifolds are smooth. -/
theorem exists_isRokhlinInvariant (M : BordismB.ClosedOrientedManifold 3)
    (hM : M.IsIntegralHomologySphere) :
    ∃ μ : ZMod 2, Manifold3.IsRokhlinInvariantMod2 M.orientation μ ∧
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (k : ℤ),
        Kirby.IsSurgery L M.carrier M.orientation ∧ (∀ i, Even (L.framing i)) ∧
          IsUnit (L.toLink.linkingMatrix L.framing).det ∧
          ((L.toLink.linkingMatrix L.framing).map fun a : ℤ => (a : ℝ)).signature = 8 * k ∧
          μ = (k : ZMod 2) :=
  sorry

end Export
