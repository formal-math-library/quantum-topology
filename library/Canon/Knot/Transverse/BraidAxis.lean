/-
Closed braids about the vertical axis and the braids that they represent.
-/
import Canon.Braid.Closure
import Canon.Lemmas.Braid.Braided
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Closed braids about the axis

A link in `ℝ³` that misses the `z`-axis and along which the polar angle `θ` increases is a closed
braid about this axis, a geometric braid in the sense of Orevkov and Shevchishin.  Cutting it
along a half-plane through the axis gives a braid, whose conjugacy class is unchanged by isotopies
through such links; this conjugacy class is the braid that the link represents.

## Main definitions

* `Knot.Link.IsClosedBraidAboutAxis`: `dθ` is positive along the link.
* `Knot.Link.RepresentsBraid`: the closed braid represents the given braid.
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {m : ℕ}

/-- A link in `ℝ³` is a closed braid about the `z`-axis (a geometric braid): it does not meet the
axis and `dθ` is positive on its velocities, that is, `x y' - y x' > 0` along every component.  In
cylindrical coordinates: every component has smooth coordinates `r > 0` and `θ` with `θ' > 0`
(`Checks.CylindricalBraid.isClosedBraidAboutAxis_iff_exists_angle`).  Those of degree `n`, up to
isotopy through closed braids, are the conjugacy classes of the braid group on `n` strands:
`Checks.GeometricBraid.exists_correspondence`.

See more: orevkov-shevchishin-markov-theorem-transversal p.2
Convention: as `r² dθ = x dy - y dx`, the one inequality `x y' - y x' > 0` says both that the link misses the axis and that `dθ` is positive on it. -/
def IsClosedBraidAboutAxis (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  Braid.IsBraided L

/-- The closed braid `L` about the `z`-axis represents the braid `β` on `n` strands: cutting `L`
along the half-plane `θ = 0` gives `β`, up to conjugation
(`Knot.Link.exists_representsBraid_iff_cut`).  Here this is said so: after a renumbering of its
components `L` can be deformed, through closed braids about the axis, into the closed braid of a
word that represents `β`.  Closed braids up to such deformations correspond to conjugacy classes of
braids (`Checks.GeometricBraid.exists_correspondence`), so `L` represents every conjugate of `β` as
well.

See more: orevkov-shevchishin-markov-theorem-transversal p.2
Convention: the generators are those of `Braid.IsClosedBraid`, each giving a positive crossing of the projection to the plane `z = 0` seen from above; the word's strands start on the half-plane `θ = 0`, so `n` is the degree of `θ` on `L`. -/
def RepresentsBraid (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {n : ℕ}
    (β : Braid.BraidGroup n) : Prop :=
  ∃ (w : List (Fin (n - 1) × Bool)) (C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (σ : Equiv.Perm (Fin m))
    (F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
    Braid.BraidGroup.mk n (FreeGroup.mk w) = β ∧ Braid.IsClosedBraid w C ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
      F 0 = L.reindex σ ∧ F 1 = C ∧ ∀ u, (F u).IsClosedBraidAboutAxis

end Knot.Link
