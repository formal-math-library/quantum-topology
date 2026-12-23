/-
Embeddings of chord diagrams in three-space.
-/
import Canon.Knot.SingularKnot
import Mathlib.Data.Finset.Sym

/-!
# Embeddings of chord diagrams

A chord diagram drawn on the unit circle is a finite set of chords, each given by its two ends,
with no end shared.  It is embedded in three-space by an immersion of the circle which glues the
two ends of every chord at a transversal double point and glues nothing else.

## Main definitions

* `Knot.IsEmbeddingOfChords D f`: the map `f` of the circle to `ℝ³` is an embedding of the chord
  diagram with the set of chords `D`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The map `f` of the unit circle to Euclidean three-space is an embedding of the chord diagram
with the finite set of chords `D`, that is, a singular knot realizing it.  The set `D` is a chord
diagram on the circle: each chord is an unordered pair of two different points, and no point is
an end of two chords; its degree is the number of chords.  The map `f` is a smooth immersion, all
its self-intersections are transversal double points (`Knot.HasOnlyDoublePoints`), and two points
of the circle have the same image exactly when they are equal or are the two ends of one chord
of `D`.

See more: bar-natan-vassiliev-invariants p.11
Convention: immersions are smooth (`C^∞`); the circle is Mathlib's `Circle` and a chord is an element of `Sym2 Circle`; the degree of `D` is its number of chords, which may be zero, and then the embeddings are the knots. -/
def IsEmbeddingOfChords (D : Finset (Sym2 Circle)) (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  (∀ c ∈ D, ¬ c.IsDiag) ∧ (∀ c ∈ D, ∀ c' ∈ D, ∀ z, z ∈ c → z ∈ c' → c = c') ∧
    ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧ HasOnlyDoublePoints f ∧
    ∀ z w, f z = f w ↔ z = w ∨ s(z, w) ∈ D

end Knot
