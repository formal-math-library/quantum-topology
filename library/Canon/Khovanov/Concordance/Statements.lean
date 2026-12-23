/-
Rasmussen's invariant as a homomorphism of the concordance group: statement.
-/
import Canon.Khovanov.Rasmussen
import Canon.Knot.Concordance
import Canon.Knot.SphereConnectedSum
import Canon.Diagram.Presents

/-!
# Rasmussen's invariant and concordance

Rasmussen's invariant `s` of a knot in the 3-sphere, read off any oriented diagram of the knot,
takes the same value on concordant knots and is additive under connected sum.  So it induces a
homomorphism from the concordance group of knots in the 3-sphere to the integers.
-/

open scoped Manifold

namespace KhovanovB

/-- **Rasmussen's invariant is a concordance homomorphism** (Rasmussen, Theorem 2).  Rasmussen's
invariant `s` of a knot in the 3-sphere is the invariant of any of its oriented diagrams.
Concordant knots have the same invariant, so `s` is a well-defined map on the set of concordance
classes; and if `K` is a connected sum of `K₁` and `K₂` then `s(K) = s(K₁) + s(K₂)`, so this map
is a homomorphism from the concordance group, whose operation is the connected sum, to the
integers.

Catalogue: qt-thm-s-induces-a-homomorphism-from-the-concordance-group-to-the-i
First proved or stated (we believe): Rasmussen (2010), Khovanov homology and the slice genus. -/
theorem rasmussenS_concordance_homomorphism :
    (∀ (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' K' → Knot.Concordant K K' →
        rasmussenS D o = rasmussenS D' o') ∧
      ∀ (K₁ K₂ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        Knot.IsSphereConnectedSum K₁ K₂ K →
        ∀ (D₁ D₂ D : Diagram.PD) (o₁ : D₁.Orientation) (o₂ : D₂.Orientation)
          (o : D.Orientation),
          D₁.IsDiagramOfSphere o₁ K₁ → D₂.IsDiagramOfSphere o₂ K₂ → D.IsDiagramOfSphere o K →
          rasmussenS D o = rasmussenS D₁ o₁ + rasmussenS D₂ o₂ :=
  sorry

end KhovanovB
