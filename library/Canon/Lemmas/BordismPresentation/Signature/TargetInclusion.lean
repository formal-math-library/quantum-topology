/-
The inclusion of the bounding 3-manifold of the target of a 2-cell.
-/
import Canon.Bordism.Signature

/-!
# The inclusion of the target

* `BordismPresentation.Signature.preservesAt_neg_inclTarget`: at interior points it reverses the
  orientation.
-/

open scoped Manifold ContDiff
open Set Manifold BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

/-- At its interior points the bounding 3-manifold of the target is included by a map which
reverses its orientation. -/
theorem preservesAt_neg_inclTarget {A B : Obj} {f g : CSig.Hom A B} (x : TwoHom f g)
    (p : g.bounding.carrier) (hp : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint p) :
    MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.inclTarget p ∧
      (-g.bounding.orientation).PreservesAt x.closed.orientation x.inclTarget p := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, -, -, -, -, hn, -⟩ :=
    x.isClosedUp
  have hp' : p ∉ g.bounding.targetCollar '' {q | q.1.1 0 = 0} := fun hm =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).1 hp
      (show p ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary g.bounding.carrier by
        rw [g.bounding.boundary_eq]
        exact Or.inl (Or.inr hm))
  exact ⟨(hn.2.2.2.2.1 p hp').1.mdifferentiableAt (by simp), (hn.2.2.2.2.1 p hp').2⟩

end BordismPresentation.Signature
