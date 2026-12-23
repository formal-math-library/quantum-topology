/-
Surfaces with p₁-structure bound handlebodies.
-/
import Canon.Bordism.P1.DisjointUnion
import Canon.Bridge.Proofs.BHMV.EmbeddedDomain
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.FurtherNotions.P1Number.GivenEnds

/-!
# Surfaces with `p₁`-structure bound handlebodies

A closed oriented surface is the boundary of standard handlebodies, one for each component, and a
`p₁`-structure extends from the ends of a bordism.

## Main results

* `BordismB.nonempty_p1Cobordism_to_empty`, `BordismB.nonempty_p1Cobordism_from_empty`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- **A closed oriented surface bounds** standard handlebodies. -/
theorem nonempty_bordism_to_empty (S : ClosedOrientedManifold 2) :
    Nonempty (BordismB S (ClosedOrientedManifold.empty 2)) := by
  rcases isEmpty_or_nonempty S.carrier with hS | ⟨⟨x⟩⟩
  · exact ⟨emptyBordism S _⟩
  · obtain ⟨genera, c, hc⟩ :=
      Canon.StandardCollar.exists_isBoundaryCollar_closedSurface S.toOther.reverse
    exact ⟨ofOther (Canon.StandardPair.handlebodies (S := S.toOther)
      (p₀ := c (x, ⟨1 / 2, by norm_num, by norm_num⟩)) hc)⟩

/-- A surface with `p₁`-structure bounds, as the incoming end. -/
theorem nonempty_p1Cobordism_to_empty (S : P1Surface) :
    Nonempty (P1Cobordism S P1Surface.empty) :=
  (nonempty_bordism_to_empty S.manifold).map fun W =>
    (FurtherNotions.P1.exists_p1Cobordism (M := S) (N := P1Surface.empty) W).choose

/-- A surface with `p₁`-structure bounds, as the outgoing end. -/
theorem nonempty_p1Cobordism_from_empty (S : P1Surface) :
    Nonempty (P1Cobordism P1Surface.empty S) :=
  (nonempty_bordism_symm (nonempty_bordism_to_empty S.manifold)).map fun W =>
    (FurtherNotions.P1.exists_p1Cobordism (M := P1Surface.empty) (N := S) W).choose

end BordismB
