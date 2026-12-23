/-
The space of the flat colourings of a triangulation is spanned freely by the colourings.
-/
import Canon.FiniteGauge.Cylinder
import Canon.Lemmas.FiniteGauge.Colouring

/-!
# The space of the flat colourings

The state sum of a triangulated cylinder over `T` acts on the vector space whose basis are the flat
colourings of `T` by a finite group.  The library takes all functions on the flat colourings, which
is the same, as there are finitely many of them.

## Main results

* `TriangulationB.ColouringSpace.exists_linearEquiv_finsupp`: the two spaces agree.

See more: Dijkgraaf, Witten, *Topological gauge theories and group cohomology*, Section 6.
-/

namespace TriangulationB.ColouringSpace

/-- **The space of the flat colourings** by a finite group is the free vector space on them: every
function on the flat colourings is exactly one linear combination of flat colourings. -/
theorem exists_linearEquiv_finsupp {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (G : Type*) [Group G] [Finite G] :
    ∃ e : (T.FlatColouring G →₀ ℂ) ≃ₗ[ℂ] T.ColouringSpace G, ∀ x γ, e x γ = x γ :=
  ⟨Finsupp.linearEquivFunOnFinite ℂ ℂ (T.FlatColouring G), fun _ _ => rfl⟩

end TriangulationB.ColouringSpace
