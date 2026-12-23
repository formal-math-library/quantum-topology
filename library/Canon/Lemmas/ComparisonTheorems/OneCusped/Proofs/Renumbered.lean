/-
One-cusped manifolds and ideal triangulations with renumbered vertices.
-/
import Canon.KnotResurgence.CuspLoop.OneCuspedManifold
import Canon.Lemmas.ComparisonTheorems.OneCusped.Proofs.BoundaryTorus
import Canon.Lemmas.KnotResurgence.OrientedRenumbering

/-!
# All ideal triangulations of one-cusped manifolds

## Main results

* `ComparisonTheorems.OneCusped.isOneCuspedManifold_iff_exists_relabel`: an ideal triangulation of an
  oriented 3-manifold is one-cusped, for some numbering of the vertices of its tetrahedra, exactly
  when the manifold is.
-/

open TopManifold TuraevViro

namespace ComparisonTheorems.OneCusped

/-- **All ideal triangulations of one-cusped manifolds.**  Let `T` be an ideal triangulation of a
compact connected oriented 3-manifold `M` with boundary.  Then `M` is one-cusped exactly when the
triangulation `T`, with suitably renumbered vertices, is one-cusped. -/
theorem isOneCuspedManifold_iff_exists_relabel {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : IsTopologicalManifold 3 M) (o : Orientation 3 M)
    (T : GluedTetrahedra M) (hT : ∀ t a, T.ideal t a) :
    IsOneCuspedManifold M ↔ ∃ σ : T.Tet → Equiv.Perm (Fin 4), (T.relabel 1 σ).IsOneCusped := by
  refine ⟨fun h => ?_, fun ⟨σ, h⟩ =>
    ⟨hM, inferInstance, inferInstance, ⟨o⟩, (isOneCusped_iff_nonempty_homeomorph h.1).1 h⟩⟩
  obtain ⟨σ, hσ⟩ := T.exists_isOrientedIdeal_relabel hM o hT
  exact ⟨σ, (isOneCusped_iff_nonempty_homeomorph hσ).2 h.torus⟩

end ComparisonTheorems.OneCusped
