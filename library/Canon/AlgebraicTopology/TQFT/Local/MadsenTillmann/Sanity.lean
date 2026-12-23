import Canon.AlgebraicTopology.TQFT.Local.MadsenTillmann
import Mathlib.Topology.Separation.Connected

/-!
# Tests of the manifolds among the families

A family of `d`-manifolds in `Emb_d` has one point for its base, not any manifold of dimension zero.
-/

namespace StructuredManifoldSite.EmbSanity

open CategoryTheory
open scoped Manifold ContDiff

/-- The base of an object of `Emb_d` is a point. -/
theorem nonempty_unique_base {S : StructuredManifoldSite} {d : ℕ} (X : S.Emb d) :
    Nonempty (Unique (S.reduction.obj X.obj.arrow.right)) := by
  obtain ⟨n, ⟨e⟩⟩ : S.cartesian X.obj.arrow.right := X.obj.obj.property.2
  have hX : (S.reduction.obj X.obj.arrow.right).dim = 0 := X.property
  generalize S.reduction.obj X.obj.arrow.right = U at *
  have : Subsingleton (EuclideanSpace ℝ (Fin U.dim)) := by
    rw [hX]
    infer_instance
  have : DiscreteTopology U := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin U.dim)) U
  have : PreconnectedSpace U :=
    e.toHomeomorph.symm.surjective.denseRange.preconnectedSpace e.toHomeomorph.symm.continuous
  have : Subsingleton U := PreconnectedSpace.trivial_of_discrete
  exact ⟨⟨⟨e.symm 0⟩, fun _ => Subsingleton.elim _ _⟩⟩

end StructuredManifoldSite.EmbSanity
