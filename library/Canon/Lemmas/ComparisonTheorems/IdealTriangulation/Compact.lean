/-
The space glued from truncated tetrahedra is compact, Hausdorff and second countable.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.Quotient
import Canon.Lemmas.TuraevViro.IdealGluedSpaceHausdorff

/-!
# Global properties of a space glued from truncated tetrahedra

Whatever the gluings of the faces, the space glued from finitely many truncated tetrahedra is
compact, Hausdorff and second countable.  So it is a manifold as soon as every point has a chart.

## Main results

* `ComparisonTheorems.IdealTriangulation.compactSpace_truncatedTetrahedron`
* `ComparisonTheorems.IdealTriangulation.compactSpace_gluedSpace`
* `ComparisonTheorems.IdealTriangulation.secondCountableTopology_gluedSpace`
* `ComparisonTheorems.IdealTriangulation.compactSpace_t2Space_secondCountableTopology`: the three
  properties for a space with a triangulation by truncated tetrahedra.
-/

open Set Topology TuraevViro

namespace ComparisonTheorems.IdealTriangulation

/-- A truncated tetrahedron is compact. -/
theorem compactSpace_truncatedTetrahedron (I : Fin 4 → Prop) :
    CompactSpace (truncatedTetrahedron I) := by
  refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_
    fun _ hx => hx.1)
  have h : truncatedTetrahedron I = stdSimplex ℝ (Fin 4) ∩ ⋂ a, ⋂ _ : I a, {x | x a ≤ 2 / 3} := by
    ext
    simp [truncatedTetrahedron]
  rw [h]
  exact (isClosed_stdSimplex ℝ (Fin 4)).inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply a) continuous_const)

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Equiv.Perm (Fin 4)}
  {ideal : Tet → Fin 4 → Prop}

/-- The space glued from finitely many truncated tetrahedra is compact. -/
theorem compactSpace_gluedSpace [Finite Tet] : CompactSpace (GluedSpace side perm ideal) :=
  have := fun t => compactSpace_truncatedTetrahedron (ideal t)
  inferInstanceAs (CompactSpace (Quot (GlueStep side perm ideal)))

/-- The space glued from finitely many tetrahedra, all of whose vertices are truncated, is second
countable. -/
theorem secondCountableTopology_gluedSpace [Finite Tet] (hI : ∀ t a, ideal t a) :
    SecondCountableTopology (GluedSpace side perm ideal) :=
  have := fun t => compactSpace_truncatedTetrahedron (ideal t)
  have := GluedSpace.t2Space_of_forall_ideal (side := side) (perm := perm) hI
  TopologicalFour.secondCountableTopology_of_surjective
    (f := (Quot.mk (GlueStep side perm ideal) : _ → GluedSpace side perm ideal))
    continuous_quot_mk Quot.mk_surjective

/-- **A space with a triangulation by glued tetrahedra, all of whose vertices are truncated, is
compact, Hausdorff and second countable**, whatever the gluings of the faces. -/
theorem compactSpace_t2Space_secondCountableTopology {M : Type*} [TopologicalSpace M]
    (T : GluedTetrahedra M) (hI : ∀ t a, T.ideal t a) :
    CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M :=
  have : CompactSpace (GluedSpace T.side T.perm T.ideal) := compactSpace_gluedSpace
  have : T2Space (GluedSpace T.side T.perm T.ideal) := GluedSpace.t2Space_of_forall_ideal hI
  have : SecondCountableTopology (GluedSpace T.side T.perm T.ideal) :=
    secondCountableTopology_gluedSpace hI
  ⟨T.homeo.compactSpace, T.homeo.t2Space, T.homeo.symm.secondCountableTopology⟩

end ComparisonTheorems.IdealTriangulation
