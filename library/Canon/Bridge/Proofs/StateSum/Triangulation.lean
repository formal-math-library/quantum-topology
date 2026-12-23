import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Bridge.Proofs.StateSum.SingularManifold
import Canon.Other.Proofs.Manifold.Triangulation.Oriented

/-!
# Oriented triangulations of three-manifolds in the two parts of the library

An oriented triangulation whose signed chain is a fundamental cycle is an oriented triangulation
of the other part of the library by the manifold ordered by the numbering, and conversely.

## Main results

* `TriangulationB.Orientation.isOrientedTriangulation_toOtherManifold`
* `Canon.OrientedSingularManifold.IsOrientedTriangulation.isFundamentalCycle_singularChain`
-/

open scoped Manifold
open AlgebraicTopology

noncomputable section

namespace TriangulationB

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M} (o : T.Orientation 3)
  (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)

/-- The homeomorphism of a triangulation on the realisation of its singular manifold. -/
def Orientation.otherHomeomorph :
    Canon.geometricRealization (o.toOtherManifold hK).toAbstractSimplicialComplex ≃ₜ M :=
  T.toHomeomorph

/-- The chain of an oriented triangulation is the signed sum of its singular manifold. -/
theorem Orientation.otherChainEquiv_singularChain :
    otherChainEquiv M 3 o.singularChain =
      ∑ t : (o.toOtherManifold hK).Simplex 3, ((o.toOtherManifold hK).sign t : ℤ) •
        Canon.SingularSimplex.toChain (ContinuousMap.comp
          ⟨o.otherHomeomorph hK, (o.otherHomeomorph hK).continuous⟩
          (Canon.OrderedSimplicialComplex.Simplex.toRealization t)) := by
  rw [Orientation.singularChain, map_sum]
  refine (Fintype.sum_bijective (T.otherSimplexEquiv 3) (T.otherSimplexEquiv 3).bijective _ _
    fun t => ?_).symm
  rw [otherChainEquiv_apply, chainToOther_single]
  refine congrArg₂ (fun (a : ℤ) c => a • Canon.SingularSimplex.toChain c) rfl ?_
  refine ContinuousMap.ext fun x => ?_
  show T.toHomeomorph ⟨⇑(stdSimplex.map t.1 x), _⟩ =
    SingularSimplex.toMap (SingularSimplex.ofMap (T.otherSimplexEquiv 3 t).toSingular) x
  rw [SingularSimplex.toMap_ofMap]
  exact congrArg T.toHomeomorph
    (Subtype.ext (congrArg (fun g : Fin 4 → Fin T.numVertices => ⇑(stdSimplex.map g x))
      (T.vertex_otherSimplexEquiv t).symm))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- An oriented triangulation whose chain is a fundamental cycle triangulates the oriented
manifold in the sense of the other part of the library. -/
theorem Orientation.isOrientedTriangulation_toOtherManifold
    (h : Manifold.IsFundamentalCycle oM o.singularChain) :
    (o.toOtherManifold hK).IsOrientedTriangulation (o.otherHomeomorph hK) oM.toOther := by
  have h' := h.toOther
  rw [o.otherChainEquiv_singularChain hK] at h'
  exact h'

end TriangulationB

namespace Canon.OrientedSingularManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {oM : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {S : Canon.OrientedSingularManifold (Fin n)}
  {e : Canon.geometricRealization S.toAbstractSimplicialComplex ≃ₜ M}

/-- An oriented triangulation of the other part of the library, ordered by the numbering, has a fundamental
cycle as chain. -/
theorem IsOrientedTriangulation.isFundamentalCycle_singularChain
    (h : S.IsOrientedTriangulation e oM.toOther) (hrel : ∀ v w, S.rel v w → v < w) :
    Manifold.IsFundamentalCycle oM (S.toTriangulationOrientation e hrel).singularChain := by
  refine Manifold.isFundamentalCycle_iff_other.2 ⟨finrank_euclideanSpace_fin, ?_⟩
  unfold OrientedSingularManifold.IsOrientedTriangulation at h
  convert h using 1
  rw [TriangulationB.Orientation.singularChain, map_sum]
  symm
  refine Finset.sum_bij (fun (t : S.Simplex 3) _ => (⟨t.vertices, t.2.2, t.card_vertices⟩ :
      (S.toTriangulation e).Simplex 3)) ?_ ?_ ?_ fun t _ => ?_
  · exact fun _ _ => @Finset.mem_univ _ (TriangulationB.Simplex.instFintype _ 3) _
  · exact fun a _ b _ hab => OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      (congrArg Subtype.val hab)
  · exact fun s _ => (OrderedSimplicialComplex.exists_simplex (K := S.toOrderedSimplicialComplex)
      s.2.1 s.2.2).imp fun t ht => ⟨Finset.mem_univ _, Subtype.ext ht⟩
  rw [otherChainEquiv_apply, chainToOther_single]
  refine congrArg₂ (fun (a : ℤ) c => a • SingularSimplex.toChain c)
    (congrArg (fun u : ℤˣ => (u : ℤ)) (S.sign_toTriangulationOrientation e hrel t).symm) ?_
  refine ContinuousMap.ext fun x => ?_
  show e ⟨⇑(stdSimplex.map t.1 x), _⟩ = _root_.SingularSimplex.toMap
    (_root_.SingularSimplex.ofMap
      (TriangulationB.Simplex.toSingular (T := S.toTriangulation e)
        ⟨t.vertices, t.2.2, t.card_vertices⟩)) x
  rw [_root_.SingularSimplex.toMap_ofMap]
  exact congrArg e (Subtype.ext (congrArg (fun g : Fin 4 → Fin n => ⇑(stdSimplex.map g x))
    (S.vertex_eq e hrel t _ rfl).symm))

end Canon.OrientedSingularManifold
