/-
Gluings homeomorphic off their vertices are joined by moves keeping all vertices.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Main
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ConeStars
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.FourMoveChain
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.RealisationSpace

/-!
# From homeomorphisms to moves of gluings

A piecewise affine bijection of the polyhedra of two twice subdivided gluings that carries the
original vertices onto the original vertices gives a chain of marked moves of the gluings.
When the complements of the vertices are homeomorphic three-manifolds there is such a bijection.

## Main results

* `TetrahedralGluing.markedEquivalent_of_bijOn`: from a piecewise affine bijection.
* `TetrahedralGluing.markedEquivalent_of_homeomorph`: marked moves from a homeomorphism off the
  vertices.
-/

open Set Geometry Canon Canon.Ends

noncomputable section

namespace SpineModels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The realisation has the geometric realisation for space. -/
theorem space_realise_eq_geometricRealization (L : AbstractSimplicialComplex ι) :
    (realise L.toPreAbstractSimplicialComplex).space = geometricRealization L := by
  ext x
  refine mem_space_realise_iff.trans ⟨fun ⟨h0, h1, hs⟩ => ?_, fun hx => ?_⟩
  · exact mem_iUnion₂.2 ⟨_, hs, ⟨h0, h1⟩, fun i hi => by simpa using hi⟩
  obtain ⟨s, hs, ⟨h0, h1⟩, hv⟩ := mem_iUnion₂.1 hx
  refine ⟨h0, h1, (L.isRelLowerSet_faces hs).2 (fun i hi => ?_) ?_⟩
  · exact by_contra fun h => (Finset.mem_filter.1 hi).2 (hv i h)
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) (f := x) (by rw [h1]; exact one_ne_zero)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

end SpineModels

namespace TetrahedralGluing

variable {σ σ' : Type} {K : TetrahedralGluing σ} {K' : TetrahedralGluing σ'}

/-- **From piecewise affine bijections to marked moves.**  Two gluings of several tetrahedra
without reversed edges are joined by the four moves keeping all vertices when the polyhedra of
their second subdivisions are piecewise affinely bijective, original vertices onto original
vertices. -/
theorem markedEquivalent_of_bijOn [Finite σ] [Nontrivial σ] [Finite σ'] [Nontrivial σ']
    (hK : K.HasNoReversedEdge) (hK' : K'.HasNoReversedEdge)
    [Fintype (secondSubdivision K).Vertices] [Fintype (secondSubdivision K').Vertices]
    [DecidableEq (secondSubdivision K).Vertices] [DecidableEq (secondSubdivision K').Vertices]
    {g : ((secondSubdivision K).Vertices → ℝ) → (secondSubdivision K').Vertices → ℝ}
    (hg : IsPiecewiseAffineBijOn g
      (SpineModels.realise
        (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex).space
      (SpineModels.realise
        (secondSubdivision K').simplicialComplex.toPreAbstractSimplicialComplex).space)
    (hV : g '' (SpineModels.corner '' originalVertices K) =
      SpineModels.corner '' originalVertices K') :
    MarkedEquivalent ⟨K, fun _ => True⟩ ⟨K', fun _ => True⟩ := by
  obtain ⟨g', hg', hinv⟩ := exists_symm_space (SpineModels.finite_faces_realise _) hg
  rw [SpineModels.space_realise_eq_geometricRealization,
    SpineModels.space_realise_eq_geometricRealization] at hg hg' hinv
  exact markedEquivalent_of_plHomeomorph hK hK'
    ⟨g, g', hg.bijOn.mapsTo, hg'.bijOn.mapsTo, hinv.1, hinv.2, hg.isPiecewiseAffineOn,
      hg'.isPiecewiseAffineOn⟩ hV

/-- Off the original vertices the polyhedron of the second subdivision is the glued space off
its vertices. -/
theorem exists_homeomorph_offVertices [Finite σ] [Fintype (secondSubdivision K).Vertices]
    [DecidableEq (secondSubdivision K).Vertices]
    {V : Finset ((secondSubdivision K).Vertices → ℝ)}
    (hV : (V : Set ((secondSubdivision K).Vertices → ℝ)) =
      SpineModels.corner '' originalVertices K) :
    Nonempty (↥((SpineModels.realise
        (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex).space \
          (V : Set ((secondSubdivision K).Vertices → ℝ))) ≃ₜ
      ↥(Set.range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ) := by
  obtain ⟨h, hh⟩ := K.exists_homeomorph_secondSubdivision
  exact ⟨
    { toFun := fun p => ⟨h ⟨p.1, p.2.1⟩, fun hp => p.2.2 (hV.symm.subset ((hh _).1 hp))⟩
      invFun := fun q => ⟨(h.symm q.1).1, (h.symm q.1).2, fun hq => q.2 (by
        have := (hh (h.symm q.1)).2 (hV.subset hq)
        rwa [h.apply_symm_apply] at this)⟩
      left_inv := fun p => Subtype.ext (by simp)
      right_inv := fun q => Subtype.ext (h.apply_symm_apply q.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

/-- **From homeomorphisms to marked moves.**  Two gluings of several tetrahedra without reversed
edges are joined by the four moves keeping all vertices when their complements of the vertices
are homeomorphic three-manifolds. -/
theorem markedEquivalent_of_homeomorph [Finite σ] [Nontrivial σ] [Finite σ'] [Nontrivial σ']
    (hK : K.HasNoReversedEdge) (hK' : K'.HasNoReversedEdge)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3))
      ↥(Set.range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ]
    (e : ↥(Set.range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ ≃ₜ
      ↥(Set.range fun x : σ' × Fin 4 => K'.vertex x.1 x.2)ᶜ) :
    MarkedEquivalent ⟨K, fun _ => True⟩ ⟨K', fun _ => True⟩ := by
  classical
  let := Fintype.ofFinite (secondSubdivision K).Vertices
  let := Fintype.ofFinite (secondSubdivision K').Vertices
  let : LinearOrder ((secondSubdivision K).Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
  let : LinearOrder ((secondSubdivision K').Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
  have hV := ((originalVertices K).toFinite.image SpineModels.corner).coe_toFinset
  have hV' := ((originalVertices K').toFinite.image SpineModels.corner).coe_toFinset
  obtain ⟨a⟩ := exists_homeomorph_offVertices hV
  obtain ⟨a'⟩ := exists_homeomorph_offVertices hV'
  let := a.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  let := (a.trans (e.trans a'.symm)).chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  obtain ⟨g, hg, hgV⟩ := exists_bijOn_of_homeomorph
    (hasConeStars_secondSubdivision K hV) (hasConeStars_secondSubdivision K' hV')
    (a.trans (e.trans a'.symm))
  exact markedEquivalent_of_bijOn hK hK' hg (by rw [← hV, ← hV']; exact hgV)

end TetrahedralGluing

end
