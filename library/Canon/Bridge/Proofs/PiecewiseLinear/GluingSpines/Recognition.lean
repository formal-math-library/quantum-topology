/-
A special polyhedron in a 3-manifold is the dual spine of a gluing, neighbourhood included.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.CommonIso
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.DualSpineCharts
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingOrientation
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingReading
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Uniqueness

/-!
# Recognition of dual spines

Triangulated with full singular set, a special polyhedron in the interior of a 3-manifold gives a
gluing without reversed edge that has a tetrahedron at each vertex, here two or more.  The dual
spine of the gluing reads the same, so the two polyhedra correspond, and so do their
neighbourhoods.

## Main results

* `Canon.GluingSpines.exists_gluing_neighbourhood`: the gluing with the neighbourhoods.
-/

noncomputable section

open Set Geometry Topology
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E]

/-- **Recognition.**  A special polyhedron inside a 3-manifold is the dual spine of a gluing
without reversed edge, by a piecewise affine bijection of neighbourhoods. -/
theorem exists_gluing_neighbourhood
    {M Q : SimplicialComplex ℝ E} (hM : M.IsCombinatorialManifoldWithBoundary 3)
    (hQ : Q.faces.Finite) (hQM : Q.space ⊆ M.space \ (M.boundary 3).space)
    (hspec : IsSpecialPolyhedron Q.space) (htwo : (spineVertices Q.space).Nontrivial) :
    ∃ n, 1 < n ∧ ∃ g : TetrahedralGluing (Fin n), g.HasNoReversedEdge ∧
      ∀ [Fintype g.secondSubdivision.Vertices] [DecidableEq g.secondSubdivision.Vertices],
      ∃ (f : (g.secondSubdivision.Vertices → ℝ) → E) (N : Set (g.secondSubdivision.Vertices → ℝ)),
        IsCompact N ∧ N ⊆ (SpineModels.realise
          g.secondSubdivision.simplicialComplex.toPreAbstractSimplicialComplex).space ∧
        (∀ z ∈ g.dualSpineComplex.space, N ∈ 𝓝[(SpineModels.realise
          g.secondSubdivision.simplicialComplex.toPreAbstractSimplicialComplex).space] z) ∧
        IsPiecewiseAffineOn f N ∧ InjOn f N ∧ MapsTo f N M.space ∧
        f '' g.dualSpineComplex.space = Q.space ∧ ∀ y ∈ Q.space, f '' N ∈ 𝓝[M.space] y := by
  have hX := isPLManifoldSet_of_links hM
  have hchart : ∀ x ∈ Q.space,
      ∃ U f, IsPLChartOn 3 M.space U f ∧ x ∈ U ∧ x ∉ plBoundary 3 M.space := fun x hx ↦ by
    obtain ⟨U, f, hf, hxU⟩ := hX x (hQM hx).1
    exact ⟨U, f, hf, hxU, (plBoundary_eq_space_boundary hM.1 hX).symm ▸ (hQM hx).2⟩
  -- a full singular thickened triangulation of the polyhedron
  obtain ⟨K₀, hK₀, hsub₀, hfull₀, -⟩ :=
    exists_subdivision_restrict hM.1 hQ fun x hx ↦ (hQM hx).1
  obtain ⟨c, hc⟩ := exists_isCentreMap K₀
  set A := Q.space
  set K := Canon.Ends.derived K₀ c hc
  have hfull : fullSet K A = A := fullSet_derived hc hfull₀
  obtain ⟨hfin, hfs⟩ := isFullSingular_restrict_derived hK₀ hc hfull₀ hspec
  have hsp : IsSpecialPolyhedron (restrict K A).space := by
    rwa [space_restrict, hfull]
  have hspace : K.space = M.space := (isSubdivision_derived hc).space_eq.trans hsub₀.space_eq
  have hL : IsSpineComplex (restrict K A) := isSpineComplex_of_isSimpleSpine hfin hsp.1
  obtain ⟨d, hd⟩ := exists_isCentreMap K
  have hT : IsThickened K d A := isThickened_of_charts (finite_derived hK₀) hL hfull hd
    fun x hx _ ↦ hspace.symm ▸ hchart x hx
  obtain ⟨n, g, η, germ, hg⟩ := exists_isReading hL
  have hrev : g.HasNoReversedEdge := hg.hasNoReversedEdge hT hfs hsp
    (image_spineSingularSet hfin hsp.1)
  have hnodes : (nodes hL.finite).Nontrivial := by
    rw [nodes_eq_image hL.finite hsp.1,
      image_spineVertices_congr ((space_restrict).trans hfull)]
    exact htwo.image Subtype.val_injective
  rw [← hg.node_bijOn.image_eq] at hnodes
  obtain ⟨_, ⟨t, -, rfl⟩, _, ⟨u, -, rfl⟩, hne⟩ := hnodes
  have : Nontrivial (Fin n) := ⟨t, u, fun h ↦ hne (h ▸ rfl)⟩
  refine ⟨n, Fin.nontrivial_iff_two_le.1 this, g, hrev, fun {_ _} ↦ ?_⟩
  -- the dual spine reads the same
  obtain ⟨η', germ', hg'⟩ := g.exists_isReading_dualSpineComplex
  have hD := g.finite_faces_dualSpineComplex
  have hDfs := g.isFullSingular_dualSpineComplex
  have hDsp := g.isSpecialPolyhedron_dualSpineComplex
  obtain ⟨φ, hφ⟩ := exists_bijOn_of_isReading (isSpineComplex_of_isSimpleSpine hD hDsp.1) hL hDfs
    hfs hDsp hsp hg' hg
  rw [space_restrict, hfull] at hφ
  obtain ⟨f, N, N', hf, hN, -, hNX, hN'M, hND, hN'Q, himg⟩ := exists_thickening_bijection
    (SpineModels.finite_faces_realise _) hM.1 hD hQ
    (fun x hx ↦ ((g.mem_space_dualSpineComplex_iff).1 hx).1) (fun x hx ↦ (hQM hx).1) hDsp hspec
    (fun x hx ↦ let ⟨⟨U, k, hk, hxU⟩, hb⟩ := g.exists_chart_dualSpine hrev hx
      ⟨U, k, hk, hxU, hb⟩) hchart hφ
  exact ⟨f, N, hN, hNX, hND, hf.isPiecewiseAffineOn, hf.bijOn.injOn,
    fun x hx ↦ hN'M (hf.bijOn.mapsTo hx), himg, fun y hy ↦ hf.bijOn.image_eq.symm ▸ hN'Q y hy⟩

end Canon.GluingSpines
