/-
The complement of a neighbourhood of the vertices of a gluing is a manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingChain
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineRealisation
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.Manifold
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Boundary

/-!
# Truncated gluings

When a finite complex is a three-manifold off some cone points, what is left of it without an open
derived neighbourhood of these points is a compact three-manifold with boundary.  So when a gluing
is a three-manifold off its vertices, the polyhedron of its second subdivision without an open
derived neighbourhood of the original vertices is one, and the dual spine lies in its interior.

## Main results

* `Canon.GluingSpines.exists_complex_derivedNhd_compl`: complexes with cone points.
* `TetrahedralGluing.exists_truncated`: the manifold.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus

namespace Canon

/-- Near a cone point there are charts at the other points. -/
theorem Ends.HasConeStars.exists_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LinearOrder E] [FiniteDimensional ℝ E] {X : SimplicialComplex ℝ E} {V : Finset E}
    (h : HasConeStars X V) {v : E} (hv : v ∈ V) {x : E} (hx : x ∈ X.space)
    (hpos : 0 < bary X v x) (hne : x ≠ v) : ∃ U f, IsPLChartOn 3 X.space U f ∧ x ∈ U := by
  obtain ⟨U, f, hf, hxU⟩ := (h.isCone v hv).exists_chart x (mem_starComplex_of_bary_pos hx hpos) hne
  obtain ⟨U', hU'⟩ := exists_chart_of_starComplex h.finite hx hpos hf hxU
  exact ⟨U', f, hU'⟩

namespace GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Sets which agree near a point are manifolds at this point together. -/
theorem mem_manifoldInterior_of_inter_eq {n : ℕ} {X Y O : Set E} (hO : IsOpen O)
    (h : X ∩ O = Y ∩ O) {x : E} (hxO : x ∈ O) (hx : x ∈ X) (hy : x ∈ Y)
    (hi : (⟨x, hx⟩ : X) ∈ manifoldInterior n X) : (⟨x, hy⟩ : Y) ∈ manifoldInterior n Y := by
  have hopen : ∀ {Z : Set E} (hZ : X ∩ O = Z ∩ O),
      IsOpenEmbedding (inclusion (hZ.trans_subset inter_subset_left)) := fun {Z} hZ =>
    ⟨.inclusion _, by
      rw [range_inclusion, show {y : Z | y.1 ∈ X ∩ O} = Subtype.val ⁻¹' O from
        Set.ext fun y => by rw [hZ]; exact and_iff_right y.2]
      exact hO.preimage continuous_subtype_val⟩
  have : Nonempty ↥(X ∩ O) := ⟨⟨x, hx, hxO⟩⟩
  have key : ∀ {Z : Set E} (hZ : X ∩ O = Z ∩ O) (hz : x ∈ Z),
      (⟨x, hx, hxO⟩ : ↥(X ∩ O)) ∈ manifoldInterior n ↥(X ∩ O) ↔
        (⟨x, hz⟩ : Z) ∈ manifoldInterior n Z := fun hZ hz =>
    OpenPartialHomeomorph.mem_manifoldInterior_iff ((hopen hZ).toOpenPartialHomeomorph _)
      (mem_univ _)
  exact (key h hy).1 ((key rfl hx).2 hi)

variable [FiniteDimensional ℝ E] [DecidableEq E] {X : SimplicialComplex ℝ E} {V : Set E}
  {c : Finset E → E}

/-- **A complex without a neighbourhood of some vertices.**  If a complex without some vertices is
a three-manifold, with piecewise linear charts in their open stars, the closed complement of a
derived neighbourhood of these vertices is a compact three-manifold, and its points off this
neighbourhood are interior. -/
theorem exists_complex_derivedNhd_compl (hX : X.faces.Finite) (hV : ∀ v ∈ V, {v} ∈ X.faces)
    (hchart : ∀ v ∈ V, ∀ x ∈ X.space, 0 < bary X v x → x ≠ v →
      ∃ U f, IsPLChartOn 3 X.space U f ∧ x ∈ U)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(X.space \ V)] (hc : IsCentreMap X c) :
    ∃ W : SimplicialComplex ℝ E, W.IsCombinatorialManifoldWithBoundary 3 ∧
      W.space = derivedNhd X c Vᶜ ∧
        X.space \ derivedNhd X c V ⊆ W.space \ (W.boundary 3).space := by
  classical
  let P : E → ℝ := fun w ↦ if w ∈ V then 0 else 1
  have hne : ∀ w, P w ≠ 1 / 2 := fun w ↦ by simp only [P]; split_ifs <;> norm_num
  have habove : {w | 1 / 2 < P w} = Vᶜ := Set.ext fun w ↦ by
    by_cases h : w ∈ V
    · simp only [mem_ofPred_eq, P, mem_compl_iff, h, not_true_eq_false, iff_false]
      norm_num
    · simp only [mem_ofPred_eq, P, mem_compl_iff, h, not_false_iff, iff_true]; norm_num
  obtain ⟨d, hd, hlev, -⟩ := exists_levelCentres hc P (1 / 2)
  have hsup := derivedNhd_eq_superlevel hd (fun w _ ↦ hne w) hlev
  rw [habove] at hsup
  have hint : ∀ x : ↥(X.space \ V), x ∈ manifoldInterior 3 ↥(X.space \ V) := fun x ↦
    manifoldInterior_eq_univ_of_chartedSpace.superset (mem_univ x)
  have hP0 : ∀ v ∈ V, vertexMap X P v = 0 := fun v hv ↦ by
    rw [vertexMap_vertex (hV v hv) (Finset.mem_singleton_self v)]
    exact if_pos hv
  have hT : IsTopologicalManifoldWithBoundary 3 ↥(derivedNhd X d Vᶜ) := by
    have := FiniteDimensional.proper ℝ E
    refine ⟨inferInstance, inferInstance, fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨hxX, hθ⟩ := hsup.subset hx
    have hxV : x ∉ V := fun h ↦ by
      rw [hP0 x h] at hθ
      norm_num at hθ
    rcases hθ.eq_or_lt with h | h
    · -- at the level there is a chart in the star of a vertex
      obtain ⟨t, ht, hxt⟩ := exists_face_mem_openFace X hxX
      obtain ⟨v, hvt, hv⟩ : ∃ v ∈ t, v ∈ V := by
        by_contra! hno
        have hxt' := openFace_subset_convexHull t hxt
        rw [vertexMap_eq_sum ht hxt', Finset.sum_congr rfl fun v hv ↦ by
          rw [show P v = 1 from if_neg (hno v hv), smul_eq_mul, mul_one],
          (bary_spec ht hxt').2.2.1] at h
        norm_num at h
      obtain ⟨U, f, hf, hxU⟩ := hchart v hv x hxX ((bary_pos_iff ht hxt v).2 hvt) fun e ↦
        hxV (e ▸ hv)
      obtain ⟨-, U', f', hf', hxU', -⟩ :=
        exists_chart_level hX (fun _ _ w _ ↦ hne w) hxX h.symm hf hxU
      rw [← hsup] at hf'
      obtain ⟨e, he, -⟩ := hf'.exists_halfSpace_chart ⟨x, hx⟩
      exact ⟨e, he.superset hxU'⟩
    · -- above the level the set is open
      obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 (isPiecewiseAffineOn_vertexMap hX P).1
        (Ioi (1 / 2)) isOpen_Ioi
      refine exists_halfSpace_chart_of_mem_manifoldInterior (mem_manifoldInterior_of_inter_eq
        (X := X.space \ V) hO ?_ (hOeq.subset ⟨h, hxX⟩).1 ⟨hxX, hxV⟩ hx (hint _))
      rw [hsup]
      ext y
      constructor
      · exact fun ⟨hy, hyO⟩ ↦ ⟨⟨hy.1, le_of_lt (hOeq.superset ⟨hyO, hy.1⟩).1⟩, hyO⟩
      · refine fun ⟨hy, hyO⟩ ↦ ⟨⟨hy.1, fun hyV ↦ ?_⟩, hyO⟩
        have := hy.2
        rw [hP0 y hyV] at this
        norm_num at this
  obtain ⟨S, hS, hSs⟩ := isCompactPolyhedron_derivedNhd (c := d) (V := Vᶜ) hX
  obtain ⟨W, hW, hWs⟩ := isCompactPolyhedron_derivedNhd (c := c) (V := Vᶜ) hX
  have hSm := ShortProofs.TuraevViroExtended.isCombinatorialManifoldWithBoundary_of_topological hS
    (hSs ▸ hT)
  obtain ⟨h, hh, hN, -, -⟩ := exists_bijOn_centres hX hc hd
  have hWm : W.IsCombinatorialManifoldWithBoundary 3 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (f := h) hSm hW (by
      rw [hSs, hWs]
      exact ⟨hh.isPiecewiseAffineOn.mono (derivedNhd_subset_space hc),
        hN Vᶜ ▸ (hh.bijOn.injOn.mono (derivedNhd_subset_space hc)).bijOn_image⟩)
  refine ⟨W, hWm, hWs, fun x hx ↦ ?_⟩
  have hun := derivedNhd_union_compl (V := V) hc
  have hxW : x ∈ W.space := hWs ▸ (hun.superset hx.1).resolve_left hx.2
  refine ⟨hxW, fun hb ↦ (mem_manifoldBoundary_iff_mem_space_boundary hW
    (isTopologicalManifoldWithBoundary_of_links hWm) ⟨x, hxW⟩).2 hb ?_⟩
  have hVN : V ⊆ derivedNhd X c V := fun v hv ↦ (vertex_mem_derivedNhd_iff hc (hV v hv)).2 hv
  have hcl := (isCompact_of_isCompactPolyhedron
    (isCompactPolyhedron_derivedNhd (c := c) (V := V) hX)).isClosed
  refine mem_manifoldInterior_of_inter_eq (X := X.space \ V) hcl.isOpen_compl ?_ hx.2
    ⟨hx.1, fun h ↦ hx.2 (hVN h)⟩ hxW (hint _)
  rw [hWs]
  ext y
  exact ⟨fun ⟨hy, hyO⟩ ↦ ⟨(hun.superset hy.1).resolve_left hyO, hyO⟩,
    fun ⟨hy, hyO⟩ ↦ ⟨⟨derivedNhd_subset_space hc hy, fun h ↦ hyO (hVN h)⟩, hyO⟩⟩

end GluingSpines

end Canon

namespace TetrahedralGluing

variable {σ : Type} (K : TetrahedralGluing σ)
  [Fintype (secondSubdivision K).Vertices] [DecidableEq (secondSubdivision K).Vertices]

/-- **The truncated gluing** is a three-manifold with the dual spine in its interior. -/
theorem exists_truncated [Finite σ] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥K.offVertices]
    {c : Finset ((secondSubdivision K).Vertices → ℝ) → (secondSubdivision K).Vertices → ℝ}
    (hc : IsCentreMap (SpineModels.realise
      (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex) c) :
    ∃ W : SimplicialComplex ℝ ((secondSubdivision K).Vertices → ℝ),
      W.IsCombinatorialManifoldWithBoundary 3 ∧
      W.space = HandleCalculus.derivedNhd (SpineModels.realise
        (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex) c
          (SpineModels.corner '' K.originalVertices)ᶜ ∧
      K.dualSpineComplex.space ⊆ W.space \ (W.boundary 3).space := by
  classical
  set X := SpineModels.realise
    (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex
  have hX : X.faces.Finite := SpineModels.finite_faces_realise _
  have hV := (K.originalVertices.toFinite.image SpineModels.corner).coe_toFinset
  obtain ⟨a⟩ := exists_homeomorph_offVertices hV
  rw [hV] at a
  let := a.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  obtain ⟨hmem, hchart⟩ : (∀ v ∈ SpineModels.corner '' K.originalVertices, {v} ∈ X.faces) ∧
      ∀ v ∈ SpineModels.corner '' K.originalVertices, ∀ x ∈ X.space, 0 < bary X v x → x ≠ v →
        ∃ U f, IsPLChartOn 3 X.space U f ∧ x ∈ U := by
    let : LinearOrder ((secondSubdivision K).Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
    have h := hasConeStars_secondSubdivision K hV
    exact ⟨fun v hv => h.vertex_mem v (hV.superset hv), fun v hv x hx hpos hne =>
      h.exists_chart (hV.superset hv) hx hpos hne⟩
  obtain ⟨W, hW, hWs, hint⟩ := exists_complex_derivedNhd_compl hX hmem hchart hc
  refine ⟨W, hW, hWs, fun x hx => hint ⟨((K.mem_space_dualSpineComplex_iff).1 hx).1, fun h => ?_⟩⟩
  -- near an original vertex the weight there is positive
  obtain ⟨C, hC, -, ⟨_, ⟨u, ⟨⟨⟨_, ρ⟩, _⟩, ⟨-, hρ, -⟩, hu⟩, rfl⟩, hCu⟩, hxC⟩ := mem_derivedNhd.1 h
  have hpos : 0 < x u := by
    refine convexHull_min (t := {z | 0 < z u}) (fun z hz => ?_)
      (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) u).isLinear 0) hxC
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    obtain ⟨s, -, hs⟩ := SpineModels.mem_faces_realise_iff.1 (hC.1 r hr)
    obtain ⟨w, hw, -, hwr⟩ := hc r (hC.1 r hr)
    rw [mem_ofPred_eq, ← hwr, Finset.sum_apply]
    refine Finset.sum_pos' (fun v hv => ?_) ⟨_, hCu r hr, ?_⟩
    · rw [← hs] at hv
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      exact mul_nonneg (hw _ (hs ▸ hv)).le
        ((Pi.single_nonneg.2 zero_le_one : 0 ≤ SpineModels.corner k) u)
    · simpa [SpineModels.corner] using hw _ (hCu r hr)
  obtain ⟨y, j, hj, hyj⟩ := ((K.mem_space_dualSpineComplex_iff).1 hx).2 u hpos.ne'
  obtain ⟨rfl, hcl⟩ := (subdivision K).cellLabels_eq (fun _ => rfl)
    ((congrArg Subtype.val hyj).trans hu.symm)
  have h0 : (0 : Fin 4) ∈ cellLabels ρ j :=
    (zero_mem_cellLabels_iff ρ j).2 ((ρ.symm_apply_eq.2 hρ.symm).trans_le (Fin.zero_le j))
  exact ((zero_mem_cellLabels_iff _ _).1 (hcl ▸ h0)).not_gt hj

end TetrahedralGluing
