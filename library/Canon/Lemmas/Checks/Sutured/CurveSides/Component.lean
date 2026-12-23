/-
The components of `R(γ)` as topological surfaces, with bands around the closed curves of a surface.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Regions
import Canon.Lemmas.Sutured.SideSurface
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# The components of `R(γ)`

A component of `R(γ)` is a compact oriented topological surface whose boundary consists of its
points in the annuli.  A closed component of its intersection with a decomposing surface is the
middle circle of a band.

## Main results

* `Checks.CurveSides.isTopologicalManifold_component`,
  `Checks.CurveSides.mem_boundary_component_iff`,
  `Checks.CurveSides.nonempty_rOrientation_component`
* `Checks.CurveSides.nonempty_component_inter_annuli`: in a balanced sutured manifold the boundary
  is not empty.
* `Checks.CurveSides.exists_curve_eq`, `Checks.CurveSides.exists_band`
* `Checks.CurveSides.exists_isOutwardPointing_mfderiv`: decomposing surfaces are transverse to the
  boundary.
-/

open Set Topology TopManifold Sutured Sutured.SuturedManifold Sutured.GoodSurface
open scoped Manifold ContDiff

namespace Checks.CurveSides

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

section

variable {σ : ℝ} {P : Set M}

/-- A side of the sutures is a topological surface. -/
theorem isTopologicalManifold_side (hP : γ.IsSide σ P) : IsTopologicalManifold 2 P := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  refine isTopologicalManifold_of_compactSpace fun x => ?_
  obtain ⟨φ, hφ⟩ := hP.exists_chart x
  exact ⟨φ.trans (halfSpaceAppend 1 1).toOpenPartialHomeomorph, by simp [hφ]⟩

/-- The boundary of a side consists of its points in the annuli. -/
theorem mem_boundary_side_iff (hP : γ.IsSide σ P) (x : P) :
    x ∈ boundary 2 P ↔ (x : M) ∈ γ.annuli := by
  constructor
  · intro hx
    by_contra ha
    let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
      Manifold.BoundaryChart.boundaryChartedSpace 3 M
    obtain ⟨O, hO, hxO, hOP⟩ := mem_nhdsWithin.1 (hP.mem_nhds_boundary x x.2 ha)
    let U : TopologicalSpace.Opens ((𝓡∂ 3).boundary M) :=
      ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val⟩
    let j : U → P := fun u => ⟨u.1.1, hOP ⟨u.2, u.1.2⟩⟩
    have hj : IsOpenEmbedding j := by
      have hjc : Continuous j :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have hji : Function.Injective j := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun w : P => (w : M)) h))
      exact .of_continuous_injective_isOpenMap hjc hji
        (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
          (F := EuclideanSpace ℝ (Fin 2)) rfl continuous_subtype_val Subtype.val_injective
          (fun p => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) p, mem_chart_source _ p⟩)
          (isTopologicalManifold_side hP).exists_halfSpace_chart hjc hji)
    have h := (mem_boundary_iff_of_isOpenEmbedding hj ⟨⟨x, hP.subset_boundary x.2⟩, hxO⟩).1 hx
    rw [boundary_eq_empty_of_chartedSpace] at h
    exact h
  · intro ha
    obtain ⟨i, z, hiz⟩ := hP.exists_eq_collar_of_mem_annuli x.2 ha
    obtain ⟨c, hc, hc0⟩ := hP.exists_collar
    let d : EuclideanHalfSpace 1 × Circle → P := fun p => c (p.1, (i, p.2))
    have hd : IsOpenEmbedding d := hc.comp (((Homeomorph.refl _).isOpenEmbedding).prodMap
      (.of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => (Prod.ext_iff.1 h).2)
        fun V hV => by
          rw [show (fun w : Circle => (i, w)) '' V = {i} ×ˢ V by
            ext ⟨j, w⟩
            simp [eq_comm, and_comm]]
          exact (isOpen_discrete _).prod hV))
    have hx : d (Manifold.halfLineMk 0, z) = x := Subtype.ext ((hc0 i z).trans hiz.symm)
    rw [← hx, mem_boundary_iff_of_isOpenEmbedding hd]
    refine (mem_boundary_prod_iff (k := 1) (m := 1) ⟨.refl _, mem_univ _⟩
      ⟨chartAt (EuclideanSpace ℝ (Fin 1)) z, mem_chart_source _ z⟩).2 ?_
    rw [boundary_halfSpace]
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0
    exact Manifold.halfLineCoord_mk_of_nonneg le_rfl

end

/-- The part of each sign is a side of the sutures. -/
theorem isSide_signedPart (σ : ℤˣ) : γ.IsSide ((σ : ℤ) : ℝ) (signedPart γ σ) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using γ.isSide_rPlus
  · simpa using γ.isSide_rMinus

/-- Every point of `R(γ)` lies in the part of one of the signs. -/
theorem exists_mem_signedPart {v : M} (hv : v ∈ γ.surfaceR) : ∃ σ : ℤˣ, v ∈ signedPart γ σ := by
  rcases hv with h | h
  · exact ⟨1, by simpa using h⟩
  · exact ⟨-1, by simpa using h⟩

/-- A component of `R(γ)` is open in its part. -/
theorem isOpenEmbedding_component {σ : ℤˣ} {v : M} (hv : v ∈ signedPart γ σ) :
    IsOpenEmbedding (inclusion (connectedComponentIn_surfaceR_subset hv)) := by
  have := (isSide_signedPart (γ := γ) σ).locallyConnectedSpace
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [range_inclusion, isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
    fun y hy => ?_
  have h : (Subtype.val '' connectedComponent x : Set M) ⊆ connectedComponentIn γ.surfaceR x :=
    (isPreconnected_connectedComponent.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ mem_connectedComponent) (by
          rintro _ ⟨q, -, rfl⟩
          exact signedPart_subset_surfaceR σ q.2)
  show (y : M) ∈ connectedComponentIn γ.surfaceR v
  rw [connectedComponentIn_eq hx]
  exact h (mem_image_of_mem _ hy)

/-- A component of `R(γ)` is a topological surface. -/
theorem isTopologicalManifold_component {v : M} (hv : v ∈ γ.surfaceR) :
    IsTopologicalManifold 2 (connectedComponentIn γ.surfaceR v) := by
  obtain ⟨σ, hσ⟩ := exists_mem_signedPart hv
  exact (isTopologicalManifold_side (isSide_signedPart σ)).of_isOpenEmbedding
    (isOpenEmbedding_component hσ)

/-- The boundary of a component of `R(γ)` consists of its points in the annuli. -/
theorem mem_boundary_component_iff {v : M} (hv : v ∈ γ.surfaceR)
    (x : connectedComponentIn γ.surfaceR v) :
    x ∈ boundary 2 (connectedComponentIn γ.surfaceR v) ↔ (x : M) ∈ γ.annuli := by
  obtain ⟨σ, hσ⟩ := exists_mem_signedPart hv
  rw [← mem_boundary_iff_of_isOpenEmbedding (isOpenEmbedding_component hσ),
    mem_boundary_side_iff (isSide_signedPart σ)]

/-- A component of `R(γ)` is compact. -/
theorem compactSpace_component (v : M) : CompactSpace (connectedComponentIn γ.surfaceR v) := by
  have hR : IsClosed γ.surfaceR := γ.isClosed_rPlus.union γ.isClosed_rMinus
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  by_cases hv : v ∈ γ.surfaceR
  · rw [connectedComponentIn_eq_image hv]
    exact hR.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hv]
    exact isClosed_empty

/-- The points of `R(γ)` lie in the boundary of `M`. -/
theorem surfaceR_subset_boundary : γ.surfaceR ⊆ (𝓡∂ 3).boundary M := fun x hx => by
  rw [γ.boundary_eq]
  exact .inl (.inl hx)

/-- A component of `R(γ)` is oriented. -/
theorem nonempty_rOrientation_component {v : M} (hv : v ∈ γ.surfaceR) :
    Nonempty (ROrientation ℤ 2 ↥(boundary 2 (connectedComponentIn γ.surfaceR v))ᶜ) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := Manifold.BoundaryChart.isManifold_boundary 3 M
  obtain ⟨oM, -⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2)
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M) o
  have h1 := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 2)).1 ⟨oM⟩
  rw [finrank_euclideanSpace_fin] at h1
  obtain ⟨ν⟩ := h1
  set V := connectedComponentIn γ.surfaceR v
  have hV := isTopologicalManifold_component hv
  have hbo : IsOpen (boundary 2 V)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hV.exists_halfSpace_chart).isOpen_compl
  have hVi : IsTopologicalManifold 2 ↥(boundary 2 V)ᶜ := hV.of_isOpen hbo
  let j : ↥(boundary 2 V)ᶜ → (𝓡∂ 3).boundary M := fun x =>
    ⟨x.1.1, surfaceR_subset_boundary (connectedComponentIn_subset _ _ x.1.2)⟩
  have hjc : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hji : Function.Injective j := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun w : (𝓡∂ 3).boundary M => (w : M)) h))
  have hj : IsOpenEmbedding j := .of_continuous_injective_isOpenMap hjc hji
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) rfl continuous_id Function.injective_id
      (hVi.boundary_eq_empty_iff.1 (by
        rw [boundary_subtype_of_isOpen hbo]
        ext x
        exact ⟨fun hx => x.2 hx, fun hx => hx.elim⟩))
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩) hjc hji)
  have : CompactSpace ((𝓡∂ 3).boundary M) :=
    isCompact_iff_compactSpace.1 (((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).isCompact)
  obtain ⟨μ, -⟩ := ROrientation.exists_map_eq j hj ν
  exact ⟨μ⟩

/-- In a balanced sutured manifold every component of `R(γ)` has boundary. -/
theorem nonempty_component_inter_annuli (hγ : γ.IsBalanced) {v : M} (hv : v ∈ γ.surfaceR) :
    (connectedComponentIn γ.surfaceR v ∩ γ.annuli).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_mem_signedPart hv
  have hP := isSide_signedPart (γ := γ) σ
  obtain ⟨i, z, hz⟩ := hP.exists_collar_mem_connectedComponentIn hγ.2.2 hσ
  exact ⟨_, connectedComponentIn_mono _ (GoodSurface.signedPart_subset_surfaceR σ) hz,
    mem_iUnion.2 ⟨i, _, hP.neg_one_le, rfl⟩⟩

variable (S : DecomposingSurface γ)

/-- A closed component of the intersection of a decomposing surface with a component of `R(γ)` is a
boundary curve of the surface. -/
theorem exists_curve_eq {v y : M} (hy : y ∈ S.carrier ∩ connectedComponentIn γ.surfaceR v)
    (hC : Nonempty
      (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y ≃ₜ Circle)) :
    ∃ x : (𝓡∂ 2).boundary S.Surface, curve S x =
      connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y := by
  have hsub : S.carrier ∩ connectedComponentIn γ.surfaceR v ⊆ S.carrier ∩ (𝓡∂ 3).boundary M :=
    inter_subset_inter_right _ ((connectedComponentIn_subset _ _).trans surfaceR_subset_boundary)
  obtain ⟨x, rfl⟩ : y ∈ range (curvePoint S) := by
    rw [range_curvePoint]
    exact hsub hy
  obtain ⟨e⟩ := hC
  exact ⟨x, (eq_curve_of_homeomorph_circle S e (subset_curve S isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans hsub) (mem_connectedComponentIn hy))).symm⟩

/-- A boundary curve in a component of `R(γ)` is the middle circle of a band in it. -/
theorem exists_band {v : M} (hv : v ∈ γ.surfaceR) {x : (𝓡∂ 2).boundary S.Surface}
    (hx : curve S x ⊆ connectedComponentIn γ.surfaceR v) :
    ∃ u : Circle × ℝ → connectedComponentIn γ.surfaceR v, IsOpenEmbedding u ∧
      range (fun z => (u (z, 0) : M)) = curve S x := by
  obtain ⟨σ, hσ⟩ := exists_mem_signedPart hv
  have hxσ : curve S x ⊆ openPart γ σ := by
    have h1 := hx.trans (connectedComponentIn_surfaceR_subset hσ)
    refine subset_sdiff.2 ⟨h1, disjoint_annuli_of_subset_surfaceR S ?_⟩
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact .inl (by simpa using h1)
    · exact .inr (by simpa using h1)
  obtain ⟨e⟩ := nonempty_homeomorph_curve S x
  let h : connectedComponent x ≃ₜ Circle := ((isEmbedding_curvePoint S).homeomorphImage _).trans e
  let β := OpenPartialHomeomorph.univBall (0 : ℝ) 1
  have hβ : IsOpenEmbedding β := β.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hβ1 : ∀ t, β t ∈ Icc (-1 : ℝ) 1 := fun t => by
    have := β.map_source (x := t) (by simp [β])
    rw [OpenPartialHomeomorph.univBall_target _ one_pos, Real.ball_eq_Ioo] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hmem : ∀ (p : connectedComponent x), ∀ s ∈ Icc (-1 : ℝ) 1,
      S.tube (p.1.1, s) ∈ connectedComponentIn γ.surfaceR v := fun p s hs => by
    have hp : curvePoint S p.1 ∈ curve S x := mem_image_of_mem _ p.2
    rw [connectedComponentIn_eq (hx hp)]
    have hc : Continuous fun s => S.tube (p.1.1, s) :=
      S.isDecomposingTube.1.continuous.comp (by fun_prop)
    refine (isPreconnected_Icc.image (fun s => S.tube (p.1.1, s))
      hc.continuousOn).subset_connectedComponentIn ⟨0, by simp, rfl⟩ ?_ ⟨s, hs, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    exact signedPart_subset_surfaceR σ (tube_mem_openPart S (hxσ hp) hr).1
  let u : Circle × ℝ → connectedComponentIn γ.surfaceR v := fun p =>
    ⟨S.tube ((h.symm p.1).1.1, β p.2), hmem _ _ (hβ1 _)⟩
  have huc : Continuous u := (S.isDecomposingTube.1.continuous.comp
    ((continuous_subtype_val.comp (continuous_subtype_val.comp
      (h.symm.continuous.comp continuous_fst))).prodMk
        (hβ.continuous.comp continuous_snd))).subtype_mk _
  have hui : Function.Injective u := fun p q hpq => by
    have h1 := S.isDecomposingTube.2.1.injective (congrArg Subtype.val hpq)
    exact Prod.ext (h.symm.injective (Subtype.ext (Subtype.ext (congrArg Prod.fst h1))))
      (hβ.injective (congrArg Prod.snd h1))
  refine ⟨u, .of_continuous_injective_isOpenMap huc hui
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 1) × ℝ)
      (F := EuclideanSpace ℝ (Fin 2)) (by simp) continuous_subtype_val Subtype.val_injective
      (fun p => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (.refl ℝ), by simp⟩)
      (isTopologicalManifold_component hv).exists_halfSpace_chart huc hui), ?_⟩
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(h.symm z).1, (h.symm z).2, ?_⟩
    show S.tube _ = S.tube _
    rw [OpenPartialHomeomorph.univBall_apply_zero]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨h ⟨p, hp⟩, ?_⟩
    show S.tube _ = S.tube _
    rw [OpenPartialHomeomorph.univBall_apply_zero, h.symm_apply_apply]

/-- **A decomposing surface is transverse to the boundary of `M`**: at each point of its boundary
some vector tangent to the surface points out of `M`. -/
theorem exists_isOutwardPointing_mfderiv {x : S.Surface}
    (hx : x ∈ (𝓡∂ 2).boundary S.Surface) :
    ∃ a : TangentSpace (𝓡∂ 2) x, Manifold.IsOutwardPointing (𝓡∂ 3) (S.tube (x, 0))
      (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun y => S.tube (y, 0)) x a) := by
  have hsm := S.isDecomposingTube.1
  have hbij := S.isDecomposingTube.2.2.1
  have hbd := S.isDecomposingTube.2.2.2.1
  obtain ⟨a, ha'⟩ := Manifold.exists_isOutwardPointing (I := 𝓡∂ 2) (p := x) hx
  obtain ⟨ε, hε, ha⟩ := ha'.2
  have hout : Manifold.IsOutwardPointing ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (x, (0 : ℝ))
      ((a, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    refine ⟨?_, ε, hε, fun t h0 h2 => ?_⟩
    · show (x, (0 : ℝ)) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S.Surface × ℝ)
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨hx, mem_univ _⟩
    · rw [extChartAt_prod, modelWithCorners_prod_coe, range_prodMap, interior_prod_eq]
      exact ⟨ha t h0 h2, by simp⟩
  have hb : (𝓡∂ 3).IsBoundaryPoint (S.tube (x, 0)) := (hbd (x, 0)).2 hx
  have hd0 : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) :=
    (hsm (x, 0)).mdifferentiableAt (by simp)
  have h := hout.map_mfderiv hd0 (hbij (x, 0)) hb
  refine ⟨a, ?_⟩
  have hd : mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y : S.Surface => (y, (0 : ℝ))) x a =
      ((a, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    have h1 := mfderiv_prodMk (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (I'' := 𝓘(ℝ, ℝ)) (x := x)
      (f := fun y : S.Surface => y) (g := fun _ => (0 : ℝ)) mdifferentiableAt_id
      mdifferentiableAt_const
    rw [h1]
    refine Prod.ext ?_ ?_
    · exact congrArg (fun L => L a) (mfderiv_id (I := 𝓡∂ 2) (x := x))
    · exact congrArg (fun L => L a) (mfderiv_const (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
        (x := x) (c := (0 : ℝ)))
  have hc := mfderiv_comp_apply (I := 𝓡∂ 2) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I'' := 𝓡∂ 3) x
    (g := S.tube) (f := fun y : S.Surface => (y, (0 : ℝ)))
    hd0 (mdifferentiableAt_id.prodMk mdifferentiableAt_const) a
  rw [hd] at hc
  have hc' : mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun y => S.tube (y, 0)) x a = _ := hc
  rw [hc']
  exact h

end Checks.CurveSides
