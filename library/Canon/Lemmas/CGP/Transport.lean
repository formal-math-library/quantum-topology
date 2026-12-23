/-
The image of a decorated cobordism under an identification of collared bordisms.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.CGP.ClosedCobordism
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.AlgebraicTopology.RelativeMap

/-!
# Transport of decorated cobordisms

Let `M` be a decorated cobordism from `S` to `S'`, let `W'` be a second collared bordism between
the surfaces of `S` and `S'`, and let `ψ` be a diffeomorphism from the manifold of `M` to `W'`
which preserves the orientation and carries the collars of `M` to those of `W'` near the
boundary.  Then `W'` carries a decorated cobordism, the image of `M` under `ψ`: its graph is
the drawing of the graph of `M` with the embedding followed by `ψ`, its class is the pull-back
of the class of `M` along `ψ⁻¹`, and its weight is that of `M`.  It is diffeomorphic to `M`, and
the points of its graph are the images under `ψ` of the points of the graph of `M`.

## Main definitions and results

* `CGP.IsProductEnd.comp`: a product end followed by a map which respects the collars.
* `CGP.CobordismGraph.map`, `CGP.CobordismGraph.support_map`, `CGP.CobordismGraph.figure_map`:
  the image of a ribbon graph of a bordism, its points and its figure.
* `CGP.CobordismGraph.exists_colour_eq_of_mem_figure`,
  `CGP.CobordismGraph.exists_mem_figure_colour_eq`: the colours of the points of the figure of a
  ribbon graph are the colours of its ribbons.
* `CGP.DecoratedCobordism.map`: the image of a decorated cobordism.
* `CGP.DecoratedCobordism.isDiffeomorphic_map`: a decorated cobordism is diffeomorphic to its
  image.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- A product end stays a product end when the map is followed by a map `ψ` which carries the
collar `c` to the collar `c'` near the boundary. -/
theorem IsProductEnd.comp {F : ClosedOrientedManifold 2} {X Y : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {c' : EuclideanHalfSpace 1 × F.carrier → Y}
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ top a p) (ψ : X → Y) {ε : ℝ} (hε : 0 < ε)
    (hψ : ∀ q : EuclideanHalfSpace 1 × F.carrier, q.1.1 0 < ε → ψ (c q) = c' q) :
    IsProductEnd c' N (ψ ∘ φ) top a p := by
  obtain ⟨hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk01, hklim, hg, hdg, hq⟩ := h
  refine ⟨hc, hs, g, k, U, min δ ε, hU, haU, lt_min hδ hε,
    hk.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
    fun u hu => hk01 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, hklim, hg, hdg,
    fun q hqU u hu => ?_⟩
  have h1 := hq q hqU u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  refine ⟨h1.1, ?_⟩
  rw [Function.comp_apply, h1.2]
  refine hψ _ ?_
  have h2 : (Manifold.halfLineMk u).1 0 = max u 0 := Manifold.halfLineCoord_mk u
  change (Manifold.halfLineMk u).1 0 < ε
  rw [h2, max_eq_left hu.1.le]
  exact hu.2.trans_le (min_le_right _ _)

variable {S S' : DecoratedSurface r}

namespace CobordismGraph

variable {W W' : BordismB S.surface S'.surface}

/-- The image of a ribbon graph `T` of the bordism `W` under an identification `ψ` of `W` with
the bordism `W'`: the same drawing, with the embedding followed by `ψ`. -/
def map (T : CobordismGraph (S := S) (S' := S') W)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (hψ : IsBordismEquiv W W' ψ) :
    CobordismGraph (S := S) (S' := S') W' where
  bottom := T.bottom
  top := T.top
  diagram := T.diagram
  nhd := T.nhd
  chart h := ψ ∘ T.chart h
  isOpen_nhd := T.isOpen_nhd
  support_subset_nhd := T.support_subset_nhd
  contMDiffOn_chart h := ψ.contMDiff.comp_contMDiffOn (T.contMDiffOn_chart h)
  injOn_chart h := ψ.injective.comp_injOn (T.injOn_chart h)
  preservesAt_chart h p hp :=
    (hψ.1 _).comp (T.preservesAt_chart h p hp) (ψ.mdifferentiable (by simp) _)
      (((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hp)).mdifferentiableAt
        (by simp))
  bottom_end a ha := by
    obtain ⟨p, hp, h, hprod⟩ := T.bottom_end a ha
    obtain ⟨ε, hε, hin⟩ := hψ.2.1
    exact ⟨p, hp, h, hprod.comp ψ hε hin⟩
  marks_bottom p hp := by
    obtain ⟨a, ha, h, hprod⟩ := T.marks_bottom p hp
    obtain ⟨ε, hε, hin⟩ := hψ.2.1
    exact ⟨a, ha, h, hprod.comp ψ hε hin⟩
  top_end a ha := by
    obtain ⟨p, hp, h, hprod⟩ := T.top_end a ha
    obtain ⟨ε, hε, hout⟩ := hψ.2.2
    exact ⟨p, hp, h, hprod.comp ψ hε hout⟩
  marks_top p hp := by
    obtain ⟨a, ha, h, hprod⟩ := T.marks_top p hp
    obtain ⟨ε, hε, hout⟩ := hψ.2.2
    exact ⟨a, ha, h, hprod.comp ψ hε hout⟩

variable (T : CobordismGraph (S := S) (S' := S') W)
  (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (hψ : IsBordismEquiv W W' ψ)

/-- The points of the image of a ribbon graph are the images of its points. -/
theorem support_map : (T.map ψ hψ).support = ψ '' T.support := by
  have hin : ψ '' (W.inEnd '' (MarkedPoint.pt '' S.marks)) =
      W'.inEnd '' (MarkedPoint.pt '' S.marks) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hψ.apply_inEnd x
  have hout : ψ '' (W.outEnd '' (MarkedPoint.pt '' S'.marks)) =
      W'.outEnd '' (MarkedPoint.pt '' S'.marks) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hψ.apply_outEnd x
  have hmid : ψ '' (⋃ h, T.chart h '' (T.diagram.support ∩ openCube)) =
      ⋃ h, (T.map ψ hψ).chart h '' ((T.map ψ hψ).diagram.support ∩ openCube) := by
    rw [Set.image_iUnion]
    exact Set.iUnion_congr fun h => (Set.image_comp ψ (T.chart h) _).symm
  rw [CobordismGraph.support, CobordismGraph.support, Set.image_union, Set.image_union, hin,
    hout, hmid]

/-- The figure of the image of a ribbon graph is the image of its figure. -/
theorem figure_map : (T.map ψ hψ).figure = T.figure.map ψ := by
  by_cases h : T.nhd.Nonempty
  · have e1 : (T.map ψ hψ).figure = ManifoldFigure.ofChart (ψ ∘ T.chart h)
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2) :=
      iSup_pos (f := fun h' => ManifoldFigure.ofChart ((T.map ψ hψ).chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    have e2 : T.figure = ManifoldFigure.ofChart (T.chart h)
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2) :=
      iSup_pos (f := fun h' => ManifoldFigure.ofChart (T.chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    rw [e1, e2]
    refine (ManifoldFigure.map_ofChart ψ (T.chart h) _ (fun z _ => ψ.mdifferentiable (by simp) _)
      fun z hz => ?_).symm
    obtain ⟨⟨ρ, s, hs, a, -, b, -, c, rfl⟩, hcube⟩ := hz
    have hmem : T.diagram.strand ρ s ∈ T.nhd :=
      T.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hcube⟩
    exact ((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hmem)).mdifferentiableAt
      (by simp)
  · have e1 : (T.map ψ hψ).figure = ⊥ :=
      iSup_neg (f := fun h' => ManifoldFigure.ofChart ((T.map ψ hψ).chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    have e2 : T.figure = ⊥ :=
      iSup_neg (f := fun h' => ManifoldFigure.ofChart (T.chart h')
        ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)) h
    rw [e1, e2]
    exact Prod.ext (image_empty _).symm (image_empty _).symm

omit ψ in
/-- Every point of the figure of a ribbon graph of a bordism carries the colour of a ribbon of
the drawing. -/
theorem exists_colour_eq_of_mem_figure
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} (hz : z ∈ T.figure.1) :
    ∃ ρ, z.2.2.2 = T.diagram.colouring.ribbon ρ := by
  have hfig1 : T.figure.1 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 := by
    show (⨆ h, ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 = _
    rw [Prod.fst_iSup, Set.iSup_eq_iUnion]
  rw [hfig1] at hz
  obtain ⟨h, z₀, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩ := mem_iUnion.1 hz
  exact ⟨ρ, rfl⟩

omit ψ in
/-- A point of a ribbon of the drawing in the open cube gives a point of the figure of a ribbon
graph of a bordism, with the colour of the ribbon. -/
theorem exists_mem_figure_colour_eq (h : T.nhd.Nonempty) (ρ : Fin T.diagram.graph.ribbons)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hcube : T.diagram.strand ρ s ∈ openCube) :
    ∃ z ∈ T.figure.1, z.2.2.2 = T.diagram.colouring.ribbon ρ := by
  have hfig1 : T.figure.1 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 := by
    show (⨆ h, ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 = _
    rw [Prod.fst_iSup, Set.iSup_eq_iUnion]
  rw [hfig1]
  exact ⟨_, mem_iUnion.2 ⟨h, (T.diagram.strand ρ s,
    (1 * outward (T.diagram.graph.dir ρ)) • deriv (T.diagram.strand ρ) s,
    (1 : ℝ) • T.diagram.framing ρ s + (0 : ℝ) • deriv (T.diagram.strand ρ) s,
    T.diagram.colouring.ribbon ρ),
    ⟨⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube⟩, rfl⟩, rfl⟩

/-- The restriction of an identification of bordisms to the complement of a ribbon graph, with
values in the complement of the image of the graph. -/
def complMap : C(↥(T.support)ᶜ, ↥((T.map ψ hψ).support)ᶜ) :=
  ⟨fun x => ⟨ψ x, fun hx => x.2 (by
      rw [support_map] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact ψ.injective hyx ▸ hy)⟩,
    (ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The restriction of the inverse of an identification of bordisms to the complement of the
image of a ribbon graph, with values in the complement of the graph. -/
def complMapSymm : C(↥((T.map ψ hψ).support)ᶜ, ↥(T.support)ᶜ) :=
  ⟨fun x => ⟨ψ.symm x, fun hx => x.2
      ((T.support_map ψ hψ).ge ⟨_, hx, ψ.apply_symm_apply _⟩)⟩,
    (ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The restriction of an identification of bordisms carries base points to base points. -/
theorem mapsTo_complMap : MapsTo (T.complMap ψ hψ) T.basePoints (T.map ψ hψ).basePoints := by
  rintro x (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
  · exact Or.inl ⟨y, hy, (hψ.apply_inEnd y).symm.trans (congrArg ψ hyx)⟩
  · exact Or.inr ⟨y, hy, (hψ.apply_outEnd y).symm.trans (congrArg ψ hyx)⟩

/-- The restriction of the inverse of an identification of bordisms carries base points to base
points. -/
theorem mapsTo_complMapSymm :
    MapsTo (T.complMapSymm ψ hψ) (T.map ψ hψ).basePoints T.basePoints := by
  rintro x (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
  · refine Or.inl ⟨y, hy, ?_⟩
    change W.inEnd y = ψ.symm (x : W'.carrier)
    rw [← hyx, ← hψ.apply_inEnd y, ψ.symm_apply_apply]
  · refine Or.inr ⟨y, hy, ?_⟩
    change W.outEnd y = ψ.symm (x : W'.carrier)
    rw [← hyx, ← hψ.apply_outEnd y, ψ.symm_apply_apply]

/-- Pulling a class of the complement of a ribbon graph back along the restriction of `ψ⁻¹` and
then along the restriction of `ψ` gives the class back. -/
theorem map_complMap_map_complMapSymm
    (c : relativeCohomology ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      T.basePoints 1) :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (T.complMap ψ hψ)
      (T.mapsTo_complMap ψ hψ)
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (T.complMapSymm ψ hψ)
        (T.mapsTo_complMapSymm ψ hψ) c) = c := by
  have hid : MapsTo (ContinuousMap.id ↥(T.support)ᶜ) T.basePoints T.basePoints := fun _ h => h
  have hcomp : MapsTo ((T.complMapSymm ψ hψ).comp (T.complMap ψ hψ)) T.basePoints
      T.basePoints := (T.mapsTo_complMapSymm ψ hψ).comp (T.mapsTo_complMap ψ hψ)
  have heq : (T.complMapSymm ψ hψ).comp (T.complMap ψ hψ) = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Subtype.ext (ψ.symm_apply_apply _)
  rw [relativeCohomology.map_map ℤ _ 1 (T.complMapSymm ψ hψ) (T.complMap ψ hψ)
    (T.mapsTo_complMapSymm ψ hψ) (T.mapsTo_complMap ψ hψ) c hcomp,
    relativeCohomology.map_congr ℤ _ 1 hcomp hid heq, relativeCohomology.map_id]
  rfl

end CobordismGraph

namespace DecoratedCobordism

/-- The **image of a decorated cobordism** `M` under an identification `ψ` of its collared
bordism with a collared bordism `W'`: the decorated cobordism on `W'` whose graph is the image
of the graph of `M`, whose class is the pull-back of the class of `M` along `ψ⁻¹`, and whose
weight is the weight of `M`. -/
def map (M : DecoratedCobordism S S') (W' : BordismB S.surface S'.surface)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hψ : IsBordismEquiv M.toBordismB W' ψ) : DecoratedCobordism S S' where
  toBordismB := W'
  graph := M.graph.map ψ hψ
  cohomologyClass := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (M.graph.complMapSymm ψ hψ) (M.graph.mapsTo_complMapSymm ψ hψ) M.cohomologyClass
  restrict_in := by
    obtain ⟨ι, hι, hιv, hc⟩ := M.restrict_in
    refine ⟨(M.graph.complMap ψ hψ).comp ι, (M.graph.mapsTo_complMap ψ hψ).comp hι,
      fun x => (congrArg ψ (hιv x)).trans (hψ.apply_inEnd x), ?_⟩
    rw [← relativeCohomology.map_map ℤ _ 1 (M.graph.complMap ψ hψ) ι
      (M.graph.mapsTo_complMap ψ hψ) hι, M.graph.map_complMap_map_complMapSymm ψ hψ, hc]
  restrict_out := by
    obtain ⟨ι, hι, hιv, hc⟩ := M.restrict_out
    refine ⟨(M.graph.complMap ψ hψ).comp ι, (M.graph.mapsTo_complMap ψ hψ).comp hι,
      fun x => (congrArg ψ (hιv x)).trans (hψ.apply_outEnd x), ?_⟩
    rw [← relativeCohomology.map_map ℤ _ 1 (M.graph.complMap ψ hψ) ι
      (M.graph.mapsTo_complMap ψ hψ) hι, M.graph.map_complMap_map_complMapSymm ψ hψ, hc]
  compatible ρ := by
    obtain ⟨h, p, u, v, y, γ, hd, hnhd, hγ, hdeg⟩ := M.compatible ρ
    refine ⟨h, p, u, v, M.graph.complMap ψ hψ y, γ.map (M.graph.complMap ψ hψ).continuous, hd,
      hnhd, fun t => congrArg ψ (hγ t), ?_⟩
    rw [← relativeCohomology.evalLoop_map (M.graph.complMap ψ hψ) (M.graph.mapsTo_complMap ψ hψ),
      M.graph.map_complMap_map_complMapSymm ψ hψ]
    exact hdeg
  weight := M.weight
  admissible x' hx' := by
    have himg : ∀ z : M.toBordismB.carrier, z ∈ connectedComponent (ψ.symm x') →
        ψ z ∈ connectedComponent x' := by
      intro z hz
      have h1 := ψ.continuous.image_connectedComponent_subset (ψ.symm x') ⟨z, hz, rfl⟩
      rwa [ψ.apply_symm_apply] at h1
    have hdisj : Disjoint (connectedComponent (ψ.symm x')) (range M.toBordismB.inEnd) := by
      rw [Set.disjoint_left]
      rintro z hz ⟨b, rfl⟩
      exact Set.disjoint_left.1 hx' (himg _ hz) ⟨b, (hψ.apply_inEnd b).symm⟩
    rcases M.admissible (ψ.symm x') hdisj with ⟨y, γ, hy, hn⟩ | ⟨h, ρ, s, hs, hmem, hproj⟩
    · refine Or.inl ⟨M.graph.complMap ψ hψ y, γ.map (M.graph.complMap ψ hψ).continuous,
        himg _ hy, fun n => ?_⟩
      rw [← relativeCohomology.evalLoop_map (M.graph.complMap ψ hψ)
        (M.graph.mapsTo_complMap ψ hψ), M.graph.map_complMap_map_complMapSymm ψ hψ]
      exact hn n
    · exact Or.inr ⟨h, ρ, s, hs, himg _ hmem, hproj⟩

/-- **A decorated cobordism is diffeomorphic to its image** under an identification of collared
bordisms: the identification carries the graph onto the graph and pulls the class of the image
back to the class of the cobordism. -/
theorem isDiffeomorphic_map (M : DecoratedCobordism S S') (W' : BordismB S.surface S'.surface)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hψ : IsBordismEquiv M.toBordismB W' ψ) : M.IsDiffeomorphic (M.map W' ψ hψ) :=
  ⟨ψ, hψ, ManifoldFigure.IsSame.of_eq (M.graph.figure_map ψ hψ).symm,
    ⟨M.graph.complMap ψ hψ, M.graph.mapsTo_complMap ψ hψ, fun _ => rfl,
      M.graph.map_complMap_map_complMapSymm ψ hψ M.cohomologyClass⟩, rfl⟩

end DecoratedCobordism

end CGP
