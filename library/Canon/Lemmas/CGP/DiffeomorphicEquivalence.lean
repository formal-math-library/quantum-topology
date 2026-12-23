/-
Diffeomorphism of decorated cobordisms is symmetric and transitive.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.CGP.VoidGraph
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.AlgebraicTopology.RelativeMap

/-!
# Diffeomorphic decorated cobordisms

`CGP.DecoratedCobordism.IsDiffeomorphic` is a relation between decorated cobordisms from one
decorated surface to another.  The inverse of a diffeomorphism of decorated cobordisms and the
composite of two of them are diffeomorphisms of decorated cobordisms, so the relation is
symmetric and transitive.

## Main results

* `CGP.IsBordismEquiv.symm`, `CGP.IsBordismEquiv.trans`: inverses and composites of
  identifications of collared bordisms.
* `CGP.ManifoldFigure.map_map`: the image of a figure under a composite.
* `CGP.ManifoldFigure.IsSame.refl`, `.symm`, `.trans`, `.map`: being the same figure up to the
  parametrisations of the coupons is an equivalence relation, kept by the image under a map.
* `CGP.ManifoldFigure.isSame_ofChart_image`: the two images of a figure of space in a manifold,
  with squares moved one by one or with all their parametrisations, are the same figure.
* `CGP.CobordismGraph.iUnion_chart_image_support_eq`: the points of a graph inside the bordism
  are the points of its figure.
* `CGP.DecoratedCobordism.image_support_of_isSame`: a diffeomorphism of bordisms that carries
  the figure of one graph to the figure of another, up to the parametrisations of the coupons,
  carries the points of the first graph onto those of the second.
* `CGP.DecoratedCobordism.IsDiffeomorphic.refl`, `CGP.DecoratedCobordism.IsDiffeomorphic.symm`, `CGP.DecoratedCobordism.IsDiffeomorphic.trans`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

namespace CGP

/-- The inverse of an identification of collared bordisms is an identification of collared
bordisms. -/
theorem IsBordismEquiv.symm {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier} (h : IsBordismEquiv W W' ψ) :
    IsBordismEquiv W' W ψ.symm := by
  obtain ⟨ho, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  refine ⟨ho.diffeomorph_symm, ⟨ε, hε, fun p hp => ?_⟩, ⟨δ, hδ, fun p hp => ?_⟩⟩
  · rw [← hin p hp, ψ.symm_apply_apply]
  · rw [← hout p hp, ψ.symm_apply_apply]

/-- The composite of two identifications of collared bordisms is an identification of collared
bordisms. -/
theorem IsBordismEquiv.trans {m : ℕ} {M N : ClosedOrientedManifold m} {W W' W'' : BordismB M N}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier}
    {ψ' : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W''.carrier}
    (h : IsBordismEquiv W W' ψ) (h' : IsBordismEquiv W' W'' ψ') :
    IsBordismEquiv W W'' (ψ.trans ψ') := by
  obtain ⟨ho, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  obtain ⟨ho', ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩⟩ := h'
  refine ⟨ho.diffeomorph_trans ho', ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩,
    ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩⟩
  · show ψ' (ψ (W.inCollar p)) = W''.inCollar p
    rw [hin p (lt_of_lt_of_le hp (min_le_left _ _)),
      hin' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · show ψ' (ψ (W.outCollar p)) = W''.outCollar p
    rw [hout p (lt_of_lt_of_le hp (min_le_left _ _)),
      hout' p (lt_of_lt_of_le hp (min_le_right _ _))]

/-- An identification of collared bordisms carries the incoming end to the incoming end. -/
theorem IsBordismEquiv.apply_inEnd {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier} (h : IsBordismEquiv W W' ψ)
    (x : M.carrier) : ψ (W.inEnd x) = W'.inEnd x := by
  obtain ⟨-, ⟨ε, hε, hin⟩, -⟩ := h
  refine hin (Manifold.halfLineMk 0, x) ?_
  simpa [Manifold.halfLineMk] using hε

/-- An identification of collared bordisms carries the outgoing end to the outgoing end. -/
theorem IsBordismEquiv.apply_outEnd {m : ℕ} {M N : ClosedOrientedManifold m}
    {W W' : BordismB M N} {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier}
    (h : IsBordismEquiv W W' ψ) (y : N.carrier) : ψ (W.outEnd y) = W'.outEnd y := by
  obtain ⟨-, -, ⟨δ, hδ, hout⟩⟩ := h
  refine hout (Manifold.halfLineMk 0, y) ?_
  simpa [Manifold.halfLineMk] using hδ

variable {r : ℕ}

/-- The image of a figure under a composite of two maps which are differentiable at the points
of the figure is the image under the second map of its image under the first. -/
theorem ManifoldFigure.map_map {X Y Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] (f : X → Y) (g : Y → Z)
    (T : ManifoldFigure r X)
    (hf : ∀ z ∈ T.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z.1)
    (hg : ∀ z ∈ T.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g (f z.1)) :
    (T.map f).map g = T.map (g ∘ f) := by
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' ((fun z => _) '' T.1) = (fun z => _) '' T.1
    rw [Set.image_image]
    refine Set.image_congr fun z hz => ?_
    rw [mfderiv_comp z.1 (hg z hz) (hf z hz)]
    rfl
  · change (fun w => _) '' ((fun w => _) '' T.2) = (fun w => _) '' T.2
    rw [Set.image_image]
    rfl

/-- The points of the image of a figure under a map are the images of the points of the
figure. -/
theorem ManifoldFigure.fst_image_map {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (f : X → Y) (T : ManifoldFigure r X) :
    Sigma.fst '' (T.map f).1 = f '' (Sigma.fst '' T.1) := by
  change Sigma.fst '' ((fun z => _) '' T.1) = _
  rw [Set.image_image, Set.image_image]

/-- The points of the squares of the image of a figure under a map are the images of the points
of the squares of the figure. -/
theorem ManifoldFigure.iUnion_range_map {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (f : X → Y) (T : ManifoldFigure r X) :
    (⋃ w ∈ (T.map f).2, range w.1) = f '' ⋃ w ∈ T.2, range w.1 := by
  change (⋃ w ∈ (fun w : (unitSquare → X) × CategoryTheory.Arrow (WeightModuleB r) =>
    (f ∘ w.1, w.2)) '' T.2, range w.1) = _
  rw [Set.biUnion_image, Set.image_iUnion₂]
  exact Set.iUnion₂_congr fun w _ => Set.range_comp f w.1

section IsSame

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- A figure is the same figure as itself. -/
theorem ManifoldFigure.IsSame.refl (T : ManifoldFigure r X) : T.IsSame T :=
  ⟨rfl, fun w hw => ⟨w, hw, rfl, IsSameCoupon.refl w.1⟩,
    fun w hw => ⟨w, hw, rfl, IsSameCoupon.refl w.1⟩⟩

/-- Equal figures are the same figure. -/
theorem ManifoldFigure.IsSame.of_eq {T T' : ManifoldFigure r X} (h : T = T') : T.IsSame T' :=
  h ▸ ManifoldFigure.IsSame.refl T

/-- Being the same figure up to the parametrisations of the coupons is symmetric. -/
theorem ManifoldFigure.IsSame.symm {T T' : ManifoldFigure r X} (h : T.IsSame T') :
    T'.IsSame T := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, fun w' hw' => ?_, fun w hw => ?_⟩
  · obtain ⟨w, hw, hc, hs⟩ := h3 w' hw'
    exact ⟨w, hw, hc.symm, hs.symm⟩
  · obtain ⟨w', hw', hc, hs⟩ := h2 w hw
    exact ⟨w', hw', hc.symm, hs.symm⟩

/-- Being the same figure up to the parametrisations of the coupons is transitive. -/
theorem ManifoldFigure.IsSame.trans {T T' T'' : ManifoldFigure r X} (h : T.IsSame T')
    (h' : T'.IsSame T'') : T.IsSame T'' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨h1.trans h1', fun w hw => ?_, fun w'' hw'' => ?_⟩
  · obtain ⟨w', hw', hc, hs⟩ := h2 w hw
    obtain ⟨w'', hw'', hc', hs'⟩ := h2' w' hw'
    exact ⟨w'', hw'', hc'.trans hc, hs.trans hs'⟩
  · obtain ⟨w', hw', hc', hs'⟩ := h3' w'' hw''
    obtain ⟨w, hw, hc, hs⟩ := h3 w' hw'
    exact ⟨w, hw, hc'.trans hc, hs.trans hs'⟩

/-- The images under a map of two figures which are the same up to the parametrisations of
their coupons are the same up to the parametrisations of their coupons. -/
theorem ManifoldFigure.IsSame.map (f : X → Y) {T T' : ManifoldFigure r X} (h : T.IsSame T') :
    (T.map f).IsSame (T'.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · change (fun z => _) '' T.1 = (fun z => _) '' T'.1
    rw [h1]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', hc, hs⟩ := h2 w hw
    exact ⟨_, ⟨w', hw', rfl⟩, hc, hs.comp_left f⟩
  · rintro _ ⟨w', hw', rfl⟩
    obtain ⟨w, hw, hc, hs⟩ := h3 w' hw'
    exact ⟨_, ⟨w, hw, rfl⟩, hc, hs.comp_left f⟩

/-- Two figures which are the same up to the parametrisations of their coupons have the same
points on their ribbons and the same points on their coupons. -/
theorem ManifoldFigure.IsSame.points_eq {T T' : ManifoldFigure r X} (h : T.IsSame T') :
    Sigma.fst '' T.1 ∪ ⋃ w ∈ T.2, range w.1 = Sigma.fst '' T'.1 ∪ ⋃ w ∈ T'.2, range w.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1]
  congr 1
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨w, hw, hx⟩
    obtain ⟨w', hw', -, hs⟩ := h2 w hw
    exact ⟨w', hw', by rw [hs.range_eq]; exact hx⟩
  · rintro ⟨w', hw', hx⟩
    obtain ⟨w, hw, -, hs⟩ := h3 w' hw'
    exact ⟨w, hw, by rw [← hs.range_eq]; exact hx⟩

/-- The image in a 3-manifold of a figure of space, with its squares moved one by one, is the same
figure, up to the parametrisations of the coupons, as its image as the figure of a ribbon graph
(`RibbonGraphB.Figure.image`), in which every coupon comes with all its parametrisations. -/
theorem ManifoldFigure.isSame_ofChart_image (φ : ℝ × ℝ × ℝ → X)
    (F : Figure (WeightModuleB r)) :
    (ManifoldFigure.ofChart φ F).IsSame (Figure.image (𝓡∂ (2 + 1)) φ F) := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro _ ⟨w₀, hw₀, rfl⟩
    exact ⟨(φ ∘ w₀.1, w₀.2), ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩, rfl, IsSameCoupon.refl _⟩
  · rintro w' ⟨w₀, hw₀, hc, hs⟩
    exact ⟨(φ ∘ w₀.1, w₀.2), ⟨w₀, hw₀, rfl⟩, hc, hs⟩

end IsSame

variable [NeZero r] {S S' : DecoratedSurface r}

/-- The points inside the bordism of a ribbon graph in a bordism between decorated surfaces are
the points of its figure: the points of the ribbons and the points of the coupons. -/
theorem CobordismGraph.iUnion_chart_image_support_eq {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) :
    (⋃ h, T.chart h '' (T.diagram.support ∩ openCube)) =
      Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1 := by
  have hfig1 : T.figure.1 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 := by
    show (⨆ h, ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 = _
    rw [Prod.fst_iSup, Set.iSup_eq_iUnion]
  have hfig2 : T.figure.2 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).2 := by
    show (⨆ h, ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).2 = _
    rw [Prod.snd_iSup, Set.iSup_eq_iUnion]
  ext x
  constructor
  · intro hx
    obtain ⟨h, q, ⟨hq, hcube⟩, rfl⟩ := mem_iUnion.1 hx
    rcases hq with hq | hq
    · obtain ⟨ρ, hρ⟩ := mem_iUnion.1 hq
      obtain ⟨s, hs, rfl⟩ := hρ
      have hmem : ∃ z ∈ T.figure.1, z.1 = T.chart h (T.diagram.strand ρ s) := by
        rw [hfig1]
        exact ⟨_, mem_iUnion.2 ⟨h, (T.diagram.strand ρ s,
          (1 * outward (T.diagram.graph.dir ρ)) • deriv (T.diagram.strand ρ) s,
          (1 : ℝ) • T.diagram.framing ρ s + (0 : ℝ) • deriv (T.diagram.strand ρ) s,
          T.diagram.colouring.ribbon ρ),
          ⟨⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube⟩, rfl⟩, rfl⟩
      obtain ⟨z, hz, hz1⟩ := hmem
      exact Or.inl ⟨z, hz, hz1⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hq
      obtain ⟨q₀, hq₀, rfl⟩ := hc
      refine Or.inr (mem_iUnion₂.2 ⟨(T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c),
        CategoryTheory.Arrow.mk (T.diagram.colouring.coupon c)), ?_, ⟨⟨q₀, hq₀⟩, rfl⟩⟩)
      rw [hfig2]
      exact mem_iUnion.2 ⟨h, _, ⟨c, rfl⟩, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | hx)
    · rw [hfig1] at hz
      obtain ⟨h, z₀, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨h, _, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hcube⟩, rfl⟩
    · obtain ⟨w, hw, ⟨q, rfl⟩⟩ := mem_iUnion₂.1 hx
      rw [hfig2] at hw
      obtain ⟨h, w₀, ⟨c, rfl⟩, rfl⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨h, _, ⟨Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, rfl⟩),
        T.diagram.plaque_mem_openCube c q.1 q.2⟩, rfl⟩

namespace DecoratedCobordism

/-- A diffeomorphism of collared bordisms which carries the figure of the graph of a decorated
cobordism to the figure of the graph of another one, up to the parametrisations of the coupons,
carries the points of the first graph onto the points of the second. -/
theorem image_support_of_isSame {M M' : DecoratedCobordism S S'}
    {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier}
    (hψ : IsBordismEquiv M.toBordismB M'.toBordismB ψ)
    (hfig : (M.graph.figure.map ψ).IsSame M'.graph.figure) :
    ψ '' M.graph.support = M'.graph.support := by
  have hin : ψ '' (M.toBordismB.inEnd '' (MarkedPoint.pt '' S.marks)) =
      M'.toBordismB.inEnd '' (MarkedPoint.pt '' S.marks) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hψ.apply_inEnd x
  have hout : ψ '' (M.toBordismB.outEnd '' (MarkedPoint.pt '' S'.marks)) =
      M'.toBordismB.outEnd '' (MarkedPoint.pt '' S'.marks) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hψ.apply_outEnd x
  have hmid : ψ '' (⋃ h, M.graph.chart h '' (M.graph.diagram.support ∩ openCube)) =
      ⋃ h, M'.graph.chart h '' (M'.graph.diagram.support ∩ openCube) := by
    rw [M.graph.iUnion_chart_image_support_eq, M'.graph.iUnion_chart_image_support_eq,
      ← hfig.points_eq, Set.image_union, ManifoldFigure.fst_image_map,
      ManifoldFigure.iUnion_range_map]
  rw [CobordismGraph.support, CobordismGraph.support, Set.image_union, Set.image_union, hin,
    hout, hmid]

/-- Every decorated cobordism is diffeomorphic to itself. -/
theorem IsDiffeomorphic.refl (M : DecoratedCobordism S S') :
    M.IsDiffeomorphic M := by
  refine ⟨Diffeomorph.refl _ _ _, ⟨fun x => M.toBordismB.orientation.preservesAt_id x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩,
    ManifoldFigure.IsSame.of_eq (ManifoldFigure.map_id _),
    ⟨ContinuousMap.id _, fun _ h => h, fun _ => rfl, ?_⟩, rfl⟩
  exact LinearMap.congr_fun (relativeCohomology.map_id (R := ℤ)
    (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (S := M.graph.basePoints) (n := 1)
    (h := fun _ h => h)) _

/-- Diffeomorphism of decorated cobordisms is symmetric: the inverse of a diffeomorphism of
decorated cobordisms is one. -/
theorem IsDiffeomorphic.symm {M M' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M') :
    M'.IsDiffeomorphic M := by
  obtain ⟨ψ, hψ, hfig, ⟨ι, hι, hιψ, hc⟩, hw⟩ := h
  have hsupp := image_support_of_isSame hψ hfig
  have hcompl : ∀ y : ↥(M'.graph.support)ᶜ, ψ.symm y.1 ∈ (M.graph.support)ᶜ := by
    intro y hy
    have hmem : ψ (ψ.symm y.1) ∈ ψ '' M.graph.support := ⟨_, hy, rfl⟩
    rw [hsupp, ψ.apply_symm_apply] at hmem
    exact y.2 hmem
  let κ : C(↥(M'.graph.support)ᶜ, ↥(M.graph.support)ᶜ) :=
    ⟨fun y => ⟨ψ.symm y.1, hcompl y⟩,
      (ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hκ : Set.MapsTo κ M'.graph.basePoints M.graph.basePoints := by
    rintro y (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
    · refine Or.inl ⟨x, hx, ?_⟩
      show M.toBordismB.inEnd x = ψ.symm y.1
      rw [← hxy, ← hψ.apply_inEnd x, ψ.symm_apply_apply]
    · refine Or.inr ⟨x, hx, ?_⟩
      show M.toBordismB.outEnd x = ψ.symm y.1
      rw [← hxy, ← hψ.apply_outEnd x, ψ.symm_apply_apply]
  refine ⟨ψ.symm, hψ.symm, ?_, ⟨κ, hκ, fun _ => rfl, ?_⟩, hw.symm⟩
  · have hid : (ψ.symm ∘ ψ : M.toBordismB.carrier → M.toBordismB.carrier) = id :=
      funext fun x => ψ.symm_apply_apply x
    have hmap := hfig.map ψ.symm
    rw [ManifoldFigure.map_map ψ ψ.symm _
      (fun z _ => ψ.mdifferentiable (by simp) _)
      (fun z _ => ψ.symm.mdifferentiable (by simp) _), hid, ManifoldFigure.map_id] at hmap
    exact hmap.symm
  · have hcomp : Set.MapsTo (ι.comp κ) M'.graph.basePoints M'.graph.basePoints :=
      fun y hy => hι (hκ hy)
    have hid : ι.comp κ = ContinuousMap.id _ := by
      ext y
      show ((ι (κ y) : ↥(M'.graph.support)ᶜ) : M'.toBordismB.carrier) = y.1
      rw [hιψ]
      exact ψ.apply_symm_apply _
    rw [← hc, relativeCohomology.map_map ℤ _ 1 ι κ hι hκ _ hcomp,
      relativeCohomology.map_congr ℤ _ 1 hcomp (fun _ h => h) hid]
    exact LinearMap.congr_fun (relativeCohomology.map_id (R := ℤ)
      (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (S := M'.graph.basePoints) (n := 1)
      (h := fun _ h => h)) _

/-- Diffeomorphism of decorated cobordisms is transitive: the composite of two diffeomorphisms
of decorated cobordisms is one. -/
theorem IsDiffeomorphic.trans {M M' M'' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M')
    (h' : M'.IsDiffeomorphic M'') : M.IsDiffeomorphic M'' := by
  obtain ⟨ψ, hψ, hfig, ⟨ι, hι, hιψ, hc⟩, hw⟩ := h
  obtain ⟨ψ', hψ', hfig', ⟨ι', hι', hιψ', hc'⟩, hw'⟩ := h'
  refine ⟨ψ.trans ψ', hψ.trans hψ', ?_, ⟨ι'.comp ι, fun y hy => hι' (hι hy), fun y => ?_, ?_⟩,
    hw.trans hw'⟩
  · have hmap := hfig.map ψ'
    rw [ManifoldFigure.map_map ψ ψ' _
      (fun z _ => ψ.mdifferentiable (by simp) _)
      (fun z _ => ψ'.mdifferentiable (by simp) _)] at hmap
    exact hmap.trans hfig'
  · show ((ι' (ι y) : ↥(M''.graph.support)ᶜ) : M''.toBordismB.carrier) = ψ' (ψ y.1)
    rw [hιψ', hιψ]
  · rw [← hc, ← hc', relativeCohomology.map_map ℤ _ 1 ι' ι hι' hι _ (fun y hy => hι' (hι hy))]

end DecoratedCobordism

end CGP
