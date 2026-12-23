/-
Points and transport of ribbon graphs coloured by a category in bordisms.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.DGGPR.EmptyUnion

/-!
# Points of ribbon graphs in bordisms and their transport

The points of a ribbon graph in a bordism inside the bordism are the points of its figure, its
points on an end are the marked points, and an identification of bordisms carries a graph to a
graph.

## Main definitions

* `DGGPR.CobordismGraph.map`: the image of a graph under an identification of bordisms.

## Main results

* `DGGPR.CobordismGraph.iUnion_chart_image_support_eq`: the points inside read off the figure.
* `DGGPR.CobordismGraph.inEnd_mem_support_iff`, `outEnd_mem_support_iff`.
* `DGGPR.CobordismGraph.figure_map`, `DGGPR.CobordismGraph.support_map`.
* `DGGPR.DecoratedCobordism.image_support_eq`: diffeomorphisms carry points onto points.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

/-- A product end stays a product end after a map that carries the collar to a collar near the
boundary. -/
theorem IsProductEnd.comp {F : ClosedOrientedManifold 2} {X Y : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {c' : EuclideanHalfSpace 1 × F.carrier → Y}
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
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
  change (Manifold.halfLineMk u).1 0 < ε
  rw [show (Manifold.halfLineMk u).1 0 = max u 0 from Manifold.halfLineCoord_mk u,
    max_eq_left hu.1.le]
  exact hu.2.trans_le (min_le_right _ _)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface C}

namespace CobordismGraph

variable {W W' : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)

/-- The points of a graph inside the bordism are those of its figure. -/
theorem iUnion_chart_image_support_eq :
    (⋃ h, T.chart h '' (T.diagram.support ∩ openCube)) =
      Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨h, q, ⟨hq, hcube⟩, rfl⟩ := mem_iUnion.1 hx
    rcases hq with hq | hq
    · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact Or.inl ⟨_, (T.mem_figure_fst_iff _).2
        ⟨h, _, ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube, rfl⟩, rfl⟩
    · obtain ⟨c, q₀, hq₀, rfl⟩ := mem_iUnion.1 hq
      exact Or.inr (mem_iUnion₂.2 ⟨(T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c),
        Arrow.mk (T.diagram.colouring.coupon c)), (T.mem_figure_snd_iff _).2
          ⟨h, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩, ⟨q₀, hq₀⟩, rfl⟩)
  · rintro (⟨z, hz, rfl⟩ | hx)
    · obtain ⟨h, w, ⟨ρ, s, hs, a, -, b, -, c, rfl⟩, hcube, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
      exact mem_iUnion.2 ⟨h, _, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hcube⟩, rfl⟩
    · obtain ⟨w, hw, hq⟩ := mem_iUnion₂.1 hx
      obtain ⟨h, w₀, ⟨c, rfl⟩, -, hsame⟩ := (T.mem_figure_snd_iff w).1 hw
      rw [hsame.range_eq] at hq
      obtain ⟨q, rfl⟩ := hq
      exact mem_iUnion.2 ⟨h, _, ⟨Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, rfl⟩),
        T.diagram.plaque_mem_openCube c q.1 q.2⟩, rfl⟩

/-- The points of a graph on the incoming end are the marked points. -/
theorem inEnd_mem_support_iff (y : S.surface.carrier) :
    W.inEnd y ∈ T.support ↔ y ∈ MarkedPoint.pt '' S.marks := by
  refine ⟨?_, fun hy => Or.inl (Or.inr ⟨y, hy, rfl⟩)⟩
  rintro ((hy | ⟨y', hy', he⟩) | ⟨y', -, he⟩)
  · obtain ⟨h, q, ⟨hq, hqc⟩, he⟩ := mem_iUnion.1 hy
    exact absurd he (T.chart_ne_inEnd h (T.support_subset_nhd ⟨hq, hqc⟩) y)
  · obtain rfl : y' = y := (Prod.ext_iff.1 (W.injective_inCollar he)).2
    exact hy'
  · exact absurd he.symm (fun h => disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩)

/-- The points of a graph on the outgoing end are the marked points. -/
theorem outEnd_mem_support_iff (y : S'.surface.carrier) :
    W.outEnd y ∈ T.support ↔ y ∈ MarkedPoint.pt '' S'.marks := by
  refine ⟨?_, fun hy => Or.inr ⟨y, hy, rfl⟩⟩
  rintro ((hy | ⟨y', -, he⟩) | ⟨y', hy', he⟩)
  · obtain ⟨h, q, ⟨hq, hqc⟩, he⟩ := mem_iUnion.1 hy
    exact absurd he (T.chart_ne_outEnd h (T.support_subset_nhd ⟨hq, hqc⟩) y)
  · exact absurd he (fun h => disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩)
  · obtain rfl : y' = y := (Prod.ext_iff.1 (W.injective_outCollar he)).2
    exact hy'

/-- A coloured point of the figure is a point of the graph on neither end. -/
theorem fst_mem_of_mem_figure
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ T.figure.1) :
    z.1 ∈ T.support ∧ z.1 ∉ W.inCollar '' {p | p.1.1 0 = 0} ∧
      z.1 ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
  have h0 : z.1 ∈ ⋃ h, T.chart h '' (T.diagram.support ∩ openCube) := by
    rw [T.iUnion_chart_image_support_eq]
    exact Or.inl ⟨z, hz, rfl⟩
  obtain ⟨h, q, ⟨hq, hqc⟩, he⟩ := mem_iUnion.1 h0
  have hqN := T.support_subset_nhd ⟨hq, hqc⟩
  refine ⟨Or.inl (Or.inl h0), ?_, ?_⟩
  · rintro ⟨⟨u, y⟩, hu, heq⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    exact T.chart_ne_inEnd h hqN y (he.trans heq.symm)
  · rintro ⟨⟨u, y⟩, hu, heq⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    exact T.chart_ne_outEnd h hqN y (he.trans heq.symm)

/-- The image of a graph under an identification of bordisms. -/
def map (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hψ : CGP.IsBordismEquiv W W' ψ) : CobordismGraph (S := S) (S' := S') W' where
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
      (T.mdifferentiableAt_chart h hp)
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

variable (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
  (hψ : CGP.IsBordismEquiv W W' ψ)

/-- The figure of the image of a graph is the image of its figure. -/
theorem figure_map : (T.map ψ hψ).figure = T.figure.map ψ := by
  have hkey : ∀ h : T.nhd.Nonempty, ∀ w ∈ T.diagram.figure.1, w.1 ∈ openCube →
      pushPoint (ψ ∘ T.chart h) w = ⟨ψ (T.chart h w.1),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ (T.chart h w.1) (pushPoint (T.chart h) w).2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ (T.chart h w.1) (pushPoint (T.chart h) w).2.2.1,
        w.2.2.2⟩ := by
    intro h w hw hc
    refine (map_pushPoint w (ψ.mdifferentiable (by simp) _) (T.mdifferentiableAt_chart h ?_)).symm
    obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := hw
    exact T.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hc⟩
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_)
  · rw [(T.map ψ hψ).mem_figure_fst_iff]
    constructor
    · rintro ⟨h, w, hw, hc, rfl⟩
      exact ⟨pushPoint (T.chart h) w, (T.mem_figure_fst_iff _).2 ⟨h, w, hw, hc, rfl⟩,
        (hkey h w hw hc).symm⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨h, w, hw, hc, rfl⟩ := (T.mem_figure_fst_iff z₀).1 hz₀
      exact ⟨h, w, hw, hc, hkey h w hw hc⟩
  · rw [(T.map ψ hψ).mem_figure_snd_iff, T.mem_figure_map_snd_iff]
    rfl

/-- The points of the image of a graph are the images of its points. -/
theorem support_map : (T.map ψ hψ).support = ψ '' T.support := by
  have hin : ψ '' (W.inEnd '' (MarkedPoint.pt '' S.marks)) =
      W'.inEnd '' (MarkedPoint.pt '' S.marks) :=
    (Set.image_image _ _ _).trans (Set.image_congr fun x _ => hψ.apply_inEnd x)
  have hout : ψ '' (W.outEnd '' (MarkedPoint.pt '' S'.marks)) =
      W'.outEnd '' (MarkedPoint.pt '' S'.marks) :=
    (Set.image_image _ _ _).trans (Set.image_congr fun x _ => hψ.apply_outEnd x)
  rw [CobordismGraph.support, CobordismGraph.support, Set.image_union, Set.image_union, hin, hout,
    Set.image_iUnion]
  refine congrArg (fun A => A ∪ _ ∪ _) (Set.iUnion_congr fun h => ?_)
  exact Set.image_comp ψ (T.chart h) _

end CobordismGraph

/-- A diffeomorphism of decorated cobordisms carries the points of the graph onto the points of
the graph. -/
theorem DecoratedCobordism.image_support_eq {M M' : DecoratedCobordism S S'}
    {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier}
    (hψ : CGP.IsBordismEquiv M.toBordismB M'.toBordismB ψ)
    (hfig : M.graph.figure.map ψ = M'.graph.figure) :
    ψ '' M.graph.support = M'.graph.support := by
  rw [← M.graph.support_map ψ hψ, CobordismGraph.support, CobordismGraph.support,
    (M.graph.map ψ hψ).iUnion_chart_image_support_eq, M.graph.figure_map ψ hψ, hfig,
    M'.graph.iUnion_chart_image_support_eq]

end DGGPR

end
