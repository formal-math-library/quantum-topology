/-
Tests for decorated cobordisms.
-/
import Canon.Bordism.Relabel
import Canon.CGP.DecoratedCobordism
import Canon.CGP.DecoratedSurface.Sanity
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.Analysis.CommonValue
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Canon.Lemmas.CGP.ClosedGraph
import Canon.Lemmas.CGP.ClosedGraphEmbedding
import Canon.Lemmas.CGP.CompatibleClass
import Canon.Lemmas.CGP.CylinderCobordism
import Canon.Lemmas.CGP.CylinderFigure
import Canon.Lemmas.CGP.DegreeShift
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.GraphMeridian
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.CGP.Pants.Cobordism
import Canon.Lemmas.CGP.SphereCap
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.CGP.TorusSurface
import Canon.Lemmas.CGP.Transport
import Canon.Lemmas.CGP.VoidGraph
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.RibbonGraph.InManifold.Sanity

namespace CGP

namespace DecoratedCobordism

namespace Sanity

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

variable {r : ℕ} [NeZero r]

section Graph

variable {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- **The ribbons of a graph end at every marked point**: a ribbon graph in a bordism from a
decorated surface with a marked point has a point on the bottom face of its drawing, and its
neighbourhood is not empty; so it is not the graph without ribbons. -/
theorem nonempty_bottom_of_marks_nonempty (T : CobordismGraph (S := S) (S' := S') W)
    (hS : S.marks.Nonempty) : T.bottom.pts.Nonempty ∧ T.nhd.Nonempty := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨a, ha, h, -⟩ := T.marks_bottom p hp
  exact ⟨⟨a, ha⟩, h⟩

/-- **The end points of the drawing carry the colours and the signs of the marked points**: a
point of the bottom face has the colour of a marked point of the incoming surface, and it is
directed upwards exactly when that marked point is positive; likewise on the top face, for the
outgoing surface. -/
theorem exists_mark_of_mem_pts (T : CobordismGraph (S := S) (S' := S') W) :
    (∀ a ∈ T.bottom.pts, ∃ p ∈ S.marks, a.2.2.1 = p.colour ∧ a.2.2.2 = p.positive) ∧
      ∀ a ∈ T.top.pts, ∃ p ∈ S'.marks, a.2.2.1 = p.colour ∧ a.2.2.2 = p.positive := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨p, hp, -, hc, hd, -⟩ := T.bottom_end a ha
    exact ⟨p, hp, hc, hd⟩
  · obtain ⟨p, hp, -, hc, hd, -⟩ := T.top_end a ha
    exact ⟨p, hp, hc, hd⟩

/-- The marked points of the two ends are points of the graph. -/
theorem image_marks_subset_support (T : CobordismGraph (S := S) (S' := S') W) :
    W.inEnd '' (MarkedPoint.pt '' S.marks) ⊆ T.support ∧
      W.outEnd '' (MarkedPoint.pt '' S'.marks) ⊆ T.support :=
  ⟨fun _ h => Or.inl (Or.inr h), fun _ h => Or.inr h⟩

/-- **The embedding is defined near the drawing**: the domain of the embedding of a ribbon
graph in a bordism is a neighbourhood of the part of the drawing in the open cube. -/
theorem nhd_mem_nhdsSet (T : CobordismGraph (S := S) (S' := S') W) :
    T.nhd ∈ 𝓝ˢ (T.diagram.support ∩ openCube) :=
  T.isOpen_nhd.mem_nhdsSet.2 T.support_subset_nhd

omit [NeZero r] in
/-- Where an embedding is a product with a collar over a marked point, the point of the marked
point on the boundary is a limit of images of points of the vertical line through the point of
the face. -/
theorem mem_closure_of_isProductEnd {F : ClosedOrientedManifold 2} {X : Type*}
    [TopologicalSpace X] {c : EuclideanHalfSpace 1 × F.carrier → X} (hc : Continuous c)
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ top a p) :
    c (Manifold.halfLineMk 0, p.pt) ∈ closure (φ '' (N ∩ {q | (q.1, q.2.1) = a.1})) := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, hg, -, hprod⟩ := h
  have htend : Filter.Tendsto (fun u : ℝ => c (Manifold.halfLineMk u, p.pt)) (𝓝[>] 0)
      (𝓝 (c (Manifold.halfLineMk 0, p.pt))) :=
    ((hc.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
  obtain ⟨h1, h2⟩ := hprod a.1 haU u hu
  exact ⟨(a.1.1, a.1.2, k u), ⟨h1, rfl⟩, by rw [h2, hg]⟩

/-- **The ribbons end at the marked points**: for every point `a` of the bottom face of the
drawing of a ribbon graph in a bordism there is a marked point of the incoming surface whose
point on the boundary is a limit of images, under the embedding, of points of the vertical line
through `a`; likewise on the top face, for the outgoing surface. -/
theorem exists_mark_mem_closure (T : CobordismGraph (S := S) (S' := S') W) :
    (∀ a ∈ T.bottom.pts, ∃ p ∈ S.marks, ∃ h,
        W.inEnd p.pt ∈ closure (T.chart h '' (T.nhd ∩ {q | (q.1, q.2.1) = a.1}))) ∧
      ∀ a ∈ T.top.pts, ∃ p ∈ S'.marks, ∃ h,
        W.outEnd p.pt ∈ closure (T.chart h '' (T.nhd ∩ {q | (q.1, q.2.1) = a.1})) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨p, hp, h, hend⟩ := T.bottom_end a ha
    exact ⟨p, hp, h,
      mem_closure_of_isProductEnd W.isLocalDiffeomorph_inCollar.contMDiff.continuous hend⟩
  · obtain ⟨p, hp, h, hend⟩ := T.top_end a ha
    exact ⟨p, hp, h,
      mem_closure_of_isProductEnd W.isLocalDiffeomorph_outCollar.contMDiff.continuous hend⟩

omit [NeZero r] in
/-- Two product ends of one embedding over one injective collar: points of the face at the same
position lie over marked points at the same position.  The two height functions take a common
value, and there the embedding is the collar over both marked points. -/
theorem pt_eq_of_isProductEnd {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} (hc : Function.Injective c)
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a a' : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p p' : MarkedPoint r F}
    (h : IsProductEnd c N φ top a p) (h' : IsProductEnd c N φ top a' p') (haa : a.1 = a'.1) :
    p.pt = p'.pt := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, hk, hkmem, hkt, hg, -, hprod⟩ := h
  obtain ⟨-, -, g', k', U', δ', -, haU', hδ', hk', hkmem', hkt', hg', -, hprod'⟩ := h'
  obtain ⟨u, hu, u', hu', huu⟩ : ∃ u ∈ Ioo (0 : ℝ) δ, ∃ u' ∈ Ioo (0 : ℝ) δ', k u = k' u' := by
    cases top
    · exact exists_eq_of_tendsto_nhdsGT_zero hδ hδ' hk hk' (fun u hu => (hkmem u hu).1)
        (fun u hu => (hkmem' u hu).1) (by simpa [level] using hkt) (by simpa [level] using hkt')
    · exact exists_eq_of_tendsto_nhdsGT_one hδ hδ' hk hk' (fun u hu => (hkmem u hu).2)
        (fun u hu => (hkmem' u hu).2) (by simpa [level] using hkt) (by simpa [level] using hkt')
  have h1 := (hprod a.1 haU u hu).2
  have h2 := (hprod' a'.1 haU' u' hu').2
  have e : φ (a.1.1, a.1.2, k u) = φ (a'.1.1, a'.1.2, k' u') := by rw [haa, huu]
  have h3 := hc (h1.symm.trans (e.trans h2))
  rw [← hg, ← hg']
  exact (Prod.ext_iff.1 h3).2

omit [NeZero r] in
/-- Two product ends of one embedding that is injective on its domain: points of the face over
marked points at the same position are at the same position. -/
theorem position_eq_of_isProductEnd {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    (hφ : InjOn φ N) {top : Bool} {a a' : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool}
    {p p' : MarkedPoint r F} (h : IsProductEnd c N φ top a p)
    (h' : IsProductEnd c N φ top a' p') (hpp : p.pt = p'.pt) : a.1 = a'.1 := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, hg, -, hprod⟩ := h
  obtain ⟨-, -, g', k', U', δ', -, haU', hδ', -, -, -, hg', -, hprod'⟩ := h'
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  have hu : min δ δ' / 2 ∈ Ioo (0 : ℝ) δ :=
    ⟨half_pos hm, lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)⟩
  have hu' : min δ δ' / 2 ∈ Ioo (0 : ℝ) δ' :=
    ⟨half_pos hm, lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)⟩
  obtain ⟨m1, e1⟩ := hprod a.1 haU _ hu
  obtain ⟨m2, e2⟩ := hprod' a'.1 haU' _ hu'
  have e := hφ m1 m2 (by rw [e1, e2, hg, hg', hpp])
  exact Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1

/-- **The free ends of the drawing correspond to the marked points, with colours and signs**:
the points of the bottom face of the drawing of a ribbon graph in a bordism are in bijection with
the marked points of the incoming surface, each point of the face having the colour of its marked
point and being directed upwards exactly when the marked point is positive; likewise for the top
face and the outgoing surface.  Each point of a face lies under one marked point only, since the
collar is injective, and each marked point over one point of the face only, since the embedding
is injective. -/
theorem exists_bijective_pts_marks (T : CobordismGraph (S := S) (S' := S') W) :
    (∃ f : T.bottom.pts → S.marks, Function.Bijective f ∧
        ∀ a, a.1.2.2.1 = (f a).1.colour ∧ a.1.2.2.2 = (f a).1.positive) ∧
      ∃ f : T.top.pts → S'.marks, Function.Bijective f ∧
        ∀ a, a.1.2.2.1 = (f a).1.colour ∧ a.1.2.2.2 = (f a).1.positive := by
  constructor
  · refine ⟨fun a => ⟨(T.bottom_end a.1 a.2).choose, (T.bottom_end a.1 a.2).choose_spec.1⟩,
      ⟨fun a b hab => ?_, fun p => ?_⟩, fun a => ?_⟩
    · obtain ⟨-, h, hend⟩ := (T.bottom_end a.1 a.2).choose_spec
      obtain ⟨-, h', hend'⟩ := (T.bottom_end b.1 b.2).choose_spec
      exact Subtype.ext (T.bottom.position_injective a.1 a.2 b.1 b.2
        (position_eq_of_isProductEnd (T.injOn_chart h) hend hend'
          (congrArg (fun q : S.marks => q.1.pt) hab)))
    · obtain ⟨a, ha, h, hend⟩ := T.marks_bottom p.1 p.2
      obtain ⟨hp', h', hend'⟩ := (T.bottom_end a ha).choose_spec
      exact ⟨⟨a, ha⟩, Subtype.ext
        (S.injOn_pt hp' p.2 (pt_eq_of_isProductEnd W.injective_inCollar hend' hend rfl))⟩
    · obtain ⟨-, h, hc, hd, -⟩ := (T.bottom_end a.1 a.2).choose_spec
      exact ⟨hc, hd⟩
  · refine ⟨fun a => ⟨(T.top_end a.1 a.2).choose, (T.top_end a.1 a.2).choose_spec.1⟩,
      ⟨fun a b hab => ?_, fun p => ?_⟩, fun a => ?_⟩
    · obtain ⟨-, h, hend⟩ := (T.top_end a.1 a.2).choose_spec
      obtain ⟨-, h', hend'⟩ := (T.top_end b.1 b.2).choose_spec
      exact Subtype.ext (T.top.position_injective a.1 a.2 b.1 b.2
        (position_eq_of_isProductEnd (T.injOn_chart h) hend hend'
          (congrArg (fun q : S'.marks => q.1.pt) hab)))
    · obtain ⟨a, ha, h, hend⟩ := T.marks_top p.1 p.2
      obtain ⟨hp', h', hend'⟩ := (T.top_end a ha).choose_spec
      exact ⟨⟨a, ha⟩, Subtype.ext
        (S'.injOn_pt hp' p.2 (pt_eq_of_isProductEnd W.injective_outCollar hend' hend rfl))⟩
    · obtain ⟨-, h, hc, hd, -⟩ := (T.top_end a.1 a.2).choose_spec
      exact ⟨hc, hd⟩

/-- **As many free ends as marked points**: the points of the bottom face of the drawing of a
ribbon graph in a bordism are as many as the marked points of the incoming surface, and the
points of the top face as many as the marked points of the outgoing surface. -/
theorem ncard_pts_eq_ncard_marks (T : CobordismGraph (S := S) (S' := S') W) :
    T.bottom.pts.ncard = S.marks.ncard ∧ T.top.pts.ncard = S'.marks.ncard := by
  obtain ⟨⟨f, hf, -⟩, f', hf', -⟩ := exists_bijective_pts_marks T
  constructor
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective f hf)
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective f' hf')

/-- **Between surfaces without marked points there is the graph without ribbons**, in every
bordism: it has no points, no figure, and its drawing has no ribbon. -/
theorem void_graph (hS : S.marks = ∅) (hS' : S'.marks = ∅) :
    (CobordismGraph.void hS hS' W).support = ∅ ∧
      (CobordismGraph.void hS hS' W).figure = (∅, ∅) ∧
      (CobordismGraph.void hS hS' W).diagram.graph.ribbons = 0 :=
  ⟨CobordismGraph.support_void hS hS' W, CobordismGraph.figure_void hS hS' W, rfl⟩

/-- **Without marked points the ribbon graphs of a bordism are those of its manifold**: a ribbon
graph of the oriented manifold of a bordism between two decorated surfaces without marked points
(`RibbonGraphB.InManifold`) is a ribbon graph of the bordism, with the same points and, up to the
parametrisations of the coupons, the same ribbons and coupons. -/
theorem exists_cobordismGraph_of_inManifold (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : InManifold (WeightModuleB r) W.orientation) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      T'.support = T.support ∧ T'.figure.IsSame T.figure :=
  CobordismGraph.exists_of_inManifold hS hS' T

/-- **Conversely**: every ribbon graph of a bordism between two decorated surfaces without
marked points has no free end and is a ribbon graph of the oriented manifold of the bordism
(`RibbonGraphB.InManifold`), with the same points and, up to the parametrisations of the
coupons, the same ribbons and coupons.  The bordism without points is included: there both are
the empty graph. -/
theorem exists_inManifold_of_cobordismGraph (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : CobordismGraph (S := S) (S' := S') W) :
    (T.bottom = Boundary.empty ∧ T.top = Boundary.empty) ∧
      ∃ T' : InManifold (WeightModuleB r) W.orientation,
        T'.support = T.support ∧ T.figure.IsSame T'.figure :=
  ⟨⟨CobordismGraph.bottom_eq_empty hS T, CobordismGraph.top_eq_empty hS' T⟩,
    CobordismGraph.exists_inManifold hS hS' T⟩

/-- The drawing of a ribbon graph in a bordism between two decorated surfaces without marked
points lies in the open cube: it does not meet the two faces where free ends would be. -/
theorem support_subset_openCube_of_marks_eq_empty (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : CobordismGraph (S := S) (S' := S') W) : T.diagram.support ⊆ openCube :=
  T.diagram.support_subset_openCube_of_pts_eq_empty
    (by rw [CobordismGraph.bottom_eq_empty hS T]; rfl)
    (by rw [CobordismGraph.top_eq_empty hS' T]; rfl)

/-- **Every ribbon of a closed graph has its meridian**: in a graph between surfaces without
marked points, each ribbon has a meridian disc on which the embedding is defined, so that the
condition of compatibility can be asked of it. -/
theorem exists_meridianDisc_of_marks_eq_empty (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : CobordismGraph (S := S) (S' := S') W) (ρ : Fin T.diagram.graph.ribbons) :
    ∃ p u v : ℝ × ℝ × ℝ, T.diagram.IsMeridianDisc ρ p u v ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ T.nhd :=
  T.diagram.exists_isMeridianDisc ρ T.isOpen_nhd fun _ hq => T.support_subset_nhd
    ⟨hq, support_subset_openCube_of_marks_eq_empty hS hS' T hq⟩

end Graph

section Framing

variable {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

omit [NeZero r] in
/-- Along a product end the differential of the embedding carries the framing vector of the end
to the image, under the differential of the collar at the marked point, of minus the tangent
vector of the marked point. -/
theorem mfderiv_of_isProductEnd {F : ClosedOrientedManifold 2}
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    {c : EuclideanHalfSpace 1 × F.carrier → X}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {φ : ℝ × ℝ × ℝ → X}
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N) {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ top a p) :
    ∃ (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ Filter.Tendsto k (𝓝[>] 0) (𝓝 (level top)) ∧
      ∀ u ∈ Ioo (0 : ℝ) δ, (a.1.1, a.1.2, k u) ∈ N ∧
        φ (a.1.1, a.1.2, k u) = c (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, k u) (a.2.1.1, a.2.1.2, 0) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (Manifold.halfLineMk u, x)) p.pt (-p.vec) := by
  obtain ⟨-, -, g, k, U, δ, hU, haU, hδ, -, -, hk, hg, hdg, hprod⟩ := h
  refine ⟨k, δ, hδ, hk, fun u hu => ⟨(hprod a.1 haU u hu).1, ?_, ?_⟩⟩
  · rw [← hg]
    exact (hprod a.1 haU u hu).2
  · -- the map `g` is differentiable at the position of the end
    have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
      by_contra hnd
      rw [mfderiv_zero_of_not_mdifferentiableAt hnd] at hdg
      exact p.vec_ne_zero (neg_eq_zero.1 hdg.symm)
    have hmem : (a.1.1, a.1.2, k u) ∈ N := (hprod a.1 haU u hu).1
    have hφd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, k u) :=
      (hφ.contMDiffAt (hN.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (Manifold.halfLineMk u, x))
        (g a.1) :=
      ((hc.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)) _
    let j : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2, k u)
    have hj : HasFDerivAt j ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) a.1 :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
    have hjd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) j a.1 :=
      hj.differentiableAt.mdifferentiableAt
    have heq : (φ ∘ j) =ᶠ[𝓝 a.1] ((fun x => c (Manifold.halfLineMk u, x)) ∘ g) := by
      filter_upwards [hU.mem_nhds haU] with q hq
      exact (hprod q hq u hu).2
    have h1 := heq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_comp a.1 hφd hjd, mfderiv_comp a.1 hcd hgd] at h1
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (j a.1)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) j a.1 a.2.1) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (Manifold.halfLineMk u, x)) (g a.1)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1) :=
      DFunLike.congr_fun h1 a.2.1
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) j a.1 a.2.1 = (a.2.1.1, a.2.1.2, 0) := by
      rw [mfderiv_eq_fderiv, hj.fderiv]
      rfl
    rw [h3, hdg] at h2
    rw [← hg]
    exact h2

omit [NeZero r] in
/-- The differential of a collar at a fixed level, at a point of the surface, is injective. -/
theorem injective_mfderiv_collar {F : ClosedOrientedManifold 2}
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    {c : EuclideanHalfSpace 1 × F.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (u : ℝ) (x : F.carrier) :
    Function.Injective
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (Manifold.halfLineMk u, y)) x) := by
  have h1 : MDifferentiableAt (𝓡 2) ((𝓡∂ 1).prod (𝓡 2))
      (fun y : F.carrier => (Manifold.halfLineMk u, y)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h2 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (Manifold.halfLineMk u, x) :=
    (hc _).mdifferentiableAt (by simp)
  have h3 : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (Manifold.halfLineMk u, y)) x =
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (Manifold.halfLineMk u, x)).comp
        (mfderiv (𝓡 2) ((𝓡∂ 1).prod (𝓡 2))
          (fun y : F.carrier => (Manifold.halfLineMk u, y)) x) :=
    mfderiv_comp x h2 h1
  rw [h3]
  have h4 : Function.Injective
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (Manifold.halfLineMk u, x)) :=
    ((hc (Manifold.halfLineMk u, x)).mfderivToContinuousLinearEquiv (by simp)).injective
  refine h4.comp ?_
  have h5 : mfderiv (𝓡 2) ((𝓡∂ 1).prod (𝓡 2))
      (fun y : F.carrier => (Manifold.halfLineMk u, y)) x =
      (mfderiv (𝓡 2) (𝓡∂ 1) (fun _ : F.carrier => Manifold.halfLineMk u) x).prod
        (mfderiv (𝓡 2) (𝓡 2) (id : F.carrier → F.carrier) x) :=
    mfderiv_prodMk (f := fun _ : F.carrier => Manifold.halfLineMk u) (g := id)
      mdifferentiableAt_const mdifferentiableAt_id
  rw [h5, mfderiv_id]
  intro v w hvw
  exact congrArg Prod.snd hvw

/-- **The framing at the incoming ends**: let a ribbon graph have an end on the bottom face at
the position `(x, y)` with the framing vector `(v, w)`. It lies over a marked point `p` of the
incoming surface, and the ribbon runs along the segment of the collar over `p`: at the heights
`k u`, which tend to the height `0` of the face, the embedding takes `(x, y, k u)` to the point
`inCollar (u, p)`, and its differential there carries the framing vector `(v, w, 0)` to the image
of **minus** the tangent vector of `p` under the differential of the collar at the level `u`; this
vector is not zero. -/
theorem mfderiv_chart_bottom_framing (T : CobordismGraph (S := S) (S' := S') W) (x y v w : ℝ)
    (X : WeightModuleB r) (d : Bool) (ha : ((x, y), (v, w), X, d) ∈ T.bottom.pts) :
    ∃ p ∈ S.marks, ∃ (h : T.nhd.Nonempty) (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      Filter.Tendsto k (𝓝[>] 0) (𝓝 0) ∧ ∀ u ∈ Ioo (0 : ℝ) δ,
        (x, y, k u) ∈ T.nhd ∧
        T.chart h (x, y, k u) = W.inCollar (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (x, y, k u) (v, w, 0) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun z => W.inCollar (Manifold.halfLineMk u, z)) p.pt
            (-p.vec) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (x, y, k u) (v, w, 0) ≠ 0 := by
  obtain ⟨p, hp, h, hprod⟩ := T.bottom_end _ ha
  obtain ⟨k, δ, hδ, hk, hval⟩ := mfderiv_of_isProductEnd
    W.isLocalDiffeomorph_inCollar.contMDiff T.isOpen_nhd (T.contMDiffOn_chart h) hprod
  refine ⟨p, hp, h, k, δ, hδ, hk, fun u hu =>
    ⟨(hval u hu).1, (hval u hu).2.1, (hval u hu).2.2, fun h0 => ?_⟩⟩
  exact p.vec_ne_zero (neg_eq_zero.1
    (injective_mfderiv_collar W.isLocalDiffeomorph_inCollar u p.pt
      (((hval u hu).2.2.symm.trans h0).trans (map_zero _).symm)))

/-- **The framing at the outgoing ends**: let a ribbon graph have an end on the top face at the
position `(x, y)` with the framing vector `(v, w)`. It lies over a marked point `p` of the
outgoing surface: at the heights `k u`, which tend to the height `1` of the face, the embedding
takes `(x, y, k u)` to the point `outCollar (u, p)`, and its differential there carries the
framing vector `(v, w, 0)` to the image of **minus** the tangent vector of `p` under the
differential of the collar at the level `u`; this vector is not zero. -/
theorem mfderiv_chart_top_framing (T : CobordismGraph (S := S) (S' := S') W) (x y v w : ℝ)
    (X : WeightModuleB r) (d : Bool) (ha : ((x, y), (v, w), X, d) ∈ T.top.pts) :
    ∃ p ∈ S'.marks, ∃ (h : T.nhd.Nonempty) (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      Filter.Tendsto k (𝓝[>] 0) (𝓝 1) ∧ ∀ u ∈ Ioo (0 : ℝ) δ,
        (x, y, k u) ∈ T.nhd ∧
        T.chart h (x, y, k u) = W.outCollar (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (x, y, k u) (v, w, 0) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun z => W.outCollar (Manifold.halfLineMk u, z)) p.pt
            (-p.vec) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (x, y, k u) (v, w, 0) ≠ 0 := by
  obtain ⟨p, hp, h, hprod⟩ := T.top_end _ ha
  obtain ⟨k, δ, hδ, hk, hval⟩ := mfderiv_of_isProductEnd
    W.isLocalDiffeomorph_outCollar.contMDiff T.isOpen_nhd (T.contMDiffOn_chart h) hprod
  refine ⟨p, hp, h, k, δ, hδ, hk, fun u hu =>
    ⟨(hval u hu).1, (hval u hu).2.1, (hval u hu).2.2, fun h0 => ?_⟩⟩
  exact p.vec_ne_zero (neg_eq_zero.1
    (injective_mfderiv_collar W.isLocalDiffeomorph_outCollar u p.pt
      (((hval u hu).2.2.symm.trans h0).trans (map_zero _).symm)))

end Framing

section Ends

variable {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- **Near an end on a face of the cube a ribbon is a vertical segment**: if the end `e` of the
ribbon `ρ` of the drawing lies on the bottom face or on the top face of the cube, over the point
`(x, y)` of the square, then the points of the ribbon near this end lie over `(x, y)`. -/
theorem eventually_strand_vertical (T : CobordismGraph (S := S) (S' := S') W)
    (ρ : Fin T.diagram.graph.ribbons) (e : Bool) (x y z : ℝ) (hz : z = 0 ∨ z = 1)
    (hρ : T.diagram.strand ρ (level e) = (x, y, z)) :
    ∀ᶠ s in 𝓝[Icc 0 1] (level e),
      (T.diagram.strand ρ s).1 = x ∧ (T.diagram.strand ρ s).2.1 = y := by
  -- the end is free: its point is not in the open cube
  have hfree : T.diagram.graph.IsFree (ρ, e) := by
    by_contra hnf
    have hle : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    have hmem := T.diagram.strand_mem_openCube ρ (level e) hle (fun e' he' hee' => by
      have : e = e' := by
        cases e <;> cases e' <;> simp [level] at hee' ⊢
      exact hnf (this ▸ he'))
    rw [hρ] at hmem
    rcases hz with rfl | rfl
    · exact lt_irrefl _ hmem.2.1
    · exact lt_irrefl _ hmem.2.2
  obtain ⟨top, a, -, -, -, hγ, -, hnear⟩ := T.diagram.free_end (ρ, e) hfree
  rw [hρ] at hγ
  have hx : a.1.1 = x := (congrArg (fun q : ℝ × ℝ × ℝ => q.1) hγ).symm
  have hy : a.1.2 = y := (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hγ).symm
  filter_upwards [hnear] with s hs
  exact ⟨hs.1.trans hx, hs.2.1.trans hy⟩

/-- **A ribbon that ends on the bottom face ends at a marked point of the incoming surface, which
gives it its colour, its direction and its framing.**  Let the end `e` of the ribbon `ρ` of the
drawing lie on the bottom face, over the point `(x, y)` of the square.  There is a marked point
`p` of the incoming surface such that the embedding carries the points `(x, y, k u)` over
`(x, y)`, whose heights `k u` tend to `0`, to the points `inCollar (u, p)` of the collar line
over `p`.  The ribbon has the colour of `p`.  The point `p` is positive exactly when the ribbon
is directed away from this end, into the bordism: the end is then the first point of a ribbon of
direction `+`, or the last point of a ribbon of direction `-`.  The differential of the embedding
carries the framing vector of the ribbon at its end to the image of minus the tangent vector of
`p` under the differential of the collar at the level `u`, which is not zero. -/
theorem ribbon_end_bottom (T : CobordismGraph (S := S) (S' := S') W)
    (ρ : Fin T.diagram.graph.ribbons) (e : Bool) (x y : ℝ)
    (hρ : T.diagram.strand ρ (level e) = (x, y, 0)) :
    ∃ p ∈ S.marks, ∃ (h : T.nhd.Nonempty) (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      Filter.Tendsto k (𝓝[>] 0) (𝓝 0) ∧
      T.diagram.colouring.ribbon ρ = p.colour ∧
      (p.positive = true ↔ T.diagram.graph.dir ρ ≠ e) ∧
      ∀ u ∈ Ioo (0 : ℝ) δ,
        (x, y, k u) ∈ T.nhd ∧
        T.chart h (x, y, k u) = W.inCollar (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (x, y, k u)
            (T.diagram.framing ρ (level e)) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun z => W.inCollar (Manifold.halfLineMk u, z)) p.pt
            (-p.vec) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (x, y, k u)
            (T.diagram.framing ρ (level e)) ≠ 0 := by
  -- the end is free: its point is not in the open cube
  have hfree : T.diagram.graph.IsFree (ρ, e) := by
    by_contra hnf
    have hle : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    have hmem := T.diagram.strand_mem_openCube ρ (level e) hle (fun e' he' hee' => by
      have : e = e' := by
        cases e <;> cases e' <;> simp [level] at hee' ⊢
      exact hnf (this ▸ he'))
    rw [hρ] at hmem
    exact lt_irrefl _ hmem.2.1
  obtain ⟨top, a, ha, hcol, hdir, hvert⟩ := T.diagram.free_end (ρ, e) hfree
  obtain ⟨hγ, hν, -⟩ := hvert
  rw [hρ] at hγ
  have htop : top = false := by
    cases top
    · rfl
    · have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hγ
      simp [level] at this
  subst htop
  have hx : a.1.1 = x := (congrArg (fun q : ℝ × ℝ × ℝ => q.1) hγ).symm
  have hy : a.1.2 = y := (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hγ).symm
  obtain ⟨p, hp, h, hprod⟩ := T.bottom_end a ha
  obtain ⟨k, δ, hδ, hk, hval⟩ := mfderiv_of_isProductEnd
    W.isLocalDiffeomorph_inCollar.contMDiff T.isOpen_nhd (T.contMDiffOn_chart h) hprod
  refine ⟨p, hp, h, k, δ, hδ, hk, hcol.trans hprod.1, ?_, fun u hu => ?_⟩
  · have h1 : p.positive = T.diagram.graph.upward (ρ, e) false := hprod.2.1.symm.trans hdir
    rw [h1]
    cases e <;> cases hd : T.diagram.graph.dir ρ <;> simp [RibbonGraphB.upward, hd]
  · obtain ⟨h1, h2, h3⟩ := hval u hu
    rw [hx, hy] at h1 h2 h3
    rw [hν]
    refine ⟨h1, h2, h3, fun h0 => ?_⟩
    exact p.vec_ne_zero (neg_eq_zero.1
      (injective_mfderiv_collar W.isLocalDiffeomorph_inCollar u p.pt
        ((h3.symm.trans h0).trans (map_zero _).symm)))

/-- **A ribbon that ends on the top face ends at a marked point of the outgoing surface, which
gives it its colour, its direction and its framing.**  Let the end `e` of the ribbon `ρ` of the
drawing lie on the top face, over the point `(x, y)` of the square.  There is a marked point `p`
of the outgoing surface such that the embedding carries the points `(x, y, k u)` over `(x, y)`,
whose heights `k u` tend to `1`, to the points `outCollar (u, p)` of the collar line over `p`.
The ribbon has the colour of `p`.  The point `p` is positive exactly when the ribbon is directed
towards this end, out of the bordism: the end is then the last point of a ribbon of direction
`+`, or the first point of a ribbon of direction `-`.  The differential of the embedding carries
the framing vector of the ribbon at its end to the image of minus the tangent vector of `p`
under the differential of the collar at the level `u`, which is not zero. -/
theorem ribbon_end_top (T : CobordismGraph (S := S) (S' := S') W)
    (ρ : Fin T.diagram.graph.ribbons) (e : Bool) (x y : ℝ)
    (hρ : T.diagram.strand ρ (level e) = (x, y, 1)) :
    ∃ p ∈ S'.marks, ∃ (h : T.nhd.Nonempty) (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      Filter.Tendsto k (𝓝[>] 0) (𝓝 1) ∧
      T.diagram.colouring.ribbon ρ = p.colour ∧
      (p.positive = true ↔ T.diagram.graph.dir ρ = e) ∧
      ∀ u ∈ Ioo (0 : ℝ) δ,
        (x, y, k u) ∈ T.nhd ∧
        T.chart h (x, y, k u) = W.outCollar (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (x, y, k u)
            (T.diagram.framing ρ (level e)) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun z => W.outCollar (Manifold.halfLineMk u, z)) p.pt
            (-p.vec) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (x, y, k u)
            (T.diagram.framing ρ (level e)) ≠ 0 := by
  have hfree : T.diagram.graph.IsFree (ρ, e) := by
    by_contra hnf
    have hle : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    have hmem := T.diagram.strand_mem_openCube ρ (level e) hle (fun e' he' hee' => by
      have : e = e' := by
        cases e <;> cases e' <;> simp [level] at hee' ⊢
      exact hnf (this ▸ he'))
    rw [hρ] at hmem
    exact lt_irrefl _ hmem.2.2
  obtain ⟨top, a, ha, hcol, hdir, hvert⟩ := T.diagram.free_end (ρ, e) hfree
  obtain ⟨hγ, hν, -⟩ := hvert
  rw [hρ] at hγ
  have htop : top = true := by
    cases top
    · have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hγ
      simp [level] at this
    · rfl
  subst htop
  have hx : a.1.1 = x := (congrArg (fun q : ℝ × ℝ × ℝ => q.1) hγ).symm
  have hy : a.1.2 = y := (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hγ).symm
  obtain ⟨p, hp, h, hprod⟩ := T.top_end a ha
  obtain ⟨k, δ, hδ, hk, hval⟩ := mfderiv_of_isProductEnd
    W.isLocalDiffeomorph_outCollar.contMDiff T.isOpen_nhd (T.contMDiffOn_chart h) hprod
  refine ⟨p, hp, h, k, δ, hδ, hk, hcol.trans hprod.1, ?_, fun u hu => ?_⟩
  · have h1 : p.positive = T.diagram.graph.upward (ρ, e) true := hprod.2.1.symm.trans hdir
    rw [h1]
    cases e <;> cases hd : T.diagram.graph.dir ρ <;> simp [RibbonGraphB.upward, hd]
  · obtain ⟨h1, h2, h3⟩ := hval u hu
    rw [hx, hy] at h1 h2 h3
    rw [hν]
    refine ⟨h1, h2, h3, fun h0 => ?_⟩
    exact p.vec_ne_zero (neg_eq_zero.1
      (injective_mfderiv_collar W.isLocalDiffeomorph_outCollar u p.pt
        ((h3.symm.trans h0).trans (map_zero _).symm)))

omit [NeZero r] in
/-- The vertical ribbons of the cylinder over a surface `M`, over the points of a set `P` of
marked points of `M`, as a figure of the cylinder: over every point `p` of `P` the points of the
heights `t` strictly between `0` and `1` over `p`, with the colour of `p`.  The tangent vectors
over `p` are the positive multiples of the velocity of the segment when `p` is positive, and its
negative multiples when `p` is negative; the framing vectors are the positive multiples of minus
the tangent vector of `p`, carried to the height `t`, up to multiples of the velocity.  There are
no coupons. -/
def verticalRibbons (M : ClosedOrientedManifold 2) (P : Set (MarkedPoint r M)) :
    ManifoldFigure r (BordismB.cylinder M).carrier :=
  ({z | ∃ p ∈ P, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨cylinderPoint M t p.pt,
      (a * if p.positive then 1 else -1) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint M s p.pt) t 1,
      b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint M t) p.pt (-p.vec) +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint M s p.pt) t 1,
      p.colour⟩}, ∅)

/-- **The cylinder with its vertical ribbons, their directions and their framings**: let `f` be
an orientation-preserving diffeomorphism of the surfaces of two decorated surfaces which carries
the marked points of the first onto those of the second, for instance the identity of a
decorated surface.  The cylinder over the second surface, with its incoming end read through
`f`, contains a ribbon graph whose figure is formed by the vertical ribbons over the marked
points: a ribbon over a positive point is directed from the incoming to the outgoing surface, a
ribbon over a negative point from the outgoing to the incoming surface, and the framing is minus
the tangent vector of the point. -/
theorem exists_figure_eq_verticalRibbons
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S.marks = S'.marks) :
    ∃ T : CobordismGraph (S := S) (S' := S') ((BordismB.cylinder S'.surface).relabelIn f hf),
      T.figure = verticalRibbons S'.surface S'.marks := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S'
  exact ⟨D.cylinderGraph f hf hmarks, D.figure_cylinderGraph f hf hmarks⟩

end Ends

section Ribbons

omit [NeZero r] in
/-- The squares around the positions of the vertical ribbons lie in the open square. -/
theorem tube_subset_openSquare (n : ℕ) (i : Fin n) : tube n i ⊆ openSquare := by
  rintro q ⟨h1, h2⟩
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hw : tubeWidth n * (n + 1) = 1 / 2 := by
    unfold tubeWidth
    field_simp
  have hc : (tubeCentre n i).1 * (n + 1) = (i : ℕ) + 1 := by
    unfold tubeCentre
    field_simp
  have hw2 : tubeWidth n ≤ 1 / 2 := by
    have : tubeWidth n * 1 ≤ tubeWidth n * (n + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (tubeWidth_pos n).le
    linarith
  have hc2 : (tubeCentre n i).2 = 1 / 2 := rfl
  rw [abs_lt] at h1 h2
  have h3 : 0 < q.1 * (n + 1) := by nlinarith [h1.1]
  have h4 : q.1 * (n + 1) < 1 * (n + 1) := by nlinarith [h1.2]
  refine ⟨⟨pos_of_mul_pos_left h3 hn.le, lt_of_mul_lt_mul_right h4 hn.le⟩, ?_, ?_⟩
  · linarith [h2.1]
  · linarith [h2.2]

/-- **Real example with ribbons, drawn inside the open cube**: every decorated surface `S` has
a decorated cobordism from `S` to itself with one ribbon for each marked point of `S`, whose
embedding is defined on a subset of the open cube.  It is the cylinder over `S` with the
vertical ribbons over the marked points and the pull-back of the class of `S`. -/
theorem exists_ribbons_eq_ncard_marks (S : DecoratedSurface r) :
    ∃ M : DecoratedCobordism S S,
      M.graph.diagram.graph.ribbons = S.marks.ncard ∧ M.graph.nhd ⊆ openCube := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S
  have hid : MapsTo (ContinuousMap.id ↥(MarkedPoint.pt '' S.marks)ᶜ)
      (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) := fun _ hx => hx
  have hmap : ∀ p : MarkedPoint r S.surface,
      MarkedPoint.map (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) p = p := by
    rintro ⟨pt, positive, vec, hvec, colour, degree, hdeg⟩
    simp only [MarkedPoint.map, Diffeomorph.coe_refl, id_eq]
    congr 1
    rw [mfderiv_id]
    rfl
  have hmarks : MarkedPoint.map (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) '' S.marks =
      S.marks := by
    rw [image_congr fun p _ => hmap p, image_id']
  have hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) S.cohomologyClass S.cohomologyClass :=
    ⟨ContinuousMap.id _, hid, fun _ => rfl, by
      rw [relativeCohomology.map_id, LinearMap.id_apply]⟩
  refine ⟨D.mappingCylinder _ (Manifold.Orientation.Preserves.id _) hmarks
    (fun i => ⟨i, rfl⟩) hclass, ?_, ?_⟩
  · show n = S.marks.ncard
    have h : S.marks = range D.mark := by
      ext p
      exact ⟨fun hp => D.exists_mark p hp, fun ⟨i, hi⟩ => hi ▸ D.mark_mem i⟩
    rw [h, ← image_univ, ncard_image_of_injective _ D.mark_injective, ncard_univ, Nat.card_fin]
  · rintro p ⟨⟨i, hi⟩, hp⟩
    exact ⟨tube_subset_openSquare n i hi, hp⟩

end Ribbons

section Class

variable {S S' : DecoratedSurface r}

/-- **The class of a decorated cobordism restricts to the classes of its two ends**: if the
class of a decorated cobordism is zero, so are the classes of its incoming and of its outgoing
surface. -/
theorem cohomologyClass_eq_zero_of_cohomologyClass_eq_zero (M : DecoratedCobordism S S')
    (h : M.cohomologyClass = 0) : S.cohomologyClass = 0 ∧ S'.cohomologyClass = 0 := by
  obtain ⟨g, hg, -, h1⟩ := M.restrict_in
  obtain ⟨g', hg', -, h2⟩ := M.restrict_out
  rw [h, map_zero] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- **A decorated cobordism of genus one with a non-zero class**: the torus with the class of
its first angle with a value `a ≠ 0` has a decorated cobordism to itself, and the class of
every decorated cobordism from it or to it is not zero. -/
theorem cohomologyClass_ne_zero_of_torus {a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (ha : a ≠ 0) :
    Nonempty (DecoratedCobordism (torusSurface r (torusClass r a))
        (torusSurface r (torusClass r a))) ∧
      (∀ M : DecoratedCobordism (torusSurface r (torusClass r a)) S', M.cohomologyClass ≠ 0) ∧
      ∀ M : DecoratedCobordism S (torusSurface r (torusClass r a)), M.cohomologyClass ≠ 0 := by
  refine ⟨?_, fun M h => ?_, fun M h => ?_⟩
  · obtain ⟨M, -⟩ := exists_ribbons_eq_ncard_marks (torusSurface r (torusClass r a))
    exact ⟨M⟩
  · exact torusClass_ne_zero r ha (cohomologyClass_eq_zero_of_cohomologyClass_eq_zero M h).1
  · exact torusClass_ne_zero r ha (cohomologyClass_eq_zero_of_cohomologyClass_eq_zero M h).2

end Class

section Cylinder

omit [NeZero r] in
/-- The cylinder over a connected closed manifold is connected. -/
theorem connectedSpace_cylinder {m : ℕ} (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] : ConnectedSpace (BordismB.cylinder M).carrier :=
  (BordismB.cylinderDiffeomorph M).symm.surjective.connectedSpace
    (BordismB.cylinderDiffeomorph M).symm.continuous

/-- **The cylinder over the sphere without marked points**, with the graph without ribbons, the
zero class and the weight `n`, is a decorated cobordism from this sphere to itself. -/
noncomputable def sphereCylinder (r : ℕ) [NeZero r] (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.Sanity.sphereEmpty r)
      (DecoratedSurface.Sanity.sphereEmpty r) :=
  ofVoid rfl rfl rfl rfl (BordismB.cylinder (ClosedOrientedManifold.sphere 2))
    (fun x => by
      have := connectedSpace_cylinder (ClosedOrientedManifold.sphere 2)
      rw [PreconnectedSpace.connectedComponent_eq_univ x, Set.univ_disjoint]
      exact (Set.range_nonempty (ι := (ClosedOrientedManifold.sphere 2).carrier) _).ne_empty) n

/-- The weight of a decorated cobordism is any integer. -/
theorem weight_sphereCylinder (n : ℤ) : (sphereCylinder r n).weight = n :=
  rfl

end Cylinder

section Admissible

/-- **A decorated cobordism from the empty surface without ribbons is not simply connected
outside its graph.**  Its manifold, if it has a point, is admissible: as no ribbon has a
projective colour, the class takes a value outside `ℤ / 2ℤ` on some closed curve, which is then
not contractible.  So the ball without graph is not a decorated cobordism from the empty surface
to the sphere without marked points, and neither is the sphere `S³` without graph a decorated
cobordism from the empty surface to itself. -/
theorem not_simplyConnectedSpace_of_ribbons_eq_zero {S' : DecoratedSurface r}
    (M : DecoratedCobordism (DecoratedSurface.empty r) S')
    (h0 : M.graph.diagram.graph.ribbons = 0) [Nonempty M.toBordismB.carrier] :
    ¬ SimplyConnectedSpace ↥(M.graph.support)ᶜ := by
  intro hsc
  obtain ⟨x⟩ := ‹Nonempty M.toBordismB.carrier›
  have hdis : Disjoint (connectedComponent x) (range M.toBordismB.inEnd) := by
    rw [Set.range_eq_empty]
    exact Set.disjoint_empty _
  rcases M.admissible x hdis with ⟨y, γ, -, hγ⟩ | ⟨h, ρ, -⟩
  · refine hγ 0 ?_
    rw [relativeCohomology.evalLoop_eq_of_homotopic _
      (SimplyConnectedSpace.paths_homotopic γ (Path.refl y)), relativeCohomology.evalLoop_refl]
    simp
  · exact (h0 ▸ ρ).elim0

/-- **A component that meets the incoming end need not be admissible**, even if it misses the
outgoing end: the ball without graph, with the zero class and any weight, is a decorated cobordism
from the sphere without marked points, with the zero class, to the empty surface. -/
theorem exists_sphere_to_empty {S : DecoratedSurface r}
    (hS : S.surface = ClosedOrientedManifold.sphere 2) (hm : S.marks = ∅)
    (hω : S.cohomologyClass = 0) (n : ℤ) :
    ∃ M : DecoratedCobordism S (DecoratedSurface.empty r),
      M.weight = n ∧ M.graph.diagram.graph.ribbons = 0 ∧ M.cohomologyClass = 0 :=
  exists_cap hS hm hω n

/-- **Each component is admissible by itself**: a component which meets neither the incoming end
nor the graph is not simply connected, whatever the other components are.  The class takes a
value outside `ℤ / 2ℤ` on a closed curve of this component. -/
theorem not_simplyConnectedSpace_connectedComponent {S S' : DecoratedSurface r}
    (M : DecoratedCobordism S S') (x : M.toBordismB.carrier)
    (hin : Disjoint (connectedComponent x) (range M.toBordismB.inEnd))
    (hT : Disjoint (connectedComponent x) M.graph.support) :
    ¬ SimplyConnectedSpace ↥(connectedComponent x) := by
  intro hsc
  rcases M.admissible x hin with ⟨y, γ, hy, hγ⟩ | ⟨h, ρ, s, hs, hρ, -⟩
  · have hmem : ∀ t, (γ t : M.toBordismB.carrier) ∈ connectedComponent x := fun t => by
      rw [connectedComponent_eq hy]
      have hpre : IsPreconnected (range fun t => (γ t : M.toBordismB.carrier)) :=
        isPreconnected_range (continuous_subtype_val.comp γ.continuous)
      exact hpre.subset_connectedComponent ⟨0, by simp⟩ ⟨t, rfl⟩
    let i : C(↥(connectedComponent x), ↥(M.graph.support)ᶜ) :=
      ⟨fun z => ⟨z.1, disjoint_left.1 hT z.2⟩, continuous_subtype_val.subtype_mk _⟩
    let δ : Path (⟨y, hy⟩ : ↥(connectedComponent x)) ⟨y, hy⟩ :=
      { toFun := fun t => ⟨γ t, hmem t⟩
        continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
        source' := by simp
        target' := by simp }
    have hδ : γ = δ.map i.continuous := Path.ext (funext fun t => rfl)
    have hnull : γ.Homotopic (Path.refl y) := by
      have h := (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map i
      rw [hδ]
      exact h
    refine hγ 0 ?_
    rw [relativeCohomology.evalLoop_eq_of_homotopic _ hnull, relativeCohomology.evalLoop_refl]
    simp
  · refine disjoint_left.1 hT hρ (Or.inl (Or.inl (mem_iUnion.2 ⟨h, _, ⟨?_, ?_⟩, rfl⟩)))
    · exact Or.inl (mem_iUnion.2 ⟨ρ, s, ⟨hs.1.le, hs.2.le⟩, rfl⟩)
    · exact M.graph.diagram.strand_mem_openCube ρ s ⟨hs.1.le, hs.2.le⟩ fun e _ => by
        cases e
        · exact hs.1.ne'
        · exact hs.2.ne

end Admissible

section SameFigure

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

omit [NeZero r] in
/-- **Figures without coupons are the same figure exactly when they are equal**: the coloured
points, with their tangent and framing vectors, are compared on the nose. -/
theorem isSame_iff_eq_of_squares_eq_empty {T T' : ManifoldFigure r X} (h : T.2 = ∅)
    (h' : T'.2 = ∅) : T.IsSame T' ↔ T = T' := by
  refine ⟨fun hs => Prod.ext hs.1 (h.trans h'.symm), fun hs => ?_⟩
  subst hs
  exact ⟨rfl, fun w hw => absurd hw (by rw [h]; exact Set.notMem_empty w),
    fun w hw => absurd hw (by rw [h]; exact Set.notMem_empty w)⟩

omit [NeZero r] in
/-- **The same figure has the same points in its coupons**: two figures which are the same up
to the parametrisations of their coupons cover the same set with their squares. -/
theorem iUnion_range_eq_of_isSame {T T' : ManifoldFigure r X} (h : T.IsSame T') :
    (⋃ w ∈ T.2, range w.1) = ⋃ w ∈ T'.2, range w.1 := by
  obtain ⟨-, h2, h3⟩ := h
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun w hw => ?_)
    (Set.iUnion₂_subset fun w' hw' => ?_)
  · obtain ⟨w', hw', -, hs⟩ := h2 w hw
    rw [← hs.range_eq]
    exact Set.subset_biUnion_of_mem (u := fun w : (unitSquare → X) × _ => range w.1) hw'
  · obtain ⟨w, hw, -, hs⟩ := h3 w' hw'
    rw [hs.range_eq]
    exact Set.subset_biUnion_of_mem (u := fun w : (unitSquare → X) × _ => range w.1) hw

omit [NeZero r] in
/-- **The same figure has the same colours of coupons**: two figures which are the same up to
the parametrisations of their coupons have the same set of colours of squares. -/
theorem image_snd_eq_of_isSame {T T' : ManifoldFigure r X} (h : T.IsSame T') :
    Prod.snd '' T.2 = Prod.snd '' T'.2 := by
  obtain ⟨-, h2, h3⟩ := h
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', hc, -⟩ := h2 w hw
    exact ⟨w', hw', hc⟩
  · rintro _ ⟨w', hw', rfl⟩
    obtain ⟨w, hw, hc, -⟩ := h3 w' hw'
    exact ⟨w, hw, hc.symm⟩

/-- **Ribbon graphs with the same figure have the same colours of coupons**: if the figures of
two ribbon graphs in a bordism are the same figure up to the parametrisations of their coupons,
every colour of a coupon of each graph is the colour of a coupon of the other one. -/
theorem image_snd_figure_eq_of_isSame {S S' : DecoratedSurface r}
    {W : BordismB S.surface S'.surface} {T T' : CobordismGraph W}
    (h : T.figure.IsSame T'.figure) :
    Prod.snd '' T.figure.2 = Prod.snd '' T'.figure.2 :=
  image_snd_eq_of_isSame h

omit [NeZero r] in
/-- **Reparametrising a coupon gives the same figure**: a figure with one coupon and the figure
with this coupon run through the change of parametrisation `(x, y) ↦ (x², y)` of the unit
square are the same figure. -/
theorem isSame_squareFirst
    (P : Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r))
    (w : unitSquare → X) (c : CategoryTheory.Arrow (WeightModuleB r)) :
    ManifoldFigure.IsSame (r := r) (X := X) (P, {(w, c)})
      (P, {(fun q => w (InManifoldSanity.squareFirst q), c)}) := by
  refine ⟨rfl, fun a ha => ?_, fun a' ha' => ?_⟩
  · rw [Set.mem_singleton_iff.1 ha]
    exact ⟨_, rfl, rfl, InManifoldSanity.isSameCoupon_squareFirst w⟩
  · rw [Set.mem_singleton_iff.1 ha']
    exact ⟨_, rfl, rfl, InManifoldSanity.isSameCoupon_squareFirst w⟩

omit [NeZero r] in
/-- **Turning a coupon upside down gives another figure**: a figure with one embedded coupon and
the figure with this coupon turned by a half-turn, which exchanges its two bases, are not the
same figure, although they have the same points and the same colour. -/
theorem not_isSame_halfTurn
    (P : Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r))
    {w : unitSquare → X} (hw : Function.Injective w)
    (c : CategoryTheory.Arrow (WeightModuleB r)) :
    ¬ ManifoldFigure.IsSame (r := r) (X := X) (P, {(w, c)})
      (P, {(fun q => w (InManifoldSanity.halfTurn q), c)}) := by
  rintro ⟨-, h2, -⟩
  obtain ⟨a', ha', -, hs⟩ := h2 (w, c) rfl
  rw [Set.mem_singleton_iff.1 ha'] at hs
  exact InManifoldSanity.not_isSameCoupon_halfTurn hw hs

omit [NeZero r] in
/-- **The colour of a coupon matters**: two figures with the same coupon and different colours
on it are not the same figure. -/
theorem not_isSame_of_colour_ne
    (P : Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r))
    (w : unitSquare → X) {c c' : CategoryTheory.Arrow (WeightModuleB r)} (h : c ≠ c') :
    ¬ ManifoldFigure.IsSame (r := r) (X := X) (P, {(w, c)}) (P, {(w, c')}) := by
  rintro ⟨-, h2, -⟩
  obtain ⟨a', ha', hc, -⟩ := h2 (w, c) rfl
  rw [Set.mem_singleton_iff.1 ha'] at hc
  exact h hc.symm

omit [NeZero r] in
/-- **The framing matters**: two figures with one point, with the same tangent vector and colour
and with opposite framing vectors, are not the same figure; so a ribbon is not the same as the
ribbon which shows its other side. -/
theorem not_isSame_of_framing_neg (x : X) (t : TangentSpace (𝓡∂ (2 + 1)) x)
    {v : TangentSpace (𝓡∂ (2 + 1)) x} (hv : v ≠ 0) (c : WeightModuleB r) :
    ¬ ManifoldFigure.IsSame (r := r) (X := X) ({⟨x, t, v, c⟩}, ∅) ({⟨x, t, -v, c⟩}, ∅) := by
  rintro ⟨h, -⟩
  have h1 := eq_of_heq (Sigma.mk.inj (Set.singleton_eq_singleton_iff.1 h)).2
  have h2 : v = -v := congrArg (fun z => z.2.1) h1
  have h3 : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h2
  exact hv ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

omit [NeZero r] in
/-- **A set and its complement cut a figure into two parts**, which together make up the figure; a
coupon that meets both sets belongs to both parts.  The part in the empty set is empty. -/
theorem part_sup_part_compl (T : ManifoldFigure r X) (K : Set X) :
    T.part K ⊔ T.part Kᶜ = T ∧ T.part ∅ = (∅, ∅) := by
  refine ⟨Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ⟨fun h => h.elim And.left And.left,
    fun h => ?_⟩), by simp [ManifoldFigure.part]⟩
  · by_cases hz : z.1 ∈ K <;> simp [ManifoldFigure.part, hz]
  · let o : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
    exact (em (w.1 o ∈ K)).imp (⟨h, _, mem_range_self o, ·⟩) (⟨h, _, mem_range_self o, ·⟩)

end SameFigure

section Diffeomorphic

variable {S S' : DecoratedSurface r}

/-- **Every decorated cobordism is diffeomorphic to itself**, by the identity map. -/
theorem isDiffeomorphic_refl (M : DecoratedCobordism S S') : M.IsDiffeomorphic M := by
  refine ⟨Diffeomorph.refl _ _ _, ⟨fun x => M.toBordismB.orientation.preservesAt_id x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩,
    ManifoldFigure.IsSame.of_eq (ManifoldFigure.map_id _),
    ⟨ContinuousMap.id _, fun _ h => h, fun _ => rfl, ?_⟩, rfl⟩
  exact LinearMap.congr_fun (relativeCohomology.map_id (R := ℤ)
    (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (S := M.graph.basePoints) (n := 1)
    (h := fun _ h => h)) _

/-- **Diffeomorphism of decorated cobordisms is symmetric**: the inverse of a diffeomorphism of
decorated cobordisms carries the second graph onto the first and pulls the class of the first
cobordism back to the class of the second. -/
theorem isDiffeomorphic_symm {M M' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M') :
    M'.IsDiffeomorphic M :=
  h.symm

/-- **Diffeomorphism of decorated cobordisms is transitive**: the composite of two
diffeomorphisms of decorated cobordisms is one. -/
theorem isDiffeomorphic_trans {M M' M'' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M')
    (h' : M'.IsDiffeomorphic M'') : M.IsDiffeomorphic M'' :=
  h.trans h'

/-- **A diffeomorphism of decorated cobordisms carries the graph onto the graph**: between
diffeomorphic decorated cobordisms there is a diffeomorphism which maps the set of points of the
first graph, the ribbons, the coupons and the marked points of the two ends, onto the set of
points of the second. -/
theorem exists_image_support_eq_of_isDiffeomorphic {M M' : DecoratedCobordism S S'}
    (h : M.IsDiffeomorphic M') :
    ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
      ψ '' M.graph.support = M'.graph.support := by
  obtain ⟨ψ, hψ, hfig, -, -⟩ := h
  exact ⟨ψ, image_support_of_isSame hψ hfig⟩

/-- **Diffeomorphic decorated cobordisms have the same weight**: two decorated cobordisms on the
same manifold with the same graph and class but different weights are not diffeomorphic. -/
theorem not_isDiffeomorphic_of_weight_ne {M M' : DecoratedCobordism S S'}
    (h : M.weight ≠ M'.weight) : ¬ M.IsDiffeomorphic M' :=
  fun ⟨_, _, _, _, hw⟩ => h hw

/-- The cylinders over the sphere without marked points with the weights `0` and `1` are not
diffeomorphic decorated cobordisms. -/
theorem not_isDiffeomorphic_sphereCylinder :
    ¬ (sphereCylinder r 0).IsDiffeomorphic (sphereCylinder r 1) :=
  not_isDiffeomorphic_of_weight_ne (by rw [weight_sphereCylinder, weight_sphereCylinder]; simp)

/-- **A diffeomorphism of decorated cobordisms respects the parametrisations of the two ends**:
between diffeomorphic decorated cobordisms there is a homeomorphism which carries every point of
the incoming end of the first to the same point of the incoming end of the second, and likewise
for the outgoing ends. -/
theorem exists_apply_ends_of_isDiffeomorphic {M M' : DecoratedCobordism S S'}
    (h : M.IsDiffeomorphic M') :
    ∃ ψ : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier,
      (∀ x, ψ (M.toBordismB.inEnd x) = M'.toBordismB.inEnd x) ∧
      ∀ y, ψ (M.toBordismB.outEnd y) = M'.toBordismB.outEnd y := by
  obtain ⟨ψ, hψ, -, -, -⟩ := h
  exact ⟨ψ.toHomeomorph, hψ.apply_inEnd, hψ.apply_outEnd⟩

/-- The cylinders over the sphere without marked points are classified by their weights: two of
them are diffeomorphic decorated cobordisms exactly when the weights are equal. -/
theorem isDiffeomorphic_sphereCylinder_iff (n m : ℤ) :
    (sphereCylinder r n).IsDiffeomorphic (sphereCylinder r m) ↔ n = m := by
  constructor
  · intro h
    by_contra hnm
    exact not_isDiffeomorphic_of_weight_ne
      (by rw [weight_sphereCylinder, weight_sphereCylinder]; exact hnm) h
  · rintro rfl
    exact isDiffeomorphic_refl _

/-- **The classes of diffeomorphic decorated cobordisms correspond**: the class of one is zero
exactly when the class of the other is. -/
theorem cohomologyClass_eq_zero_iff_of_isDiffeomorphic {M M' : DecoratedCobordism S S'}
    (h : M.IsDiffeomorphic M') : M.cohomologyClass = 0 ↔ M'.cohomologyClass = 0 := by
  have key : ∀ {N N' : DecoratedCobordism S S'}, N.IsDiffeomorphic N' →
      N'.cohomologyClass = 0 → N.cohomologyClass = 0 := by
    rintro N N' ⟨ψ, -, -, ⟨ι, hι, -, hc⟩, -⟩ h0
    rw [← hc, h0, map_zero]
  exact ⟨key h.symm, key h⟩

/-- **Diffeomorphisms respect framings**: every decorated cobordism is diffeomorphic to itself,
and the figures which diffeomorphisms compare tell the two framings of a point apart. -/
theorem isDiffeomorphic_refl_and_not_isSame_of_framing_neg :
    (∀ (S S' : DecoratedSurface r) (M : DecoratedCobordism S S'), M.IsDiffeomorphic M) ∧
      ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
        (x : X) (t : TangentSpace (𝓡∂ (2 + 1)) x) {v : TangentSpace (𝓡∂ (2 + 1)) x} (_ : v ≠ 0)
        (c : WeightModuleB r),
        ¬ ManifoldFigure.IsSame (r := r) (X := X) ({⟨x, t, v, c⟩}, ∅) ({⟨x, t, -v, c⟩}, ∅) :=
  ⟨fun _ _ M => isDiffeomorphic_refl M,
    fun x t _ hv c => not_isSame_of_framing_neg x t hv c⟩

end Diffeomorphic

section Collars

variable {S S' : DecoratedSurface r}

/-- **Diffeomorphic decorated cobordisms have equivalent bordisms**: a diffeomorphism of
decorated cobordisms is an equivalence of the underlying collared bordisms (`BordismB.Equiv`),
the relation up to which bordisms are the morphisms of the bordism category. -/
theorem toBordism_equiv_of_isDiffeomorphic {M M' : DecoratedCobordism S S'}
    (h : M.IsDiffeomorphic M') : M.toBordismB.Equiv M'.toBordismB := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact ⟨ψ, hψ⟩

/-- **An identification of bordisms respects the parametrisation of the outgoing end**: if the
diffeomorphism `g` of the outgoing surface moves a point, the identity of the manifold does not
identify a bordism with the one whose outgoing end is parametrised through `g`. -/
theorem not_isBordismEquiv_refl_relabelOut {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hg : N.orientation.Preserves N.orientation g) {y : N.carrier} (hy : g y ≠ y) :
    ¬ IsBordismEquiv W (W.relabelOut g hg) (Diffeomorph.refl (𝓡∂ (m + 1)) W.carrier ∞) := by
  intro h
  have h1 : W.outEnd y = W.outEnd (g.symm y) := h.apply_outEnd y
  have h2 := congrArg Prod.snd (W.injective_outCollar h1)
  exact hy ((congrArg g h2).trans (g.apply_symm_apply y))

/-- **An identification of bordisms respects the parametrisation of the incoming end**: if the
diffeomorphism `f` of the incoming surface moves a point, the identity of the manifold does not
identify a bordism with the one whose incoming end is parametrised through `f`. -/
theorem not_isBordismEquiv_refl_relabelIn {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M.orientation.Preserves M.orientation f) {x : M.carrier} (hx : f x ≠ x) :
    ¬ IsBordismEquiv W (W.relabelIn f hf) (Diffeomorph.refl (𝓡∂ (m + 1)) W.carrier ∞) := by
  intro h
  have h1 : W.inEnd x = W.inEnd (f x) := h.apply_inEnd x
  have h2 := congrArg Prod.snd (W.injective_inCollar h1)
  exact hx h2.symm

/-- **A diffeomorphism of decorated cobordisms respects both parametrisations**: it is an
identification of the bordisms, and such an identification does not relabel an end by a
diffeomorphism which moves a point. -/
theorem isDiffeomorphic_respects_both_ends :
    (∀ (r : ℕ) [NeZero r] {S S' : DecoratedSurface r} (M M' : DecoratedCobordism S S'),
        M.IsDiffeomorphic M' → ∃ ψ, IsBordismEquiv M.toBordismB M'.toBordismB ψ) ∧
      ∀ {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N),
        (∀ (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) (hf : M.orientation.Preserves M.orientation f)
          (x : M.carrier), f x ≠ x →
            ¬ IsBordismEquiv W (W.relabelIn f hf) (Diffeomorph.refl (𝓡∂ (m + 1)) W.carrier ∞)) ∧
        ∀ (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hg : N.orientation.Preserves N.orientation g)
          (y : N.carrier), g y ≠ y →
            ¬ IsBordismEquiv W (W.relabelOut g hg) (Diffeomorph.refl (𝓡∂ (m + 1)) W.carrier ∞) :=
  ⟨fun _ _ _ _ _ _ ⟨ψ, hψ, _⟩ => ⟨ψ, hψ⟩, fun W =>
    ⟨fun f hf _ hx => not_isBordismEquiv_refl_relabelIn W f hf hx,
      fun g hg _ hy => not_isBordismEquiv_refl_relabelOut W g hg hy⟩⟩

/-- **On closed manifolds there is no condition on collars**: two decorated cobordisms from the
empty decorated surface to itself are diffeomorphic exactly when some orientation-preserving
diffeomorphism carries the figure of the first graph onto the figure of the second and pulls the
second class back to the first, and the weights are equal. -/
theorem isDiffeomorphic_iff_of_empty
    {M M' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)} :
    M.IsDiffeomorphic M' ↔
      ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
        M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ ∧
        (M.graph.figure.map ψ).IsSame M'.graph.figure ∧
        relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
          M.cohomologyClass M'.cohomologyClass ∧
        M.weight = M'.weight := by
  constructor
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ, hψ.1, h⟩
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ, ⟨hψ, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩, h⟩

/-- A ribbon graph whose neighbourhood is empty has no points, and its figure is empty. -/
theorem support_eq_empty_of_nhd_eq_empty {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd = ∅) :
    T.support = ∅ ∧ T.figure = (∅, ∅) := by
  have hne : ¬ T.nhd.Nonempty := by rw [h]; exact Set.not_nonempty_empty
  refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, ?_⟩
  · rcases hx with (hx | ⟨_, ⟨p, hp, rfl⟩, -⟩) | ⟨_, ⟨p, hp, rfl⟩, -⟩
    · obtain ⟨_, ⟨h1, rfl⟩, -⟩ := hx
      exact hne h1
    · obtain ⟨_, -, h1, -⟩ := T.marks_bottom p hp
      exact hne h1
    · obtain ⟨_, -, h1, -⟩ := T.marks_top p hp
      exact hne h1
  · exact iSup_neg hne

/-- **Without a graph the collars do not matter**: two decorated cobordisms without ribbon graph
and with the zero class are diffeomorphic exactly when their weights are equal and some
orientation-preserving diffeomorphism respects the parametrisations of the two ends alone. By the
uniqueness of collars such a diffeomorphism can be changed near the boundary into one which
respects the collars. -/
theorem isDiffeomorphic_iff_of_nhd_eq_empty {M M' : DecoratedCobordism S S'}
    (hM : M.graph.nhd = ∅) (hM' : M'.graph.nhd = ∅) (hc : M.cohomologyClass = 0)
    (hc' : M'.cohomologyClass = 0) :
    M.IsDiffeomorphic M' ↔
      (∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
        M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ ∧
        (∀ x, ψ (M.toBordismB.inEnd x) = M'.toBordismB.inEnd x) ∧
        ∀ y, ψ (M.toBordismB.outEnd y) = M'.toBordismB.outEnd y) ∧
      M.weight = M'.weight := by
  constructor
  · rintro ⟨ψ, hψ, -, -, hw⟩
    exact ⟨⟨ψ, hψ.1, hψ.apply_inEnd, hψ.apply_outEnd⟩, hw⟩
  · rintro ⟨⟨ψ, hor, hin, hout⟩, hw⟩
    obtain ⟨ψ', hψ'⟩ := BordismB.equiv_of_boundary ψ hor hin hout
    have hb : IsBordismEquiv M.toBordismB M'.toBordismB ψ' := hψ'
    obtain ⟨hs, hf⟩ := support_eq_empty_of_nhd_eq_empty M.graph hM
    obtain ⟨hs', hf'⟩ := support_eq_empty_of_nhd_eq_empty M'.graph hM'
    refine ⟨ψ', hb, ?_, ?_, hw⟩
    · rw [hf, hf']
      exact ⟨Set.image_empty _, fun w hw => absurd hw (by
        rintro ⟨_, h0, -⟩
        exact h0), fun w hw => absurd hw (Set.notMem_empty w)⟩
    · rw [hc, hc']
      have hmem : ∀ x : ↥(M.graph.support)ᶜ, ψ' x.1 ∈ (M'.graph.support)ᶜ := fun x => by
        rw [hs']
        exact Set.notMem_empty _
      refine ⟨⟨fun x => ⟨ψ' x.1, hmem x⟩,
        (ψ'.continuous.comp continuous_subtype_val).subtype_mk hmem⟩, ?_, fun _ => rfl,
        map_zero _⟩
      rintro x (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
      · left
        exact ⟨y, hy, (hb.apply_inEnd y).symm.trans (congrArg ψ' hxy)⟩
      · right
        exact ⟨y, hy, (hb.apply_outEnd y).symm.trans (congrArg ψ' hxy)⟩

end Collars

section Unknot

/-- The 3-sphere, with its standard orientation, as a bordism from the empty decorated surface
to itself. -/
noncomputable def sphereThree (r : ℕ) :
    BordismB (DecoratedSurface.empty r).surface (DecoratedSurface.empty r).surface :=
  BordismB.sphere 2

/-- The round unknot of the 3-sphere, coloured by `X` and directed as its parametrization when
`d` is true, as a ribbon graph in the 3-sphere: one closed ribbon, drawn as the horizontal
circle of radius `1/4` around the centre of the cube with the vertical framing, and read through
a chart defined on the whole of space. -/
noncomputable def unknotGraph (X : WeightModuleB r) (d : Bool) :
    CobordismGraph (S := DecoratedSurface.empty r) (S' := DecoratedSurface.empty r)
      (sphereThree r) where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := Diagram.roundAnnulus X d
  nhd := univ
  chart _ := SphereUnknot.chart
  isOpen_nhd := isOpen_univ
  support_subset_nhd := subset_univ _
  contMDiffOn_chart _ := SphereUnknot.contMDiff_chart.contMDiffOn
  injOn_chart _ := SphereUnknot.injective_chart.injOn
  preservesAt_chart _ p _ := SphereUnknot.preserves_chart p
  bottom_end a ha := (Set.notMem_empty a (Boundary.empty_pts (C := WeightModuleB r) ▸ ha)).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end a ha := (Set.notMem_empty a (Boundary.empty_pts (C := WeightModuleB r) ▸ ha)).elim
  marks_top p hp := (Set.notMem_empty p hp).elim

/-- A point of the unit sphere of `ℝ⁴`, as a point of the manifold of the bordism
`sphereThree r`, which is the 3-sphere charted over the half-space. -/
noncomputable def spherePoint (r : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereThree r).carrier :=
  SphereUnknot.toHalf x

omit [NeZero r] in
/-- The similarity `RibbonGraphB.roundScale` of space, in coordinates. -/
theorem roundScale_eq (p : ℝ × ℝ × ℝ) :
    roundScale p = !₂[4 * (p.1 - 1 / 2), 4 * (p.2.1 - 1 / 2), 4 * (p.2.2 - 1 / 2)] := by
  rw [roundScale, Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> simp

/-- **The embedding of the unknot graph**: it is defined on the whole of space, and it is the
similarity `p ↦ 4 (p - (1/2, 1/2, 1/2))` followed by the inverse stereographic projection onto
the 3-sphere. -/
theorem unknotGraph_chart_apply (X : WeightModuleB r) (d : Bool) (p : ℝ × ℝ × ℝ) :
    (unknotGraph X d).nhd = univ ∧
      (unknotGraph X d).chart univ_nonempty p = spherePoint r (Knot.stereoInv
        !₂[4 * (p.1 - 1 / 2), 4 * (p.2.1 - 1 / 2), 4 * (p.2.2 - 1 / 2)]) :=
  ⟨rfl, congrArg (fun q => spherePoint r (Knot.stereoInv q)) (roundScale_eq p)⟩

/-- **The unknot graph has one ribbon and no coupon**; the ribbon is closed, it is coloured by
`X`, and it is directed as its parametrization exactly when `d` is true. -/
theorem unknotGraph_ribbons (X : WeightModuleB r) (d : Bool) :
    (unknotGraph X d).diagram.graph.ribbons = 1 ∧ (unknotGraph X d).diagram.graph.coupons = 0 ∧
      ∀ ρ : Fin (unknotGraph X d).diagram.graph.ribbons,
        (unknotGraph X d).diagram.colouring.ribbon ρ = X ∧
          (unknotGraph X d).diagram.graph.annular ρ = true ∧
          (unknotGraph X d).diagram.graph.dir ρ = d :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The points of the unknot graph form the great circle `SphereUnknot.circle` of the 3-sphere
over the half-space. -/
theorem support_unknotGraph (X : WeightModuleB r) (d : Bool) :
    (unknotGraph X d).support = SphereUnknot.circle := by
  have hne : (unknotGraph X d).nhd.Nonempty := univ_nonempty
  rw [← SphereUnknot.chart_image_support X d, ← SphereUnknot.support_inter_openCube X d]
  ext x
  constructor
  · rintro ((h | ⟨y, -, -⟩) | ⟨y, -, -⟩)
    · obtain ⟨_, ⟨_, rfl⟩, hx⟩ := h
      exact hx
    · exact isEmptyElim y
    · exact isEmptyElim y
  · intro hx
    exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨hne, hx⟩))

/-- **The unknot graph is drawn on a great circle**: its points are the points of the 3-sphere
whose last two coordinates vanish. -/
theorem spherePoint_mem_support_unknotGraph_iff (X : WeightModuleB r) (d : Bool)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    spherePoint r x ∈ (unknotGraph X d).support ↔ x.1 2 = 0 ∧ x.1 3 = 0 := by
  rw [support_unknotGraph]
  exact SphereUnknot.toHalf_mem_circle_iff

/-- The unknot graph has no base point: the 3-sphere has no boundary. -/
theorem basePoints_unknotGraph (X : WeightModuleB r) (d : Bool) :
    (unknotGraph X d).basePoints = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  rcases hx with ⟨y, -, -⟩ | ⟨y, -, -⟩ <;> exact isEmptyElim y

/-- The bordism, the graph and the class of a decorated cobordism, as one object. -/
noncomputable def data {S S' : DecoratedSurface r} (M : DecoratedCobordism S S') :
    Σ (W : BordismB S.surface S'.surface) (T : CobordismGraph (S := S) (S' := S') W),
      relativeCohomology ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) T.basePoints 1 :=
  ⟨M.toBordismB, M.graph, M.cohomologyClass⟩

/-- The loop `γ` of the complement of the round unknot runs once around the boundary of the
vertical disc of radius `1/8` centred at the point `(1/4, 1/2, 1/2)` of the drawn circle, in the
sense that turns around the ribbon by the right-hand rule with respect to its direction. -/
def IsUnknotMeridian (X : WeightModuleB r) (d : Bool) {y : ↥((unknotGraph X d).support)ᶜ}
    (γ : Path y y) : Prop :=
  ∀ t : unitInterval, (γ t : (sphereThree r).carrier) =
    (unknotGraph X d).chart univ_nonempty
      ((1 / 4, 1 / 2, 1 / 2) + Real.cos (2 * Real.pi * t) • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (2 * Real.pi * t) • ((0, 0, if d then 1 / 8 else -(1 / 8)) : ℝ × ℝ × ℝ))

omit [NeZero r] in
/-- The second radius of the meridian disc of `IsUnknotMeridian`, through the sign `outward d`. -/
theorem outward_mul_eighth (d : Bool) :
    ((0, 0, if d then 1 / 8 else -(1 / 8)) : ℝ × ℝ × ℝ) = (0, 0, outward d * (1 / 8)) := by
  cases d <;> simp [outward]

/-- The explicit loop of `IsUnknotMeridian` runs around a meridian disc of the round annulus,
which the annulus crosses once, positively. -/
theorem IsUnknotMeridian.isMeridianLoop {X : WeightModuleB r} {d : Bool}
    {y : ↥((unknotGraph X d).support)ᶜ} {γ : Path y y} (h : IsUnknotMeridian X d γ) :
    SphereUnknot.IsMeridianLoop X d γ :=
  ⟨(0 : Fin 1), _, _, _, Diagram.isMeridianDisc_roundAnnulus X d (0 : Fin 1), fun t =>
    (h t).trans (congrArg (fun v : ℝ × ℝ × ℝ => SphereUnknot.chart
      ((1 / 4, 1 / 2, 1 / 2) + Real.cos (2 * Real.pi * t) • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (2 * Real.pi * t) • v)) (outward_mul_eighth d))⟩

/-- There is a loop around the explicit meridian disc. -/
theorem exists_isUnknotMeridian (X : WeightModuleB r) (d : Bool) :
    ∃ (y : ↥((unknotGraph X d).support)ᶜ) (γ : Path y y), IsUnknotMeridian X d γ := by
  obtain ⟨y, γ, -, hγ⟩ := SphereUnknot.exists_isMeridianLoop X d (support_unknotGraph X d)
  exact ⟨y, γ, fun t => (hγ t).trans (congrArg (fun v : ℝ × ℝ × ℝ => SphereUnknot.chart
      ((1 / 4, 1 / 2, 1 / 2) + Real.cos (2 * Real.pi * t) • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (2 * Real.pi * t) • v)) (outward_mul_eighth d).symm)⟩

/-- **The round unknot with a class is a decorated cobordism** as soon as its colour `X` is
homogeneous of the degree given by minus the value of the class on the meridian, and this value
is not the class of an integer: the 3-sphere with the unknot coloured by `X`, the class `ω` and
any weight `n` is then a decorated cobordism from the empty decorated surface to itself. -/
theorem exists_data_unknot (X : WeightModuleB r) (d : Bool)
    (w : relativeCohomology ℤ ↥((unknotGraph X d).support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (unknotGraph X d).basePoints 1) (n : ℤ)
    (hdeg : ∀ {y : ↥((unknotGraph X d).support)ᶜ} (γ : Path y y), IsUnknotMeridian X d γ →
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (unknotGraph X d).basePoints γ w) X)
    (hadm : ∀ {y : ↥((unknotGraph X d).support)ᶜ} (γ : Path y y), IsUnknotMeridian X d γ →
      ∀ k : ℤ, relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (unknotGraph X d).basePoints γ w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      data M = ⟨sphereThree r, unknotGraph X d, w⟩ ∧ M.weight = n := by
  obtain ⟨y, γ, hγ⟩ := exists_isUnknotMeridian X d
  have hE : IsEmpty ↥(MarkedPoint.pt '' (DecoratedSurface.empty r).marks)ᶜ :=
    ⟨fun x => isEmptyElim x.1⟩
  have hsub : Subsingleton (relativeCohomology ℤ
      ↥(MarkedPoint.pt '' (DecoratedSurface.empty r).marks)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range (DecoratedSurface.empty r).base) 1) := by
    have := isEmpty_singularSimplex (X := ↥(MarkedPoint.pt '' (DecoratedSurface.empty r).marks)ᶜ) 1
    unfold relativeCohomology
    infer_instance
  have hconn : SimplyConnectedSpace (sphereThree r).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ⟨{ toBordismB := sphereThree r
           graph := unknotGraph X d
           cohomologyClass := w
           restrict_in := ⟨⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩,
             fun x => isEmptyElim x, fun x => isEmptyElim x, Subsingleton.elim _ _⟩
           restrict_out := ⟨⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩,
             fun x => isEmptyElim x, fun x => isEmptyElim x, Subsingleton.elim _ _⟩
           compatible := fun ρ => ⟨univ_nonempty, _, _, _, y, γ,
             Diagram.isMeridianDisc_roundAnnulus X d ρ, fun _ _ _ => mem_univ _,
             fun t => (hγ t).trans (congrArg (fun v : ℝ × ℝ × ℝ => SphereUnknot.chart
               ((1 / 4, 1 / 2, 1 / 2) + Real.cos (2 * Real.pi * t) • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
                 Real.sin (2 * Real.pi * t) • v)) (outward_mul_eighth d)), hdeg γ hγ⟩
           weight := n
           admissible := fun x _ => Or.inl ⟨y, γ, by
             rw [PreconnectedSpace.connectedComponent_eq_univ]
             exact mem_univ _, hadm γ hγ⟩ }, rfl, rfl⟩

/-- **The colour of the unknot is homogeneous of minus the value of the class on the
meridian**: if the 3-sphere with the round unknot coloured by `X` and the class `ω` is a
decorated cobordism, then `X` has the degree `-ω(m)`, for the loop `m` that turns around the
ribbon by the right-hand rule with respect to its direction. -/
theorem hasDegree_of_data_unknot
    (M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (X : WeightModuleB r) (d : Bool)
    (w : relativeCohomology ℤ ↥((unknotGraph X d).support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (unknotGraph X d).basePoints 1)
    (hM : data M = ⟨sphereThree r, unknotGraph X d, w⟩)
    {y : ↥((unknotGraph X d).support)ᶜ} (γ : Path y y) (hγ : IsUnknotMeridian X d γ) :
    WeightModuleB.hasDegree r
      (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (unknotGraph X d).basePoints γ w) X := by
  obtain ⟨W, T, c, hin, hout, hcomp, n, hadm⟩ := M
  simp only [data] at hM
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj hM
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
  obtain rfl := eq_of_heq h3
  obtain ⟨h, p, u, v, y', γ', hdisc, -, hγ', hdeg⟩ := hcomp (0 : Fin 1)
  have hml : SphereUnknot.IsMeridianLoop X d γ' := ⟨(0 : Fin 1), p, u, v, hdisc, hγ'⟩
  have key : relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (unknotGraph X d).basePoints γ c =
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (unknotGraph X d).basePoints γ' c :=
    SphereUnknot.evalLoop_eq_of_isMeridianLoop (support_unknotGraph X d) _ c
      hγ.isMeridianLoop hml
  rw [key]
  exact hdeg

/-- The class of a complex number that is not an integer is not the opposite of itself, in
`ℂ / 2ℤ`, after any integer shift. -/
theorem typical_degree_ne_neg {α : ℂ} (hα : ∀ k : ℤ, α ≠ k) (m : ℤ) :
    ((α + m : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ -((α + m : ℂ) : ℂ ⧸ _) := by
  intro h
  rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  refine hα (-k - m) ?_
  have h2 : (k : ℂ) * 2 = -(α + m) + -(α + m) := by simpa using hk
  have h3 : α + m + k = 0 := by linear_combination (1 / 2 : ℂ) * h2
  push_cast
  linear_combination h3

/-- The class of a complex number that is not an integer is not the class of an integer, in
`ℂ / 2ℤ`, after any integer shift and up to sign. -/
theorem typical_degree_ne_int {α : ℂ} (hα : ∀ k : ℤ, α ≠ k) (m k : ℤ) :
    -((α + m : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ ((k : ℂ) : ℂ ⧸ _) := by
  intro h
  rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨j, hj⟩ := h
  refine hα (2 * j - m - k) ?_
  have : (j : ℂ) * 2 = -(-(α + m)) + k := by simpa using hj
  push_cast
  linear_combination -this

/-- **Real example, the unknot coloured by a typical module**: for `α` not an integer, the
3-sphere with the round unknot coloured by `V_α`, directed either way, is a decorated cobordism
from the empty decorated surface to itself, for every weight `n`, with a class whose value on
the meridian that turns around the ribbon by the right-hand rule is minus the degree
`α + r - 1` of `V_α`. -/
theorem exists_unknot_typical (α : ℂ) (hα : ∀ k : ℤ, α ≠ k) (d : Bool) (n : ℤ) :
    ∃ (M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
      (w : relativeCohomology ℤ ↥((unknotGraph (typicalModule r α) d).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (unknotGraph (typicalModule r α) d).basePoints 1),
      data M = ⟨sphereThree r, unknotGraph (typicalModule r α) d, w⟩ ∧ M.weight = n ∧
        ∀ {y : ↥((unknotGraph (typicalModule r α) d).support)ᶜ} (γ : Path y y),
          IsUnknotMeridian (typicalModule r α) d γ →
            relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
              (unknotGraph (typicalModule r α) d).basePoints γ w =
                -((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨w, hw⟩ := SphereUnknot.exists_class (typicalModule r α) d
    (support_unknotGraph (typicalModule r α) d) (basePoints_unknotGraph (typicalModule r α) d)
    (-(roundSign d • ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))))
  have hval : ∀ {y : ↥((unknotGraph (typicalModule r α) d).support)ᶜ} (γ : Path y y),
      IsUnknotMeridian (typicalModule r α) d γ →
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (unknotGraph (typicalModule r α) d).basePoints γ w =
            -((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    intro y γ hγ
    refine (hw γ hγ.isMeridianLoop).trans ?_
    cases d <;> simp [roundSign]
  have hm : ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      ((α + ((r : ℤ) - 1 : ℤ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    congr 1
    push_cast
    ring
  obtain ⟨M, hM, hn⟩ := exists_data_unknot (typicalModule r α) d w n
    (fun γ hγ => by
      rw [hval γ hγ, neg_neg]
      exact hasDegree_highestWeightRep _ le_rfl)
    (fun γ hγ k => by
      rw [hval γ hγ, hm]
      exact typical_degree_ne_int hα _ k)
  exact ⟨M, w, hM, hn, hval⟩

/-- **Non-example, the wrong sign**: for `α` not an integer, the 3-sphere with the round unknot
coloured by `V_α` and a class whose value on the meridian that turns around the ribbon by the
right-hand rule is the degree `α + r - 1` of `V_α`, and not its opposite, is not a decorated
cobordism. -/
theorem not_exists_data_unknot_of_eq_degree (α : ℂ) (hα : ∀ k : ℤ, α ≠ k) (d : Bool)
    (w : relativeCohomology ℤ ↥((unknotGraph (typicalModule r α) d).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (unknotGraph (typicalModule r α) d).basePoints 1)
    {y : ↥((unknotGraph (typicalModule r α) d).support)ᶜ} (γ : Path y y)
    (hγ : IsUnknotMeridian (typicalModule r α) d γ)
    (hw : relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (unknotGraph (typicalModule r α) d).basePoints γ w =
        ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ¬ ∃ M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      data M = ⟨sphereThree r, unknotGraph (typicalModule r α) d, w⟩ := by
  rintro ⟨M, hM⟩
  have h1 := hasDegree_of_data_unknot M (typicalModule r α) d w hM γ hγ
  rw [hw] at h1
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have h2 : Module.End.HasEigenvalue ((typicalModule r α).obj.ρ H) (α + r - 1) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single (⟨0, hr⟩ : Fin r) 1)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
    · have := highestWeightRep_H_single (r := r) (n := r) (lam := α + r - 1)
        (h := hwCoeff_cast_self r _) (⟨0, hr⟩ : Fin r)
      simpa using this
    · intro h0
      have := congrFun h0 (⟨0, hr⟩ : Fin r)
      rw [Pi.single_eq_same, Pi.zero_apply] at this
      exact one_ne_zero this
  have h3 := h1 _ h2
  have hm : ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      ((α + ((r : ℤ) - 1 : ℤ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [hm] at h3
  exact typical_degree_ne_neg hα _ h3

/-- **The round unknot with a projective colour is a decorated cobordism, whatever the class
takes on the closed curves**: if the colour `X` is projective and homogeneous of the degree
given by minus the value of the class on the meridian, the 3-sphere with the unknot coloured by
`X`, the class `ω` and any weight `n` is a decorated cobordism from the empty decorated surface
to itself.  It is admissible through the colour of its ribbon; no value of the class outside
`ℤ / 2ℤ` is asked. -/
theorem exists_data_unknot_of_projective (X : WeightModuleB r) (d : Bool)
    (w : relativeCohomology ℤ ↥((unknotGraph X d).support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (unknotGraph X d).basePoints 1) (n : ℤ)
    (hdeg : ∀ {y : ↥((unknotGraph X d).support)ᶜ} (γ : Path y y), IsUnknotMeridian X d γ →
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (unknotGraph X d).basePoints γ w) X)
    (hX : CategoryTheory.Projective X) :
    ∃ M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      data M = ⟨sphereThree r, unknotGraph X d, w⟩ ∧ M.weight = n := by
  obtain ⟨y, γ, hγ⟩ := exists_isUnknotMeridian X d
  have hE : IsEmpty ↥(MarkedPoint.pt '' (DecoratedSurface.empty r).marks)ᶜ :=
    ⟨fun x => isEmptyElim x.1⟩
  have hsub : Subsingleton (relativeCohomology ℤ
      ↥(MarkedPoint.pt '' (DecoratedSurface.empty r).marks)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range (DecoratedSurface.empty r).base) 1) := by
    have := isEmpty_singularSimplex (X := ↥(MarkedPoint.pt '' (DecoratedSurface.empty r).marks)ᶜ) 1
    unfold relativeCohomology
    infer_instance
  have hconn : SimplyConnectedSpace (sphereThree r).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ⟨{ toBordismB := sphereThree r
           graph := unknotGraph X d
           cohomologyClass := w
           restrict_in := ⟨⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩,
             fun x => isEmptyElim x, fun x => isEmptyElim x, Subsingleton.elim _ _⟩
           restrict_out := ⟨⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩,
             fun x => isEmptyElim x, fun x => isEmptyElim x, Subsingleton.elim _ _⟩
           compatible := fun ρ => ⟨univ_nonempty, _, _, _, y, γ,
             Diagram.isMeridianDisc_roundAnnulus X d ρ, fun _ _ _ => mem_univ _,
             fun t => (hγ t).trans (congrArg (fun v : ℝ × ℝ × ℝ => SphereUnknot.chart
               ((1 / 4, 1 / 2, 1 / 2) + Real.cos (2 * Real.pi * t) • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
                 Real.sin (2 * Real.pi * t) • v)) (outward_mul_eighth d)), hdeg γ hγ⟩
           weight := n
           admissible := fun x _ => Or.inr ⟨univ_nonempty, (0 : Fin 1), 1 / 2,
             ⟨by norm_num, by norm_num⟩, by
               rw [PreconnectedSpace.connectedComponent_eq_univ]
               exact mem_univ _, hX⟩ }, rfl, rfl⟩

/-- **Real example, the unknot coloured by the projective module `V_0`**, the triple of the
source in which the class sends the meridian to the degree of `V_0`: the 3-sphere with the round
unknot coloured by `V_0`, directed either way, is a decorated cobordism from the empty decorated
surface to itself, for every weight `n`, with a class whose value on the meridian that turns
around the ribbon by the right-hand rule is the class of the integer `1 - r`, minus the degree
`r - 1` of `V_0`.  The class is integral on the meridian: the cobordism is admissible through
the projective colour of its ribbon. -/
theorem exists_unknot_typicalModule_zero (d : Bool) (n : ℤ) :
    ∃ (M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
      (w : relativeCohomology ℤ ↥((unknotGraph (typicalModule r 0) d).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (unknotGraph (typicalModule r 0) d).basePoints 1),
      data M = ⟨sphereThree r, unknotGraph (typicalModule r 0) d, w⟩ ∧ M.weight = n ∧
        ∀ {y : ↥((unknotGraph (typicalModule r 0) d).support)ᶜ} (γ : Path y y),
          IsUnknotMeridian (typicalModule r 0) d γ →
            relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
              (unknotGraph (typicalModule r 0) d).basePoints γ w =
                (((1 - (r : ℤ) : ℤ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨w, hw⟩ := SphereUnknot.exists_class (typicalModule r 0) d
    (support_unknotGraph (typicalModule r 0) d) (basePoints_unknotGraph (typicalModule r 0) d)
    (-(roundSign d • ((0 + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))))
  have hval : ∀ {y : ↥((unknotGraph (typicalModule r 0) d).support)ᶜ} (γ : Path y y),
      IsUnknotMeridian (typicalModule r 0) d γ →
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (unknotGraph (typicalModule r 0) d).basePoints γ w =
            -((0 + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    intro y γ hγ
    refine (hw γ hγ.isMeridianLoop).trans ?_
    cases d <;> simp [roundSign]
  obtain ⟨M, hM, hn⟩ := exists_data_unknot_of_projective (typicalModule r 0) d w n
    (fun γ hγ => by
      rw [hval γ hγ, neg_neg]
      exact hasDegree_highestWeightRep _ le_rfl)
    (WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩))
  refine ⟨M, w, hM, hn, fun γ hγ => (hval γ hγ).trans ?_⟩
  rw [← QuotientAddGroup.mk_neg]
  congr 1
  push_cast
  ring

/-- **Real example with the zero class**: for odd `r` the module `V_0` is projective and
homogeneous of degree `0`, and the 3-sphere with the round unknot coloured by `V_0`, the zero
class and any weight `n` is a decorated cobordism from the empty decorated surface to itself.
The zero class takes the value `0` on every closed curve, so this cobordism is admissible
through the projective colour of its ribbon only. -/
theorem exists_data_unknot_typicalModule_zero (hr : Odd r) (d : Bool) (n : ℤ) :
    ∃ M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      data M = ⟨sphereThree r, unknotGraph (typicalModule r 0) d, 0⟩ ∧ M.weight = n :=
  exists_data_unknot_of_projective (typicalModule r 0) d 0 n
    (fun γ _ => by
      rw [map_zero, neg_zero]
      exact hasDegree_zero_typicalModule_zero hr)
    (WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩))

/-- **With an integral class the colour is projective**: if the 3-sphere with the round unknot
coloured by `X` and the class `ω` is a decorated cobordism, and `ω` takes the class of an
integer on every closed curve of the complement of the unknot, then `X` is projective. -/
theorem projective_of_data_unknot
    (M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (X : WeightModuleB r) (d : Bool)
    (w : relativeCohomology ℤ ↥((unknotGraph X d).support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (unknotGraph X d).basePoints 1)
    (hM : data M = ⟨sphereThree r, unknotGraph X d, w⟩)
    (hw : ∀ (y : ↥((unknotGraph X d).support)ᶜ) (γ : Path y y), ∃ k : ℤ,
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (unknotGraph X d).basePoints γ w = ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    CategoryTheory.Projective X := by
  obtain ⟨W, T, c, hin, hout, hcomp, n, hadm⟩ := M
  simp only [data] at hM
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj hM
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
  obtain rfl := eq_of_heq h3
  have hdis : Disjoint (connectedComponent ((unknotGraph X d).chart univ_nonempty 0))
      (range (sphereThree r).inEnd) := by
    rw [Set.range_eq_empty]
    exact Set.disjoint_empty _
  rcases hadm _ hdis with ⟨y, γ, -, hγ⟩ | ⟨h, ρ, s, -, -, hproj⟩
  · obtain ⟨k, hk⟩ := hw y γ
    exact (hγ k hk).elim
  · exact hproj

/-- **Failing example, an integral class and a colour that is not projective**: for `r ≥ 2` the
module `V_{r-1}`, of highest weight `2r - 2`, is homogeneous of degree `0`, as the zero class
asks of the colour of the unknot, but it is not projective; the 3-sphere with the round unknot
coloured by `V_{r-1}` and the zero class is not a decorated cobordism. -/
theorem not_exists_data_unknot_typicalModule_pred (hr : 2 ≤ r) (d : Bool) :
    WeightModuleB.hasDegree r 0 (typicalModule r (((r : ℤ) - 1 : ℤ) : ℂ)) ∧
      ¬ ∃ M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
        data M = ⟨sphereThree r, unknotGraph (typicalModule r (((r : ℤ) - 1 : ℤ) : ℂ)) d, 0⟩ := by
  refine ⟨?_, ?_⟩
  · rw [hasDegree_typicalModule_iff]
    refine ((QuotientAddGroup.eq_zero_iff _).2 ?_).symm
    exact ⟨(r : ℤ) - 1, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · rintro ⟨M, hM⟩
    refine CGP.not_isProjective_typicalModule (r := r) (β := (r : ℤ) - 1) ?_
      (projective_of_data_unknot M _ d 0 hM fun y γ => ⟨0, by simp⟩)
    intro hdvd
    have h1 : (r : ℤ) ∣ 1 := by
      have := dvd_sub (dvd_refl (r : ℤ)) hdvd
      simpa using this
    have h2 := Int.le_of_dvd one_pos h1
    omega

end Unknot

section Meridians

variable {S S' : DecoratedSurface r}

/-- The loop `γ` turns once around the ribbon `ρ` of the graph `T`: it is the image, under the
embedding of the graph, of the boundary of the meridian disc of `ρ` with the centre `p` and the
radii `u` and `v`, run from `u` to `v`. -/
structure TurnsAround {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)
    (ρ : Fin T.diagram.graph.ribbons) (p u v : ℝ × ℝ × ℝ) {y : ↥(T.support)ᶜ} (γ : Path y y) :
    Prop where
  isMeridianDisc : T.diagram.IsMeridianDisc ρ p u v
  mem_nhd (a b : ℝ) : a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ T.nhd
  nonempty : T.nhd.Nonempty
  apply_eq (t : unitInterval) : (γ t : W.carrier) = T.chart nonempty
    (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)

/-- The value of the class of a decorated cobordism on a loop around its graph. -/
noncomputable abbrev value (M : DecoratedCobordism S S') {y : ↥(M.graph.support)ᶜ} (γ : Path y y) :
    ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ M.cohomologyClass

/-- **The colour has the degree of every meridian**: on each meridian disc of a ribbon in the
domain of the embedding, not only on one, minus the value of the class on the loop which turns
around the drawn ribbon by the right-hand rule is a degree of the colour of the ribbon. -/
theorem hasDegree_neg_value (M : DecoratedCobordism S S') {ρ : Fin M.graph.diagram.graph.ribbons}
    {p u v : ℝ × ℝ × ℝ} {y : ↥(M.graph.support)ᶜ} {γ : Path y y}
    (h : TurnsAround M.graph ρ p u v γ) :
    WeightModuleB.hasDegree r (-value M γ) (M.graph.diagram.colouring.ribbon ρ) :=
  M.hasDegree_of_isMeridianDisc h.nonempty h.isMeridianDisc h.mem_nhd h.apply_eq

/-- **The value of the class on the meridian of the source is the degree of the colour.**  The
edge of the source runs against the drawn ribbon, so the reverse of a loop which turns around the
drawn ribbon by the right-hand rule turns around that edge by the right-hand rule: it is the
meridian of the source, and the colour is homogeneous of the value of the class on it, with no
sign. -/
theorem hasDegree_value_symm (M : DecoratedCobordism S S') {ρ : Fin M.graph.diagram.graph.ribbons}
    {p u v : ℝ × ℝ × ℝ} {y : ↥(M.graph.support)ᶜ} {γ : Path y y}
    (h : TurnsAround M.graph ρ p u v γ) :
    WeightModuleB.hasDegree r (value M γ.symm) (M.graph.diagram.colouring.ribbon ρ) := by
  rw [value, relativeCohomology.evalLoop_symm]
  exact hasDegree_neg_value M h

/-- **The value on a meridian does not depend on the disc**: the class of a decorated cobordism
takes the same value on the boundaries of any two meridian discs of a ribbon in the domain of
the embedding. -/
theorem value_eq_of_turnsAround (M : DecoratedCobordism S S')
    {ρ : Fin M.graph.diagram.graph.ribbons} {p u v p' u' v' : ℝ × ℝ × ℝ}
    {y y' : ↥(M.graph.support)ᶜ} {γ : Path y y} {γ' : Path y' y'}
    (h : TurnsAround M.graph ρ p u v γ) (h' : TurnsAround M.graph ρ p' u' v' γ') :
    value M γ = value M γ' :=
  M.graph.evalLoop_eq_of_isMeridianDisc _ _ h.isMeridianDisc h.mem_nhd h'.isMeridianDisc h'.mem_nhd
    h.apply_eq h'.apply_eq

/-- The loop `γ` of the surface of `S` turns once around the marked point `p` in the positive sense:
it is a circle in a disc of the oriented surface with the centre `p` and no other marked point. -/
def TurnsAroundMark (S : DecoratedSurface r) (p : MarkedPoint r S.surface)
    (γ : unitInterval → S.surface.carrier) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 2) → S.surface.carrier, Topology.IsOpenEmbedding e ∧
    (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation e ∧ e 0 = p.pt ∧
    e '' Metric.closedBall 0 1 ∩ MarkedPoint.pt '' S.marks = {p.pt} ∧
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ∀ t, γ t = e (s • !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])

/-- **The meridian of a marked point, seen in the cylinder.**  For a marked point `p` of a
decorated surface `S`, in the cylinder over `S` the ribbon over `p` has the colour of `p` and is
drawn upwards exactly when `p` is positive.  A loop `γ` which turns around this drawn ribbon by the
right-hand rule projects to a loop around `p` in the oriented surface, in the positive sense if `p`
is positive and in the negative sense if `p` is negative.  The reverse of `γ` is the meridian of `p`
in the decorated surface, and the class takes on it the degree of `p`. -/
theorem exists_cylinder_meridian {p : MarkedPoint r S.surface} (hp : p ∈ S.marks) :
    ∃ (M : DecoratedCobordism S S) (π : C(M.toBordismB.carrier, S.surface.carrier))
      (ρ : Fin M.graph.diagram.graph.ribbons) (q u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ)
      (γ : Path y y),
      (∀ x, π (M.toBordismB.inEnd x) = x ∧ π (M.toBordismB.outEnd x) = x) ∧
      M.graph.diagram.colouring.ribbon ρ = p.colour ∧ M.graph.diagram.graph.dir ρ = p.positive ∧
      (deriv (M.graph.diagram.strand ρ) (1 / 2)).2.2 = 1 ∧ TurnsAround M.graph ρ q u v γ ∧
      TurnsAroundMark S p (fun t => π ((if p.positive then γ else γ.symm) t)) ∧
      value M γ.symm = p.degree := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S
  let f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
  have hf : S.surface.orientation.Preserves S.surface.orientation f :=
    Manifold.Orientation.Preserves.id _
  have hmap : ∀ q : MarkedPoint r S.surface, MarkedPoint.map f q = q := by
    rintro ⟨pt, positive, vec, hvec, colour, degree, hdeg⟩
    simp only [MarkedPoint.map, f, Diffeomorph.coe_refl, id_eq]
    congr 1
    rw [mfderiv_id]
    rfl
  have hmarks : MarkedPoint.map f '' S.marks = S.marks := by
    rw [image_congr fun q _ => hmap q, image_id']
  have hbase : ∀ i, f (S.base i) ∈ range S.base := fun i => ⟨i, rfl⟩
  have hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass :=
    ⟨ContinuousMap.id _, fun _ hx => hx, fun _ => rfl, LinearMap.congr_fun
      (relativeCohomology.map_id (R := ℤ) (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (S := Subtype.val ⁻¹' range S.base) (n := 1) (h := fun _ hx => hx)) _⟩
  obtain ⟨i, rfl⟩ := D.exists_mark p hp
  obtain ⟨h, q, u, v, y, γ, hd, hn, hγ, hπ, -⟩ := D.exists_meridian_apply f hf hmarks hbase i
  have hs : 0 < D.radius / 4 := by linarith [D.radius_pos]
  have hs1 : D.radius / 4 ≤ 1 := by linarith [D.radius_le_one, D.radius_pos]
  have hπδ : ∀ t : unitInterval,
      cylinderProj S.surface (γ.symm t : ((BordismB.cylinder S.surface).relabelIn f hf).carrier) =
        D.disc i ((D.radius / 4) • !₂[Real.cos (2 * Real.pi * t),
          (if (D.mark i).positive then -1 else 1) * Real.sin (2 * Real.pi * t)]) := by
    intro t
    show cylinderProj S.surface
      (γ (unitInterval.symm t) : ((BordismB.cylinder S.surface).relabelIn f hf).carrier) = _
    rw [hπ, unitInterval.coe_symm_eq, mul_sub, mul_one, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    cases (D.mark i).positive <;> simp [outward]
  refine ⟨D.mappingCylinder f hf hmarks hbase hclass, ⟨cylinderProj S.surface,
    continuous_cylinderProj _⟩, i, q, u, v, y, γ, fun x => ⟨?_, ?_⟩, rfl, rfl, ?_,
    ⟨hd, hn, h, hγ⟩, ⟨D.disc i, D.isOpenEmbedding_disc i, D.preserves_disc i, D.disc_zero i,
      D.disc_inter i, D.radius / 4, hs, hs1, fun t => ?_⟩, ?_⟩
  · show cylinderProj S.surface (((BordismB.cylinder S.surface).relabelIn f hf).inEnd x) = x
    rw [relabelIn_cylinder_inEnd, cylinderProj_cylinderPoint]
    rfl
  · show cylinderProj S.surface (((BordismB.cylinder S.surface).relabelIn f hf).outEnd x) = x
    rw [relabelIn_cylinder_outEnd, cylinderProj_cylinderPoint]
  · show (deriv (D.points.curve i) (1 / 2)).2.2 = 1
    rw [MovingPoints.deriv_curve]
    simp [MovingPoints.velocity, MarkDiscs.points]
  · cases hpos : (D.mark i).positive
    · exact (hπδ t).trans (by simp [hpos])
    · exact (hπ t).trans (by simp [hpos, outward])
  · show relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ.symm
      (D.cylinderClass f hf hmarks hbase) = _
    rw [MarkDiscs.cylinderClass, relativeCohomology.evalLoop_map]
    cases hpos : (D.mark i).positive
    · rw [D.evalLoop_circle i hs hs1 _ (fun t => (hπδ t).trans (by simp [hpos]))]
      simp [hpos]
    · rw [D.evalLoop_circle_neg i hs hs1 _ (fun t => (hπδ t).trans (by simp [hpos]))]
      simp [hpos]

end Meridians

section CompatibleClasses

variable {S S' : DecoratedSurface r}

/-- The class `w` restricts to zero on the complement of the marked points of `S`, along the
inclusion `f` of the surface of `S`. -/
def VanishesOn (S : DecoratedSurface r) {X : Type} [TopologicalSpace X]
    (f : S.surface.carrier → X) {Q : Set X} {T : Set ↥Qᶜ}
    (w : relativeCohomology ℤ ↥Qᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) T 1) : Prop :=
  relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
    (0 : relativeCohomology ℤ ↥(MarkedPoint.pt '' S.marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' range S.base) 1) w

/-- **Two compatible classes differ by a class that vanishes on the meridians and on the two
ends** (Remark 3.4 of the source, the direct part): if two decorated cobordisms have one bordism
and one graph, their classes take the same value on every loop around a ribbon whose colour has a
weight, and their difference restricts to zero on both ends. -/
theorem sub_vanishes_of_data (M M' : DecoratedCobordism S S')
    (w' : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1)
    (hM' : data M' = ⟨M.toBordismB, M.graph, w'⟩) :
    (∀ {ρ : Fin M.graph.diagram.graph.ribbons} {p u v : ℝ × ℝ × ℝ} {y : ↥(M.graph.support)ᶜ}
      {γ : Path y y}, TurnsAround M.graph ρ p u v γ →
      (∃ μ : ℂ, Module.End.HasEigenvalue ((M.graph.diagram.colouring.ribbon ρ).obj.ρ H) μ) →
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ w' = value M γ) ∧
    VanishesOn S M.toBordismB.inEnd (M.cohomologyClass - w') ∧
    VanishesOn S' M.toBordismB.outEnd (M.cohomologyClass - w') := by
  obtain ⟨W', T', c', hin', hout', hcomp', n', hadm'⟩ := M'
  simp only [data] at hM'
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj hM'
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
  obtain rfl := eq_of_heq h3
  refine ⟨fun {ρ p u v y γ} h hμ => ?_, ?_, ?_⟩
  · obtain ⟨_, p', u', v', y', γ', hd', hn', hγ', hdeg'⟩ := hcomp' ρ
    rw [← M.graph.evalLoop_eq_of_isMeridianDisc _ c' h.isMeridianDisc h.mem_nhd hd' hn' h.apply_eq
      hγ'] at hdeg'
    exact (neg_inj.1 (WeightModuleB.eq_of_hasDegree hμ (hasDegree_neg_value M h) hdeg')).symm
  · obtain ⟨ι, hι, hιf, hc⟩ := M.restrict_in
    obtain ⟨ι', hι', hιf', hc'⟩ := hin'
    have e : ι' = ι := ContinuousMap.ext fun x => Subtype.ext ((hιf' x).trans (hιf x).symm)
    subst e
    exact ⟨ι', hι, hιf, by rw [map_sub, hc, hc', sub_self]⟩
  · obtain ⟨ι, hι, hιf, hc⟩ := M.restrict_out
    obtain ⟨ι', hι', hιf', hc'⟩ := hout'
    have e : ι' = ι := ContinuousMap.ext fun x => Subtype.ext ((hιf' x).trans (hιf x).symm)
    subst e
    exact ⟨ι', hι, hιf, by rw [map_sub, hc, hc', sub_self]⟩

/-- **Classes of the manifold relative to its boundary act on compatible classes** (Remark 3.4 of
the source, the converse part): when every component meets the incoming end, adding to the class
of a decorated cobordism the restriction of any class of `H¹(M, ∂M; ℂ / 2ℤ)` gives a decorated
cobordism with the same manifold, graph and weight. -/
theorem exists_data_add_boundaryClass (M : DecoratedCobordism S S')
    (hcomp : ∀ x : M.toBordismB.carrier,
      ¬ Disjoint (connectedComponent x) (range M.toBordismB.inEnd))
    (e : relativeCohomology ℤ M.toBordismB.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (range M.toBordismB.inEnd ∪ range M.toBordismB.outEnd) 1)
    (hι : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(M.graph.support)ᶜ, M.toBordismB.carrier)) M.graph.basePoints
      (range M.toBordismB.inEnd ∪ range M.toBordismB.outEnd)) :
    ∃ M' : DecoratedCobordism S S', M'.weight = M.weight ∧
      data M' = ⟨M.toBordismB, M.graph, M.cohomologyClass +
        relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          ⟨Subtype.val, continuous_subtype_val⟩ hι e⟩ :=
  ⟨M.addBoundaryClass hcomp e, rfl, rfl⟩

/-- **In the 3-sphere the compatible class is unique** (Remark 3.4 of the source, where the
first cohomology vanishes): two decorated cobordisms on the 3-sphere with the round unknot
coloured by the same typical module have the same class. -/
theorem eq_of_data_unknot_typical (α : ℂ) (d : Bool)
    (M M' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (w w' : relativeCohomology ℤ ↥((unknotGraph (typicalModule r α) d).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (unknotGraph (typicalModule r α) d).basePoints 1)
    (hM : data M = ⟨sphereThree r, unknotGraph (typicalModule r α) d, w⟩)
    (hM' : data M' = ⟨sphereThree r, unknotGraph (typicalModule r α) d, w'⟩) : w = w' := by
  obtain ⟨y, γ, hγ⟩ := exists_isUnknotMeridian (typicalModule r α) d
  have e := hasDegree_of_data_unknot M (typicalModule r α) d w hM γ hγ
  have e' := hasDegree_of_data_unknot M' (typicalModule r α) d w' hM' γ hγ
  rw [hasDegree_typicalModule_iff] at e e'
  exact SphereUnknot.eq_of_evalLoop_meridian (typicalModule r α) d
    (support_unknotGraph _ d) (basePoints_unknotGraph _ d) hγ.isMeridianLoop
    (neg_inj.1 (e.trans e'.symm))

end CompatibleClasses

section SourceExamples

variable {S : DecoratedSurface r}

/-- **Real example, degree cylinders.**  For a function `φ` on the components of a decorated
surface `S`, some cylinder `M₀` over `S` with one ribbon for each marked point, its incoming
end joined to its outgoing end, is changed to a decorated cobordism with the same manifold,
graph and weight whose class differs from that of `M₀` by a class which is `0` on closed curves
and `φ i` on the paths from incoming base points to the `i`-th outgoing base point. -/
theorem exists_degreeCylinder (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (M₀ M : DecoratedCobordism S S)
      (δφ : relativeCohomology ℤ ↥(M₀.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        M₀.graph.basePoints 1),
      M₀.graph.diagram.graph.ribbons = S.marks.ncard ∧ M.weight = M₀.weight ∧
      data M = ⟨M₀.toBordismB, M₀.graph, M₀.cohomologyClass + δφ⟩ ∧
      (∀ {y : ↥(M₀.graph.support)ᶜ} (γ : Path y y),
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ δφ = 0) ∧
      ∀ (i : Fin S.numComponentsB) {y₀ y₁ : ↥(M₀.graph.support)ᶜ}
        (h₀ : y₀ ∈ M₀.graph.basePoints) (h₁ : y₁ ∈ M₀.graph.basePoints) (γ : Path y₀ y₁),
        (y₀ : M₀.toBordismB.carrier) ∈ range M₀.toBordismB.inEnd →
        y₁ = M₀.toBordismB.outEnd (S.base i) →
        relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ δφ = φ i := by
  obtain ⟨M₀, hn, -⟩ := exists_ribbons_eq_ncard_marks S
  exact ⟨M₀, M₀.degreeShift φ, M₀.shiftClass φ, hn, rfl, rfl,
    fun γ => M₀.evalLoop_shiftClass φ γ,
    fun i _ _ h₀ h₁ γ ⟨_, hx⟩ hi => M₀.evalPath_shiftClass φ h₀ h₁ γ hx hi.symm⟩

/-- **Real example, pants.**  There is a decorated cobordism from the disjoint union of two
copies of the sphere with two marked points of opposite signs coloured by `V₀` to one copy, on
a connected manifold, with three ribbons and one coupon, for every weight. -/
theorem exists_pants (n : ℤ) :
    ∃ M : DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0),
      ConnectedSpace M.toBordismB.carrier ∧ M.graph.diagram.graph.ribbons = 3 ∧
        M.graph.diagram.graph.coupons = 1 ∧ M.weight = n := by
  obtain ⟨B⟩ := Pants.nonempty_model
  exact ⟨B.cobordism r n, B.connectedSpace, rfl, rfl, rfl⟩

end SourceExamples

section Transport

variable {S S' : DecoratedSurface r}

/-- **Decorated cobordisms are transported by identifications of collared bordisms**: if the
diffeomorphism `ψ` identifies the collared bordism of `M` with a collared bordism `W'`, then `W'`
carries a decorated cobordism diffeomorphic to `M`, with the weight of `M`, whose graph has the
images under `ψ` of the points of the graph of `M`. -/
theorem exists_isDiffeomorphic_of_isBordismEquiv (M : DecoratedCobordism S S')
    (W' : BordismB S.surface S'.surface)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hψ : IsBordismEquiv M.toBordismB W' ψ) :
    ∃ (M' : DecoratedCobordism S S') (T' : CobordismGraph (S := S) (S' := S') W')
      (w' : relativeCohomology ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        T'.basePoints 1),
      data M' = ⟨W', T', w'⟩ ∧ T'.support = ψ '' M.graph.support ∧ M'.weight = M.weight ∧
        M.IsDiffeomorphic M' :=
  ⟨M.map W' ψ hψ, M.graph.map ψ hψ, _, rfl, M.graph.support_map ψ hψ, rfl,
    M.isDiffeomorphic_map W' ψ hψ⟩

/-- **A decorated cobordism does not depend on its collars**: let `W'` be a collared bordism and
`ψ` an orientation-preserving diffeomorphism from the manifold of `M` to that of `W'` which
respects the parametrisations of the two ends alone; for instance `W'` is the manifold of `M`
with other collars and `ψ` is the identity.  Then `W'` carries a decorated cobordism
diffeomorphic to `M`, with the weight of `M`: by the uniqueness of collars some diffeomorphism
identifies the two collared bordisms, and `M` is transported by it. -/
theorem exists_isDiffeomorphic_of_boundary (M : DecoratedCobordism S S')
    (W' : BordismB S.surface S'.surface)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hor : M.toBordismB.orientation.Preserves W'.orientation ψ)
    (hin : ∀ x, ψ (M.toBordismB.inEnd x) = W'.inEnd x)
    (hout : ∀ y, ψ (M.toBordismB.outEnd y) = W'.outEnd y) :
    ∃ (M' : DecoratedCobordism S S') (T' : CobordismGraph (S := S) (S' := S') W')
      (w' : relativeCohomology ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        T'.basePoints 1),
      data M' = ⟨W', T', w'⟩ ∧ M'.weight = M.weight ∧ M.IsDiffeomorphic M' := by
  obtain ⟨ψ', hψ'⟩ := BordismB.equiv_of_boundary ψ hor hin hout
  obtain ⟨M', T', w', h, -, hw, hd⟩ := exists_isDiffeomorphic_of_isBordismEquiv M W' ψ' hψ'
  exact ⟨M', T', w', h, hw, hd⟩

/-- **Up to diffeomorphism only the isotopy class of the parametrisation of the boundary
matters**: when the two ends of the manifold of `M` are parametrised anew through diffeomorphisms
`f` and `g` of the surfaces which are isotopic to the identity, the new bordism carries a
decorated cobordism diffeomorphic to `M`, with the weight of `M`. -/
theorem exists_isDiffeomorphic_of_isotopic (M : DecoratedCobordism S S')
    {f : S.surface.OrientedDiffeo S.surface}
    (hf : f.Isotopic ⟨.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _⟩)
    {g : S'.surface.OrientedDiffeo S'.surface}
    (hg : g.Isotopic ⟨.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _⟩) :
    ∃ (M' : DecoratedCobordism S S')
      (T' : CobordismGraph (S := S) (S' := S')
        ((M.toBordismB.relabelIn f.1 f.2).relabelOut g.1 g.2))
      (w' : relativeCohomology ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        T'.basePoints 1),
      data M' = ⟨_, T', w'⟩ ∧ M'.weight = M.weight ∧ M.IsDiffeomorphic M' := by
  have h : M.toBordismB.Equiv ((M.toBordismB.relabelIn f.1 f.2).relabelOut g.1 g.2) := by
    refine Hom.mk_eq_mk_iff.1 ?_
    rw [← Hom.mk_comp_ofDiffeo, ← Hom.ofDiffeo_comp_mk, hf.ofDiffeo_eq, hg.ofDiffeo_eq,
      Hom.ofDiffeo_refl, Hom.ofDiffeo_refl, Hom.comp_id, Hom.id_comp]
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨M', T', w', h, -, hw, hd⟩ := exists_isDiffeomorphic_of_isBordismEquiv M _ ψ hψ
  exact ⟨M', T', w', h, hw, hd⟩

end Transport

section Swap

/-- The rotation `(x₀, x₁, x₂, x₃) ↦ (x₂, x₃, x₀, x₁)` of the 3-sphere, as a diffeomorphism of
the manifold of the bordism `sphereThree r`. -/
noncomputable def sphereSwap (r : ℕ) :
    (sphereThree r).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (sphereThree r).carrier :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  (Manifold.OverHalfSpace.diffeomorph 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm.trans
    (({ toEquiv := Manifold.sphereEquiv Manifold.swapPairs
        contMDiff_toFun :=
          (Manifold.contMDiff_sphereEquiv (n := 3) Manifold.swapPairs).of_le le_top
        contMDiff_invFun :=
          (Manifold.contMDiff_sphereEquiv (n := 3) Manifold.swapPairs.symm).of_le le_top } :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).trans
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞))

omit [NeZero r] in
/-- The rotation of the 3-sphere exchanges the two pairs of coordinates of a point. -/
theorem sphereSwap_spherePoint (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereSwap r (spherePoint r x) = spherePoint r (Manifold.sphereEquiv Manifold.swapPairs x) :=
  rfl

omit [NeZero r] in
/-- The rotation of the 3-sphere preserves the orientation, so it identifies the bordism
`sphereThree r`, which has no boundary, with itself. -/
theorem isBordismEquiv_sphereSwap :
    IsBordismEquiv (sphereThree r) (sphereThree r) (sphereSwap r) := by
  have hdet : LinearMap.det (Manifold.swapPairs.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
    have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Manifold.swapPairs.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [Manifold.swapPairs_apply]
    rw [h]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hA : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv Manifold.swapPairs) :=
    (Manifold.preserves_sphereEquiv_iff 3 Manifold.swapPairs).2 (by rw [hdet]; norm_num)
  have hΦ : (Manifold.sphereOrientation 3).Preserves
      (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3))
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  exact ⟨hΦ.diffeomorph_symm.diffeomorph_trans
      (Manifold.Orientation.Preserves.diffeomorph_trans hA hΦ),
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩

/-- A reflection of `ℝ⁴` in a hyperplane. -/
noncomputable def mirrorIsometry : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.reflection

/-- The mirror image `(x₀, x₁, x₂, x₃) ↦ (-x₀, x₁, x₂, x₃)` of the 3-sphere, as a diffeomorphism
of the manifold of the bordism `sphereThree r`. -/
noncomputable def sphereMirror (r : ℕ) :
    (sphereThree r).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (sphereThree r).carrier :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  (Manifold.OverHalfSpace.diffeomorph 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm.trans
    (({ toEquiv := Manifold.sphereEquiv mirrorIsometry
        contMDiff_toFun :=
          (Manifold.contMDiff_sphereEquiv (n := 3) mirrorIsometry).of_le le_top
        contMDiff_invFun :=
          (Manifold.contMDiff_sphereEquiv (n := 3) mirrorIsometry.symm).of_le le_top } :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).trans
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞))

omit [NeZero r] in
/-- **A mirror image is not a diffeomorphism of cobordisms**: the reflection of the 3-sphere in
a hyperplane does not identify the bordism `sphereThree r` with itself, although there is no
collar to respect; the diffeomorphisms of decorated cobordisms preserve orientation. -/
theorem not_isBordismEquiv_sphereMirror :
    ¬ IsBordismEquiv (sphereThree r) (sphereThree r) (sphereMirror r) := by
  rintro ⟨h, -⟩
  have hdet : LinearMap.det (mirrorIsometry.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
    have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
    have h1 := (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
    exact h1.trans_lt (by norm_num)
  have hΦ : (Manifold.sphereOrientation 3).Preserves
      (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3))
      (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have h2 := hΦ.diffeomorph_trans
    (Manifold.Orientation.Preserves.diffeomorph_trans h hΦ.diffeomorph_symm)
  have h3 : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv mirrorIsometry) := by
    convert h2 using 1
    rfl
  exact lt_asymm hdet ((Manifold.preserves_sphereEquiv_iff 3 mirrorIsometry).1 h3)

omit [NeZero r] in
/-- The reflection of the 3-sphere in a hyperplane reverses the standard orientation. -/
theorem reverses_mirrorIsometry :
    (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv mirrorIsometry) := by
  refine (Manifold.reverses_sphereEquiv_iff 3 mirrorIsometry).2 ?_
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
  have h1 := (Submodule.span ℝ
    {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  exact h1.trans_lt (by norm_num)

/-- **A drawing read in a mirror is no ribbon graph.**  The chart of the round unknot followed by
the mirror image of the 3-sphere is smooth and injective and has invertible differentials, but it
is the embedding of no ribbon graph: the right-hand rule of a drawing is the right-hand rule of
the oriented 3-manifold. -/
theorem not_exists_cobordismGraph_sphereMirror :
    ¬ ∃ T : CobordismGraph (S := DecoratedSurface.empty r) (S' := DecoratedSurface.empty r)
        (sphereThree r),
      T.nhd = univ ∧ ∀ h, T.chart h = sphereMirror r ∘ SphereUnknot.chart := by
  rintro ⟨T, hU, hT⟩
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ T.nhd := hU ▸ mem_univ _
  have hp := (T.preservesAt_chart ⟨0, h0⟩ 0 h0).congr_of_eventuallyEq
    (g := sphereMirror r ∘ SphereUnknot.chart)
    (Filter.Eventually.of_forall fun x => congrFun (hT ⟨0, h0⟩) x)
  let Φ := Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  have hΦ : (Manifold.sphereOrientation 3).Preserves
      (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)) Φ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have hd : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (sphereMirror r ∘ SphereUnknot.chart) :=
    ((sphereMirror r).contMDiff.comp SphereUnknot.contMDiff_chart).mdifferentiable (by simp)
  have h1 := (hΦ.diffeomorph_symm _).comp hp (Φ.symm.mdifferentiable (by simp) _) (hd 0)
  have hm : (⇑Φ.symm ∘ (sphereMirror r ∘ SphereUnknot.chart)) =
      Manifold.sphereEquiv mirrorIsometry ∘ roundChart := rfl
  have h2 := Manifold.Orientation.PreservesAt.of_comp_right (preserves_roundChart 0)
    (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => congrFun hm x))
    (((Manifold.contMDiff_sphereEquiv (n := 3) mirrorIsometry) _).mdifferentiableAt (by simp))
    ((contMDiff_roundChart.mdifferentiable (by simp)) 0)
  exact h2.not_neg (reverses_mirrorIsometry _)

/-- **Two different decorated cobordisms which are diffeomorphic.**  For `α` not an integer, the
3-sphere with the round unknot coloured by the typical module `V_α`, whose points are those with
`x₂ = x₃ = 0`, is diffeomorphic, by the rotation `(x₀, x₁, x₂, x₃) ↦ (x₂, x₃, x₀, x₁)`, to a
decorated cobordism on the 3-sphere whose graph has the points with `x₀ = x₁ = 0`. -/
theorem exists_isDiffeomorphic_unknot_sphereSwap (α : ℂ) (hα : ∀ k : ℤ, α ≠ k) (d : Bool)
    (n : ℤ) :
    ∃ (M M' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
      (w : relativeCohomology ℤ ↥((unknotGraph (typicalModule r α) d).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (unknotGraph (typicalModule r α) d).basePoints 1)
      (T' : CobordismGraph (S := DecoratedSurface.empty r) (S' := DecoratedSurface.empty r)
        (sphereThree r))
      (w' : relativeCohomology ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        T'.basePoints 1),
      data M = ⟨sphereThree r, unknotGraph (typicalModule r α) d, w⟩ ∧
        data M' = ⟨sphereThree r, T', w'⟩ ∧
        (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          spherePoint r x ∈ T'.support ↔ x.1 0 = 0 ∧ x.1 1 = 0) ∧
        M.weight = n ∧ M'.weight = n ∧ M ≠ M' ∧ M.IsDiffeomorphic M' := by
  obtain ⟨M, w, hM, hn, -⟩ := exists_unknot_typical (r := r) α hα d n
  obtain ⟨W, T, c, hin, hout, hcomp, n', hadm⟩ := M
  simp only [data] at hM
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj hM
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
  obtain rfl := eq_of_heq h3
  obtain ⟨M', T', w', hM', hsupp, hw', hdiff⟩ := exists_isDiffeomorphic_of_isBordismEquiv
    (⟨sphereThree r, unknotGraph (typicalModule r α) d, c, hin, hout, hcomp, n', hadm⟩ :
      DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (sphereThree r) (sphereSwap r) isBordismEquiv_sphereSwap
  have hiff : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      spherePoint r x ∈ T'.support ↔ x.1 0 = 0 ∧ x.1 1 = 0 := by
    intro x
    rw [hsupp]
    have hx : spherePoint r x = sphereSwap r
        (spherePoint r (Manifold.sphereEquiv Manifold.swapPairs x)) := by
      rw [sphereSwap_spherePoint]
      congr 1
      ext : 1
      change x.1 = Manifold.swapPairs (Manifold.swapPairs x.1)
      have h := Manifold.swapPairs.symm_apply_apply x.1
      rw [Manifold.swapPairs_symm] at h
      exact h.symm
    have hinj : Function.Injective
        (sphereSwap r : (sphereThree r).carrier → (sphereThree r).carrier) :=
      (sphereSwap r).injective
    rw [hx, hinj.mem_set_image]
    change spherePoint r (Manifold.sphereEquiv Manifold.swapPairs x) ∈
      (unknotGraph (typicalModule r α) d).support ↔ _
    rw [spherePoint_mem_support_unknotGraph_iff, Manifold.coe_sphereEquiv,
      Manifold.swapPairs_apply]
    simp
  refine ⟨_, M', c, T', w', rfl, hM', hiff, hn, hw'.trans hn, fun hne => ?_, hdiff⟩
  -- the point `(1, 0, 0, 0)` lies on the first graph and not on the second
  have hdata : (⟨sphereThree r, T', w'⟩ : Σ (W : BordismB (DecoratedSurface.empty r).surface
      (DecoratedSurface.empty r).surface) (T : CobordismGraph (S := DecoratedSurface.empty r)
        (S' := DecoratedSurface.empty r) W),
      relativeCohomology ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) T.basePoints 1) =
      ⟨sphereThree r, unknotGraph (typicalModule r α) d, c⟩ := by
    rw [← hM', ← hne]
    rfl
  obtain ⟨-, h4⟩ := Sigma.mk.inj hdata
  obtain ⟨hT, -⟩ := Sigma.mk.inj (eq_of_heq h4)
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h5 : spherePoint r e ∈ T'.support := by
    rw [hT, spherePoint_mem_support_unknotGraph_iff]
    simp [e]
  have h6 := ((hiff e).1 h5).1
  simp [e] at h6

end Swap

section Colour

/-- **Non-example with equal weights: the colours.**  Two decorated cobordisms on the 3-sphere
whose graphs are the round unknot coloured by `X` and the round unknot coloured by `Y`, with
`X ≠ Y`, are not diffeomorphic, whatever their directions, classes and weights: a
diffeomorphism of decorated cobordisms carries the ribbons onto the ribbons with their
colours. -/
theorem not_isDiffeomorphic_of_data_unknot_of_colour_ne {X Y : WeightModuleB r} (hXY : X ≠ Y)
    (d d' : Bool)
    (M M' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (w : relativeCohomology ℤ ↥((unknotGraph X d).support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (unknotGraph X d).basePoints 1)
    (w' : relativeCohomology ℤ ↥((unknotGraph Y d').support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (unknotGraph Y d').basePoints 1)
    (hM : data M = ⟨sphereThree r, unknotGraph X d, w⟩)
    (hM' : data M' = ⟨sphereThree r, unknotGraph Y d', w'⟩) : ¬ M.IsDiffeomorphic M' := by
  obtain ⟨W, T, c, hin, hout, hcomp, n, hadm⟩ := M
  simp only [data] at hM
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj hM
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
  obtain rfl := eq_of_heq h3
  obtain ⟨W', T', c', hin', hout', hcomp', n', hadm'⟩ := M'
  simp only [data] at hM'
  obtain ⟨rfl, h2'⟩ := Sigma.mk.inj hM'
  obtain ⟨rfl, h3'⟩ := Sigma.mk.inj (eq_of_heq h2')
  obtain rfl := eq_of_heq h3'
  rintro ⟨ψ, -, hfig, -, -⟩
  have hcube : (unknotGraph X d).diagram.strand (0 : Fin 1) 0 ∈ openCube := by
    have h0 : (unknotGraph X d).diagram.strand (0 : Fin 1) 0 ∈
        (Diagram.roundAnnulus X d).support :=
      Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    rw [← SphereUnknot.support_inter_openCube X d] at h0
    exact h0.2
  obtain ⟨z, hz, hzX⟩ := (unknotGraph X d).exists_mem_figure_colour_eq univ_nonempty
    (0 : Fin 1) ⟨le_rfl, zero_le_one⟩ hcube
  have hmem : (⟨ψ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : (sphereThree r).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
      ((unknotGraph X d).figure.map ψ).1 := ⟨z, hz, rfl⟩
  rw [hfig.1] at hmem
  obtain ⟨ρ, hρ⟩ := (unknotGraph Y d').exists_colour_eq_of_mem_figure hmem
  exact hXY (hzX.symm.trans hρ)

end Colour

section ClassShift

/-- **Non-example with equal weights: the class.**  On the cylinder over the sphere without
marked points there is a decorated cobordism with the bordism, the graph and the weight of
`sphereCylinder r n` whose class is not zero; it is not diffeomorphic to `sphereCylinder r n`,
whose class is zero.  Its class is the coboundary of a function which takes the value `1` on the
outgoing end and `0` on the incoming end. -/
theorem exists_not_isDiffeomorphic_sphereCylinder_of_cohomologyClass_ne (n : ℤ) :
    ∃ (M' : DecoratedCobordism (DecoratedSurface.Sanity.sphereEmpty r)
        (DecoratedSurface.Sanity.sphereEmpty r))
      (w' : relativeCohomology ℤ ↥((sphereCylinder r n).graph.support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (sphereCylinder r n).graph.basePoints 1),
      data M' = ⟨(sphereCylinder r n).toBordismB, (sphereCylinder r n).graph, w'⟩ ∧ w' ≠ 0 ∧
        (sphereCylinder r n).cohomologyClass = 0 ∧ M'.weight = (sphereCylinder r n).weight ∧
        ¬ (sphereCylinder r n).IsDiffeomorphic M' := by
  have hone : ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨k, hk⟩ := h
    have h1 : ((2 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
      push_cast
      simpa [mul_comm] using hk
    have h2 : 2 * k = 1 := by exact_mod_cast h1
    omega
  let M := sphereCylinder r n
  let φ : Fin (DecoratedSurface.Sanity.sphereEmpty r).numComponentsB →
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun _ => ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  have hsupp : ∀ x : M.toBordismB.carrier, x ∈ (M.graph.support)ᶜ := fun x hx =>
    Set.notMem_empty _ ((CobordismGraph.support_void rfl rfl _).subset hx)
  let b : (ClosedOrientedManifold.sphere 2).carrier :=
    (DecoratedSurface.Sanity.sphereEmpty r).base (0 : Fin 1)
  let γ : Path (⟨M.toBordismB.inEnd b, hsupp _⟩ : ↥(M.graph.support)ᶜ)
      ⟨M.toBordismB.outEnd b, hsupp _⟩ :=
    { toFun := fun t => ⟨(BordismB.cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)).symm
        (t, b), hsupp _⟩
      continuous_toFun := ((BordismB.cylinderDiffeomorph
        (ClosedOrientedManifold.sphere 2)).symm.continuous.comp
          (continuous_id.prodMk continuous_const)).subtype_mk _
      source' := Subtype.ext ((BordismB.cylinderDiffeomorph
        (ClosedOrientedManifold.sphere 2)).symm_apply_eq.2
          (cylinderDiffeomorph_inCollar_zero b).symm)
      target' := Subtype.ext ((BordismB.cylinderDiffeomorph
        (ClosedOrientedManifold.sphere 2)).symm_apply_eq.2
          (cylinderDiffeomorph_outCollar_zero b).symm) }
  have h₀ : (⟨M.toBordismB.inEnd b, hsupp _⟩ : ↥(M.graph.support)ᶜ) ∈ M.graph.basePoints :=
    Or.inl ⟨b, ⟨(0 : Fin 1), rfl⟩, rfl⟩
  have h₁ : (⟨M.toBordismB.outEnd b, hsupp _⟩ : ↥(M.graph.support)ᶜ) ∈ M.graph.basePoints :=
    Or.inr ⟨b, ⟨(0 : Fin 1), rfl⟩, rfl⟩
  have hval := M.evalPath_shiftClass φ h₀ h₁ γ (x := b) rfl (i := (0 : Fin 1)) rfl
  have hne : M.cohomologyClass + M.shiftClass φ ≠ 0 := by
    intro h0
    have hM0 : M.cohomologyClass = 0 := rfl
    rw [hM0, zero_add] at h0
    rw [h0, map_zero] at hval
    exact hone hval.symm
  refine ⟨M.degreeShift φ, M.cohomologyClass + M.shiftClass φ, rfl, hne, rfl, rfl, fun h => ?_⟩
  exact hne ((cohomologyClass_eq_zero_iff_of_isDiffeomorphic h).1 rfl)

end ClassShift

section Empty

/-- **The decorated cobordism without points**, with the weight `n`, from the empty decorated
surface to itself: the bordism without points with the graph without ribbons and the zero
class. -/
noncomputable def emptyCobordism (r : ℕ) [NeZero r] (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
  ofVoid rfl rfl rfl rfl (BordismB.emptyBordism _ _) (fun x => isEmptyElim x) n

/-- **The decorated cobordisms without points are classified by their weights**: two of them
are diffeomorphic exactly when their weights are equal. -/
theorem isDiffeomorphic_emptyCobordism_iff (n m : ℤ) :
    (emptyCobordism r n).IsDiffeomorphic (emptyCobordism r m) ↔ n = m := by
  constructor
  · rintro ⟨-, -, -, -, hw⟩
    exact hw
  · rintro rfl
    exact isDiffeomorphic_refl _

end Empty

section WithoutClass

variable {S S' : DecoratedSurface r}

/-- What is left of a decorated surface without its base points and its cohomology class: a
decorated surface `DGGPR.DecoratedSurface` coloured by the category of weight modules, with the
framing vectors of the drawn ribbons, which are opposite to those of the marked points. -/
abbrev surfaceWithoutClass (S : DecoratedSurface r) : DGGPR.DecoratedSurface (WeightModuleB r) where
  toExtendedSurface := S.toExtendedSurface
  marks := (fun p => ⟨p.pt, p.positive, -p.vec, neg_ne_zero.2 p.vec_ne_zero, p.colour⟩) '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]

/-- A ribbon graph in a bordism between decorated surfaces as a ribbon graph `DGGPR.CobordismGraph`
coloured by the category of weight modules, with the same drawing and the same embedding. -/
def graphWithoutClass {W : BordismB S.surface S'.surface} (T : CobordismGraph W) :
    DGGPR.CobordismGraph (S := surfaceWithoutClass S) (S' := surfaceWithoutClass S') W where
  bottom := T.bottom
  top := T.top
  diagram := T.diagram
  nhd := T.nhd
  chart := T.chart
  isOpen_nhd := T.isOpen_nhd
  support_subset_nhd := T.support_subset_nhd
  contMDiffOn_chart := T.contMDiffOn_chart
  injOn_chart := T.injOn_chart
  preservesAt_chart := T.preservesAt_chart
  bottom_end a ha := by
    obtain ⟨p, hp, h⟩ := T.bottom_end a ha
    exact ⟨_, ⟨p, hp, rfl⟩, h⟩
  marks_bottom := by
    rintro _ ⟨p, hp, rfl⟩
    exact T.marks_bottom p hp
  top_end a ha := by
    obtain ⟨p, hp, h⟩ := T.top_end a ha
    exact ⟨_, ⟨p, hp, rfl⟩, h⟩
  marks_top := by
    rintro _ ⟨p, hp, rfl⟩
    exact T.marks_top p hp

/-- **The two kinds of ribbon graphs in a bordism are the same**: every `DGGPR.CobordismGraph`
coloured by the category of weight modules is exactly one ribbon graph of this file. -/
theorem bijective_graphWithoutClass (W : BordismB S.surface S'.surface) :
    Function.Bijective (graphWithoutClass : CobordismGraph W →
      DGGPR.CobordismGraph (S := surfaceWithoutClass S) (S' := surfaceWithoutClass S') W) := by
  constructor
  · rintro ⟨⟩ ⟨⟩ h
    simpa only [graphWithoutClass, DGGPR.CobordismGraph.mk.injEq, CobordismGraph.mk.injEq] using h
  · intro T
    refine ⟨{ T with
      bottom_end := fun a ha => ?_
      marks_bottom := fun p hp => T.marks_bottom _ ⟨p, hp, rfl⟩
      top_end := fun a ha => ?_
      marks_top := fun p hp => T.marks_top _ ⟨p, hp, rfl⟩ }, rfl⟩
    · obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := T.bottom_end a ha
      exact ⟨p, hp, h⟩
    · obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := T.top_end a ha
      exact ⟨p, hp, h⟩

/-- What is left of a decorated cobordism without its cohomology class: a decorated cobordism
`DGGPR.DecoratedCobordism` coloured by the category of weight modules, with the same bordism,
the same ribbon graph and the same weight. -/
def withoutClass (M : DecoratedCobordism S S') :
    DGGPR.DecoratedCobordism (surfaceWithoutClass S) (surfaceWithoutClass S') where
  toBordismB := M.toBordismB
  graph := graphWithoutClass M.graph
  weight := M.weight

/-- The coupons of the graph without the class are those of the graph, each with all its
parametrisations. -/
theorem figure_withoutClass (M : DecoratedCobordism S S') :
    (withoutClass M).graph.figure.1 = M.graph.figure.1 ∧
      ∀ w, w ∈ (withoutClass M).graph.figure.2 ↔
        ∃ w₀ ∈ M.graph.figure.2, w.2 = w₀.2 ∧ IsSameCoupon w₀.1 w.1 := by
  refine ⟨by simp only [DGGPR.CobordismGraph.figure, CobordismGraph.figure, Prod.fst_iSup]; rfl,
    fun w => ?_⟩
  simp only [DGGPR.CobordismGraph.figure, CobordismGraph.figure, Prod.snd_iSup, iSup_eq_iUnion,
    mem_iUnion]
  constructor
  · rintro ⟨h, w₀, hw, hc, hs⟩
    exact ⟨_, ⟨h, w₀, hw, rfl⟩, hc, hs⟩
  · rintro ⟨_, ⟨h, w₀, hw, rfl⟩, hc, hs⟩
    exact ⟨h, w₀, hw, hc, hs⟩

/-- **Decorated cobordisms with a class and without one.** A decorated cobordism consists of a
decorated cobordism coloured by the category of weight modules (`DGGPR.DecoratedCobordism`) and
of a cohomology class: two of them are diffeomorphic exactly when there is a diffeomorphism
that shows that what is left of them without the classes is diffeomorphic and that pulls the
class of the second one back to the class of the first one. -/
theorem isDiffeomorphic_iff_withoutClass {M M' : DecoratedCobordism S S'} :
    M.IsDiffeomorphic M' ↔
      ∃ ψ : (withoutClass M).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
          (withoutClass M').toBordismB.carrier,
        (IsBordismEquiv (withoutClass M).toBordismB (withoutClass M').toBordismB ψ ∧
          (withoutClass M).graph.figure.map ψ = (withoutClass M').graph.figure ∧
          (withoutClass M).weight = (withoutClass M').weight) ∧
        relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
          M.cohomologyClass M'.cohomologyClass := by
  obtain ⟨h1, h2⟩ := figure_withoutClass M
  obtain ⟨h1', h2'⟩ := figure_withoutClass M'
  refine exists_congr fun ψ => ⟨fun ⟨hW, ⟨hf, hs, hs'⟩, hc, hw⟩ => ⟨⟨hW, Prod.ext ?_ ?_, hw⟩, hc⟩,
    fun ⟨⟨hW, hf, hw⟩, hc⟩ => ⟨hW, ⟨?_, ?_, ?_⟩, hc, hw⟩⟩
  · exact (congrArg (Set.image _) h1).trans (hf.trans h1'.symm)
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨w₀, hw₀, hc₀, hs₀⟩ := (h2 u).1 hu
      obtain ⟨w', hw', hc', he⟩ := hs _ ⟨w₀, hw₀, rfl⟩
      exact (h2' _).2 ⟨w', hw', hc₀.trans hc'.symm, he.symm.trans (hs₀.comp_left ψ)⟩
    · intro hw
      obtain ⟨w', hw', hc', he⟩ := (h2' w).1 hw
      obtain ⟨_, ⟨w₀, hw₀, rfl⟩, hc₀, hs₀⟩ := hs' w' hw'
      obtain ⟨ρ, hρ, hb⟩ := hs₀.trans he
      exact ⟨(w₀.1 ∘ ρ, w₀.2), (h2 _).2 ⟨w₀, hw₀, rfl, ρ, fun _ => rfl, hb⟩,
        Prod.ext (funext fun q => (hρ q).symm) (hc'.trans hc₀).symm⟩
  · exact (congrArg (Set.image _) h1).symm.trans ((congrArg Prod.fst hf).trans h1')
  · rintro _ ⟨w₀, hw₀, rfl⟩
    obtain ⟨w', hw', hc', he⟩ := (h2' _).1 (hf ▸ ⟨w₀, (h2 w₀).2 ⟨w₀, hw₀, rfl, .refl _⟩, rfl⟩ :
      ((ψ ∘ w₀.1, w₀.2) :
        (unitSquare → M'.toBordismB.carrier) × CategoryTheory.Arrow (WeightModuleB r)) ∈
          (withoutClass M').graph.figure.2)
    exact ⟨w', hw', hc'.symm, he.symm⟩
  · intro w' hw'
    have hw := (h2' w').2 ⟨w', hw', rfl, .refl _⟩
    rw [← hf] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨w₀, hw₀, hc₀, hs₀⟩ := (h2 u).1 hu
    exact ⟨_, ⟨w₀, hw₀, rfl⟩, hc₀, hs₀.comp_left ψ⟩

/-- **Diffeomorphic decorated cobordisms stay diffeomorphic without their classes**, in the sense of
`DGGPR.DecoratedCobordism.IsDiffeomorphic`. -/
theorem isDiffeomorphic_withoutClass {M M' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M') :
    DGGPR.DecoratedCobordism.IsDiffeomorphic (withoutClass M) (withoutClass M') := by
  obtain ⟨ψ, hψ, -⟩ := isDiffeomorphic_iff_withoutClass.1 h
  exact ⟨ψ, hψ⟩

end WithoutClass

end Sanity

end DecoratedCobordism

end CGP
