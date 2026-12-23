/-
Tests for decorated cobordisms coloured by a category.
-/
import Canon.CGP.DecoratedCobordism.Sanity
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.RoughChart
import Canon.Lemmas.CGP.UnitBall.CoBall
import Canon.Lemmas.CGP.WindingChart
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.MappingCylinder
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.DGGPR.RotatedUnknot
import Canon.Lemmas.RibbonGraph.CouponPair

/-!
# Tests for decorated cobordisms coloured by a category

* Graphs end exactly at the marks, with their colours, signs and framings, and have no other points
  on the ends; without marks they are the ribbon graphs of the manifold.
* The closed graph of a directed unknot is the drawn one of the same direction only, and that of
  coupons without legs the drawn one with the same morphism only.
* The 3-sphere with an unknot is admissible exactly when the colour is projective, and with two
  unknots when one of the colours is; without a graph it is not, nor is it beside such an unknot or
  a cylinder, nor the ball into the sphere; a connected cobordism out of a non-empty surface always
  is, as the ball out of the sphere.
* Diffeomorphism is an equivalence relation and keeps weights and the colours of ribbons and
  coupons; it identifies the rotated unknot with the round one, two different triples, but not the
  cylinder of a Dehn twist with the straight one.  Without ribbons only the parametrisations of the
  ends matter, not the collars.
* Graphs have compositions and disjoint unions, and the latter have the points and framings of
  both pieces.
* A decorated cobordism of the unrolled theory gives one, with the framings of the marks reversed;
  so a cylinder has its vertical ribbons as a graph with ends.
-/

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordismTest

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

section Ends

/-- The end points of a drawing carry the colours and signs of marks, and a mark forces an end. -/
theorem ends_spec (T : CobordismGraph (S := S) (S' := S') W) :
    (∀ a ∈ T.bottom.pts, ∃ p ∈ S.marks, a.2.2.1 = p.colour ∧ a.2.2.2 = p.positive) ∧
      (∀ a ∈ T.top.pts, ∃ p ∈ S'.marks, a.2.2.1 = p.colour ∧ a.2.2.2 = p.positive) ∧
      (S.marks.Nonempty → T.bottom.pts.Nonempty) ∧ (S'.marks.Nonempty → T.top.pts.Nonempty) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun ⟨p, hp⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩
  · obtain ⟨p, hp, -, hc, hd, -⟩ := T.bottom_end a ha
    exact ⟨p, hp, hc, hd⟩
  · obtain ⟨p, hp, -, hc, hd, -⟩ := T.top_end a ha
    exact ⟨p, hp, hc, hd⟩
  · obtain ⟨a, ha, -⟩ := T.marks_bottom p hp
    exact ⟨a, ha⟩
  · obtain ⟨a, ha, -⟩ := T.marks_top p hp
    exact ⟨a, ha⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Ends of one injective chart over marks at one position are at one position. -/
theorem position_eq_of_isProductEnd {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    (hφ : InjOn φ N) {top : Bool} {a a' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {p p' : MarkedPoint C F} (h : IsProductEnd c N φ top a p)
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

/-- A bottom end over a mark is unique: at most one point of the face lies under each mark. -/
theorem bottom_end_unique (T : CobordismGraph (S := S) (S' := S') W) {a a' : _}
    (ha : a ∈ T.bottom.pts) (ha' : a' ∈ T.bottom.pts) {p : MarkedPoint C S.surface} {h h' : _}
    (e : IsProductEnd W.inCollar T.nhd (T.chart h) false a p)
    (e' : IsProductEnd W.inCollar T.nhd (T.chart h') false a' p) : a = a' :=
  T.bottom.position_injective a ha a' ha'
    (position_eq_of_isProductEnd (T.injOn_chart h) e e' rfl)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Along a product end the differential of the chart carries the framing of the end to that of
the mark. -/
theorem mfderiv_of_isProductEnd {F : ClosedOrientedManifold 2}
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    {c : EuclideanHalfSpace 1 × F.carrier → X}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {φ : ℝ × ℝ × ℝ → X}
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N) {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (h : IsProductEnd c N φ top a p) :
    ∃ (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ Tendsto k (𝓝[>] 0) (𝓝 (level top)) ∧
      ∀ u ∈ Ioo (0 : ℝ) δ, (a.1.1, a.1.2, k u) ∈ N ∧
        φ (a.1.1, a.1.2, k u) = c (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, k u) (a.2.1.1, a.2.1.2, 0) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (Manifold.halfLineMk u, x)) p.pt p.vec := by
  obtain ⟨-, -, g, k, U, δ, hU, haU, hδ, -, -, hk, hg, hdg, hprod⟩ := h
  refine ⟨k, δ, hδ, hk, fun u hu => ⟨(hprod a.1 haU u hu).1, ?_, ?_⟩⟩
  · rw [← hg]
    exact (hprod a.1 haU u hu).2
  · have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
      by_contra hnd
      rw [mfderiv_zero_of_not_mdifferentiableAt hnd] at hdg
      exact p.vec_ne_zero hdg.symm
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

/-- The framing at a bottom end: the chart takes the framing vector of the drawing to the
framing of the mark, pushed along the collar. -/
theorem bottom_framing (T : CobordismGraph (S := S) (S' := S') W) {a : _}
    (ha : a ∈ T.bottom.pts) :
    ∃ p ∈ S.marks, ∃ (h : T.nhd.Nonempty) (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      Tendsto k (𝓝[>] 0) (𝓝 0) ∧ ∀ u ∈ Ioo (0 : ℝ) δ,
        (a.1.1, a.1.2, k u) ∈ T.nhd ∧
        T.chart h (a.1.1, a.1.2, k u) = W.inCollar (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (a.1.1, a.1.2, k u)
            (a.2.1.1, a.2.1.2, 0) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun z => W.inCollar (Manifold.halfLineMk u, z)) p.pt
            p.vec := by
  obtain ⟨p, hp, h, hprod⟩ := T.bottom_end a ha
  obtain ⟨k, δ, hδ, hk, hval⟩ := mfderiv_of_isProductEnd
    W.isLocalDiffeomorph_inCollar.contMDiff T.isOpen_nhd (T.contMDiffOn_chart h) hprod
  exact ⟨p, hp, h, k, δ, hδ, by simpa [level] using hk, fun u hu =>
    ⟨(hval u hu).1, (hval u hu).2.1, (hval u hu).2.2⟩⟩

/-- The framing at a top end: near the top face the drawing runs into the outgoing collar, over a
mark, and the chart takes the framing vector of the drawing to the framing of that mark. -/
theorem top_framing (T : CobordismGraph (S := S) (S' := S') W) {a : _} (ha : a ∈ T.top.pts) :
    ∃ p ∈ S'.marks, ∃ (h : T.nhd.Nonempty) (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      Tendsto k (𝓝[>] 0) (𝓝 1) ∧ ∀ u ∈ Ioo (0 : ℝ) δ,
        (a.1.1, a.1.2, k u) ∈ T.nhd ∧
        T.chart h (a.1.1, a.1.2, k u) = W.outCollar (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (a.1.1, a.1.2, k u)
            (a.2.1.1, a.2.1.2, 0) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun z => W.outCollar (Manifold.halfLineMk u, z)) p.pt
            p.vec := by
  obtain ⟨p, hp, h, hprod⟩ := T.top_end a ha
  obtain ⟨k, δ, hδ, hk, hval⟩ := mfderiv_of_isProductEnd
    W.isLocalDiffeomorph_outCollar.contMDiff T.isOpen_nhd (T.contMDiffOn_chart h) hprod
  exact ⟨p, hp, h, k, δ, hδ, by simpa [level] using hk, hval⟩

/-- **The points of a graph** on the two ends are the marked points, and those inside the bordism
are the points of its figure. -/
theorem support_spec (T : CobordismGraph (S := S) (S' := S') W) :
    T.support ∩ range W.inEnd = W.inEnd '' (MarkedPoint.pt '' S.marks) ∧
      T.support ∩ range W.outEnd = W.outEnd '' (MarkedPoint.pt '' S'.marks) ∧
      T.support \ (range W.inEnd ∪ range W.outEnd) =
        Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1 := by
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨h, y, rfl⟩
    exact mem_image_of_mem _ ((T.inEnd_mem_support_iff y).1 h)
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(T.inEnd_mem_support_iff y).2 hy, y, rfl⟩
  · rintro _ ⟨h, y, rfl⟩
    exact mem_image_of_mem _ ((T.outEnd_mem_support_iff y).1 h)
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(T.outEnd_mem_support_iff y).2 hy, y, rfl⟩
  · rintro x ⟨(h | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩, hx⟩
    · exact T.iUnion_chart_image_support_eq.le h
    · exact (hx (Or.inl ⟨y, rfl⟩)).elim
    · exact (hx (Or.inr ⟨y, rfl⟩)).elim
  · intro x hx
    have hx' := T.iUnion_chart_image_support_eq.ge hx
    obtain ⟨h, q, hq, rfl⟩ := mem_iUnion.1 hx'
    refine ⟨Or.inl (Or.inl hx'), ?_⟩
    rintro (⟨y, e⟩ | ⟨y, e⟩)
    · exact T.chart_ne_inEnd h (T.support_subset_nhd hq) y e.symm
    · exact T.chart_ne_outEnd h (T.support_subset_nhd hq) y e.symm

end Ends

section Closed

/-- The graph of a drawing in a bordism between surfaces without marks. -/
def ofDrawing (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (P : InManifold.Drawing C W.orientation) : CobordismGraph (S := S) (S' := S') W where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := P.diagram
  nhd := P.nhd
  chart _ := P.chart
  isOpen_nhd := P.isOpen_nhd
  support_subset_nhd := inter_subset_left.trans P.support_subset_nhd
  contMDiffOn_chart _ := P.contMDiffOn_chart
  injOn_chart _ := P.injOn_chart
  preservesAt_chart _ := P.preservesAt_chart
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := by rw [hS] at hp; exact (Set.notMem_empty p hp).elim
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p hp := by rw [hS'] at hp; exact (Set.notMem_empty p hp).elim

/-- The graph of a drawing has the figure that the drawing draws in the manifold. -/
theorem figure_ofDrawing (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (P : InManifold.Drawing C W.orientation) :
    (ofDrawing hS hS' P).figure = P.graph.figure := by
  have hcube : ({z ∈ P.diagram.figure.1 | z.1 ∈ openCube}, P.diagram.figure.2) =
      P.diagram.figure := by
    refine Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩) rfl
    refine P.diagram.support_subset_openCube_of_pts_eq_empty rfl rfl ?_
    rw [Diagram.support_eq_figure]
    exact Or.inl ⟨z, hz, rfl⟩
  show (⨆ _ : P.nhd.Nonempty, Figure.image (𝓡∂ (2 + 1)) P.chart
    ({z ∈ P.diagram.figure.1 | z.1 ∈ openCube}, P.diagram.figure.2)) = _
  rw [hcube, InManifold.Drawing.figure_graph]
  by_cases h : P.nhd.Nonempty
  · rw [iSup_pos h]
  · have hsupp : P.diagram.support = ∅ :=
      subset_empty_iff.1 (P.support_subset_nhd.trans (not_nonempty_iff_eq_empty.1 h).le)
    rw [Diagram.support_eq_figure, union_empty_iff, image_eq_empty] at hsupp
    have h2 : P.diagram.figure.2 = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      exact hsupp.2.le (mem_iUnion₂.2 ⟨w, hw, mem_range_self ⟨(0, 0), by simp [unitSquare]⟩⟩)
    rw [iSup_neg h]
    refine Prod.ext ?_ ?_
    · show (∅ : Set _) = _ '' P.diagram.figure.1
      rw [hsupp.1, image_empty]
    · symm
      refine eq_empty_of_forall_notMem ?_
      rintro w ⟨w₀, hw₀, -⟩
      rw [h2] at hw₀
      exact hw₀

/-- The graph without ribbons. -/
def void (hS : S.marks = ∅) (hS' : S'.marks = ∅) (W : BordismB S.surface S'.surface) :
    CobordismGraph (S := S) (S' := S') W where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := Diagram.void rfl rfl
  nhd := ∅
  chart h := (Set.not_nonempty_empty h).elim
  isOpen_nhd := isOpen_empty
  support_subset_nhd := by
    rintro p ⟨hp, -⟩
    rcases hp with hp | hp
    · obtain ⟨_, ⟨ρ, rfl⟩, -⟩ := hp
      exact ρ.elim0
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  contMDiffOn_chart h := (Set.not_nonempty_empty h).elim
  injOn_chart h := (Set.not_nonempty_empty h).elim
  preservesAt_chart h := (Set.not_nonempty_empty h).elim
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := by rw [hS] at hp; exact (Set.notMem_empty p hp).elim
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p hp := by rw [hS'] at hp; exact (Set.notMem_empty p hp).elim

/-- The graph without ribbons has the empty figure. -/
theorem figure_void (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W : BordismB S.surface S'.surface) : (void (C := C) hS hS' W).figure = (∅, ∅) := by
  rw [CobordismGraph.figure]
  have : IsEmpty (void (C := C) hS hS' W).nhd.Nonempty := ⟨Set.not_nonempty_empty⟩
  rw [iSup_of_empty]
  rfl

/-- The agreement with ribbon graphs of manifolds: without marks every ribbon graph of the
manifold is the graph of a decorated cobordism of any weight. -/
theorem exists_hasClosedGraph (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : InManifold C W.orientation) (n : ℤ) :
    ∃ G : CobordismGraph (S := S) (S' := S') W,
      DecoratedCobordism.HasClosedGraph ⟨W, G, n⟩ T := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨void hS hS' W, (figure_void hS hS' W).symm⟩
  · exact ⟨ofDrawing hS hS' P, (figure_ofDrawing hS hS' P).symm⟩

/-- Conversely the graph of a cobordism between surfaces without marks has no free end and is a
ribbon graph of the manifold, exactly one. -/
theorem existsUnique_hasClosedGraph (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (M : DecoratedCobordism S S') :
    (M.graph.bottom.pts = ∅ ∧ M.graph.top.pts = ∅) ∧
      ∃! T : InManifold C M.toBordismB.orientation, M.HasClosedGraph T := by
  obtain ⟨W, ⟨bottom, top, diagram, nhd, chart, hopen, hsupp, hsmooth, hinj, hpres, hbe, hmb, hte,
    hmt⟩, n⟩ := M
  have hb : bottom.pts = ∅ := Set.eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨p, hp, -⟩ := hbe a ha
    rw [hS] at hp
    exact hp
  have ht : top.pts = ∅ := Set.eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨p, hp, -⟩ := hte a ha
    rw [hS'] at hp
    exact hp
  refine ⟨⟨hb, ht⟩, ?_⟩
  obtain rfl := Boundary.eq_empty_of_pts hb
  obtain rfl := Boundary.eq_empty_of_pts ht
  have hex : ∃ T : InManifold C W.orientation, DecoratedCobordism.HasClosedGraph
      ⟨W, ⟨Boundary.empty, Boundary.empty, diagram, nhd, chart, hopen, hsupp, hsmooth, hinj,
        hpres, hbe, hmb, hte, hmt⟩, n⟩ T := by
    rcases isEmpty_or_nonempty W.carrier with hW | hW
    · have : IsEmpty (unitSquare → W.carrier) :=
        ⟨fun w => hW.false (w ⟨(0, 0), by simp [unitSquare]⟩)⟩
      exact ⟨InManifold.void _, Prod.ext ((eq_empty_of_isEmpty _).trans
        (eq_empty_of_isEmpty _).symm) ((eq_empty_of_isEmpty _).trans
        (eq_empty_of_isEmpty _).symm)⟩
    · classical
      have hcube : diagram.support ∩ openCube = diagram.support :=
        inter_eq_left.2 (diagram.support_subset_openCube_of_pts_eq_empty rfl rfl)
      let P : InManifold.Drawing C W.orientation := InManifold.Drawing.mk diagram nhd
        (fun p => if h : nhd.Nonempty then chart h p else Classical.arbitrary _)
        hopen (hcube ▸ hsupp)
        (fun p hp => by
          have h : nhd.Nonempty := ⟨p, hp⟩
          simpa only [dif_pos h] using hsmooth h p hp)
        (fun p hp q hq => by
          have h : nhd.Nonempty := ⟨p, hp⟩
          simpa only [dif_pos h] using hinj h hp hq)
        (fun p hp => by
          have h : nhd.Nonempty := ⟨p, hp⟩
          simpa only [dif_pos h] using hpres h p hp)
      refine ⟨P.graph, ((figure_ofDrawing hS hS' P).symm).trans ?_⟩
      refine iSup_congr fun h => ?_
      have hP : P.chart = chart h := funext fun p => dif_pos h
      show Figure.image _ P.chart _ = _
      rw [hP]
      rfl
  obtain ⟨T, hT⟩ := hex
  exact ⟨T, hT, fun T' hT' => InManifold.ext_figure (hT'.trans hT.symm)⟩

end Closed

section Admissible

/-- The 3-sphere as a bordism of the empty decorated surface to itself. -/
def sphereThree : BordismB (DecoratedSurface.empty (C := C)).surface
    (DecoratedSurface.empty (C := C)).surface :=
  BordismB.sphere 2

instance connectedSpace_sphereThree : ConnectedSpace (sphereThree (C := C)).carrier :=
  have : SimplyConnectedSpace (sphereThree (C := C)).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  inferInstance

/-- The 3-sphere with the round unknot coloured by `X`, of weight `n`. -/
def unknot (X : C) (d : Bool) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty where
  toBordismB := sphereThree
  graph :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Diagram.roundAnnulus X d
      nhd := univ
      chart := fun _ => CGP.SphereUnknot.chart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := subset_univ _
      contMDiffOn_chart := fun _ => CGP.SphereUnknot.contMDiff_chart.contMDiffOn
      injOn_chart := fun _ => CGP.SphereUnknot.injective_chart.injOn
      preservesAt_chart := fun _ p _ => CGP.SphereUnknot.preserves_chart p
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  weight := n

/-- The 3-sphere with the unknot is admissible exactly when the colour is projective. -/
theorem isAdmissible_unknot_iff (X : C) (d : Bool) (n : ℤ) :
    (unknot X d n).IsAdmissible ↔ Projective X := by
  constructor
  · intro h
    obtain ⟨h', ρ, s, -, -, hX⟩ := h (CGP.SphereUnknot.chart 0) (by
      rw [range_eq_empty]
      exact Set.disjoint_empty _)
    exact hX
  · intro hX x _
    refine ⟨univ_nonempty, (0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, hX⟩
    have : PreconnectedSpace (unknot X d n).toBordismB.carrier :=
      (connectedSpace_sphereThree (C := C)).toPreconnectedSpace
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _

/-- The drawing of two round unknots, in the two halves of the cube. -/
def unknotPair (X Y : C) : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  ((unknot X true 0).graph.diagram.moveBy (Block.shrinkLow (1 / 8)) (Block.det_shrinkLow_pos hδ)
      (Block.shrinkLow_mem_openSquare hδ)).union
    ((unknot Y true 0).graph.diagram.moveBy (Block.shrinkHigh (1 / 8)) (Block.det_shrinkHigh_pos hδ)
      (Block.shrinkHigh_mem_openSquare hδ))
    ((unknot X true 0).graph.disjoint_support_moveBy (unknot Y true 0).graph hδ)
    (by simp [Boundary.moveBy, unknot, Boundary.empty])
    (by simp [Boundary.moveBy, unknot, Boundary.empty])

/-- The 3-sphere with two round unknots coloured by `X` and `Y`, of weight `n`. -/
def unknots (X Y : C) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
  ⟨sphereThree, ofDrawing rfl rfl ⟨(unknotPair X Y, univ, CGP.SphereUnknot.chart), isOpen_univ,
    subset_univ _, CGP.SphereUnknot.contMDiff_chart.contMDiffOn,
    CGP.SphereUnknot.injective_chart.injOn, fun p _ => CGP.SphereUnknot.preserves_chart p⟩, n⟩

/-- One projective edge is enough: the 3-sphere with two unknots is admissible exactly when one of
the two colours is projective. -/
theorem isAdmissible_unknots_iff (X Y : C) (n : ℤ) :
    (unknots X Y n).IsAdmissible ↔ Projective X ∨ Projective Y := by
  have hc (x : (unknots X Y n).toBordismB.carrier) : connectedComponent x = univ :=
    have := (connectedSpace_sphereThree (C := C)).toPreconnectedSpace
    PreconnectedSpace.connectedComponent_eq_univ (X := (sphereThree (C := C)).carrier) x
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun h => ?_, fun h x _ => ?_⟩
  · obtain ⟨-, ρ, -, -, -, hρ⟩ := h (CGP.SphereUnknot.chart 0) (by
      rw [range_eq_empty]
      exact Set.disjoint_empty _)
    change Fin (1 + 1) at ρ
    fin_cases ρ
    · exact Or.inl hρ
    · exact Or.inr hρ
  · rcases h with h | h
    · exact ⟨univ_nonempty, (0 : Fin (1 + 1)), 1 / 2, h2, (hc x).symm ▸ mem_univ _, h⟩
    · exact ⟨univ_nonempty, (1 : Fin (1 + 1)), 1 / 2, h2, (hc x).symm ▸ mem_univ _, h⟩

/-- The 3-sphere without a graph is not admissible, whatever its weight. -/
theorem not_isAdmissible_voidSphere (n : ℤ) :
    ¬ (⟨sphereThree, void rfl rfl _, n⟩ :
      DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty).IsAdmissible := fun h => by
  obtain ⟨h', -⟩ := h (CGP.SphereUnknot.chart 0) (by
    rw [range_eq_empty]
    exact Set.disjoint_empty _)
  exact Set.not_nonempty_empty h'

/-- A connected cobordism out of a non-empty surface is admissible, whatever its graph. -/
theorem isAdmissible_of_connected (M : DecoratedCobordism S S') [Nonempty S.surface.carrier]
    [ConnectedSpace M.toBordismB.carrier] : M.IsAdmissible := fun x hx => by
  rw [PreconnectedSpace.connectedComponent_eq_univ x, Set.univ_disjoint] at hx
  exact absurd hx (Set.range_nonempty _).ne_empty

/-- The cylinder over the sphere without marks, admissible with the empty graph. -/
theorem exists_sphereCylinder (n : ℤ) :
    ∃ (S : DecoratedSurface C) (M : DecoratedCobordism S S),
      Nonempty M.toBordismB.carrier ∧ M.graph.figure = (∅, ∅) ∧ M.weight = n ∧
        M.IsAdmissible := by
  let S : DecoratedSurface C := ⟨CGP.extendedSphere, ∅, Set.finite_empty, Set.injOn_empty _⟩
  let M : DecoratedCobordism S S :=
    ⟨BordismB.cylinder S.surface, void rfl rfl _, n⟩
  have : ConnectedSpace M.toBordismB.carrier :=
    CGP.DecoratedCobordism.Sanity.connectedSpace_cylinder (ClosedOrientedManifold.sphere 2)
  have : Nonempty S.surface.carrier :=
    inferInstanceAs (Nonempty (ClosedOrientedManifold.sphere 2).carrier)
  exact ⟨S, M, inferInstance, figure_void rfl rfl _, rfl, isAdmissible_of_connected M⟩

end Admissible

section Diffeomorphic

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under the identity is the figure. -/
theorem map_id {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (T : BordismFigure C X) : T.map id = T := by
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' T.1 = T.1
    convert Set.image_id T.1 using 2
    simp only [mfderiv_id]
    rfl
  · exact Set.image_id T.2

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under a composite is the image of the image. -/
theorem map_map {X Y Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] (f : X → Y) (g : Y → Z)
    (T : BordismFigure C X) (hf : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f)
    (hg : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g) :
    (T.map f).map g = T.map (g ∘ f) := by
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' ((fun z => _) '' T.1) = (fun z => _) '' T.1
    rw [Set.image_image]
    refine Set.image_congr fun z _ => ?_
    rw [mfderiv_comp z.1 (hg _) (hf _)]
    rfl
  · change (fun w => _) '' ((fun w => _) '' T.2) = (fun w => _) '' T.2
    rw [Set.image_image]
    rfl

/-- Diffeomorphism of decorated cobordisms is an equivalence relation. -/
theorem isDiffeomorphic_equivalence :
    Equivalence (DecoratedCobordism.IsDiffeomorphic (C := C) (S := S) (S' := S')) := by
  refine ⟨fun M => ⟨Diffeomorph.refl _ _ _, ⟨fun x => M.toBordismB.orientation.preservesAt_id x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, map_id _, rfl⟩, ?_, ?_⟩
  · rintro M M' ⟨ψ, hψ, hfig, hw⟩
    refine ⟨ψ.symm, hψ.symm, ?_, hw.symm⟩
    rw [← hfig, map_map ψ ψ.symm _ (ψ.mdifferentiable (by simp))
      (ψ.symm.mdifferentiable (by simp))]
    have h : (ψ.symm ∘ ψ : M.toBordismB.carrier → _) = id :=
      funext fun x => ψ.symm_apply_apply x
    rw [h, map_id]
  · rintro M M' M'' ⟨ψ, hψ, hfig, hw⟩ ⟨ψ', hψ', hfig', hw'⟩
    refine ⟨ψ.trans ψ', hψ.trans hψ', ?_, hw.trans hw'⟩
    rw [← hfig', ← hfig, map_map ψ ψ' _ (ψ.mdifferentiable (by simp))
      (ψ'.mdifferentiable (by simp))]
    rfl

/-- A diffeomorphism keeps the weight, the set of colours and the two ends pointwise. -/
theorem invariants_of_isDiffeomorphic {M M' : DecoratedCobordism S S'}
    (h : M.IsDiffeomorphic M') :
    M.weight = M'.weight ∧
      (fun z => z.2.2.2) '' M.graph.figure.1 = (fun z => z.2.2.2) '' M'.graph.figure.1 ∧
      ∃ ψ : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier,
        (∀ x, ψ (M.toBordismB.inEnd x) = M'.toBordismB.inEnd x) ∧
        ∀ y, ψ (M.toBordismB.outEnd y) = M'.toBordismB.outEnd y := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  refine ⟨hw, ?_, ψ.toHomeomorph, hψ.apply_inEnd, hψ.apply_outEnd⟩
  rw [← hfig]
  show _ = (fun z => _) '' ((fun z => _) '' M.graph.figure.1)
  rw [Set.image_image]

/-- The colours of the unknot. -/
theorem colours_unknot (Z : C) (d : Bool) (n : ℤ) :
    (fun z => z.2.2.2) '' (unknot Z d n).graph.figure.1 = {Z} := by
  have hfig : (unknot Z d n).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart
        ({z ∈ (Diagram.roundAnnulus Z d).figure.1 | z.1 ∈ openCube},
          (Diagram.roundAnnulus Z d).figure.2) := iSup_pos univ_nonempty
  rw [hfig]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, ⟨⟨ρ, s, -, a, -, b, -, c, rfl⟩, -⟩, rfl⟩, rfl⟩
    rfl
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    refine ⟨_, ⟨_, ⟨⟨(0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos,
      0, rfl⟩, ?_⟩, rfl⟩, rfl⟩
    exact (Diagram.roundAnnulus Z d).strand_mem_openCube (0 : Fin 1) (1 / 2)
      ⟨by norm_num, by norm_num⟩ fun e _ he => by
        cases e <;> simp [level] at he

/-- What fails: the empty graph is not the graph of the unknot. -/
theorem not_hasClosedGraph_void (X : C) (d : Bool) (n : ℤ) :
    ¬ (unknot X d n).HasClosedGraph (InManifold.void _) := fun h => by
  have h1 := colours_unknot X d n
  rw [← (show (InManifold.void _).figure = (unknot X d n).graph.figure from h),
    show (InManifold.void (C := C) (unknot X d n).toBordismB.orientation).figure.1 = ∅ from rfl,
    Set.image_empty] at h1
  exact Set.singleton_ne_empty X h1.symm

/-- What fails: unknots of different colours or weights are not diffeomorphic. -/
theorem isDiffeomorphic_unknot_iff (X Y : C) (d : Bool) (n m : ℤ) :
    (unknot X d n).IsDiffeomorphic (unknot Y d m) ↔ X = Y ∧ n = m := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hw, hc, -⟩ := invariants_of_isDiffeomorphic h
    refine ⟨?_, hw⟩
    have hX := colours_unknot X d n
    have hY := colours_unknot Y d n
    exact Set.singleton_eq_singleton_iff.1 (hX.symm.trans (hc.trans hY))
  · obtain ⟨rfl, rfl⟩ := h
    exact isDiffeomorphic_equivalence.refl _

/-- The drawing of the round unknot in the 3-sphere. -/
def unknotDrawing (X : C) (d : Bool) :
    InManifold.Drawing C (sphereThree (C := C)).orientation :=
  ⟨(Diagram.roundAnnulus X d, univ, CGP.SphereUnknot.chart), isOpen_univ, subset_univ _,
    CGP.SphereUnknot.contMDiff_chart.contMDiffOn, CGP.SphereUnknot.injective_chart.injOn,
    fun p _ => CGP.SphereUnknot.preserves_chart p⟩

/-- The graph that the drawing draws is the image of the round annulus. -/
theorem figure_unknotDrawing (X : C) (d : Bool) :
    (unknotDrawing X d).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart (Diagram.roundAnnulus X d).figure :=
  (unknotDrawing X d).figure_graph

/-- A ribbon of the round unknot is not run backwards. -/
theorem not_mem_reverse (X : C) (d : Bool) :
    (⟨CGP.SphereUnknot.chart (roundStrand (1 / 2)),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart (roundStrand (1 / 2))
          ((-outward ((annulusGraph d).dir (0 : Fin 1))) • deriv roundStrand (1 / 2)),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart (roundStrand (1 / 2))
          (0, 0, 1), X⟩ : Σ x, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∉
      (Figure.image (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart (Diagram.roundAnnulus X d).figure).1 := by
  rintro ⟨_, ⟨ρ, s, -, a, ha, b, -, c, rfl⟩, hze⟩
  have hs : roundStrand s = roundStrand (1 / 2) :=
    CGP.SphereUnknot.injective_chart (congrArg Sigma.fst hze)
  have hd : deriv roundStrand s = deriv roundStrand (1 / 2) := by
    obtain ⟨k, hk⟩ := roundStrand_eq_iff.1 hs
    rw [show s = 1 / 2 + (k : ℝ) by linarith, deriv_roundStrand, deriv_roundStrand, mul_add,
      Real.sin_add, Real.cos_add, mul_comm (2 * Real.pi) (k : ℝ), Real.cos_int_mul_two_pi,
      show (k : ℝ) * (2 * Real.pi) = (2 * k : ℤ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
    simp
  have key : ∀ {p q v v' w w' : ℝ × ℝ × ℝ} {Y Y' : C}, p = q →
      (⟨CGP.SphereUnknot.chart p,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart p v,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart p w, Y⟩ :
        Σ x, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      ⟨CGP.SphereUnknot.chart q,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart q v',
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart q w', Y'⟩ → v = v' := by
    rintro p q v v' w w' Y Y' rfl he
    obtain ⟨A, hA, -⟩ := CGP.SphereUnknot.preserves_chart p
    have h1 := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 he).2)).1
    exact A.injective ((hA v).trans (h1.trans (hA v').symm))
  have ht : ((a * outward ((Diagram.roundAnnulus X d).graph.dir ρ)) • deriv roundStrand s) =
      (-outward ((annulusGraph d).dir (0 : Fin 1))) • deriv roundStrand (1 / 2) := key hs hze
  rw [hd] at ht
  have hne : deriv roundStrand (1 / 2) ≠ 0 := by
    rw [deriv_roundStrand]
    intro h0
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
    norm_num [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h1
  have h2 := smul_left_injective ℝ hne ht
  cases d <;> simp [Diagram.roundAnnulus, annulusGraph, outward] at h2 <;> linarith

/-- The known closed graph, and what fails: a cobordism of the directed unknot has the drawn
unknot of the same direction as its graph, and not the one run backwards. -/
theorem hasClosedGraph_unknot_iff (X : C) (d d' : Bool) (n : ℤ) :
    (unknot X d n).HasClosedGraph (unknotDrawing X d').graph ↔ d' = d := by
  have hfig : (unknot X d n).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart (Diagram.roundAnnulus X d).figure :=
    figure_ofDrawing rfl rfl (unknotDrawing X d) |>.trans (figure_unknotDrawing X d)
  constructor
  · intro h
    have e := congrArg Prod.fst ((figure_unknotDrawing X d').symm.trans (h.trans hfig))
    by_contra hne
    refine not_mem_reverse X d (e.le ⟨_, ⟨(0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, 1,
      one_pos, 1, one_pos, 0, rfl⟩, ?_⟩)
    cases d <;> cases d' <;> first
      | exact absurd rfl hne
      | simp [Diagram.roundAnnulus, annulusGraph, outward]; exact ⟨rfl, rfl⟩
  · rintro rfl
    exact (figure_unknotDrawing X d').trans hfig.symm

/-- Two coupons without legs in the 3-sphere, both coloured by the endomorphism `f` of the unit
object. -/
def couponsDrawing (f : 𝟙_ C ⟶ 𝟙_ C) : InManifold.Drawing C (sphereThree (C := C)).orientation :=
  ⟨(Diagram.couponPair rfl rfl (1 / 3) (2 / 3) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) f f, univ, CGP.SphereUnknot.chart), isOpen_univ,
    subset_univ _, CGP.SphereUnknot.contMDiff_chart.contMDiffOn,
    CGP.SphereUnknot.injective_chart.injOn, fun p _ => CGP.SphereUnknot.preserves_chart p⟩

/-- The 3-sphere with these two coupons and no ribbon, of weight `n`. -/
def coupons (f : 𝟙_ C ⟶ 𝟙_ C) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty :=
  ⟨sphereThree, ofDrawing rfl rfl (couponsDrawing f), n⟩

/-- The figure of the coupons has no ribbon, and its only colour is `f`. -/
theorem figure_coupons (f : 𝟙_ C ⟶ 𝟙_ C) (n : ℤ) :
    (coupons f n).graph.figure.1 = ∅ ∧ Prod.snd '' (coupons f n).graph.figure.2 = {Arrow.mk f} := by
  have h : (coupons f n).graph.figure = Figure.image (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart
      (couponsDrawing f).diagram.figure :=
    (figure_ofDrawing rfl rfl (couponsDrawing f)).trans (couponsDrawing f).figure_graph
  have h' : (couponsDrawing f).diagram.figure = _ := Diagram.couponPair_figure rfl rfl (1 / 3) (2 / 3)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) f f
  rw [h, h']
  refine ⟨image_empty _, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨w, ⟨w₀, hw₀, hw, -⟩, rfl⟩
    rcases hw₀ with rfl | rfl <;> exact hw
  · rintro _ rfl
    exact ⟨(_, _), ⟨_, Or.inl rfl, rfl, IsSameCoupon.refl _⟩, rfl⟩

/-- What fails: the morphisms on the coupons are seen. -/
theorem isDiffeomorphic_coupons_iff (f g : 𝟙_ C ⟶ 𝟙_ C) (n : ℤ) :
    (coupons f n).IsDiffeomorphic (coupons g n) ↔ f = g := by
  refine ⟨?_, fun h => h ▸ isDiffeomorphic_equivalence.refl _⟩
  rintro ⟨ψ, -, hfig, -⟩
  have h : Prod.snd '' (coupons f n).graph.figure.2 = Prod.snd '' (coupons g n).graph.figure.2 := by
    rw [← hfig]
    show _ = Prod.snd '' ((fun w => _) '' (coupons f n).graph.figure.2)
    rw [image_image]
  rw [(figure_coupons f n).2, (figure_coupons g n).2, singleton_eq_singleton_iff] at h
  exact Arrow.mk_inj _ _ |>.1 h

/-- The closed graph of the coupons is the drawn one with the same morphism only. -/
theorem hasClosedGraph_coupons_iff (f g : 𝟙_ C ⟶ 𝟙_ C) (n : ℤ) :
    (coupons f n).HasClosedGraph (couponsDrawing g).graph ↔ g = f := by
  have hg : (couponsDrawing g).graph.figure = (coupons g n).graph.figure :=
    (figure_ofDrawing rfl rfl (couponsDrawing g)).symm
  refine ⟨fun h => ?_, fun h => h ▸ hg⟩
  have h : Prod.snd '' (coupons g n).graph.figure.2 = Prod.snd '' (coupons f n).graph.figure.2 :=
    congrArg (fun T => Prod.snd '' T.2) (hg.symm.trans h)
  rw [(figure_coupons f n).2, (figure_coupons g n).2, singleton_eq_singleton_iff] at h
  exact Arrow.mk_inj _ _ |>.1 h

end Diffeomorphic

section Unrolled

open QuantumGroup.UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- A decorated surface of the unrolled theory, with the framings of its marks reversed and
without base points and class. -/
def ofCGPSurface (S : CGP.DecoratedSurface r) : DecoratedSurface (WeightModuleB r) where
  toExtendedSurface := S.toExtendedSurface
  marks := (fun p => ⟨p.pt, p.positive, -p.vec, neg_ne_zero.2 p.vec_ne_zero, p.colour⟩) '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]

/-- The agreement with the unrolled theory: its decorated cobordisms are decorated cobordisms
between the surfaces with reversed framings, with the same points and weight. -/
theorem exists_ofCGP {S S' : CGP.DecoratedSurface r} (W : BordismB S.surface S'.surface)
    (T : CGP.CobordismGraph (S := S) (S' := S') W) (n : ℤ) :
    ∃ M : DecoratedCobordism (ofCGPSurface S) (ofCGPSurface S'),
      ∃ h : M.toBordismB = W, M.weight = n ∧ M.graph.nhd = T.nhd ∧
        M.graph.figure.1 = (h.symm ▸ T).figure.1 ∧
        M.graph.diagram.graph.ribbons = T.diagram.graph.ribbons := by
  obtain ⟨bottom, top, diagram, nhd, chart, hopen, hsupp, hsmooth, hinj, hpres, hbe, hmb, hte,
    hmt⟩ := T
  refine ⟨⟨W,
    { bottom := bottom
      top := top
      diagram := diagram
      nhd := nhd
      chart := chart
      isOpen_nhd := hopen
      support_subset_nhd := hsupp
      contMDiffOn_chart := hsmooth
      injOn_chart := hinj
      preservesAt_chart := hpres
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, he⟩ := hbe a ha
        exact ⟨_, ⟨p, hp, rfl⟩, h, he⟩
      marks_bottom := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨a, ha, h, he⟩ := hmb p hp
        exact ⟨a, ha, h, he⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, h, he⟩ := hte a ha
        exact ⟨_, ⟨p, hp, rfl⟩, h, he⟩
      marks_top := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨a, ha, h, he⟩ := hmt p hp
        exact ⟨a, ha, h, he⟩ }, n⟩, rfl, rfl, rfl, ?_, rfl⟩
  show (⨆ h, Figure.image (𝓡∂ (2 + 1)) (chart h) _).1 =
    (⨆ h, CGP.ManifoldFigure.ofChart (chart h) _).1
  rw [Prod.fst_iSup, Prod.fst_iSup]
  rfl

/-- Real example with ends: the cylinder over the sphere with two points of a colour `V_α` has a
graph ending on both sides and is admissible. -/
theorem exists_cylinder_two_ends (α : ℂ) :
    ∃ (S : DecoratedSurface (WeightModuleB r)) (M : DecoratedCobordism S S),
      S.marks.ncard = 2 ∧ M.graph.bottom.pts.Nonempty ∧ M.graph.top.pts.Nonempty ∧
        M.IsAdmissible := by
  let S₀ := CGP.DecoratedSurface.Sanity.typicalSphere r α
  let f : S₀.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₀.surface.carrier := Diffeomorph.refl _ _ _
  have hf : S₀.surface.orientation.Preserves S₀.surface.orientation f :=
    fun x => S₀.surface.orientation.preservesAt_id x
  have hmap : CGP.MarkedPoint.map f '' S₀.marks = S₀.marks := by
    have h : ∀ p : CGP.MarkedPoint r S₀.surface, CGP.MarkedPoint.map f p = p := by
      rintro ⟨pt, positive, vec, hvec, colour, degree, hdeg⟩
      simp only [CGP.MarkedPoint.map, f, Diffeomorph.coe_refl, mfderiv_id, id_eq]
      rfl
    rw [funext h]
    exact Set.image_id _
  obtain ⟨T, -⟩ := CGP.DecoratedCobordism.Sanity.exists_figure_eq_verticalRibbons f hf hmap
  obtain ⟨M, hW, -, -, -, -⟩ := exists_ofCGP _ T 0
  have h2 : S₀.marks.ncard = 2 := by
    rw [← CGP.DecoratedSurface.Sanity.ncard_image_pt,
      show CGP.MarkedPoint.pt '' S₀.marks = {CGP.leftPole, CGP.rightPole} from Set.image_pair _ _ _]
    exact Set.ncard_pair CGP.rightPole_ne_leftPole.symm
  refine ⟨_, M, ?_, ?_, ?_, ?_⟩
  · refine (Set.InjOn.ncard_image fun p hp q hq h => ?_).trans h2
    exact S₀.injOn_pt hp hq (congrArg MarkedPoint.pt h :)
  · exact (ends_spec M.graph).2.2.1 ((Set.insert_nonempty _ _).image _)
  · exact (ends_spec M.graph).2.2.2 ((Set.insert_nonempty _ _).image _)
  · have : ConnectedSpace M.toBordismB.carrier := by
      rw [hW]
      exact CGP.DecoratedCobordism.Sanity.connectedSpace_cylinder
        (ClosedOrientedManifold.sphere 2)
    have : Nonempty (ofCGPSurface S₀).surface.carrier :=
      inferInstanceAs (Nonempty (ClosedOrientedManifold.sphere 2).carrier)
    exact isAdmissible_of_connected M

/-- Projectivity matters: for `r = 2` the unknot of `V_0` is admissible, that of `V_1` not. -/
theorem isAdmissible_typical_two (d : Bool) (n : ℤ) :
    (unknot (typicalModule 2 0) d n).IsAdmissible ∧
      ¬ (unknot (typicalModule 2 (((2 : ℤ) - 1 : ℤ) : ℂ)) d n).IsAdmissible := by
  rw [isAdmissible_unknot_iff, isAdmissible_unknot_iff]
  refine ⟨WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩), ?_⟩
  exact CGP.not_isProjective_typicalModule (r := 2) (β := (2 : ℤ) - 1) (by norm_num)

/-- Other edges may have any colour: beside the unknot of `V_0`, that of `V_1` does no harm. -/
theorem exists_isAdmissible_not_projective_typical :
    ∃ M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2))
        DecoratedSurface.empty,
      M.IsAdmissible ∧ ∃ ρ, ¬ Projective (M.graph.diagram.colouring.ribbon ρ) :=
  ⟨unknots (typicalModule 2 0) (typicalModule 2 (((2 : ℤ) - 1 : ℤ) : ℂ)) 0,
    (isAdmissible_unknots_iff _ _ 0).2
      (Or.inl (WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩))), (1 : Fin (1 + 1)),
    CGP.not_isProjective_typicalModule (r := 2) (β := (2 : ℤ) - 1) (by norm_num)⟩

/-- The colours of the two unknots differ, so the cobordisms are not diffeomorphic. -/
theorem not_isDiffeomorphic_colour (d : Bool) :
    ¬ (unknot (typicalModule 2 0) d 0).IsDiffeomorphic
      (unknot (typicalModule 2 (((2 : ℤ) - 1 : ℤ) : ℂ)) d 0) := fun h => by
  have hp := isAdmissible_typical_two d 0
  rw [isAdmissible_unknot_iff, isAdmissible_unknot_iff] at hp
  exact hp.2 (((isDiffeomorphic_unknot_iff _ _ d 0 0).1 h).1 ▸ hp.1)

/-- The weights differ, so the cobordisms are not diffeomorphic. -/
theorem not_isDiffeomorphic_weight (d : Bool) :
    ¬ (unknot (typicalModule 2 0) d 0).IsDiffeomorphic (unknot (typicalModule 2 0) d 1) :=
  fun h => zero_ne_one ((isDiffeomorphic_unknot_iff _ _ d 0 1).1 h).2

/-- The empty graph is not the graph of the unknot of `V_0`. -/
theorem not_hasClosedGraph_void_typical (d : Bool) :
    ¬ (unknot (typicalModule 2 0) d 0).HasClosedGraph (InManifold.void _) :=
  not_hasClosedGraph_void _ d 0

/-- The directed unknots and their closed graphs, for the unrolled quantum group at `r = 2`. -/
theorem hasClosedGraph_unknot_iff_typical : ∀ d d' : Bool,
    (unknot (typicalModule 2 0) d 0).HasClosedGraph (unknotDrawing (typicalModule 2 0) d').graph ↔
      d' = d :=
  fun d d' => hasClosedGraph_unknot_iff _ d d' 0

/-- The identity of the unit object and zero are different colours of a coupon. -/
theorem not_isDiffeomorphic_coupons_typical :
    ¬ (coupons (𝟙 (𝟙_ (WeightModuleB 2))) 0).IsDiffeomorphic (coupons 0 0) := fun h =>
  one_ne_zero (α := ℂ) (congrArg (fun φ : 𝟙_ (WeightModuleB 2) ⟶ 𝟙_ (WeightModuleB 2) =>
    (φ.hom.1 : ℂ →ₗ[ℂ] ℂ) (1 : ℂ)) ((isDiffeomorphic_coupons_iff _ _ 0).1 h))

/-- The closed graph sees the colours of the coupons. -/
theorem not_hasClosedGraph_coupons_typical :
    ¬ (coupons (𝟙 (𝟙_ (WeightModuleB 2))) 0).HasClosedGraph (couponsDrawing 0).graph := fun h =>
  one_ne_zero (α := ℂ) (congrArg (fun φ : 𝟙_ (WeightModuleB 2) ⟶ 𝟙_ (WeightModuleB 2) =>
    (φ.hom.1 : ℂ →ₗ[ℂ] ℂ) (1 : ℂ)) ((hasClosedGraph_coupons_iff _ _ 0).1 h).symm)

/-- The colours and signs at the ends, for the unrolled quantum group at `r = 2`. -/
theorem ends_spec_typical {S S' : DecoratedSurface (WeightModuleB 2)}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W) :
    (∀ a ∈ T.bottom.pts, ∃ p ∈ S.marks, a.2.2.1 = p.colour ∧ a.2.2.2 = p.positive) ∧
      ∀ a ∈ T.top.pts, ∃ p ∈ S'.marks, a.2.2.1 = p.colour ∧ a.2.2.2 = p.positive :=
  ⟨(ends_spec T).1, (ends_spec T).2.1⟩

/-- The points of a graph on the two ends, for the unrolled quantum group at `r = 2`. -/
theorem support_spec_typical {S S' : DecoratedSurface (WeightModuleB 2)}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W) :
    T.support ∩ range W.inEnd = W.inEnd '' (MarkedPoint.pt '' S.marks) ∧
      T.support ∩ range W.outEnd = W.outEnd '' (MarkedPoint.pt '' S'.marks) :=
  ⟨(support_spec T).1, (support_spec T).2.1⟩

/-- The framing at the bottom ends, for the unrolled quantum group at `r = 2`. -/
theorem bottom_framing_typical {S S' : DecoratedSurface (WeightModuleB 2)}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB 2 × Bool} (ha : a ∈ T.bottom.pts) :
    ∃ p ∈ S.marks, ∃ (h : T.nhd.Nonempty) (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      Tendsto k (𝓝[>] 0) (𝓝 0) ∧ ∀ u ∈ Ioo (0 : ℝ) δ,
        (a.1.1, a.1.2, k u) ∈ T.nhd ∧
        T.chart h (a.1.1, a.1.2, k u) = W.inCollar (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (a.1.1, a.1.2, k u)
            (a.2.1.1, a.2.1.2, 0) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun z => W.inCollar (Manifold.halfLineMk u, z)) p.pt
            p.vec :=
  bottom_framing T ha

/-- The framing at the top ends, for the unrolled quantum group at `r = 2`. -/
theorem top_framing_typical {S S' : DecoratedSurface (WeightModuleB 2)}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB 2 × Bool} (ha : a ∈ T.top.pts) :
    ∃ p ∈ S'.marks, ∃ (h : T.nhd.Nonempty) (k : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      Tendsto k (𝓝[>] 0) (𝓝 1) ∧ ∀ u ∈ Ioo (0 : ℝ) δ,
        (a.1.1, a.1.2, k u) ∈ T.nhd ∧
        T.chart h (a.1.1, a.1.2, k u) = W.outCollar (Manifold.halfLineMk u, p.pt) ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (a.1.1, a.1.2, k u)
            (a.2.1.1, a.2.1.2, 0) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun z => W.outCollar (Manifold.halfLineMk u, z)) p.pt
            p.vec :=
  top_framing T ha

/-- The mirror image of the 3-sphere. -/
def mirror : (BordismB.sphere 2).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier :=
  CGP.DecoratedCobordism.Sanity.sphereMirror 2

/-- What fails: the chart of the unknot read in a mirror is the chart of no graph, as it reverses
the orientation. -/
theorem not_exists_graph_mirror :
    ¬ ∃ T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)))
        (S' := DecoratedSurface.empty) (BordismB.sphere 2),
      T.nhd = univ ∧ ∀ h, T.chart h = mirror ∘ CGP.SphereUnknot.chart := by
  rintro ⟨T, hU, hT⟩
  refine CGP.DecoratedCobordism.Sanity.not_exists_cobordismGraph_sphereMirror (r := 2) ⟨
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Diagram.void rfl rfl
      nhd := T.nhd
      chart := T.chart
      isOpen_nhd := T.isOpen_nhd
      support_subset_nhd := fun x _ => hU ▸ mem_univ x
      contMDiffOn_chart := T.contMDiffOn_chart
      injOn_chart := T.injOn_chart
      preservesAt_chart := T.preservesAt_chart
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }, hU, hT⟩

/-- What fails: a chart of the 3-sphere that is only of class `C¹` is the chart of no graph. -/
theorem not_exists_graph_rough :
    ¬ ∃ T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)))
        (S' := DecoratedSurface.empty) (BordismB.sphere 2),
      T.nhd = univ ∧ ∀ h, T.chart h = CGP.SphereUnknot.roughChart := by
  rintro ⟨T, hU, hT⟩
  have h := T.contMDiffOn_chart (hU ▸ univ_nonempty)
  rw [hT, hU] at h
  exact CGP.SphereUnknot.not_contMDiff_roughChart (contMDiffOn_univ.1 h)

/-- What fails: a smooth map of space to the 3-sphere that winds round an axis, with invertible
differentials and the right orientation, is the chart of no graph: strands apart in the drawing are
to be apart in the bordism. -/
theorem not_exists_graph_winding :
    ¬ ∃ T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)))
        (S' := DecoratedSurface.empty) (BordismB.sphere 2),
      T.nhd = univ ∧ ∀ h, T.chart h = CGP.SphereUnknot.windingMap := by
  rintro ⟨T, hU, hT⟩
  have h := T.injOn_chart (hU ▸ univ_nonempty)
  rw [hT, hU] at h
  exact CGP.SphereUnknot.not_injective_windingMap (injOn_univ.1 h)

/-- The cylinder over the sphere is admissible without a graph, at `r = 2`. -/
theorem exists_sphereCylinder_typical (n : ℤ) :
    ∃ (S : DecoratedSurface (WeightModuleB 2)) (M : DecoratedCobordism S S),
      Nonempty M.toBordismB.carrier ∧ M.graph.figure = (∅, ∅) ∧ M.weight = n ∧
        M.IsAdmissible :=
  exists_sphereCylinder n

/-- The ball as a cobordism from the sphere to the empty surface is admissible without a graph,
at `r = 2`: only components away from the incoming end need a ribbon. -/
theorem exists_coBall_typical (n : ℤ) :
    ∃ (S : DecoratedSurface (WeightModuleB 2))
      (M : DecoratedCobordism S DecoratedSurface.empty),
      Nonempty M.toBordismB.carrier ∧ M.graph.figure = (∅, ∅) ∧ M.weight = n ∧
        M.IsAdmissible := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  let S : DecoratedSurface (WeightModuleB 2) :=
    ⟨CGP.extendedSphere, ∅, Set.finite_empty, Set.injOn_empty _⟩
  let M : DecoratedCobordism S DecoratedSurface.empty := ⟨B.W.reverse, void rfl rfl _, n⟩
  have hc : ConnectedSpace M.toBordismB.carrier := B.connectedSpace
  have : Nonempty S.surface.carrier :=
    inferInstanceAs (Nonempty (ClosedOrientedManifold.sphere 2).carrier)
  exact ⟨S, M, inferInstance, figure_void rfl rfl _, rfl, isAdmissible_of_connected M⟩

/-- The ball out of the empty surface is not admissible without a ribbon: only the incoming end
excuses a component. -/
theorem exists_ball_not_isAdmissible_typical (n : ℤ) :
    ∃ (S : DecoratedSurface (WeightModuleB 2))
      (M : DecoratedCobordism DecoratedSurface.empty S),
      Nonempty S.surface.carrier ∧ ConnectedSpace M.toBordismB.carrier ∧
        M.graph.figure = (∅, ∅) ∧ M.weight = n ∧ ¬ M.IsAdmissible := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  let S : DecoratedSurface (WeightModuleB 2) :=
    ⟨CGP.extendedSphere, ∅, Set.finite_empty, Set.injOn_empty _⟩
  let M : DecoratedCobordism DecoratedSurface.empty S := ⟨B.W, void rfl rfl _, n⟩
  obtain ⟨y⟩ : Nonempty S.surface.carrier :=
    inferInstanceAs (Nonempty (ClosedOrientedManifold.sphere 2).carrier)
  refine ⟨S, M, ⟨y⟩, B.connectedSpace, figure_void rfl rfl _, rfl, fun h => ?_⟩
  obtain ⟨h', -⟩ := h (M.toBordismB.outEnd y) (by
    rw [range_eq_empty]
    exact Set.disjoint_empty _)
  exact Set.not_nonempty_empty h'

/-- An incoming end excuses its own component only: beside the cylinder over the sphere, a 3-sphere
without a graph spoils admissibility. -/
theorem exists_cylinder_union_not_isAdmissible_typical (n : ℤ) :
    ∃ (S S' : DecoratedSurface (WeightModuleB 2)) (M : DecoratedCobordism S S'),
      Nonempty S.surface.carrier ∧ M.graph.figure = (∅, ∅) ∧ M.weight = n ∧ ¬ M.IsAdmissible := by
  let S₀ : DecoratedSurface (WeightModuleB 2) :=
    ⟨CGP.extendedSphere, ∅, Set.finite_empty, Set.injOn_empty _⟩
  let S := S₀.sum DecoratedSurface.empty
  have hS : S.marks = ∅ := Set.union_empty_iff.2 ⟨Set.image_empty _, Set.image_empty _⟩
  let W : BordismB S.surface S.surface := (BordismB.cylinder S₀.surface).sum sphereThree
  obtain ⟨y⟩ : Nonempty S₀.surface.carrier :=
    inferInstanceAs (Nonempty (ClosedOrientedManifold.sphere 2).carrier)
  refine ⟨S, S, ⟨W, void hS hS W, n⟩, ⟨Sum.inl y⟩, figure_void hS hS W, rfl, fun h => ?_⟩
  let b : (sphereThree (C := WeightModuleB 2)).carrier := CGP.SphereUnknot.chart 0
  obtain ⟨h', -⟩ := h (Sum.inr b) (Set.disjoint_left.2 fun z hz => by
    rintro ⟨e | e, rfl⟩
    · obtain ⟨w, hw⟩ := isClopen_range_inr.connectedComponent_subset (mem_range_self b) hz
      exact Sum.inr_ne_inl hw
    · exact e.elim)
  exact Set.not_nonempty_empty h'

/-- Every component needs its own ribbon: beside the unknot of `V_0`, a 3-sphere without a graph
spoils admissibility. -/
theorem exists_union_not_isAdmissible_typical (n : ℤ) :
    ∃ G : CobordismGraph
        (S := (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).sum
          DecoratedSurface.empty)
        (S' := (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2)).sum
          DecoratedSurface.empty)
        ((sphereThree (C := WeightModuleB 2)).sum (sphereThree (C := WeightModuleB 2))),
      (fun z => z.2.2.2) '' G.figure.1 = {typicalModule 2 0} ∧
        ¬ DecoratedCobordism.IsAdmissible ⟨_, G, n⟩ := by
  let M := unknot (typicalModule 2 0) true n
  let N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (WeightModuleB 2))
    DecoratedSurface.empty := ⟨sphereThree, void rfl rfl _, n⟩
  let G := M.graph.juxtapose N.graph (δ := 1 / 8) ⟨by norm_num, le_rfl⟩
  have hfig : G.figure.1 = (M.graph.figure.map
      (Sum.inl : _ → (M.toBordismB.sum N.toBordismB).carrier)).1 := by
    refine (M.graph.figure_juxtapose_fst N.graph _).trans ?_
    have h0 : (N.graph.figure.map
        (Sum.inr : _ → (M.toBordismB.sum N.toBordismB).carrier)).1 = ∅ := by
      rw [show N.graph.figure = (∅, ∅) from figure_void rfl rfl _]
      exact Set.image_empty _
    rw [h0, Set.union_empty]
  refine ⟨G, ?_, fun h => ?_⟩
  · refine Eq.trans ?_ (colours_unknot (typicalModule 2 0) true n)
    refine (congrArg (Set.image _) hfig).trans ?_
    exact (Set.image_image _ _ _).trans rfl
  let b : N.toBordismB.carrier := CGP.SphereUnknot.chart 0
  obtain ⟨h', ρ, s, hs, hmem, -⟩ := h (Sum.inr b) (by
    rw [Set.disjoint_right]
    rintro _ ⟨e, rfl⟩
    rcases e with e | e <;> exact e.elim)
  obtain ⟨y, hy⟩ : G.chart h' (G.diagram.strand ρ s) ∈
      range (Sum.inr : N.toBordismB.carrier → M.toBordismB.carrier ⊕ N.toBordismB.carrier) :=
    isClopen_range_inr.connectedComponent_subset (mem_range_self b) hmem
  have hc : G.diagram.strand ρ s ∈ openCube :=
    G.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => by
      cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ (⨆ h, Figure.image (𝓡∂ (2 + 1)) (G.chart h)
      ({z ∈ G.diagram.figure.1 | z.1 ∈ openCube}, G.diagram.figure.2)).1,
      z.1 = G.chart h' (G.diagram.strand ρ s) := by
    rw [Prod.fst_iSup, Set.iSup_eq_iUnion]
    refine ⟨_, mem_iUnion.2 ⟨h', _, ⟨⟨ρ, s, Ioo_subset_Icc_self hs, 1, one_pos, 1, one_pos, 0,
      rfl⟩, hc⟩, rfl⟩, rfl⟩
  replace hz : z ∈ G.figure.1 := hz
  rw [hfig] at hz
  obtain ⟨w, -, rfl⟩ := hz
  exact Sum.inl_ne_inr (hzy.trans hy.symm)

/-- The chart is defined on a neighbourhood of the drawing in the open cube. -/
theorem nhd_mem_nhdsSet_typical {S S' : DecoratedSurface (WeightModuleB 2)}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W) :
    T.nhd ∈ 𝓝ˢ (T.diagram.support ∩ openCube) :=
  T.isOpen_nhd.mem_nhdsSet.2 T.support_subset_nhd

/-- A product end reaches its mark: the point on the boundary is a limit of the ribbon. -/
theorem mem_closure_of_isProductEnd_typical {F : ClosedOrientedManifold 2} {X : Type}
    [TopologicalSpace X] {c : EuclideanHalfSpace 1 × F.carrier → X} (hc : Continuous c)
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB 2 × Bool} {p : MarkedPoint (WeightModuleB 2) F}
    (h : IsProductEnd c N φ top a p) :
    c (Manifold.halfLineMk 0, p.pt) ∈ closure (φ '' (N ∩ {q | (q.1, q.2.1) = a.1})) := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, hg, -, hprod⟩ := h
  have htend : Tendsto (fun u : ℝ => c (Manifold.halfLineMk u, p.pt)) (𝓝[>] 0)
      (𝓝 (c (Manifold.halfLineMk 0, p.pt))) :=
    ((hc.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
  obtain ⟨h1, h2⟩ := hprod a.1 haU u hu
  exact ⟨(a.1.1, a.1.2, k u), ⟨h1, rfl⟩, by rw [h2, hg]⟩

end Unrolled

section Relation

open AlgebraicTopology DecoratedCobordism

/-- Maps carry the empty graph to the empty graph. -/
theorem map_figure_plain (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W W' : BordismB S.surface S'.surface) (n n' : ℤ) 
    {g : (plain hS hS' W n).toBordismB.carrier → (plain hS hS' W' n').toBordismB.carrier} :
    (plain hS hS' W n).graph.figure.map g = (plain hS hS' W' n').graph.figure := by
  refine Eq.trans ?_ (CobordismGraph.figure_withoutRibbons hS hS' W').symm
  rw [show (plain hS hS' W n).graph.figure = _ from
    CobordismGraph.figure_withoutRibbons hS hS' W]
  exact Prod.ext (image_empty _) (image_empty _)

/-- **The collars are harmless**: cobordisms without ribbons are diffeomorphic exactly when the
weights agree and an orientation-preserving diffeomorphism respects the parametrisations of the
two ends, whatever the collars are. -/
theorem isDiffeomorphic_plain_iff (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W W' : BordismB S.surface S'.surface) (n n' : ℤ) :
    (plain hS hS' W n).IsDiffeomorphic (plain hS hS' W' n') ↔
      n = n' ∧ ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ ∧ (∀ x, ψ (W.inEnd x) = W'.inEnd x) ∧
          ∀ y, ψ (W.outEnd y) = W'.outEnd y := by
  constructor
  · rintro ⟨ψ, hψ, -, hn⟩
    exact ⟨hn, ψ, hψ.1, hψ.apply_inEnd, hψ.apply_outEnd⟩
  · rintro ⟨rfl, ψ, hψ, hin, hout⟩
    obtain ⟨θ, hθ⟩ := BordismB.equiv_of_boundary ψ hψ hin hout
    exact ⟨θ, hθ, map_figure_plain hS hS' W W' n n, rfl⟩

/-- Two different triples are diffeomorphic: the rotated unknot and the round one, in the same
3-sphere. -/
theorem isDiffeomorphic_rotated_typical (d : Bool) (n : ℤ) :
    (roundUnknot (QuantumGroup.UnrolledSl2.typicalModule 2 0) d n).IsDiffeomorphic
        (rotatedUnknot (QuantumGroup.UnrolledSl2.typicalModule 2 0) d n) ∧
      (rotatedUnknot (QuantumGroup.UnrolledSl2.typicalModule 2 0) d n).graph.figure ≠
        (roundUnknot (QuantumGroup.UnrolledSl2.typicalModule 2 0) d n).graph.figure :=
  ⟨isDiffeomorphic_rotatedUnknot _ _ _, figure_rotatedUnknot_ne _ _ _⟩

/-- What fails: the cylinder of the Dehn twist of the torus, its incoming end read through the
twist, is not diffeomorphic to the straight cylinder, although their manifolds are. -/
theorem not_isDiffeomorphic_dehnTwist
    (L : Submodule ℝ (singularCohomologyB ℝ (BordismB.flatTorus).carrier ℝ 1))
    (hL : BordismB.flatTorus.IsLagrangianB L) :
    ¬ (plain (S := DecoratedSurface.ofExtended (C := C) ⟨BordismB.flatTorus, L, hL⟩)
        (S' := DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩) rfl rfl
        ((BordismB.cylinder BordismB.flatTorus).relabelIn Manifold.FlatTorus.dehnTwist
          Manifold.FlatTorus.preserves_dehnTwist) 0).IsDiffeomorphic
      (plain rfl rfl (BordismB.cylinder BordismB.flatTorus) 0) := by
  rintro ⟨θ, ⟨hθ, ⟨ε, hε, hin⟩, δ, hδ, hout⟩, -, -⟩
  obtain ⟨ho, ρ, hρ, hin₁, hout₁⟩ := CGP.isCylinderMap_cylinder BordismB.flatTorus
  have h : (plain (S := DecoratedSurface.ofExtended (C := C) ⟨BordismB.flatTorus, L, hL⟩)
      (S' := DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩) rfl rfl
      ((BordismB.cylinder BordismB.flatTorus).relabelIn Manifold.FlatTorus.dehnTwist
        Manifold.FlatTorus.preserves_dehnTwist) 0).IsMappingCylinder (Diffeomorph.refl _ _ _) := by
    refine ⟨θ.trans (cylinderDiffeomorph BordismB.flatTorus), ⟨hθ.diffeomorph_trans ho,
      min ρ (min ε δ), lt_min hρ (lt_min hε hδ), fun p hp => ?_, fun p hp => ?_⟩, ?_, rfl⟩
    · have e := hin p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      change ((cylinderDiffeomorph BordismB.flatTorus (θ _)).1 : ℝ) = _ ∧
        (cylinderDiffeomorph BordismB.flatTorus (θ _)).2 = _
      rw [e]
      exact hin₁ p (hp.trans_le (min_le_left _ _))
    · have e := hout p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      change ((cylinderDiffeomorph BordismB.flatTorus (θ _)).1 : ℝ) = _ ∧
        (cylinderDiffeomorph BordismB.flatTorus (θ _)).2 = _
      rw [e]
      exact hout₁ p (hp.trans_le (min_le_left _ _))
    · refine (CobordismGraph.figure_withoutRibbons rfl rfl _).trans (Prod.ext ?_ rfl)
      refine (eq_empty_of_forall_notMem ?_).symm
      rintro z ⟨p, hp, -⟩
      exact hp
  have hh := singularCohomologyB.map_eq_of_homotopic (R := ℝ) (A := ℝ) 1
    ((isMappingCylinder_plainRelabel (C := C)
      (S := DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩)
      (S' := DecoratedSurface.ofExtended ⟨BordismB.flatTorus, L, hL⟩) rfl rfl _
      Manifold.FlatTorus.preserves_dehnTwist).homotopic h)
  have e := (Manifold.FlatTorus.map_dehnTwist_windingClassOne ℝ).symm.trans
    ((LinearMap.congr_fun hh (Manifold.FlatTorus.windingClassOne ℝ)).trans
      (LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) _))
  replace e : Manifold.FlatTorus.windingClassOne ℝ + Manifold.FlatTorus.windingClassTwo ℝ =
      Manifold.FlatTorus.windingClassOne ℝ := e
  rw [add_eq_left] at e
  exact Manifold.FlatTorus.windingClassTwo_ne_zero ℝ e

/-- Decorated cobordisms compose, through the marked points of the middle surface, and have
disjoint unions. -/
theorem exists_composite_and_union {S'' T T' : DecoratedSurface C} (M : DecoratedCobordism S S')
    (N : DecoratedCobordism S' S'') (N' : DecoratedCobordism T T') :
    (∃ X, M.IsGluing N X) ∧
      ∃ U : DecoratedCobordism (S.sum T) (S'.sum T'), M.IsDisjointUnion N' U :=
  ⟨exists_isGluing M N, (exists_isDisjointUnion M N').imp fun _ h => h.2⟩

/-- In a disjoint union the points of the graph are the images of those of the two pieces, with
their framings carried by the inclusions and their colours unchanged. -/
theorem exists_union_figure (M : DecoratedCobordism S S') (N : DecoratedCobordism S S') :
    ∃ G : CobordismGraph (S := S.sum S) (S' := S'.sum S') (M.toBordismB.sum N.toBordismB),
      G.figure.1 = (M.graph.figure.map Sum.inl).1 ∪ (N.graph.figure.map Sum.inr).1 :=
  ⟨M.graph.juxtapose N.graph (δ := 1 / 8) ⟨by norm_num, le_rfl⟩,
    M.graph.figure_juxtapose_fst N.graph _⟩

/-- Diffeomorphism is wider than equality: two different triples are diffeomorphic. -/
theorem exists_isDiffeomorphic_ne :
    ∃ M M' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface
        (QuantumGroup.UnrolledSl2.WeightModuleB 2)) DecoratedSurface.empty,
      M.IsDiffeomorphic M' ∧ M ≠ M' := by
  refine ⟨_, _, (isDiffeomorphic_rotated_typical true 0).1, fun e => ?_⟩
  obtain ⟨-, h⟩ : _ ∧ HEq (roundUnknot (QuantumGroup.UnrolledSl2.typicalModule 2 0) true 0).graph
      (rotatedUnknot (QuantumGroup.UnrolledSl2.typicalModule 2 0) true 0).graph :=
    ⟨congrArg DecoratedCobordism.toBordismB e, by rw [e]⟩
  exact (isDiffeomorphic_rotated_typical true 0).2 (congrArg CobordismGraph.figure (eq_of_heq h)).symm

/-- The incoming parametrisation matters: a diffeomorphism of the manifolds that respects the
outgoing collar, the graph and the weight does not make two cobordisms diffeomorphic. -/
theorem exists_not_isDiffeomorphic_outCollar :
    ∃ (S : DecoratedSurface (QuantumGroup.UnrolledSl2.WeightModuleB 2))
      (M M' : DecoratedCobordism S S)
      (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier),
      M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ ∧
        (∃ ε > (0 : ℝ), ∀ p, p.1.1 0 < ε →
          ψ (M.toBordismB.outCollar p) = M'.toBordismB.outCollar p) ∧
        M.graph.figure.map ψ = M'.graph.figure ∧ M.weight = M'.weight ∧
        ¬ M.IsDiffeomorphic M' := by
  have hL := (CGP.lineTorus 2 (Manifold.FlatTorus.windingClassOne ℝ)
    (Manifold.FlatTorus.windingClassOne_ne_zero ℝ)).isLagrangian
  refine ⟨DecoratedSurface.ofExtended ⟨BordismB.flatTorus, _, hL⟩, plain rfl rfl ((BordismB.cylinder BordismB.flatTorus).relabelIn
      Manifold.FlatTorus.dehnTwist Manifold.FlatTorus.preserves_dehnTwist) 0,
    plain rfl rfl (BordismB.cylinder BordismB.flatTorus) 0, Diffeomorph.refl _ _ _,
    (BordismB.cylinder BordismB.flatTorus).orientation.preservesAt_id,
    ⟨1, one_pos, fun _ _ => rfl⟩, ?_, rfl, not_isDiffeomorphic_dehnTwist _ hL⟩
  exact map_figure_plain rfl rfl _ _ _ _

end Relation

end DGGPR.DecoratedCobordismTest

end
