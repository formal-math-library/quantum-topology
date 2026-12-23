/-
The clopen parts of a filling as fillings of the parts of the surface.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Parts
import Canon.DGGPR.Proofs.Universal.SurfaceIso
import Canon.Homfly.GraphBasis.Proofs.Manifold.GraphMaps
import Canon.Homfly.GraphBasis.Proofs.Manifold.PartDiagram
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# Parts of fillings

A clopen part of a filling is a filling of the part of the surface on its boundary, with the
pieces of the drawing of the graph that lie there.

## Main definitions

* `SkeinStructure.GraphBasis.SurfacePart S' S`: a decorated surface as a part of another one.
* `SkeinStructure.GraphBasis.partCobordism`: the part of a filling.

## Main results

* `SkeinStructure.GraphBasis.separates_sideSet`: a clopen set cuts the drawing of the graph.
* `SkeinStructure.GraphBasis.figure_partCobordism`, `image_support_partCobordism`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Filter Function
  TopologicalSpace

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

section Sides

variable {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
  (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (U : Set W.carrier)

/-- The points of the top face whose marked points are in a set. -/
def sideEnds : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  {a ∈ T.top.pts | ∃ p ∈ S.marks, ∃ h,
    IsProductEnd W.outCollar T.nhd (T.chart h) true a p ∧ W.outEnd p.pt ∈ U}

/-- The part of the top boundary of the drawing that goes to a set. -/
def sideBoundary : Boundary C where
  pts := sideEnds T U
  finite := T.top.finite.subset (sep_subset _ _)
  mem_openSquare a ha := T.top.mem_openSquare a ha.1
  framing_ne_zero a ha := T.top.framing_ne_zero a ha.1
  position_injective a ha b hb := T.top.position_injective a ha.1 b hb.1

/-- The points of space that go to a set: points of the open cube by the chart, points of the
top face as marked points. -/
def sideSet : Set (ℝ × ℝ × ℝ) :=
  {z | (z ∈ openCube ∧ ∀ h, T.chart h z ∈ U) ∨ ∃ a ∈ sideEnds T U, z = (a.1.1, a.1.2, level true)}

variable {T U}

/-- In the open cube the chart tells where a point goes. -/
theorem mem_sideSet_iff (h : T.nhd.Nonempty) {z : ℝ × ℝ × ℝ} (hz : z ∈ openCube) :
    z ∈ sideSet T U ↔ T.chart h z ∈ U := by
  refine ⟨?_, fun hm => Or.inl ⟨hz, fun _ => hm⟩⟩
  rintro (hm | ⟨a, -, rfl⟩)
  · exact hm.2 h
  · exact absurd hz.2.2 (by simp [level])

/-- All free ends are at the top face. -/
theorem top_eq_true_of_mem {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (if top then T.top else T.bottom).pts) : top = true := by
  cases top
  · obtain ⟨p, hp, -⟩ := T.bottom_end a (by simpa using ha)
    exact (Set.notMem_empty p hp).elim
  · rfl

variable (hU : IsClopen U)
include hU

/-- A coupon lies on one side. -/
theorem coupon_mem_of_mem {w : (unitSquare → W.carrier) × Arrow C}
    (hw : w ∈ T.figure.2) (q q' : unitSquare) (hq : w.1 q ∈ U) : w.1 q' ∈ U := by
  obtain ⟨h, w₀, ⟨c, rfl⟩, -, hs⟩ := (T.mem_figure_snd_iff w).1 hw
  have hc : ContinuousOn (T.chart h ∘ T.diagram.plaque c) unitSquare :=
    (T.contMDiffOn_chart h).continuousOn.comp (T.diagram.plaque_contDiff c).continuous.continuousOn
      fun q hq => T.support_subset_nhd
        ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩), T.diagram.plaque_mem_openCube c q hq⟩
  have hp := (isPreconnected_Icc.prod isPreconnected_Icc : _root_.IsPreconnected unitSquare).image
    _ hc
  have hm : ∀ q, w.1 q ∈ (T.chart h ∘ T.diagram.plaque c) '' unitSquare := fun q => by
    obtain ⟨r, hr⟩ := hs.range_eq.subset (mem_range_self (f := w.1) q)
    exact ⟨r.1, r.2, hr⟩
  exact hp.subset_isClopen hU ⟨_, hm q, hq⟩ (hm q')

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A collar line lies on one side. -/
theorem outCollar_mem_iff (t : EuclideanHalfSpace 1) (y : S.surface.carrier) :
    W.outCollar (t, y) ∈ U ↔ W.outEnd y ∈ U := by
  have hline : _root_.IsPreconnected
      (range fun s : ℝ => W.outCollar (Manifold.halfLineMk s, y)) :=
    isPreconnected_range (W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (Manifold.continuous_halfLineMk.prodMk continuous_const))
  have hm : W.outCollar (t, y) ∈ range fun s : ℝ => W.outCollar (Manifold.halfLineMk s, y) :=
    ⟨Manifold.halfLineCoord t, by
      show W.outCollar (Manifold.halfLineMk (Manifold.halfLineCoord t), y) = _
      rw [Manifold.halfLineMk_coord]⟩
  exact ⟨fun h => hline.subset_isClopen hU ⟨_, hm, h⟩ ⟨0, rfl⟩,
    fun h => hline.subset_isClopen hU ⟨_, ⟨0, rfl⟩, h⟩ hm⟩

omit hU in
/-- The middle of a ribbon is in the open cube. -/
theorem strand_half_mem (r : Fin T.diagram.graph.ribbons) :
    T.diagram.strand r 2⁻¹ ∈ T.diagram.support ∩ openCube :=
  ⟨Or.inl (mem_iUnion.2 ⟨r, _, ⟨by norm_num, by norm_num⟩, rfl⟩),
    T.diagram.strand_mem_openCube r _ ⟨by norm_num, by norm_num⟩ fun e _ he => by
      cases e <;> norm_num [level] at he⟩

/-- The inner points of a ribbon lie on one side. -/
theorem chart_strand_mem_iff (h : T.nhd.Nonempty) {r : Fin T.diagram.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hc : T.diagram.strand r s ∈ openCube) :
    T.chart h (T.diagram.strand r s) ∈ U ↔ T.chart h (T.diagram.strand r 2⁻¹) ∈ U := by
  let J := {t ∈ Icc (0 : ℝ) 1 | T.diagram.strand r t ∈ openCube}
  have hJ : _root_.IsPreconnected J := isPreconnected_Ioo.subset_closure
    (fun t ht => ⟨Ioo_subset_Icc_self ht, T.diagram.strand_mem_openCube r t
      (Ioo_subset_Icc_self ht) fun e _ he => by
        cases e <;> simp only [level] at he <;> simp [he] at ht⟩)
    (fun t ht => by rw [closure_Ioo zero_ne_one]; exact ht.1)
  have hi : _root_.IsPreconnected ((T.chart h ∘ T.diagram.strand r) '' J) :=
    hJ.image _ ((T.contMDiffOn_chart h).continuousOn.comp
      (T.diagram.strand_contDiff r).continuous.continuousOn fun t ht => T.support_subset_nhd
        ⟨Or.inl (mem_iUnion.2 ⟨r, t, ht.1, rfl⟩), ht.2⟩)
  have hm : T.chart h (T.diagram.strand r 2⁻¹) ∈ (T.chart h ∘ T.diagram.strand r) '' J :=
    ⟨2⁻¹, ⟨⟨by norm_num, by norm_num⟩, (strand_half_mem r).2⟩, rfl⟩
  exact ⟨fun hx => hi.subset_isClopen hU ⟨_, ⟨s, ⟨hs, hc⟩, rfl⟩, hx⟩ hm,
    fun hx => hi.subset_isClopen hU ⟨_, hm, hx⟩ ⟨s, ⟨hs, hc⟩, rfl⟩⟩

/-- A free ribbon lies on the side of the marked point at its end. -/
theorem chart_strand_half_mem_iff_of_isProductEnd (h : T.nhd.Nonempty)
    {b : Fin T.diagram.graph.ribbons × Bool} (hb : T.diagram.graph.IsFree b)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ T.top.pts)
    (he : T.diagram.strand b.1 (level b.2) = (a.1.1, a.1.2, level true))
    {p : MarkedPoint C S.surface} {h' : T.nhd.Nonempty}
    (hp : IsProductEnd W.outCollar T.nhd (T.chart h') true a p) :
    T.chart h (T.diagram.strand b.1 2⁻¹) ∈ U ↔ W.outEnd p.pt ∈ U := by
  obtain ⟨top, a', ha', -, -, hend, -, hnear⟩ := T.diagram.free_end b hb
  obtain rfl : top = true := top_eq_true_of_mem ha'
  obtain rfl : a' = a := T.top.position_injective a' (by simpa using ha') a ha (by
    have := hend.symm.trans he
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 this.2.1)
  obtain ⟨-, -, g, k, V, δ, -, haV, hδ, hk, hk01, hlim, hg, -, hprod⟩ := hp
  obtain ⟨η, hη, hkη⟩ := CGP.exists_eq_height_near_face hδ hk hk01 true hlim
  have : (𝓝[Ioo (0 : ℝ) 1] level b.2).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo zero_ne_one]
    cases b.2 <;> simp [level]
  have hz : ∀ᶠ t in 𝓝 (level b.2), 1 - η < (T.diagram.strand b.1 t).2.2 := by
    refine ((continuous_snd.comp (continuous_snd.comp
      (T.diagram.strand_contDiff b.1).continuous)).tendsto _).eventually_const_lt ?_
    show 1 - η < (T.diagram.strand b.1 (level b.2)).2.2
    rw [hend]
    simp only [level, if_true]
    linarith [hη.1]
  obtain ⟨t, ⟨hx, hy, -⟩, hzt, ht⟩ := ((hnear.filter_mono
    (nhdsWithin_mono _ Ioo_subset_Icc_self)).and
      ((hz.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hct : T.diagram.strand b.1 t ∈ openCube :=
    T.diagram.strand_mem_openCube b.1 t (Ioo_subset_Icc_self ht) fun e _ he => by
      cases e <;> simp only [level] at he <;> simp [he] at ht
  obtain ⟨v, hv, hkv⟩ := hkη (1 - (T.diagram.strand b.1 t).2.2)
    ⟨by linarith [hct.2.2], by linarith⟩
  have hpt : T.diagram.strand b.1 t = (a'.1.1, a'.1.2, k v) := by
    refine Prod.ext hx (Prod.ext hy ?_)
    show _ = k v
    rw [hkv]
    simp [level, outward]
  rw [← chart_strand_mem_iff hU h (Ioo_subset_Icc_self ht) hct, hpt, (hprod _ haV v hv).2,
    outCollar_mem_iff hU, hg]

/-- A ribbon lies on the side of its middle. -/
theorem strand_mem_sideSet_iff (r : Fin T.diagram.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    T.diagram.strand r s ∈ sideSet T U ↔ T.diagram.strand r 2⁻¹ ∈ sideSet T U := by
  have h : T.nhd.Nonempty := ⟨_, T.support_subset_nhd (strand_half_mem r)⟩
  rw [mem_sideSet_iff h (strand_half_mem r).2]
  by_cases hc : T.diagram.strand r s ∈ openCube
  · rw [mem_sideSet_iff h hc, chart_strand_mem_iff hU h hs hc]
  obtain ⟨e, he, rfl⟩ : ∃ e, T.diagram.graph.IsFree (r, e) ∧ s = level e := by
    by_contra hno
    exact hc (T.diagram.strand_mem_openCube r s hs fun e he hse => hno ⟨e, he, hse⟩)
  obtain ⟨top, a, ha, -, -, hend, -⟩ := T.diagram.free_end (r, e) he
  obtain rfl : top = true := top_eq_true_of_mem ha
  constructor
  · rintro (hm | ⟨a', ⟨ha', p, hp, h', hpr, hpU⟩, hz⟩)
    · exact absurd hm.1 hc
    · exact (chart_strand_half_mem_iff_of_isProductEnd hU h (b := (r, e)) he ha' hz hpr).2 hpU
  · intro hm
    obtain ⟨p, hp, h', hpr⟩ := T.top_end a (by simpa using ha)
    exact Or.inr ⟨a, ⟨by simpa using ha, p, hp, h', hpr,
      (chart_strand_half_mem_iff_of_isProductEnd hU h (b := (r, e)) he (by simpa using ha) hend
        hpr).1 hm⟩, hend⟩

/-- **The clopen set cuts the drawing.** -/
theorem separates_sideSet : T.diagram.Separates (sideSet T U) := by
  refine ⟨fun r s hs => (strand_mem_sideSet_iff hU r hs).trans
    (strand_mem_sideSet_iff hU r (left_mem_Icc.2 zero_le_one)).symm, fun c q hq => ?_⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hcube := T.diagram.plaque_mem_openCube c
  have h : T.nhd.Nonempty :=
    ⟨_, T.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩), hcube q hq⟩⟩
  rw [mem_sideSet_iff h (hcube q hq), mem_sideSet_iff h (hcube _ h0)]
  have hw : (T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c),
      Arrow.mk (T.diagram.colouring.coupon c)) ∈ T.figure.2 :=
    (T.mem_figure_snd_iff _).2 ⟨h, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
  exact ⟨coupon_mem_of_mem hU hw ⟨q, hq⟩ ⟨_, h0⟩,
    coupon_mem_of_mem hU hw ⟨_, h0⟩ ⟨q, hq⟩⟩

/-- The ribbons of a side end at its part of the top boundary. -/
theorem isEndsIn_sideSet :
    IsEndsIn T.diagram (sideSet T U) (Boundary.empty : Boundary C) (sideBoundary T U) := by
  refine ⟨fun top a ha => ?_, fun b hb hK top a ha he => ?_⟩
  · cases top
    · simp [Boundary.empty] at ha
    replace ha : a ∈ sideEnds T U := by simpa [sideBoundary] using ha
    obtain ⟨b, hb, he⟩ := T.diagram.boundary_covered true a (by simpa using ha.1)
    exact ⟨b, hb, ((separates_sideSet hU).1 b.1 (level b.2)
      (by cases b.2 <;> simp [level])).1 (Or.inr ⟨a, ha, he⟩), he⟩
  · obtain rfl : top = true := top_eq_true_of_mem ha
    have hm := ((separates_sideSet hU).1 b.1 (level b.2) (by cases b.2 <;> simp [level])).2 hK
    rw [he] at hm
    rcases hm with hm | ⟨a', ha', e⟩
    · exact absurd hm.1.2.2 (by simp [level])
    · simp only [Prod.mk.injEq] at e
      obtain rfl : a = a' := T.top.position_injective a (by simpa using ha) a' ha'.1
        (Prod.ext e.1 e.2.1)
      simpa [sideBoundary] using ha'

end Sides

/-- The decorated surface `S'` as a part of `S`: an embedding that preserves the orientation and
carries its marked points onto those of `S` in its range. -/
structure SurfacePart (S' S : DecoratedSurface C) where
  /-- The embedding. -/
  incl : S'.surface.carrier → S.surface.carrier
  /-- The marked points seen in the surface. -/
  mark : MarkedPoint C S'.surface → MarkedPoint C S.surface
  /-- The embedding is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ incl
  /-- The embedding is injective. -/
  injective : Function.Injective incl
  /-- The embedding keeps the orientation. -/
  preserves : S'.surface.orientation.Preserves S.surface.orientation incl
  /-- A marked point is seen at the image of its position. -/
  pt_mark : ∀ p, (mark p).pt = incl p.pt
  /-- A marked point keeps its sign. -/
  positive_mark : ∀ p, (mark p).positive = p.positive
  /-- A marked point keeps its colour. -/
  colour_mark : ∀ p, (mark p).colour = p.colour
  /-- A marked point is framed by the image of its framing. -/
  vec_mark : ∀ p, ((mark p).vec : EuclideanSpace ℝ (Fin 2)) =
    mfderiv (𝓡 2) (𝓡 2) incl p.pt p.vec
  /-- The marked points are those in the range. -/
  image_marks : mark '' S'.marks = {q ∈ S.marks | q.pt ∈ range incl}

variable {S' : DecoratedSurface C}

namespace SurfacePart

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A product end over the image of a marked point is one over the point itself. -/
theorem isProductEnd (P : SurfacePart S' S) {X : Type*}
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {N N' : Set (ℝ × ℝ × ℝ)}
    {φ φ' : ℝ × ℝ × ℝ → X} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C S'.surface}
    (h : IsProductEnd c N φ true a (P.mark p))
    (hN : ∀ z ∈ N, φ z ∈ range (fun q : EuclideanHalfSpace 1 × S'.surface.carrier =>
      c (q.1, P.incl q.2)) → z ∈ N' ∧ φ' z = φ z) :
    IsProductEnd (fun q => c (q.1, P.incl q.2)) N' φ' true a p := by
  obtain ⟨hc, hs, g, k, V, δ, hV, haV, hδ, hk, hk', hlim, hg, hdg, hφ⟩ := h
  have : Nonempty S'.surface.carrier := ⟨p.pt⟩
  rw [P.colour_mark] at hc
  rw [P.positive_mark] at hs
  rw [P.pt_mark] at hg
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
    by_contra hnd
    exact (P.mark p).vec_ne_zero
      (hdg.symm.trans (congrArg (fun L => L a.2.1) (mfderiv_zero_of_not_mdifferentiableAt hnd)))
  have hopen : IsOpen (range P.incl) := P.isLocalDiffeomorph.isOpen_range
  obtain ⟨V', hV', hV'o, haV'⟩ := mem_nhds_iff.1 <| inter_mem (hV.mem_nhds haV)
    (hgd.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by rw [hg]; exact mem_range_self _)))
  set g' : ℝ × ℝ → S'.surface.carrier := invFunOn P.incl univ ∘ g
  have hgg : ∀ q ∈ V', P.incl (g' q) = g q := fun q hq => by
    obtain ⟨y, hy⟩ := (hV' hq).2
    exact invFunOn_eq ⟨y, mem_univ _, hy⟩
  have hpt : g' a.1 = p.pt := P.injective ((hgg _ haV').trans hg)
  refine ⟨hc, hs, g', k, V', δ, hV'o, haV', hδ, hk, hk', hlim, hpt, ?_, fun q hq u hu => ?_⟩
  · have hl := Manifold.isLocalDiffeomorphAt_invFunOn (S := univ) isOpen_univ
      P.injective.injOn (mem_univ p.pt) (P.isLocalDiffeomorph _)
    have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g' a.1 := by
      refine MDifferentiableAt.comp _ ?_ hgd
      rw [hg]
      exact hl.mdifferentiableAt (by simp)
    have e := (show P.incl ∘ g' =ᶠ[𝓝 a.1] g from
      eventually_of_mem (hV'o.mem_nhds haV') hgg).mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2)
    rw [mfderiv_comp a.1 ((P.isLocalDiffeomorph _).mdifferentiableAt (by simp)) hd'] at e
    refine ((P.isLocalDiffeomorph p.pt).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    show mfderiv (𝓡 2) (𝓡 2) P.incl p.pt (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g' a.1 a.2.1) =
      mfderiv (𝓡 2) (𝓡 2) P.incl p.pt p.vec
    rw [← P.vec_mark, ← hdg, ← hpt]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L a.2.1) e
  · obtain ⟨hm, e⟩ := hφ q (hV' hq).1 u hu
    rw [← hgg q hq] at e
    obtain ⟨hm', e'⟩ := hN _ hm ⟨(Manifold.halfLineMk u, g' q), e.symm⟩
    exact ⟨hm', e'.trans e⟩

end SurfacePart

variable (M : DecoratedCobordism DecoratedSurface.empty S) (U : Opens M.toBordismB.carrier)
  (hU : IsClosed (U : Set M.toBordismB.carrier)) (P : SurfacePart S' S)
  (hP : M.toBordismB.outEnd ⁻¹' U = range P.incl)
include hU hP

/-- The collar over the part lies in the part. -/
theorem outCollar_incl_mem (q : EuclideanHalfSpace 1 × S'.surface.carrier) :
    M.toBordismB.outCollar (q.1, P.incl q.2) ∈ U :=
  (outCollar_mem_iff (U := (U : Set M.toBordismB.carrier)) ⟨hU, U.isOpen⟩ _ _).2
    (hP.ge (mem_range_self q.2))

/-- The manifold of a clopen part of a filling. -/
@[reducible]
def partBordism : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S'.surface :=
  have : IsEmpty (EuclideanHalfSpace 1 ×
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) := Prod.isEmpty_right
  have hi : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (Prod.map id P.incl : EuclideanHalfSpace 1 × S'.surface.carrier →
        EuclideanHalfSpace 1 × S.surface.carrier) := fun q =>
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1).prodMap
      (P.isLocalDiffeomorph q.2)
  have hl : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ fun q =>
      (⟨M.toBordismB.outCollar (q.1, P.incl q.2), outCollar_incl_mem M U hU P hP q⟩ : U) :=
    fun q => Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U _)
      ((hi q).comp _ _ (M.toBordismB.isLocalDiffeomorph_outCollar _))
      (Continuous.subtype_mk (M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        hi.contMDiff.continuous) _).continuousAt
  { carrier := U
    compactSpace := isCompact_iff_compactSpace.1 hU.isCompact
    orientation := M.toBordismB.orientation.restrictOpens U
    inCollar := isEmptyElim
    outCollar := fun q =>
      ⟨M.toBordismB.outCollar (q.1, P.incl q.2), outCollar_incl_mem M U hU P hP q⟩
    isLocalDiffeomorph_inCollar := isEmptyElim
    injective_inCollar := isEmptyElim
    preserves_inCollar := isEmptyElim
    isLocalDiffeomorph_outCollar := hl
    injective_outCollar := fun q q' h => by
      have h' := M.toBordismB.injective_outCollar (congrArg Subtype.val h)
      exact Prod.ext (congrArg Prod.fst h' :) (P.injective (congrArg Prod.snd h' :))
    reverses_outCollar := fun q => by
      have hd : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
          (Prod.map id P.incl : EuclideanHalfSpace 1 × S'.surface.carrier →
            EuclideanHalfSpace 1 × S.surface.carrier) :=
        mdifferentiable_id.prodMap (P.isLocalDiffeomorph.mdifferentiable (by simp))
      have h1 : (BordismB.halfLine.prod S'.surface.orientation).PreservesAt
          (-M.toBordismB.orientation) (M.toBordismB.outCollar ∘ Prod.map id P.incl) q :=
        Manifold.Orientation.PreservesAt.comp (M.toBordismB.reverses_outCollar _)
          (Manifold.Orientation.Preserves.prodMap (fun t => BordismB.halfLine.preservesAt_id t)
            P.preserves mdifferentiable_id (P.isLocalDiffeomorph.mdifferentiable (by simp)) q)
          (M.toBordismB.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _) (hd q)
      refine Manifold.Orientation.PreservesAt.of_comp_left
        ((-M.toBordismB.orientation).restrictOpens_preserves U _) h1
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _) ?_
      exact (hl q).mdifferentiableAt (by simp)
    disjoint_range := disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p
    boundary_eq := by
      rw [ModelWithCorners.boundary_open, M.toBordismB.boundary_eq]
      simp only [image_eq_empty.2 (eq_empty_of_isEmpty _), empty_union]
      ext x
      constructor
      · rintro ⟨⟨t, y⟩, ht, e⟩
        have hy : M.toBordismB.outEnd y ∈ (U : Set M.toBordismB.carrier) :=
          (outCollar_mem_iff (U := (U : Set M.toBordismB.carrier)) ⟨hU, U.isOpen⟩ t y).1
            (e ▸ x.2)
        obtain ⟨y', rfl⟩ := hP.le hy
        exact ⟨(t, y'), ht, Subtype.ext e⟩
      · rintro ⟨⟨t, y⟩, ht, rfl⟩
        exact ⟨(t, P.incl y), ht, rfl⟩ }

/-- The chart of the part. -/
def partChart (h₀ : (M.graph.nhd ∩ {z | ∀ h, M.graph.chart h z ∈ U}).Nonempty)
    (z : ℝ × ℝ × ℝ) : U :=
  haveI : Decidable (M.graph.chart ⟨_, h₀.some_mem.1⟩ z ∈ U) := Classical.propDecidable _
  if hz : M.graph.chart ⟨_, h₀.some_mem.1⟩ z ∈ U then ⟨_, hz⟩
  else ⟨_, h₀.some_mem.2 ⟨_, h₀.some_mem.1⟩⟩

omit hU hP in
/-- The chart of the part is the chart of the filling. -/
theorem val_partChart {h₀ : (M.graph.nhd ∩ {z | ∀ h, M.graph.chart h z ∈ U}).Nonempty}
    {z : ℝ × ℝ × ℝ} (h : M.graph.nhd.Nonempty) (hz : M.graph.chart h z ∈ U) :
    (partChart M U h₀ z : M.toBordismB.carrier) = M.graph.chart h z := by
  rw [partChart, dif_pos hz]

omit hU hP in
/-- Near a point that goes to the part the chart of the part is the chart. -/
theorem eventuallyEq_partChart {h₀ : (M.graph.nhd ∩ {z | ∀ h, M.graph.chart h z ∈ U}).Nonempty}
    (h : M.graph.nhd.Nonempty) {z : ℝ × ℝ × ℝ} (hz : z ∈ M.graph.nhd)
    (hzU : M.graph.chart h z ∈ U) :
    Subtype.val ∘ partChart M U h₀ =ᶠ[𝓝 z] M.graph.chart h :=
  eventually_of_mem (((M.graph.contMDiffOn_chart h).continuousOn.continuousAt
    (M.graph.isOpen_nhd.mem_nhds hz)).preimage_mem_nhds (U.isOpen.mem_nhds hzU))
    fun _ hw => val_partChart M U h hw

omit hU hP in
/-- The chart of the part is smooth. -/
theorem contMDiffAt_partChart {h₀ : (M.graph.nhd ∩ {z | ∀ h, M.graph.chart h z ∈ U}).Nonempty}
    {z : ℝ × ℝ × ℝ} (hz : z ∈ M.graph.nhd ∩ {z | ∀ h, M.graph.chart h z ∈ U}) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (partChart M U h₀) z := by
  have h : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun w => (partChart M U h₀ w : M.toBordismB.carrier)) z :=
    ((M.graph.contMDiffOn_chart ⟨z, hz.1⟩).contMDiffAt (M.graph.isOpen_nhd.mem_nhds hz.1))
      |>.congr_of_eventuallyEq (eventuallyEq_partChart M U _ hz.1 (hz.2 _))
  rw [contMDiffAt_iff_target] at h ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.1, h.2⟩

/-- The product ends of the graph over the part are product ends of the part. -/
theorem exists_isProductEnd_part {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {p : MarkedPoint C S'.surface} {h : M.graph.nhd.Nonempty}
    (hpr : IsProductEnd M.toBordismB.outCollar M.graph.nhd (M.graph.chart h) true a (P.mark p)) :
    ∃ h₀, IsProductEnd (partBordism M U hU P hP).outCollar
      (M.graph.nhd ∩ {z | ∀ h, M.graph.chart h z ∈ U}) (partChart M U h₀) true a p := by
  have h' := P.isProductEnd hpr (N' := M.graph.nhd ∩ {z | ∀ h, M.graph.chart h z ∈ U})
    (φ' := M.graph.chart h) fun z hz ⟨q, hq⟩ =>
      ⟨⟨hz, fun _ => hq ▸ outCollar_incl_mem M U hU P hP q⟩, rfl⟩
  obtain ⟨hc, hs, g, k, V, δ, hV, haV, hδ, hk, hk', hlim, hg, hdg, hφ⟩ := h'
  have hne : (M.graph.nhd ∩ {z | ∀ h, M.graph.chart h z ∈ U}).Nonempty :=
    ⟨_, (hφ _ haV (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).1⟩
  refine ⟨hne, hc, hs, g, k, V, δ, hV, haV, hδ, hk, hk', hlim, hg, hdg, fun q hq u hu => ?_⟩
  exact ⟨(hφ q hq u hu).1, Subtype.ext ((val_partChart M U h ((hφ q hq u hu).1.2 h)).trans
    (hφ q hq u hu).2)⟩

/-- **The part of a filling over a part of its surface**, with the weight `n`. -/
@[reducible]
def partCobordism (n : ℤ) : DecoratedCobordism DecoratedSurface.empty S' where
  toBordismB := partBordism M U hU P hP
  weight := n
  graph :=
    { bottom := Boundary.empty
      top := sideBoundary M.graph U
      diagram := partDiagram M.graph.diagram
        (separates_sideSet (T := M.graph) (U := (U : Set M.toBordismB.carrier)) ⟨hU, U.isOpen⟩)
        (isEndsIn_sideSet (T := M.graph) (U := (U : Set M.toBordismB.carrier)) ⟨hU, U.isOpen⟩)
      nhd := M.graph.nhd ∩ {z | ∀ h, M.graph.chart h z ∈ U}
      chart := partChart M U
      isOpen_nhd := isOpen_iff_mem_nhds.2 fun z hz => by
        filter_upwards [M.graph.isOpen_nhd.mem_nhds hz.1,
          ((M.graph.contMDiffOn_chart ⟨z, hz.1⟩).continuousOn.continuousAt
            (M.graph.isOpen_nhd.mem_nhds hz.1)).preimage_mem_nhds
              (U.isOpen.mem_nhds (hz.2 _))] with w hw hw'
        exact ⟨hw, fun _ => hw'⟩
      support_subset_nhd := fun z hz => by
        obtain ⟨hz', hK⟩ := support_partDiagram_subset _ _ hz.1
        exact ⟨M.graph.support_subset_nhd ⟨hz', hz.2⟩, fun h => (mem_sideSet_iff h hz.2).1 hK⟩
      contMDiffOn_chart := fun _ z hz => (contMDiffAt_partChart M U hz).contMDiffWithinAt
      injOn_chart := fun h₀ z hz w hw e => M.graph.injOn_chart ⟨z, hz.1⟩ hz.1 hw.1
        ((val_partChart M U (h₀ := h₀) _ (hz.2 _)).symm.trans
          ((congrArg Subtype.val e).trans (val_partChart M U (h₀ := h₀) _ (hw.2 _))))
      preservesAt_chart := fun _ z hz =>
        Manifold.Orientation.PreservesAt.of_comp_left
          (M.toBordismB.orientation.restrictOpens_preserves U _)
          ((M.graph.preservesAt_chart ⟨z, hz.1⟩ z hz.1).congr_of_eventuallyEq
            (eventuallyEq_partChart M U _ hz.1 (hz.2 _)).symm)
          ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
          ((contMDiffAt_partChart M U hz).mdifferentiableAt (by simp))
      bottom_end := fun a ha => ha.elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => by
        obtain ⟨-, q, hq, h, hpr, hqU⟩ := ha
        obtain ⟨p, hp, rfl⟩ := P.image_marks.ge ⟨hq, hP.le hqU⟩
        exact ⟨p, hp, exists_isProductEnd_part M U hU P hP hpr⟩
      marks_top := fun p hp => by
        obtain ⟨hq, hqr⟩ := P.image_marks.le ⟨p, hp, rfl⟩
        obtain ⟨a, ha, h, hpr⟩ := M.graph.marks_top _ hq
        exact ⟨a, ⟨ha, _, hq, h, hpr, hP.ge hqr⟩, exists_isProductEnd_part M U hU P hP hpr⟩ }

/-- **The figure of the part** is that of the filling there. -/
theorem figure_partCobordism (n : ℤ) :
    (partCobordism M U hU P hP n).graph.figure.map (Subtype.val : U → M.toBordismB.carrier) =
      M.graph.figure.part U :=
  figure_map_eq_part (partCobordism M U hU P hP n).graph M.graph
    (fun h _ hz => mem_sideSet_iff h hz.2)
    (figure_partDiagram (separates_sideSet (T := M.graph) ⟨hU, U.isOpen⟩)
      (isEndsIn_sideSet (T := M.graph) ⟨hU, U.isOpen⟩))
    (fun _ _ _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    fun _ h _ hz => eventuallyEq_partChart M U h hz.1 (hz.2 h)

omit hU hP in
/-- The points of a graph in a filling: those of its figure and the marked points. -/
theorem support_eq_of_filling {R : DecoratedSurface C}
    (N : DecoratedCobordism DecoratedSurface.empty R) :
    N.graph.support = (Sigma.fst '' N.graph.figure.1 ∪ ⋃ w ∈ N.graph.figure.2, range w.1) ∪
      N.toBordismB.outEnd '' (MarkedPoint.pt '' R.marks) := by
  rw [CobordismGraph.support, N.graph.iUnion_chart_image_support_eq,
    eq_empty_of_isEmpty (MarkedPoint.pt '' (DecoratedSurface.empty : DecoratedSurface C).marks)]
  simp only [image_empty, union_empty]

/-- **The points of the part** are those of the filling there. -/
theorem image_support_partCobordism (n : ℤ) :
    (Subtype.val : U → M.toBordismB.carrier) '' (partCobordism M U hU P hP n).graph.support =
      M.graph.support ∩ U := by
  have hfig := figure_partCobordism M U hU P hP n
  rw [support_eq_of_filling, support_eq_of_filling]
  have h₁ : (Subtype.val : U → M.toBordismB.carrier) ''
      (Sigma.fst '' (partCobordism M U hU P hP n).graph.figure.1) =
      Sigma.fst '' (M.graph.figure.part U).1 := by
    rw [← hfig]
    simp only [BordismFigure.map, image_image]
  have h₂ : (Subtype.val : U → M.toBordismB.carrier) ''
      (⋃ w ∈ (partCobordism M U hU P hP n).graph.figure.2, range w.1) =
      ⋃ w ∈ (M.graph.figure.part U).2, range w.1 := by
    rw [← hfig, image_iUnion₂]
    simp only [BordismFigure.map, biUnion_image, range_comp]
  have h₃ : (Subtype.val : U → M.toBordismB.carrier) ''
      ((partCobordism M U hU P hP n).toBordismB.outEnd '' (MarkedPoint.pt '' S'.marks)) =
      M.toBordismB.outEnd '' (MarkedPoint.pt '' S.marks) ∩ U := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨_, ⟨_, (P.image_marks.le ⟨p, hp, rfl⟩).1, P.pt_mark p⟩, rfl⟩, Subtype.coe_prop _⟩
    · rintro ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hxU⟩
      obtain ⟨p, hp, rfl⟩ := P.image_marks.ge ⟨hq, hP.le hxU⟩
      exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, congrArg M.toBordismB.outEnd (P.pt_mark p).symm⟩
  rw [image_union, image_union, h₁, h₂, h₃, union_inter_distrib_right, union_inter_distrib_right]
  congr 2
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
    · rintro ⟨⟨z, hz, rfl⟩, hxU⟩
      exact ⟨z, ⟨hz, hxU⟩, rfl⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
      exact ⟨mem_iUnion₂.2 ⟨w, hw.1, q, rfl⟩, hw.2 q⟩
    · rintro ⟨hx, hxU⟩
      obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨w, ⟨hw, fun q' => coupon_mem_of_mem
        (T := M.graph) (U := (U : Set M.toBordismB.carrier)) ⟨hU, U.isOpen⟩ hw q q' hxU⟩, q, rfl⟩

end SkeinStructure.GraphBasis

end
