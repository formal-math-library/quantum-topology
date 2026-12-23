/-
Moving the drawing of a graph in the cube, and the room about a graph for moving.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.Skein.CubeChart
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Neighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Slab.Squeeze

/-!
# Moving drawings, and room for moving

A diffeomorphism of space supported in the open cube away from the coupons moves the drawing of a
graph without changing the graph.  The open cube without the coupons is connected, and so is each
component of the interior of the bordism without the images of the coupons.

## Main definitions

* `DGGPR.CobordismGraph.move`: the moved drawing.

## Main results

* `DGGPR.CobordismGraph.figure_move`, `DGGPR.CobordismGraph.support_move`.
* `DGGPR.CobordismGraph.exists_interior_domain`, `DGGPR.isPreconnected_cube_sdiff_plaques`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter Function
  Manifold
open Knot (coords3)
open Skein (ofCoords3)

noncomputable section

universe v u

namespace DGGPR

/-- A map which fixes the points outside a set and is injective carries the set into itself. -/
theorem mem_of_eq_off {X : Type*} {h : X → X} (hinj : Injective h) {K : Set X}
    (hfix : ∀ x ∉ K, h x = x) {x : X} (hx : x ∈ K) : h x ∈ K := by
  by_contra hn
  exact hn (by rwa [hinj (hfix _ hn)])

/-- A diffeomorphism which preserves orientation and fixes what is outside a compact set of
interior points is an equivalence of bordisms. -/
theorem isBordismEquiv_of_eq_off {M N : ClosedOrientedManifold 2} {W : BordismB M N}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : W.orientation.Preserves W.orientation ψ) {K : Set W.carrier} (hK : IsCompact K)
    (hKi : K ⊆ (𝓡∂ (2 + 1)).interior W.carrier) (hfix : ∀ x ∉ K, ψ x = x) :
    CGP.IsBordismEquiv W W ψ := by
  have key : ∀ {F : ClosedOrientedManifold 2} (c : EuclideanHalfSpace 1 × F.carrier → W.carrier),
      Continuous c → (∀ y, c (halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary W.carrier) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × F.carrier, p.1.1 0 < ε → c p ∉ K := by
    intro F c hc hb
    have h : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set F.carrier), c (halfLineMk u, y) ∉ K := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      refine (show Continuous fun q : ℝ × F.carrier => c (halfLineMk q.1, q.2) from
        hc.comp ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)).continuousAt
        |>.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds fun hy => ?_)
      have hint := hKi hy
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint (hb y)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
    refine ⟨ε, hε, fun p hp => ?_⟩
    have hu : halfLineCoord p.1 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (halfLineCoord_nonneg _)]
      exact hp
    have := hball hu p.2 (mem_univ _)
    rwa [halfLineMk_coord] at this
  obtain ⟨ε, hε, hin⟩ := key W.inCollar W.isLocalDiffeomorph_inCollar.contMDiff.continuous
    fun y => W.boundary_eq.symm ▸ Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  obtain ⟨ε', hε', hout⟩ := key W.outCollar W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    fun y => W.boundary_eq.symm ▸ Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  exact ⟨hψ, ⟨ε, hε, fun p hp => hfix _ (hin p hp)⟩, ⟨ε', hε', fun p hp => hfix _ (hout p hp)⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

namespace CobordismGraph

/-- A diffeomorphism of space which moves only points of a compact part of the open cube without
coupons and preserves orientation. -/
structure IsDrawingMove (T : CobordismGraph (S := S) (S' := S') W)
    (h : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (K : Set (ℝ × ℝ × ℝ)) : Prop where
  isCompact : IsCompact K
  subset_openCube : K ⊆ openCube
  plaque_notMem : ∀ c, ∀ q ∈ unitSquare, T.diagram.plaque c q ∉ K
  eq_off : ∀ x ∉ K, h x = x
  preserves : ∀ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), o.Preserves o h

variable {T : CobordismGraph (S := S) (S' := S') W}
  {h : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)} {K : Set (ℝ × ℝ × ℝ)}

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem symm_eq_off (hfix : ∀ x ∉ K, h x = x) : ∀ x ∉ K, h.symm x = x := fun x hx => by
  conv_lhs => rw [← hfix x hx, h.symm_apply_apply]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem injective_fderiv_diffeomorph (x : ℝ × ℝ × ℝ) : Injective (fderiv ℝ h x) := by
  have hh := ((h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  rwa [← mfderiv_eq_fderiv]

theorem IsDrawingMove.mem_openCube (hm : T.IsDrawingMove h K) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ openCube) : h x ∈ openCube ∧ h.symm x ∈ openCube := by
  refine ⟨?_, ?_⟩ <;> by_cases hxK : x ∈ K
  · exact hm.subset_openCube (mem_of_eq_off h.injective hm.eq_off hxK)
  · rwa [hm.eq_off x hxK]
  · exact hm.subset_openCube (mem_of_eq_off h.symm.injective (symm_eq_off hm.eq_off) hxK)
  · rwa [symm_eq_off hm.eq_off x hxK]

theorem IsDrawingMove.fderiv_plaque (hm : T.IsDrawingMove h K) (c : Fin T.diagram.graph.coupons)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ h (T.diagram.plaque c q) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have e : (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[𝓝 (T.diagram.plaque c q)] id :=
    eventually_of_mem (hm.isCompact.isClosed.isOpen_compl.mem_nhds (hm.plaque_notMem c q hq))
      fun x hx => hm.eq_off x hx
  rw [e.fderiv_eq, fderiv_id]

theorem IsDrawingMove.eventually_face (hm : T.IsDrawingMove h K) (p : ℝ × ℝ) (top : Bool) :
    ∀ᶠ x in 𝓝 ((p.1, p.2, level top) : ℝ × ℝ × ℝ), x ∉ K := by
  refine hm.isCompact.isClosed.isOpen_compl.mem_nhds fun hK => ?_
  have := (hm.subset_openCube hK).2
  cases top <;> simp [level] at this

/-- The drawing moved by a diffeomorphism of space. -/
def moveDiagram (T : CobordismGraph (S := S) (S' := S') W) (hm : T.IsDrawingMove h K) :
    Diagram T.bottom T.top :=
  T.diagram.mapSpace h.contMDiff.contDiff h.injective.injOn (fun _ _ hq => (hm.mem_openCube hq).1)
    (fun top a _ => (hm.eventually_face a.1 top).mono fun x hx => hm.eq_off x hx)
    (fun r s hs => by
      rw [LinearIndependent.pair_iff]
      intro a b e
      rw [← map_smul, ← map_smul, ← map_add] at e
      exact LinearIndependent.pair_iff.1 (T.diagram.framing_independent r s hs) a b
        (injective_fderiv_diffeomorph (h := h) (T.diagram.strand r s)
          (e.trans (map_zero _).symm)))
    (fun c q hq => by simp [hm.fderiv_plaque c hq, det3])
    (fun c q hq => by
      rw [hm.fderiv_plaque c hq]
      exact T.diagram.plaque_upward c q hq)

/-- The graph with the moved drawing. -/
def move (T : CobordismGraph (S := S) (S' := S') W) (hm : T.IsDrawingMove h K) :
    CobordismGraph (S := S) (S' := S') W where
  bottom := T.bottom
  top := T.top
  diagram := T.moveDiagram hm
  nhd := h.symm ⁻¹' T.nhd
  chart hne := T.chart ⟨_, hne.some_mem⟩ ∘ h.symm
  isOpen_nhd := T.isOpen_nhd.preimage h.symm.continuous
  support_subset_nhd := by
    rintro x ⟨hx, hc⟩
    refine T.support_subset_nhd ⟨?_, (hm.mem_openCube hc).2⟩
    rcases hx with hx | hx
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
      show h.symm (h (T.diagram.strand r s)) ∈ _
      rw [h.symm_apply_apply]
      exact T.diagram.strand_mem_support r hs
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      show h.symm (h (T.diagram.plaque c q)) ∈ _
      rw [h.symm_apply_apply]
      exact T.diagram.plaque_mem_support c hq
  contMDiffOn_chart hne :=
    (T.contMDiffOn_chart _).comp h.symm.contMDiff.contMDiffOn fun _ hx => hx
  injOn_chart hne := (T.injOn_chart _).comp h.symm.injective.injOn fun _ hx => hx
  preservesAt_chart hne x hx :=
    (T.preservesAt_chart _ _ hx).comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 ((hm.preserves _).of_inverse
        h.apply_symm_apply (h.contMDiff.mdifferentiable (by simp))
        (h.symm.contMDiff.mdifferentiable (by simp))) x)
      (T.mdifferentiableAt_chart _ hx) (h.symm.contMDiff.mdifferentiable (by simp) x)
  bottom_end a ha := by
    obtain ⟨p, hp, _, hend⟩ := T.bottom_end a ha
    exact ⟨p, hp, endMove hm hend⟩
  marks_bottom p hp := by
    obtain ⟨a, ha, _, hend⟩ := T.marks_bottom p hp
    exact ⟨a, ha, endMove hm hend⟩
  top_end a ha := by
    obtain ⟨p, hp, _, hend⟩ := T.top_end a ha
    exact ⟨p, hp, endMove hm hend⟩
  marks_top p hp := by
    obtain ⟨a, ha, _, hend⟩ := T.marks_top p hp
    exact ⟨a, ha, endMove hm hend⟩
where
  endMove {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
      {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
      (hm : T.IsDrawingMove h K) {hne : T.nhd.Nonempty}
      (hend : IsProductEnd c T.nhd (T.chart hne) top a p) :
      ∃ hne' : (h.symm ⁻¹' T.nhd).Nonempty, IsProductEnd c (h.symm ⁻¹' T.nhd)
        (T.chart ⟨_, hne'.some_mem⟩ ∘ h.symm) top a p := by
    refine ⟨⟨h hne.some, by
      show h.symm (h hne.some) ∈ T.nhd
      rw [h.symm_apply_apply]
      exact hne.some_mem⟩, ?_⟩
    obtain ⟨hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hg, hdg, hq⟩ := hend
    obtain ⟨m, hm0, hKm⟩ : ∃ m > (0 : ℝ), ∀ x ∈ K, m ≤ |x.2.2 - level top| := by
      rcases K.eq_empty_or_nonempty with rfl | hne'
      · exact ⟨1, one_pos, by simp⟩
      obtain ⟨x₀, hx₀, hmin⟩ := hm.isCompact.exists_isMinOn hne'
        (f := fun x : ℝ × ℝ × ℝ => |x.2.2 - level top|) (by fun_prop)
      refine ⟨_, abs_pos.2 (sub_ne_zero.2 ?_), fun x hx => hmin hx⟩
      have := (hm.subset_openCube hx₀).2
      cases top
      exacts [this.1.ne', this.2.ne]
    obtain ⟨δ', hδ', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (hlim (Metric.ball_mem_nhds _ hm0))
    refine ⟨hc, hs, g, k, U, min δ δ', hU, haU, lt_min hδ hδ',
      hk.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
      fun u hu => hk01 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, hlim, hg, hdg,
      fun q hqU u hu => ?_⟩
    have h1 := hq q hqU u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
    have hK : (q.1, q.2, k u) ∉ K := fun hmem => by
      have h2 : k u ∈ Metric.ball (level top) m := hsub ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩
      rw [Metric.mem_ball, Real.dist_eq] at h2
      exact h2.not_ge (hKm _ hmem)
    have e := symm_eq_off hm.eq_off _ hK
    exact ⟨by rw [mem_preimage, e]; exact h1.1, by rw [comp_apply, e]; exact h1.2⟩

/-- Moving the drawing does not change the figure. -/
theorem figure_move (hm : T.IsDrawingMove h K) : (T.move hm).figure = T.figure := by
  have hpush : ∀ (hne : T.nhd.Nonempty) (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
      w.1 ∈ T.nhd → pushPoint (T.chart hne ∘ h.symm)
        (h w.1, fderiv ℝ h w.1 w.2.1, fderiv ℝ h w.1 w.2.2.1, w.2.2.2) =
        pushPoint (T.chart hne) w := by
    intro hne w hw
    have hd := fderiv_comp w.1 (h.symm.contMDiff.contDiff.differentiable (by simp) (h w.1))
      (h.contMDiff.contDiff.differentiable (by simp) w.1)
    rw [show (⇑h.symm ∘ ⇑h) = id from funext h.symm_apply_apply, fderiv_id] at hd
    have hv : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart hne ∘ h.symm) (h w.1)
        (fderiv ℝ h w.1 v) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart hne) w.1 v := by
      intro v
      rw [mfderiv_comp (h w.1)
        (by rw [h.symm_apply_apply]; exact T.mdifferentiableAt_chart hne hw)
        (h.symm.contMDiff.mdifferentiable (by simp) _), mfderiv_eq_fderiv, h.symm_apply_apply]
      exact congrArg _ (DFunLike.congr_fun hd v).symm
    exact figurePoint_ext (by simp) (hv _) (hv _) _
  have hfig : (T.moveDiagram hm).figure = T.diagram.figure.map h := T.diagram.figure_mapSpace ..
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_)
  · rw [(T.move hm).mem_figure_fst_iff, T.mem_figure_fst_iff]
    constructor
    · rintro ⟨hne, z', hz', hc, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (congrArg Prod.fst hfig).le hz'
      have hwc : w.1 ∈ openCube := by simpa using (hm.mem_openCube hc).2
      exact ⟨_, w, hw, hwc, (hpush _ w (T.support_subset_nhd
        ⟨T.diagram.fst_mem_support_of_mem_figure hw, hwc⟩)).symm⟩
    · rintro ⟨hne, w, hw, hwc, rfl⟩
      have hwN := T.support_subset_nhd ⟨T.diagram.fst_mem_support_of_mem_figure hw, hwc⟩
      exact ⟨⟨h w.1, by show h.symm (h w.1) ∈ T.nhd; rwa [h.symm_apply_apply]⟩, _,
        (congrArg Prod.fst hfig).ge ⟨w, hw, rfl⟩, (hm.mem_openCube hwc).1, hpush hne w hwN⟩
  · rw [(T.move hm).mem_figure_snd_iff, T.mem_figure_snd_iff]
    have hp : ∀ c (q : unitSquare) (hne : T.nhd.Nonempty),
        (T.chart hne ∘ h.symm) (h (T.diagram.plaque c q.1)) =
          T.chart hne (T.diagram.plaque c q.1) := fun c q hne => by simp
    constructor
    · rintro ⟨hne, w, hw, e, hs⟩
      obtain ⟨w₀, ⟨c, rfl⟩, rfl⟩ := (congrArg Prod.snd hfig).le hw
      refine ⟨⟨_, hne.some_mem⟩, _, ⟨c, rfl⟩, e, ?_⟩
      convert hs using 1
      exact funext fun q => (hp c q _).symm
    · rintro ⟨hne, w, ⟨c, rfl⟩, e, hs⟩
      refine ⟨⟨h hne.some, by
        show h.symm (h hne.some) ∈ T.nhd
        rw [h.symm_apply_apply]
        exact hne.some_mem⟩, _, (congrArg Prod.snd hfig).ge ⟨_, ⟨c, rfl⟩, rfl⟩, e, ?_⟩
      convert hs using 1
      exact funext fun q => hp c q _

/-- Moving the drawing does not change the points of the graph. -/
theorem support_move (hm : T.IsDrawingMove h K) : (T.move hm).support = T.support := by
  rw [CobordismGraph.support, CobordismGraph.support,
    (T.move hm).iUnion_chart_image_support_eq, T.iUnion_chart_image_support_eq, figure_move]

/-- A component of the interior without the images of the coupons is open and connected. -/
theorem exists_interior_domain (T : CobordismGraph (S := S) (S' := S') W)
    (hne : T.nhd.Nonempty) {x : W.carrier} (hx : x ∈ (𝓡∂ (2 + 1)).interior W.carrier) :
    ∃ V : Set W.carrier, IsOpen V ∧ IsPreconnected V ∧ V ⊆ (𝓡∂ (2 + 1)).interior W.carrier ∧
      (∀ c, ∀ q ∈ unitSquare, T.chart hne (T.diagram.plaque c q) ∉ V) ∧
      ∀ y ∈ (𝓡∂ (2 + 1)).interior W.carrier, y ∈ connectedComponent x →
        (∀ c, ∀ q ∈ unitSquare, T.chart hne (T.diagram.plaque c q) ≠ y) → y ∈ V := by
  obtain ⟨N, _, _, _, _, ι, hι, he, hr⟩ := Canon.exists_interiorManifold_of_equiv
    (𝓡∂ (2 + 1)) W.carrier (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  have : SecondCountableTopology (EuclideanHalfSpace (2 + 1)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (2 + 1)) W.carrier
  have : SecondCountableTopology N := he.toIsEmbedding.secondCountableTopology
  have : LocallyCompactSpace N :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : Nonempty N := ⟨(hr.symm ▸ hx : x ∈ range ι).choose⟩
  have hback : ∀ {y : W.carrier}, y ∈ (𝓡∂ (2 + 1)).interior W.carrier → ι (invFun ι y) = y :=
    fun hy => invFun_eq (show _ ∈ range ι by rwa [hr])
  have hint : ∀ p ∈ T.nhd, T.chart hne p ∈ (𝓡∂ (2 + 1)).interior W.carrier := fun p hp =>
    MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv (T.mdifferentiableAt_chart hne hp)
      (T.bijective_mfderiv_chart hne hp).surjective BoundarylessManifold.isInteriorPoint
  -- the coupons, continued to maps of the plane
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hN : ∀ c, ∃ r : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ r ∧ (∀ q ∈ unitSquare, r q = q) ∧
      (∀ q ∈ unitSquare, fderiv ℝ r q = ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∧
      ∀ q, T.diagram.plaque c (r q) ∈ T.nhd := by
    intro c
    obtain ⟨δ, hδ, hsub⟩ := hsq.exists_cthickening_subset_open
      (T.isOpen_nhd.preimage (T.diagram.plaque_contDiff c).continuous) fun q hq =>
        T.support_subset_nhd ⟨T.diagram.plaque_mem_support c hq,
          T.diagram.plaque_mem_openCube c q hq⟩
    obtain ⟨β, hβs, hβ, hβ1, hβ0, -⟩ := Canon.exists_plateau (a' := -δ) (a := -(δ / 2))
      (b := 1 + δ / 2) (b' := 1 + δ) (by linarith) (by linarith)
    have hb : ∀ t, |β t * t - projIcc (0 : ℝ) 1 zero_le_one (β t * t)| ≤ δ := fun t => by
      rcases le_total (β t * t) 0 with h0 | h0
      · rw [projIcc_of_le_left _ h0, sub_zero, abs_of_nonpos h0]
        by_cases ht : t ≤ -δ ∨ 1 + δ ≤ t
        · simp [hβ0 t ht, hδ.le]
        · simp only [not_or, not_le] at ht
          nlinarith [(hβ t).1, (hβ t).2, ht.1]
      rcases le_total (β t * t) 1 with h1 | h1
      · rw [projIcc_of_mem _ ⟨h0, h1⟩, sub_self, abs_zero]
        exact hδ.le
      · rw [projIcc_of_right_le _ h1, abs_of_nonneg (by linarith)]
        by_cases ht : t ≤ -δ ∨ 1 + δ ≤ t
        · simp [hβ0 t ht] at h1 ⊢
          linarith
        · simp only [not_or, not_le] at ht
          nlinarith [(hβ t).1, (hβ t).2, ht.2]
    have hrs : ContDiff ℝ ∞ fun q : ℝ × ℝ => (β q.1 * q.1, β q.2 * q.2) := by fun_prop
    have hid : ∀ q ∈ unitSquare, (fun q : ℝ × ℝ => (β q.1 * q.1, β q.2 * q.2)) =ᶠ[𝓝 q] id := by
      rintro q ⟨h1, h2⟩
      filter_upwards [prod_mem_nhds
        (Icc_mem_nhds (show -(δ / 2) < q.1 by linarith [h1.1])
          (show q.1 < 1 + δ / 2 by linarith [h1.2]))
        (Icc_mem_nhds (show -(δ / 2) < q.2 by linarith [h2.1])
          (show q.2 < 1 + δ / 2 by linarith [h2.2]))]
        with y hy
      simp [hβ1 _ hy.1, hβ1 _ hy.2]
    refine ⟨_, hrs, fun q hq => (hid q hq).self_of_nhds,
      fun q hq => by rw [(hid q hq).fderiv_eq, fderiv_id], fun q => hsub ?_⟩
    refine Metric.mem_cthickening_of_dist_le _
      ((projIcc (0 : ℝ) 1 zero_le_one (β q.1 * q.1) : ℝ),
        (projIcc (0 : ℝ) 1 zero_le_one (β q.2 * q.2) : ℝ)) δ _
      ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hb _) (hb _)
  choose r hrs hrid hrd hrN using hN
  set g : Fin T.diagram.graph.coupons → ℝ × ℝ → W.carrier := fun c q =>
    T.chart hne (T.diagram.plaque c (r c q))
  set f : Fin T.diagram.graph.coupons → ℝ × ℝ → N := fun c q => invFun ι (g c q) with hf
  have hfg : ∀ c q, ι (f c q) = g c q := fun c q => hback (hint _ (hrN c q))
  have hgs : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (g c) := fun c q =>
    ((T.contMDiffOn_chart hne).contMDiffAt (T.isOpen_nhd.mem_nhds (hrN c q))).comp q
      (((T.diagram.plaque_contDiff c).comp (hrs c)).contMDiff.contMDiffAt)
  have hfs : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (f c) := fun c =>
    Canon.contMDiff_of_comp_isOpenEmbedding hι he
      (by rw [show ι ∘ f c = g c from funext (hfg c)]; exact hgs c)
  have hgeq : ∀ c, ∀ q ∈ unitSquare, g c q = T.chart hne (T.diagram.plaque c q) := fun c q hq => by
    simp only [g, hrid c q hq]
  have himm : ∀ c, ∀ q ∈ unitSquare, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (f c) q) := by
    intro c q hq v w e
    have hκ : HasFDerivAt (T.diagram.plaque c ∘ r c) (fderiv ℝ (T.diagram.plaque c) q) q := by
      have h2 : HasFDerivAt (T.diagram.plaque c) (fderiv ℝ (T.diagram.plaque c) q) (r c q) := by
        rw [hrid c q hq]
        exact ((T.diagram.plaque_contDiff c).differentiable (by simp) q).hasFDerivAt
      have h3 := h2.comp q ((hrs c).differentiable (by simp) q).hasFDerivAt
      rwa [hrd c q hq, ContinuousLinearMap.comp_id] at h3
    have hcomp := mfderiv_comp q (hι.mdifferentiable (by simp) (f c q))
      ((hfs c).mdifferentiableAt (by simp))
    rw [show ι ∘ f c = T.chart hne ∘ (T.diagram.plaque c ∘ r c) from funext (hfg c),
      mfderiv_comp q (T.mdifferentiableAt_chart hne (hrN c q))
        hκ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hκ.fderiv] at hcomp
    refine T.diagram.plaque_immersion c q hq
      ((T.bijective_mfderiv_chart hne (hrN c q)).1 ?_)
    exact (DFunLike.congr_fun hcomp v).trans ((congrArg _ e).trans
      (DFunLike.congr_fun hcomp w).symm)
  set U := connectedComponent (invFun ι x)
  have hinter : IsPreconnected (U \ ⋃ c, f c '' unitSquare ∩ U) := by
    classical
    set I := {c : Fin T.diagram.graph.coupons // f c '' unitSquare ⊆ U}
    have hsubU : ∀ c, (f c '' unitSquare ∩ U).Nonempty → f c '' unitSquare ⊆ U := by
      rintro c ⟨y, hy, hyU⟩
      refine (((isPreconnected_Icc.prod isPreconnected_Icc).image _
        (hfs c).continuous.continuousOn).subset_connectedComponent hy).trans ?_
      exact (connectedComponent_eq hyU).ge
    have h := Canon.isPreconnected_diff_pieces (f := fun i : I => f i.1)
      (c := fun _ => ((1 / 2 : ℝ), (1 / 2 : ℝ))) (fun i => hfs i.1) (fun _ => hsq)
      (fun _ => (convex_Icc _ _).prod (convex_Icc _ _))
      (fun _ => by
        refine mem_interior_iff_mem_nhds.2 (prod_mem_nhds ?_ ?_) <;>
          exact Icc_mem_nhds (by norm_num) (by norm_num))
      (fun i p hp => himm i.1 p hp)
      (fun p hp q hq e => by
        have e' := congrArg ι e
        simp only [hfg, hgeq _ _ hp, hgeq _ _ hq] at e'
        obtain ⟨h1, h2⟩ := T.diagram.plaque_injective _ _ _ _ hp hq
          (T.injOn_chart hne (T.support_subset_nhd ⟨T.diagram.plaque_mem_support _ hp,
              T.diagram.plaque_mem_openCube _ _ hp⟩)
            (T.support_subset_nhd ⟨T.diagram.plaque_mem_support _ hq,
              T.diagram.plaque_mem_openCube _ _ hq⟩) e')
        exact Prod.ext (Subtype.ext h1) h2)
      isOpen_connectedComponent isPreconnected_connectedComponent fun i => i.2
    convert h using 2
    ext y
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨c, hy, hyU⟩
      exact ⟨⟨c, hsubU c ⟨y, hy, hyU⟩⟩, hy⟩
    · rintro ⟨i, hy⟩
      exact ⟨i.1, hy, i.2 hy⟩
  have hclosed : IsClosed (⋃ c, f c '' unitSquare) :=
    (isCompact_iUnion fun c => hsq.image (hfs c).continuous).isClosed
  refine ⟨ι '' (U \ ⋃ c, f c '' unitSquare), he.isOpenMap _
    (isOpen_connectedComponent.sdiff hclosed), ?_, ?_, ?_, ?_⟩
  · have e : U \ ⋃ c, f c '' unitSquare = U \ ⋃ c, f c '' unitSquare ∩ U := by
      ext y
      simp only [Set.mem_sdiff, mem_iUnion, mem_inter_iff, not_exists, not_and]
      exact ⟨fun h => ⟨h.1, fun c hc => absurd hc (h.2 c)⟩,
        fun h => ⟨h.1, fun c hc => h.2 c hc h.1⟩⟩
    rw [e]
    exact hinter.image _ he.continuous.continuousOn
  · rintro _ ⟨y, -, rfl⟩
    exact hr ▸ mem_range_self y
  · rintro c q hq ⟨y, ⟨-, hy⟩, e⟩
    refine hy (mem_iUnion.2 ⟨c, q, hq, he.injective ?_⟩)
    rw [hfg, hgeq c q hq, e]
  · intro y hy hyx hne'
    refine ⟨invFun ι y, ⟨?_, fun hmem => ?_⟩, hback hy⟩
    · have h1 := Canon.mem_connectedComponentIn_interior (J := 𝓡∂ (2 + 1)) hx hy hyx
      rw [← hr] at h1
      have h2 : connectedComponentIn (range ι) x ⊆ ι '' U := by
        have hS : connectedComponentIn (range ι) x ⊆ range ι := connectedComponentIn_subset _ _
        have hpre : IsPreconnected (ι ⁻¹' connectedComponentIn (range ι) x) := by
          rw [← he.toIsEmbedding.isInducing.isPreconnected_image,
            image_preimage_eq_of_subset hS]
          exact isPreconnected_connectedComponentIn
        intro z hz
        obtain ⟨w, rfl⟩ := hS hz
        have hxS : invFun ι x ∈ ι ⁻¹' connectedComponentIn (range ι) x := by
          rw [mem_preimage, hback hx]
          exact mem_connectedComponentIn (by rwa [hr])
        exact ⟨w, hpre.subset_connectedComponent hxS hz, rfl⟩
      obtain ⟨z, hz, rfl⟩ := h2 h1
      rwa [leftInverse_invFun he.injective z]
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hmem
      refine hne' c q hq ?_
      rw [← hgeq c q hq, ← hfg, e, hback hy]

end CobordismGraph

/-- The open cube without the coupons of a drawing is connected. -/
theorem isPreconnected_cube_sdiff_plaques {A B : Boundary C} (D : Diagram A B) :
    IsPreconnected (openCube \ ⋃ c, D.plaque c '' unitSquare) := by
  have hsub : ∀ c, (ofCoords3 ∘ D.plaque c) '' unitSquare ⊆ coords3 ⁻¹' openCube := by
    rintro c _ ⟨q, hq, rfl⟩
    show coords3 (ofCoords3 _) ∈ openCube
    rw [Skein.coords3_ofCoords3]
    exact D.plaque_mem_openCube c q hq
  have h := Canon.isPreconnected_diff_pieces (f := fun c => ofCoords3 ∘ D.plaque c)
    (c := fun _ => ((1 / 2 : ℝ), (1 / 2 : ℝ)))
    (fun c => (ofCoords3.contDiff.comp (D.plaque_contDiff c)).contMDiff)
    (fun _ => isCompact_Icc.prod isCompact_Icc)
    (fun _ => (convex_Icc _ _).prod (convex_Icc _ _))
    (fun _ => by
      refine mem_interior_iff_mem_nhds.2 (prod_mem_nhds ?_ ?_) <;>
        exact Icc_mem_nhds (by norm_num) (by norm_num))
    (fun c p hp => by
      have hd : HasFDerivAt (ofCoords3 ∘ D.plaque c) (ofCoords3.comp (fderiv ℝ (D.plaque c) p)) p :=
        ofCoords3.hasFDerivAt.comp p ((D.plaque_contDiff c).differentiable (by simp) p).hasFDerivAt
      rw [mfderiv_eq_fderiv, hd.fderiv]
      exact fun v w e => D.plaque_immersion c p hp
        (((Skein.coords3_ofCoords3 _).symm.trans (congrArg coords3 e)).trans
          (Skein.coords3_ofCoords3 _)))
    (fun p hp q hq e => by
      obtain ⟨h1, h2⟩ := D.plaque_injective _ _ _ _ hp hq
        (((Skein.coords3_ofCoords3 _).symm.trans (congrArg coords3 e)).trans
          (Skein.coords3_ofCoords3 _))
      exact Prod.ext h1 h2)
    (U := coords3 ⁻¹' openCube)
    (((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd) |>.preimage coords3.continuous)
    ((convex_openCube.linear_preimage coords3.toLinearMap).isPreconnected) hsub
  have := h.image coords3 coords3.continuous.continuousOn
  convert this using 1
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨ofCoords3 x, ⟨by simpa [Skein.coords3_ofCoords3] using hx, fun hm => hn ?_⟩,
      Skein.coords3_ofCoords3 x⟩
    obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨c, q, hq, ((Skein.coords3_ofCoords3 _).symm.trans
      (congrArg coords3 e)).trans (Skein.coords3_ofCoords3 _)⟩
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    refine ⟨hy, fun hm => hn ?_⟩
    obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨c, q, hq, by rw [Function.comp_apply, e, Skein.ofCoords3_coords3]⟩
where
  convex_openCube : Convex ℝ openCube := by
    have : openCube = Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      ext p
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    rw [this]
    exact (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))

end DGGPR

end
