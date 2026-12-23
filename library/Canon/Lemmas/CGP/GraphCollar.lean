/-
The graph of a decorated cobordism near its outgoing end.
-/
import Canon.CGP.Cylinder
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.CGP.CylinderFigure
import Canon.Lemmas.RibbonGraph.NearFace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The graph of a decorated cobordism near its outgoing end

The axioms of a ribbon graph in a bordism say that the ribbons end at the marked points, and
that the embedding is a product with the collar near these points.  By compactness the whole
graph meets a small part of the out-collar in the segments over the marked points of the
outgoing surface only, as vertical ribbons with the colours, directions and framings of these
points, and no coupon reaches there.

## Main results

* `CGP.CobordismGraph.exists_outCollar_part`: the points, the figure and the coupons of a
  ribbon graph in a small part of the out-collar.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP

section Collar

variable {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  {c : EuclideanHalfSpace 1 × F.carrier → X}

/-- The vertical segment of a collar over a point is smooth at every positive parameter. -/
theorem contMDiffAt_collar_segment (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    {u : ℝ} (hu : 0 < u) (x : F.carrier) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (fun s => c (halfLineMk s, x)) u := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ halfLineMk u := by
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hu] with s hs
    exact halfLineCoord_mk_of_nonneg (le_of_lt hs)
  exact hc.contMDiff.contMDiffAt.comp u (h1.prodMk contMDiffAt_const)

/-- A height function which tends to the height of a face takes every value near it. -/
theorem exists_eq_height_near_face {k : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hk : ContinuousOn k (Ioo 0 δ)) (hk01 : ∀ u ∈ Ioo (0 : ℝ) δ, k u ∈ Ioo (0 : ℝ) 1)
    (top : Bool) (hlim : Tendsto k (𝓝[>] 0) (𝓝 (level top))) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ h ∈ Ioo (0 : ℝ) η,
      ∃ u ∈ Ioo (0 : ℝ) δ, k u = level top - outward top * h := by
  have hu₁ : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  set η := outward top * (level top - k (δ / 2)) with hη
  have hη01 : η ∈ Ioc (0 : ℝ) 1 := by
    have := hk01 _ hu₁
    cases top <;> simp [hη, outward, level] <;> constructor <;> linarith [this.1, this.2]
  refine ⟨η, hη01, fun h hh => ?_⟩
  have hlim' : Tendsto (fun u => outward top * (level top - k u)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := level top)).sub hlim).const_mul (outward top)
  obtain ⟨u₂, hu₂h, hu₂⟩ := ((hlim'.eventually_lt_const hh.1).and
    (Ioo_mem_nhdsGT hu₁.1)).exists
  have hsub : Icc u₂ (δ / 2) ⊆ Ioo 0 δ := fun u hu =>
    ⟨hu₂.1.trans_le hu.1, hu.2.trans_lt hu₁.2⟩
  obtain ⟨u, hu, hku⟩ := intermediate_value_Ioo hu₂.2.le
    (((continuousOn_const.sub hk).const_smul (outward top)).mono hsub)
    (show h ∈ Ioo (outward top * (level top - k u₂)) η from ⟨hu₂h, hh.2⟩)
  refine ⟨u, hsub (Ioo_subset_Icc_self hu), ?_⟩
  have hku' : outward top * (level top - k u) = h := hku
  cases top <;> simp [outward, level] at hku' ⊢ <;> linarith

/-- **A product end on the top face.**  Near the face the image of the vertical segment over
the end is the segment of the collar over the marked point, run backwards, and the horizontal
framing vector of the end goes to minus the tangent vector of the marked point. -/
theorem IsProductEnd.exists_segment {r : ℕ}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hinj : Function.Injective c) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {φ : ℝ × ℝ × ℝ → X}
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z))
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ true a p) :
    ∃ η ∈ Ioc (0 : ℝ) 1, (∀ h ∈ Ioo (0 : ℝ) η, ∃ u > (0 : ℝ),
      φ (a.1.1, a.1.2, 1 - h) = c (halfLineMk u, p.pt) ∧
      (∃ b > (0 : ℝ),
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, 1 - h) (0, 0, 1) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
          -(b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => c (halfLineMk s, p.pt)) u 1)) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, 1 - h) (a.2.1.1, a.2.1.2, 0) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk u, x)) p.pt (-p.vec)) ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ h ∈ Ioo (0 : ℝ) η,
        φ (a.1.1, a.1.2, 1 - h) = c (halfLineMk u, p.pt) := by
  obtain ⟨-, -, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hg, hdg, hq⟩ := h
  obtain ⟨η, hη, hcov⟩ := exists_eq_height_near_face hδ hk hk01 true hlim
  have hcov' : ∀ s ∈ Ioo (1 - η) (1 : ℝ), ∃ u ∈ Ioo (0 : ℝ) δ, k u = s := by
    intro s hs
    obtain ⟨u, hu, hku⟩ := hcov (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨u, hu, hku.trans (by simp [level, outward])⟩
  have : Nonempty (EuclideanHalfSpace 1 × F.carrier) := ⟨(halfLineMk 0, p.pt)⟩
  -- the collar coordinate along the segment
  set κ : ℝ → ℝ := fun s => halfLineCoord (Function.invFun c (φ (a.1.1, a.1.2, s))).1 with hκ
  have hκk : ∀ u ∈ Ioo (0 : ℝ) δ, κ (k u) = u := by
    intro u hu
    simp only [hκ]
    rw [(hq a.1 haU u hu).2, Function.leftInverse_invFun hinj,
      halfLineCoord_mk_of_nonneg hu.1.le]
  have hseg : ∀ s ∈ Ioo (1 - η) (1 : ℝ), (a.1.1, a.1.2, s) ∈ N ∧ 0 < κ s ∧
      φ (a.1.1, a.1.2, s) = c (halfLineMk (κ s), p.pt) := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := hcov' s hs
    rw [hκk u hu]
    exact ⟨(hq a.1 haU u hu).1, hu.1, by rw [(hq a.1 haU u hu).2, hg]⟩
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ => ((a.1.1, a.1.2, t) : ℝ × ℝ × ℝ)) (0, 0, 1) s :=
    fun s => (hasDerivAt_const s a.1.1).prodMk ((hasDerivAt_const s a.1.2).prodMk (hasDerivAt_id s))
  have hφline : ∀ s ∈ Ioo (1 - η) (1 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞
      (fun t => φ (a.1.1, a.1.2, t)) s := by
    intro s hs
    have h1 : ContDiff ℝ ∞ fun t : ℝ => ((a.1.1, a.1.2, t) : ℝ × ℝ × ℝ) := by fun_prop
    exact (hφ.contMDiffAt (hN.mem_nhds (hseg s hs).1)).comp s h1.contMDiff.contMDiffAt
  have hκd : ∀ s ∈ Ioo (1 - η) (1 : ℝ), DifferentiableAt ℝ κ s := by
    intro s hs
    have hsm : ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (Function.invFun c)
        (φ (a.1.1, a.1.2, s)) := by
      obtain ⟨-, -, heq⟩ := hseg s hs
      rw [heq]
      set q : EuclideanHalfSpace 1 × F.carrier := (halfLineMk (κ s), p.pt)
      have hloc := hc q
      refine hloc.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
        with y hy
      have e := hloc.localInverse_right_inv hy
      conv_lhs => rw [← e]
      exact Function.leftInverse_invFun hinj _
    have h2 := contMDiff_halfLineCoord.contMDiffAt.comp s
      (contMDiff_fst.contMDiffAt.comp s (hsm.comp s (hφline s hs)))
    exact (h2.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hvel : ∀ s ∈ Ioo (1 - η) (1 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, s) (0, 0, 1) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      deriv κ s •
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => c (halfLineMk t, p.pt)) (κ s) 1 := by
    intro s hs
    obtain ⟨hmem, hpos, heq⟩ := hseg s hs
    have h1 := mfderiv_comp s ((hφ.contMDiffAt (hN.mem_nhds hmem)).mdifferentiableAt (by simp))
      ((hline s).differentiableAt.mdifferentiableAt)
    have h2 := mfderiv_comp s
      ((contMDiffAt_collar_segment hc hpos p.pt).mdifferentiableAt (by simp))
      (hκd s hs).mdifferentiableAt
    have he : (φ ∘ fun t : ℝ => ((a.1.1, a.1.2, t) : ℝ × ℝ × ℝ)) =ᶠ[𝓝 s]
        (fun t => c (halfLineMk t, p.pt)) ∘ κ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact (hseg t ht).2.2
    have h3 := he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_eq_fderiv, (hline s).hasFDerivAt.fderiv] at h1
    rw [mfderiv_eq_fderiv, (hκd s hs).hasDerivAt.hasFDerivAt.fderiv] at h2
    have e1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1)
      (h1.symm.trans (h3.trans h2))
    set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, s)
    set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => c (halfLineMk t, p.pt)) (κ s)
    have e2 : D (ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 1) : ℝ × ℝ × ℝ) 1) =
        L (ContinuousLinearMap.toSpanSingleton ℝ (deriv κ s) 1) := e1
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at e2
    show D (0, 0, 1) = deriv κ s • L 1
    rw [e2, ← map_smul, smul_eq_mul, mul_one]
  have hneg : ∀ s ∈ Ioo (1 - η) (1 : ℝ), deriv κ s < 0 := by
    refine (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo _ _)
      (fun s hs => (hκd s hs).hasDerivAt.hasDerivWithinAt) (m := 0)
      fun s hs h0 => ?_).resolve_right fun hpos => ?_
    · have hv := hvel s hs
      rw [h0, zero_smul] at hv
      have h1 : ((0, 0, 1) : ℝ × ℝ × ℝ) = 0 := hφd _ (hseg s hs).1 (hv.trans (map_zero _).symm)
      simp at h1
    · have hmono : StrictMonoOn κ (Ioo (1 - η) 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          (fun s hs => (hκd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
        rw [interior_Ioo] at hs
        exact hpos s hs
      have hs₀ : 1 - η / 2 ∈ Ioo (1 - η) (1 : ℝ) := ⟨by linarith [hη.1], by linarith [hη.1]⟩
      obtain ⟨u₀, hu₀, hku₀⟩ := hcov' _ hs₀
      have hlim1 : Tendsto k (𝓝[>] 0) (𝓝 1) := by simpa [level] using hlim
      obtain ⟨u, hk1, hu⟩ := ((hlim1.eventually_const_lt (show k u₀ < 1 from
        (hk01 u₀ hu₀).2)).and (Ioo_mem_nhdsGT hu₀.1)).exists
      have huδ : u ∈ Ioo (0 : ℝ) δ := ⟨hu.1, hu.2.trans hu₀.2⟩
      have hmem : k u ∈ Ioo (1 - η) (1 : ℝ) :=
        ⟨(hku₀ ▸ hs₀.1).trans hk1, (hk01 u huδ).2⟩
      have := hmono (hku₀ ▸ hs₀) hmem hk1
      rw [hκk u₀ hu₀, hκk u huδ] at this
      linarith [hu.2]
  refine ⟨η, hη, fun h hh => ?_, ?_⟩
  · have hs : 1 - h ∈ Ioo (1 - η) (1 : ℝ) := ⟨by linarith [hh.2], by linarith [hh.1]⟩
    obtain ⟨hmem, hpos, heq⟩ := hseg _ hs
    refine ⟨κ (1 - h), hpos, heq, ⟨-deriv κ (1 - h), neg_pos.2 (hneg _ hs), ?_⟩, ?_⟩
    · rw [neg_smul, neg_neg]
      exact hvel _ hs
    · obtain ⟨u, hu, hku⟩ := hcov' _ hs
      have hu' : κ (1 - h) = u := hku ▸ hκk u hu
      have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
        by_contra hcon
        rw [mfderiv_zero_of_not_mdifferentiableAt hcon] at hdg
        exact p.vec_ne_zero (neg_eq_zero.1 hdg.symm)
      have hcd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk u, x)) (g a.1) :=
        ((hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
          (by simp) _)
      have hsl : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, 1 - h) : ℝ × ℝ × ℝ))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) a.1 :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ a.1))
      have h1 := mfderiv_comp a.1
        ((hφ.contMDiffAt (hN.mem_nhds hmem)).mdifferentiableAt (by simp))
        hsl.differentiableAt.mdifferentiableAt
      have h2 := mfderiv_comp a.1 hcd hgd
      have he : (φ ∘ fun q : ℝ × ℝ => ((q.1, q.2, 1 - h) : ℝ × ℝ × ℝ)) =ᶠ[𝓝 a.1]
          (fun x => c (halfLineMk u, x)) ∘ g := by
        filter_upwards [hU.mem_nhds haU] with q hqU
        have := (hq q hqU u hu).2
        rw [hku] at this
        exact this
      rw [mfderiv_eq_fderiv, hsl.fderiv] at h1
      have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L a.2.1)
        (h1.symm.trans (he.mfderiv_eq.trans h2))
      rw [hu']
      refine e1.trans ?_
      show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk u, x)) (g a.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1) = _
      rw [hdg, hg]
  · have hlim1 : Tendsto k (𝓝[>] 0) (𝓝 1) := by simpa [level] using hlim
    filter_upwards [hlim1.eventually_const_lt (show 1 - η < (1 : ℝ) by linarith [hη.1]),
      Ioo_mem_nhdsGT hδ] with u hku hu
    refine ⟨1 - k u, ⟨by linarith [(hk01 u hu).2], by linarith⟩, ?_⟩
    rw [sub_sub_cancel, (hq a.1 haU u hu).2, hg]

end Collar

namespace CobordismGraph

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
  (T : CobordismGraph (S := S) (S' := S') W)

/-- The differential of the embedding of a graph is injective on the neighbourhood of the
drawing. -/
theorem bijective_mfderiv_chart (h : T.nhd.Nonempty) {z : ℝ × ℝ × ℝ} (hz : z ∈ T.nhd) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z) := by
  obtain ⟨A, hA, -⟩ := T.preservesAt_chart h z hz
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z : ℝ × ℝ × ℝ → _) = A :=
    funext fun v => (hA v).symm
  rw [e]
  exact A.bijective

/-- The embedding of a graph takes no point of the neighbourhood of the drawing to the outgoing
end. -/
theorem chart_ne_outEnd (h : T.nhd.Nonempty) {z : ℝ × ℝ × ℝ} (hz : z ∈ T.nhd)
    (y : S'.surface.carrier) : T.chart h z ≠ W.outCollar (halfLineMk 0, y) := by
  intro heq
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (T.chart h z) :=
    MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      (((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hz)).mdifferentiableAt
        (by simp))
      (T.bijective_mfderiv_chart h hz).surjective BoundarylessManifold.isInteriorPoint
  have hbd : T.chart h z ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
    rw [← W.range_boundaryMap]
    exact ⟨Sum.inr y, heq.symm⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hbd

/-- **A graph near the outgoing end.**  In a small part `t < ε` of the out-collar the points of
a ribbon graph are the points over the marked points, its figure is formed by the vertical
ribbons over the marked points, and it has no coupon. -/
theorem exists_outCollar_part :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ q : EuclideanHalfSpace 1 × S'.surface.carrier, halfLineCoord q.1 < ε →
        (W.outCollar q ∈ T.support ↔ q.2 ∈ MarkedPoint.pt '' S'.marks)) ∧
      {z ∈ T.figure.1 | z.1 ∈ W.outCollar '' {q | halfLineCoord q.1 < ε}} =
        (verticalFigure (X := W.carrier) S'
          (fun t x => W.outCollar (halfLineMk (ε * (1 - t)), x))).1 ∧
      ∀ w ∈ T.figure.2, Disjoint (range w.1) (W.outCollar '' {q | halfLineCoord q.1 < ε}) := by
  classical
  have hinjd : ∀ h, ∀ z ∈ T.nhd,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z) :=
    fun h z hz => (T.bijective_mfderiv_chart h hz).injective
  -- the segments over the points of the two faces
  have htopA : ∀ a ∈ T.top.pts, ∀ p ∈ S'.marks, ∃ η > (0 : ℝ), ∀ h,
      IsProductEnd W.outCollar T.nhd (T.chart h) true a p →
      ∀ t ∈ Ioo (0 : ℝ) η, ∃ u > (0 : ℝ),
        T.chart h (a.1.1, a.1.2, 1 - t) = W.outCollar (halfLineMk u, p.pt) ∧
        (∃ b > (0 : ℝ),
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (a.1.1, a.1.2, 1 - t) (0, 0, 1) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
            -(b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
              (fun s => W.outCollar (halfLineMk s, p.pt)) u 1)) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (a.1.1, a.1.2, 1 - t)
            (a.2.1.1, a.2.1.2, 0) : EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => W.outCollar (halfLineMk u, x)) p.pt (-p.vec) := by
    intro a _ p _
    by_cases hP : ∃ h, IsProductEnd W.outCollar T.nhd (T.chart h) true a p
    · obtain ⟨h, hend⟩ := hP
      obtain ⟨η, hη, hseg, -⟩ := hend.exists_segment W.isLocalDiffeomorph_outCollar
        W.injective_outCollar T.isOpen_nhd (T.contMDiffOn_chart h) (hinjd h)
      exact ⟨η, hη.1, fun _ _ => hseg⟩
    · exact ⟨1, one_pos, fun h hend => absurd ⟨h, hend⟩ hP⟩
  have hbotA : ∀ a ∈ T.bottom.pts, ∃ η > (0 : ℝ), ∀ h, ∀ t ∈ Ioo (0 : ℝ) η,
      T.chart h (a.1.1, a.1.2, t) ∈ range W.inCollar := by
    intro a ha
    obtain ⟨p, -, h, -, -, g, k, U, δ, -, haU, hδ, hk, hk01, hlim, -, -, hq⟩ :=
      T.bottom_end a ha
    obtain ⟨η, hη, hcov⟩ := exists_eq_height_near_face hδ hk hk01 false hlim
    refine ⟨η, hη.1, fun h' t ht => ?_⟩
    obtain ⟨u, hu, hku⟩ := hcov t ht
    have e : k u = t := hku.trans (by simp [level, outward])
    rw [← e, (hq a.1 haU u hu).2]
    exact mem_range_self _
  choose! ηA hηA hsegA using htopA
  choose! ηB hηB hsegB using hbotA
  obtain ⟨η₁, hη₁, hvert₁, hplaque₁, hcov₁⟩ := T.diagram.exists_nearFace true
  obtain ⟨η₀, hη₀, hvert₀, hplaque₀, -⟩ := T.diagram.exists_nearFace false
  -- one distance for each face
  obtain ⟨η, hη, hηle₁, hηle₀, hηleA, hηleB⟩ : ∃ η > (0 : ℝ), η ≤ η₁ ∧ η ≤ η₀ ∧
      (∀ a ∈ T.top.pts, ∀ p ∈ S'.marks, η ≤ ηA a p) ∧ ∀ a ∈ T.bottom.pts, η ≤ ηB a := by
    have hle : ∀ x : ℝ, 0 < x → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ x := fun x hx =>
      nhdsWithin_le_nhds (Iic_mem_nhds hx)
    obtain ⟨η, hη, hpos⟩ := (((hle _ hη₁.1).and ((hle _ hη₀.1).and
      (((eventually_all_finite T.top.finite).2 fun a ha =>
        (eventually_all_finite S'.finite_marks).2 fun p hp => hle _ (hηA a ha p hp)).and
        ((eventually_all_finite T.bottom.finite).2 fun a ha => hle _ (hηB a ha))))).and
      self_mem_nhdsWithin).exists
    exact ⟨η, hpos, hη.1, hη.2.1, hη.2.2.1, hη.2.2.2⟩
  -- the middle of the drawing
  set K : Set (ℝ × ℝ × ℝ) :=
    T.diagram.support ∩ {z | η ≤ depth true z ∧ η ≤ depth false z} with hK
  have hKc : IsCompact K := by
    refine IsCompact.inter_right ?_ ((isClosed_le continuous_const (continuous_depth true)).inter
      (isClosed_le continuous_const (continuous_depth false)))
    exact (isCompact_iUnion fun ρ => isCompact_Icc.image
      (T.diagram.strand_contDiff ρ).continuous).union (isCompact_iUnion fun c =>
      (isCompact_Icc.prod isCompact_Icc).image (T.diagram.plaque_contDiff c).continuous)
  have hKN : K ⊆ T.nhd := by
    rintro z ⟨hz, hz1, hz0⟩
    refine T.support_subset_nhd ⟨hz, ?_⟩
    rcases hz with hz | hz
    · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hz
      refine T.diagram.strand_mem_openCube ρ s hs fun e he hse => ?_
      obtain ⟨top', a, -, -, -, hend⟩ := T.diagram.free_end (ρ, e) he
      have h1 : (T.diagram.strand ρ s).2.2 = level top' := by rw [hse, hend.1]
      rw [depth, h1] at hz1 hz0
      cases top' <;> simp [level, outward] at hz1 hz0 <;> linarith
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hz
      exact T.diagram.plaque_mem_openCube c q hq
  -- the collar avoids the middle
  have havoid : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h,
      Disjoint (T.chart h '' K) (W.outCollar '' {q | halfLineCoord q.1 < ε}) := by
    by_cases h : T.nhd.Nonempty
    swap
    · exact Eventually.of_forall fun ε h' => absurd h' h
    have hQ : IsClosed (T.chart h '' K) :=
      (hKc.image_of_continuousOn ((T.contMDiffOn_chart h).continuousOn.mono hKN)).isClosed
    have hopen : IsOpen (W.outCollar ⁻¹' (T.chart h '' K)ᶜ) :=
      hQ.isOpen_compl.preimage W.continuous_outCollar
    obtain ⟨V, U, hV, -, h0, hU, hUV⟩ := generalized_tube_lemma
      (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := S'.surface.carrier)) hopen
      (by
        rintro ⟨u, y⟩ ⟨rfl, -⟩ ⟨z, hz, hzy⟩
        exact T.chart_ne_outEnd h (hKN hz) y hzy)
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 (hV.preimage continuous_halfLineMk) 0
      (h0 rfl)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε h'
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨⟨u, y⟩, hu, rfl⟩ hmem
    have huV : u ∈ V := by
      rw [← halfLineMk_coord u]
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (halfLineCoord_nonneg u)]
      exact lt_trans hu hε.2
    exact hUV (show (u, y) ∈ V ×ˢ U from ⟨huV, hU (mem_univ y)⟩) hmem
  -- every marked point has its segment
  have hmark : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ S'.marks, ∀ u ∈ Ioo (0 : ℝ) ε,
      ∃ a ∈ T.top.pts, ∃ (h : T.nhd.Nonempty), ∃ t ∈ Ioo (0 : ℝ) η,
        T.chart h (a.1.1, a.1.2, 1 - t) = W.outCollar (halfLineMk u, p.pt) ∧
        IsProductEnd W.outCollar T.nhd (T.chart h) true a p := by
    refine (eventually_all_finite S'.finite_marks).2 fun p hp => ?_
    obtain ⟨a, ha, h, hend⟩ := T.marks_top p hp
    obtain ⟨η', hη', hseg, hcov⟩ := hend.exists_segment W.isLocalDiffeomorph_outCollar
      W.injective_outCollar T.isOpen_nhd (T.contMDiffOn_chart h) (hinjd h)
    obtain ⟨g, k, U, δ, -, haU, hδ, -, hk01, hlim, hg, -, hq⟩ := hend.2.2
    have hlim1 : Tendsto k (𝓝[>] 0) (𝓝 1) := by simpa [level] using hlim
    obtain ⟨ε₀, hε₀, hε₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((hlim1.eventually_const_lt (show 1 - η < (1 : ℝ) by linarith)).and (Ioo_mem_nhdsGT hδ))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε₀ from hε₀)] with ε hε u hu
    obtain ⟨hku, huδ⟩ := hε₀' ⟨hu.1, hu.2.trans hε.2⟩
    refine ⟨a, ha, h, 1 - k u, ⟨by linarith [(hk01 u huδ).2], by linarith⟩, ?_, hend⟩
    rw [sub_sub_cancel, (hq a.1 haU u huδ).2, hg]
  filter_upwards [havoid, hmark, self_mem_nhdsWithin] with ε havoid hmark hεpos
  have hεpos : 0 < ε := hεpos
  have hin : ∀ x, x ∈ range W.inCollar →
      x ∉ W.outCollar '' {q | halfLineCoord q.1 < ε} := by
    rintro _ ⟨q, rfl⟩
    exact W.inCollar_notMem_image_outCollar q _
  -- a point of a ribbon in the part of the collar is near the top face
  have hloc : ∀ h ρ, ∀ s ∈ Icc (0 : ℝ) 1, T.diagram.strand ρ s ∈ openCube →
      T.chart h (T.diagram.strand ρ s) ∈ W.outCollar '' {q | halfLineCoord q.1 < ε} →
      depth true (T.diagram.strand ρ s) < η := by
    intro h ρ s hs hcube hmem
    by_contra hcon
    rw [not_lt] at hcon
    by_cases h0 : η ≤ depth false (T.diagram.strand ρ s)
    · exact Set.disjoint_left.1 (havoid h)
        ⟨_, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hcon, h0⟩, rfl⟩ hmem
    · rw [not_le] at h0
      obtain ⟨a, ha, hx, hy, -⟩ := hvert₀ ρ s hs hcube (h0.trans_le hηle₀)
      have hz : T.diagram.strand ρ s = (a.1.1, a.1.2, (T.diagram.strand ρ s).2.2) :=
        Prod.ext hx (Prod.ext hy rfl)
      have hd : depth false (T.diagram.strand ρ s) = (T.diagram.strand ρ s).2.2 := by
        simp [depth, level, outward]
      refine hin _ ?_ hmem
      rw [hz]
      exact hsegB a ha h _ ⟨hcube.2.1, hd ▸ h0.trans_le (hηleB a ha)⟩
  -- the data of a point of a ribbon near the top face
  have hpoint : ∀ h ρ, ∀ s ∈ Icc (0 : ℝ) 1, T.diagram.strand ρ s ∈ openCube →
      depth true (T.diagram.strand ρ s) < η →
      ∃ a ∈ T.top.pts, (T.diagram.strand ρ s).1 = a.1.1 ∧ (T.diagram.strand ρ s).2.1 = a.1.2 ∧
        ∀ p ∈ S'.marks, IsProductEnd W.outCollar T.nhd (T.chart h) true a p →
          ∃ u > (0 : ℝ), ∃ d > (0 : ℝ), ∃ e : ℝ,
          T.chart h (T.diagram.strand ρ s) = W.outCollar (halfLineMk u, p.pt) ∧
          T.diagram.colouring.ribbon ρ = p.colour ∧
          e * outward (T.diagram.graph.dir ρ) = d * (if p.positive then 1 else -1) ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
              (deriv (T.diagram.strand ρ) s) : EuclideanSpace ℝ (Fin (2 + 1))) =
            e • -(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
              (fun v => W.outCollar (halfLineMk v, p.pt)) u 1 :
                EuclideanSpace ℝ (Fin (2 + 1))) ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
              (T.diagram.framing ρ s) : EuclideanSpace ℝ (Fin (2 + 1))) =
            mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => W.outCollar (halfLineMk u, x)) p.pt
              (-p.vec) := by
    intro h ρ s hs hcube hlt
    obtain ⟨a, ha, hx, hy, hfr, hcol, k, hk, hsgn⟩ := hvert₁ ρ s hs hcube (hlt.trans_le hηle₁)
    refine ⟨a, ha, hx, hy, fun p hp hend => ?_⟩
    set t := depth true (T.diagram.strand ρ s) with ht
    have hz : T.diagram.strand ρ s = (a.1.1, a.1.2, 1 - t) :=
      Prod.ext hx (Prod.ext hy (by simp [ht, depth, level, outward]))
    have htη : t ∈ Ioo (0 : ℝ) (ηA a p) :=
      ⟨depth_pos true hcube, hlt.trans_le (hηleA a ha p hp)⟩
    obtain ⟨u, hu, hpt, ⟨b, hb, hv⟩, hw⟩ := hsegA a ha p hp h hend t htη
    have hpos : a.2.2.2 = p.positive := hend.2.1
    refine ⟨u, hu, b * ((if p.positive then 1 else -1) * (outward (T.diagram.graph.dir ρ) * k)),
      mul_pos hb (hpos ▸ hsgn), k * b, by rw [hz, hpt], hcol.trans hend.1, ?_, ?_, ?_⟩
    · cases p.positive <;> simp <;> ring
    · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
        (deriv (T.diagram.strand ρ) s : ℝ × ℝ × ℝ) = _
      rw [show deriv (T.diagram.strand ρ) s = (0, 0, k) from hk]
      rw [hz]
      set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (a.1.1, a.1.2, 1 - t)
      change L (0, 0, k) = _
      rw [show ((0, 0, k) : ℝ × ℝ × ℝ) = k • (0, 0, 1) by simp, map_smul]
      refine (congrArg (k • ·) hv).trans ?_
      exact ((smul_neg k _).trans (congrArg Neg.neg (smul_smul k b _))).trans
        (smul_neg (k * b) _).symm
    · rw [hfr, hz]
      exact hw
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
  have hcoupon : ∀ h c, ∀ q ∈ unitSquare,
      T.chart h (T.diagram.plaque c q) ∉ W.outCollar '' {q | halfLineCoord q.1 < ε} :=
    fun h c q hq => Set.disjoint_left.1 (havoid h) ⟨_, ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩),
      hηle₁.trans (hplaque₁ c q hq), hηle₀.trans (hplaque₀ c q hq)⟩, rfl⟩
  -- a point over a marked point at a small height is the image of a point of a ribbon
  have hover : ∀ p ∈ S'.marks, ∀ u ∈ Ioo (0 : ℝ) ε, ∃ h ρ, ∃ s ∈ Icc (0 : ℝ) 1,
      T.diagram.strand ρ s ∈ openCube ∧ depth true (T.diagram.strand ρ s) < η ∧
      T.chart h (T.diagram.strand ρ s) = W.outCollar (halfLineMk u, p.pt) ∧
      ∀ a ∈ T.top.pts, (T.diagram.strand ρ s).1 = a.1.1 → (T.diagram.strand ρ s).2.1 = a.1.2 →
        IsProductEnd W.outCollar T.nhd (T.chart h) true a p := by
    intro p hp u hu
    obtain ⟨a, ha, h, t, ht, hpt, hend⟩ := hmark p hp u hu
    obtain ⟨ρ, s, hs, hz⟩ := hcov₁ a ha t ⟨ht.1, ht.2.trans_le hηle₁⟩
    have hz' : T.diagram.strand ρ s = (a.1.1, a.1.2, 1 - t) := by
      simpa [level, outward] using hz
    refine ⟨h, ρ, s, Ioo_subset_Icc_self hs, ?_, ?_, by rw [hz', hpt], fun a' ha' hx hy => ?_⟩
    · exact T.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => by
        cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]
    · simpa [hz', depth, level, outward] using ht.2
    · obtain rfl : a' = a := T.top.position_injective a' ha' a ha (by
        rw [hz'] at hx hy
        exact Prod.ext hx.symm hy.symm)
      exact hend
  -- the derivatives of the parametrisation by heights
  have hder : ∀ (p : MarkedPoint r S'.surface) (t : ℝ), 0 < ε * (1 - t) →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => W.outCollar (halfLineMk (ε * (1 - s)), p.pt)) t 1 :
          EuclideanSpace ℝ (Fin (2 + 1))) =
      ε • -(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun v => W.outCollar (halfLineMk v, p.pt))
        (ε * (1 - t)) 1 : EuclideanSpace ℝ (Fin (2 + 1))) := by
    intro p t ht
    have hd : HasDerivAt (fun s : ℝ => ε * (1 - s)) (-ε) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul ε
    have h1 := mfderiv_comp t ((contMDiffAt_collar_segment W.isLocalDiffeomorph_outCollar ht
      p.pt).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h1
    set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun v => W.outCollar (halfLineMk v, p.pt)) (ε * (1 - t))
    refine (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => A 1) h1).trans ?_
    show L (ContinuousLinearMap.toSpanSingleton ℝ (-ε) 1) = ε • -L 1
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_neg, ← neg_smul, ← map_smul,
      smul_eq_mul, mul_one]
  have hu_eq : ∀ {u v : ℝ} {x y : S'.surface.carrier}, 0 ≤ u → 0 ≤ v →
      W.outCollar (halfLineMk u, x) = W.outCollar (halfLineMk v, y) → u = v ∧ x = y := by
    intro u v x y hu hv heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj (W.injective_outCollar heq)
    have h3 := congrArg halfLineCoord h1
    rw [halfLineCoord_mk_of_nonneg hu, halfLineCoord_mk_of_nonneg hv] at h3
    exact ⟨h3, h2⟩
  refine ⟨fun q hq => ⟨fun hmem => ?_, ?_⟩, ?_, fun w hw => ?_⟩
  · -- the points
    rcases hmem with (hmem | ⟨y, -, hy⟩) | ⟨y, hy, hyq⟩
    · obtain ⟨h, z, ⟨hz, hcube⟩, hzq⟩ := mem_iUnion.1 hmem
      rcases hz with hz | hz
      · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hz
        obtain ⟨a, ha, -, -, hall⟩ :=
          hpoint h ρ s hs hcube (hloc h ρ s hs hcube ⟨q, hq, hzq.symm⟩)
        obtain ⟨p, hp, h', hend⟩ := T.top_end a ha
        obtain ⟨u, -, -, -, -, hpt, -⟩ := hall p hp hend
        have := Prod.ext_iff.1 (W.injective_outCollar (hzq.symm.trans hpt))
        exact ⟨p, hp, this.2.symm⟩
      · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hz
        exact absurd ⟨q, hq, hzq.symm⟩ (hcoupon h c p hp)
    · exact absurd hy (W.inCollar_ne_outCollar _ q)
    · exact (Prod.ext_iff.1 (W.injective_outCollar hyq)).2 ▸ hy
  · rintro ⟨p, hp, hpq⟩
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h0 | h0
    · refine Or.inr ⟨q.2, ⟨p, hp, hpq⟩, ?_⟩
      refine congrArg W.outCollar (Prod.ext (halfLine_ext ?_) rfl)
      rw [halfLineCoord_mk_of_nonneg le_rfl, ← h0]
    · obtain ⟨h, ρ, s, hs, hcube, -, hpt, -⟩ := hover p hp _ ⟨h0, hq⟩
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨h, _,
        ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hcube⟩, ?_⟩))
      rw [hpt, halfLineMk_coord, hpq]
  · -- the figure
    rw [hfig1]
    ext z
    constructor
    · rintro ⟨hz, hzc⟩
      obtain ⟨h, z₀, ⟨⟨ρ, s, hs, α, hα, β, hβ, γ, rfl⟩, hcube⟩, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨a, ha, -, -, hall⟩ := hpoint h ρ s hs hcube (hloc h ρ s hs hcube hzc)
      obtain ⟨p, hp, h', hend⟩ := T.top_end a ha
      obtain ⟨u, hu, d, hd, e, hpt, hcol, hde, htan, hnor⟩ := hall p hp hend
      obtain ⟨q, hq, hqz⟩ := hzc
      have huε : u < ε := by
        have h2 := congrArg halfLineCoord
          (Prod.mk.inj (W.injective_outCollar (hqz.trans hpt))).1
        rw [halfLineCoord_mk_of_nonneg hu.le] at h2
        exact h2 ▸ hq
      have hut : ε * (1 - (1 - u / ε)) = u := by field_simp; ring
      have ht : 1 - u / ε ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · have := (div_lt_one hεpos).2 huε
          linarith
        · have := div_pos hu hεpos
          linarith
      have hd' := hder p (1 - u / ε) (by rw [hut]; exact hu)
      rw [hut] at hd'
      set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
      refine ⟨p, hp, 1 - u / ε, ht, α * d / ε, div_pos (mul_pos hα hd) hεpos, β, hβ,
        γ * e / ε, ?_⟩
      dsimp only [ManifoldFigure.ofChart]
      rw [hcol]
      refine MarkDiscs.figurePoint_ext (by rw [hut]; exact hpt) ?_ ?_ _
      · show L ((α * outward (T.diagram.graph.dir ρ)) • deriv (T.diagram.strand ρ) s) = _
        refine Eq.trans ?_ (congrArg _ hd').symm
        rw [map_smul, show L (deriv (T.diagram.strand ρ) s) = _ from htan]
        refine (smul_smul _ _ _).trans ((congrArg (· • _) ?_).trans (smul_smul _ _ _).symm)
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hεpos.ne']
        linear_combination α * hde
      · show L (β • T.diagram.framing ρ s + γ • deriv (T.diagram.strand ρ) s) = _
        rw [hut]
        refine Eq.trans ?_ (congrArg (fun V => _ + (γ * e / ε) • V) hd').symm
        rw [map_add, map_smul, map_smul, show L (deriv (T.diagram.strand ρ) s) = _ from htan,
          show L (T.diagram.framing ρ s) = _ from hnor]
        refine congrArg (β • _ + ·)
          ((smul_smul _ _ _).trans ((congrArg (· • _) ?_).trans (smul_smul _ _ _).symm))
        rw [div_mul_cancel₀ _ hεpos.ne']
    · rintro ⟨p, hp, t, ht, α, hα, β, hβ, γ, rfl⟩
      have hu : ε * (1 - t) ∈ Ioo (0 : ℝ) ε :=
        ⟨mul_pos hεpos (by linarith [ht.2]), by nlinarith [ht.1]⟩
      obtain ⟨h, ρ, s, hs, hcube, hlt, hpt, hend⟩ := hover p hp _ hu
      obtain ⟨a, ha, hx, hy, hall⟩ := hpoint h ρ s hs hcube hlt
      obtain ⟨u, hu0, d, hd, e, hpt', hcol, hde, htan, hnor⟩ :=
        hall p hp (hend a ha hx hy)
      obtain ⟨rfl, -⟩ := hu_eq hu0.le hu.1.le (hpt'.symm.trans hpt)
      refine ⟨mem_iUnion.2 ⟨h, _, ⟨⟨ρ, s, hs, α * ε / d, div_pos (mul_pos hα hεpos) hd, β, hβ,
        γ * ε / e, rfl⟩, hcube⟩, ?_⟩, _, ?_, rfl⟩
      · have he : e ≠ 0 := by
          rintro rfl
          rw [zero_mul, eq_comm, mul_eq_zero] at hde
          rcases hde with h' | h'
          · exact hd.ne' h'
          · split_ifs at h' <;> norm_num at h'
        set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
        dsimp only [ManifoldFigure.ofChart]
        rw [hcol]
        refine MarkDiscs.figurePoint_ext hpt ?_ ?_ _
        · show L ((α * ε / d * outward (T.diagram.graph.dir ρ)) •
            deriv (T.diagram.strand ρ) s) = _
          refine Eq.trans ?_ (congrArg _ (hder p t hu.1)).symm
          rw [map_smul, show L (deriv (T.diagram.strand ρ) s) = _ from htan]
          refine (smul_smul _ _ _).trans ((congrArg (· • _) ?_).trans (smul_smul _ _ _).symm)
          rw [mul_assoc (α * ε / d), mul_comm (outward _) e, hde]
          field_simp
        · show L (β • T.diagram.framing ρ s + (γ * ε / e) • deriv (T.diagram.strand ρ) s) = _
          refine Eq.trans ?_ (congrArg (fun V => _ + γ • V) (hder p t hu.1)).symm
          rw [map_add, map_smul, map_smul, show L (deriv (T.diagram.strand ρ) s) = _ from htan,
            show L (T.diagram.framing ρ s) = _ from hnor]
          refine congrArg (β • _ + ·)
            ((smul_smul _ _ _).trans ((congrArg (· • _) ?_).trans (smul_smul _ _ _).symm))
          rw [div_mul_cancel₀ _ he]
      · show halfLineCoord (halfLineMk (ε * (1 - t))) < ε
        rw [halfLineCoord_mk_of_nonneg hu.1.le]
        exact hu.2
  · -- the coupons
    rw [hfig2] at hw
    obtain ⟨h, w₀, ⟨c, rfl⟩, rfl⟩ := mem_iUnion.1 hw
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩
    exact hcoupon h c q q.2

end CobordismGraph

end CGP
