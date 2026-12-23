/-
Bringing a piece of a ribbon into a column of the cube and the window over a site.
-/
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.DGGPR.Proofs.Spanning.Finger.Move
import Canon.DGGPR.Proofs.Spanning.Finger.Straight
import Canon.DGGPR.Proofs.Spanning.StrandAt
import Canon.Lemmas.DGGPR.Universal.Laws
import Canon.Lemmas.RibbonGraph.NearFace

/-!
# Placed ribbons

A column of the cube at a free part of the top face holds nothing of a drawing.  When a ribbon of
the colour of a site runs in the component of the site, the drawing and the bordism can be moved
so that this ribbon becomes a short straight segment in the column and in the window over the
site, where the chart is the identity between the two windows, and no coupon comes near.

## Main definitions

* `DGGPR.Finger.Placement`: a ribbon placed in the column and the window.

## Main results

* `DGGPR.Finger.exists_column_avoiding`: a free column.
* `DGGPR.Finger.exists_placement`: ribbons can be placed.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter Function
  Metric Manifold

noncomputable section

universe v u

namespace DGGPR.Finger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A free column.**  Some column at the top face, with heights falling from the face, contains
no point of a drawing. -/
theorem exists_column_avoiding {A B : Boundary C} (D : Diagram A B) :
    ∃ (c : ℝ × ℝ) (w : ℝ) (h : ℝ → ℝ), 0 < w ∧ ContDiff ℝ ∞ h ∧ (∀ u, deriv h u < 0) ∧
      h 0 = 1 ∧ (∀ u, 0 < h u) ∧
      (∀ a : E2, ((c.1 + squash w a 0, c.2 + squash w a 1) : ℝ × ℝ) ∈ openSquare) ∧
      ∀ p : E3, windowMap c w h p ∉ D.support := by
  obtain ⟨η, hη, hvert, hplq, -⟩ := D.exists_nearFace true
  set P : Set (ℝ × ℝ) := (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => a.1) '' B.pts
  have hopen : IsOpen (openSquare \ P) :=
    (isOpen_Ioo.prod isOpen_Ioo).sdiff (B.finite.image _).isClosed
  obtain ⟨c, hc⟩ := (((Ioo_infinite (zero_lt_one' ℝ)).prod_left
    (nonempty_Ioo.2 (zero_lt_one' ℝ))).sdiff (B.finite.image _)).nonempty
  obtain ⟨w, hw, hball⟩ := Metric.isOpen_iff.1 hopen c hc
  set ν := η / 2
  have hν : 0 < ν ∧ ν < η ∧ ν < 1 :=
    ⟨half_pos hη.1, half_lt_self hη.1, (half_lt_self hη.1).trans_le hη.2⟩
  set h : ℝ → ℝ := fun u => 1 - ν * (2 / Real.pi) * Real.arctan u
  have hd : ∀ u, HasDerivAt h (-(ν * (2 / Real.pi) * (1 / (1 + u ^ 2)))) u := fun u =>
    ((Real.hasDerivAt_arctan u).const_mul _).const_sub 1
  have hsmall : ∀ u, 1 - ν < h u := fun u => by
    have h1 : 2 / Real.pi * Real.arctan u < 1 := by
      have := Real.arctan_lt_pi_div_two u
      rw [div_mul_eq_mul_div, div_lt_one Real.pi_pos]
      linarith
    show 1 - ν < 1 - ν * (2 / Real.pi) * Real.arctan u
    nlinarith [hν.1]
  have hmem : ∀ a : E2, ((c.1 + squash w a 0, c.2 + squash w a 1) : ℝ × ℝ) ∈ openSquare \ P := by
    intro a
    refine hball ?_
    have hn := mem_ball_zero_iff.1 (squash_mem_ball hw a)
    rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
    refine ⟨?_, ?_⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
    exacts [(PiLp.norm_apply_le _ 0).trans_lt hn, (PiLp.norm_apply_le _ 1).trans_lt hn]
  refine ⟨c, w, h, hw, ?_, fun u => ?_, by simp [h], fun u => ?_, fun a => (hmem a).1,
    fun p hp => ?_⟩
  · exact contDiff_const.sub (contDiff_const.mul Real.contDiff_arctan)
  · rw [(hd u).deriv, neg_lt_zero]
    have := hν.1
    positivity
  · linarith [hsmall u]
  have hfree := hmem (planePart p)
  have hdepth : depth true (windowMap c w h p) < η := by
    simp only [depth, windowMap, outward, level, if_true]
    linarith [hsmall (p 2)]
  rcases hp with hp | hp
  · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 hp
    by_cases hcube : D.strand r s ∈ openCube
    · obtain ⟨a, ha, e1, e2, -⟩ := hvert r s hs hcube (e ▸ hdepth)
      refine hfree.2 ⟨a, ha, ?_⟩
      simp only [e, windowMap] at e1 e2
      exact Prod.ext e1.symm e2.symm
    · obtain ⟨e', he', rfl⟩ : ∃ e', D.graph.IsFree (r, e') ∧ s = level e' := by
        by_contra hn
        push Not at hn
        exact hcube (D.strand_mem_openCube r s hs hn)
      obtain ⟨top, a, ha, -, -, hend⟩ := D.free_end (r, e') he'
      have e1 := hend.1.symm.trans e
      simp only [windowMap, Prod.mk.injEq] at e1
      cases top
      · simp only [level, Bool.false_eq_true, if_false] at e1
        linarith [hsmall (p 2), e1.2.2, hν.2.2]
      · exact hfree.2 ⟨a, ha, Prod.ext e1.1 e1.2.1⟩
  · obtain ⟨k, q, hq, e⟩ := mem_iUnion.1 hp
    exact (hplq k q hq).not_gt (e ▸ hdepth)

variable {R S : DecoratedSurface C}

/-- A graph straight below a height is straight below every smaller one. -/
theorem _root_.DGGPR.CobordismGraph.IsStraightBelow.mono {W : BordismB R.surface S.surface}
    {T : CobordismGraph (S := R) (S' := S) W} {ε ε' : ℝ}
    (h : T.IsStraightBelow W.outCollar true S.marks ε) (hle : ε' ≤ ε) :
    T.IsStraightBelow W.outCollar true S.marks ε' := by
  have hsub : {q : EuclideanHalfSpace 1 × S.surface.carrier | halfLineCoord q.1 < ε'} ⊆
      {q | halfLineCoord q.1 < ε} := fun q hq => lt_of_lt_of_le hq hle
  refine ⟨fun q hq => h.1 q (hsub hq), ?_, fun w hw => (h.2.2 w hw).mono_right (image_mono hsub)⟩
  have e := sep_ribbonsOver (Ψ := collarLine W.outCollar true) (P := S.marks)
    (I := {v : ℝ | -outward true * v ∈ Ioo 0 ε}) (J := {v : ℝ | -outward true * v < ε'})
    (A := W.outCollar '' {q | halfLineCoord q.1 < ε'}) (fun p _ v hv => by
      have hv0 : 0 ≤ -outward true * v := (show -outward true * v ∈ Ioo 0 ε from hv).1.le
      constructor
      · rintro ⟨q, hq, e⟩
        obtain rfl := W.injective_outCollar e
        exact lt_of_eq_of_lt (halfLineCoord_mk_of_nonneg hv0).symm hq
      · exact fun hv' => ⟨_, lt_of_eq_of_lt (halfLineCoord_mk_of_nonneg hv0) hv', rfl⟩)
  rw [show {v : ℝ | -outward true * v ∈ Ioo 0 ε} ∩ {v : ℝ | -outward true * v < ε'} =
    {v : ℝ | -outward true * v ∈ Ioo 0 ε'} by
      ext v; exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, h'.2.trans_le hle⟩, h'.2⟩⟩,
    ← h.2.1] at e
  rw [← e]
  ext z
  exact ⟨fun hz => ⟨⟨hz.1, image_mono hsub hz.2⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩

/-- A ribbon of the colour of a site placed in a column of the cube and in the window over the
site: near a point of height `level` it is a segment along the second axis of both, framed by
the first, and the chart carries one window onto the other; below height `clear` the column is
empty and the graph is straight, and no coupon comes below `level + radius`. -/
structure Placement (σ : Site S) {W : BordismB R.surface S.surface}
    (T : CobordismGraph (S := R) (S' := S) W) where
  /-- The centre of the column. -/
  center : ℝ × ℝ
  /-- Its radius. -/
  width : ℝ
  width_pos : 0 < width
  /-- The height in the cube of a height in the collar. -/
  height : ℝ → ℝ
  contDiff_height : ContDiff ℝ ∞ height
  deriv_height_neg : ∀ u, deriv height u < 0
  height_zero : height 0 = 1
  height_pos : ∀ u, 0 < height u
  mem_openSquare : ∀ a : E2,
    ((center.1 + squash width a 0, center.2 + squash width a 1) : ℝ × ℝ) ∈ openSquare
  /-- The height of the segment. -/
  level : ℝ
  /-- The radius of the box about its middle. -/
  radius : ℝ
  /-- The height below which there is nothing. -/
  clear : ℝ
  radius_pos : 0 < radius
  clear_pos : 0 < clear
  clear_lt : clear < level - radius
  level_add_lt : level + radius < 1
  nonempty_nhd : T.nhd.Nonempty
  /-- The ribbon. -/
  ribbon : Fin T.diagram.graph.ribbons
  /-- Its parameter at the middle of the segment. -/
  base : ℝ
  colour_ribbon : T.diagram.colouring.ribbon ribbon = σ.spot.colour
  base_mem : ∀ t : ℝ, |t| < radius →
    base + outward (T.diagram.graph.dir ribbon) * t ∈ Ioo (0 : ℝ) 1
  isStraightBelow : T.IsStraightBelow W.outCollar true S.marks clear
  disjoint_coupon : ∀ w ∈ T.figure.2,
    Disjoint (range w.1) (W.outCollar '' {q | halfLineCoord q.1 < level + radius})
  plaque_ne : ∀ c, ∀ q ∈ unitSquare, ∀ p : E3,
    T.diagram.plaque c q ≠ windowMap center width height p
  strand_ne_low : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : E3, p 2 < clear →
    T.diagram.strand r s ≠ windowMap center width height p
  chart_window : ∀ p : E3, |p 0| < radius → |p 1| < radius → |p 2 - level| < radius →
    windowMap center width height p ∈ T.nhd ∧
      T.chart nonempty_nhd (windowMap center width height p) = σ.outWindow W p
  strand_box : ∀ p : E3, |p 0| < radius → |p 1| < radius → |p 2 - level| < radius →
    ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, T.diagram.strand r s = windowMap center width height p →
      r = ribbon ∧ p 0 = 0 ∧ p 2 = level ∧
        s = base + outward (T.diagram.graph.dir ribbon) * p 1
  strand_axis : ∀ t : ℝ, |t| < radius →
    T.diagram.strand ribbon (base + outward (T.diagram.graph.dir ribbon) * t) =
        windowMap center width height !₂[0, t, level] ∧
      T.diagram.framing ribbon (base + outward (T.diagram.graph.dir ribbon) * t) =
        fderiv ℝ (windowMap center width height) !₂[0, t, level] acrossDir

/-- **Placing a ribbon.**  A ribbon of the colour of a site in the component of the site can be
placed in a column and the window over it, up to diffeomorphism. -/
theorem exists_placement (W : DecoratedCobordism R S) (σ : Site S)
    (hσ : W.HasStrandAt σ.spot.colour σ.spot.pt) :
    ∃ T : DecoratedCobordism R S, T.IsDiffeomorphic W ∧ Nonempty (Placement σ T.graph) := by
  obtain ⟨M, G, k⟩ := W
  obtain ⟨hne, ρ, s₀, hs₀, hcomp, hcol⟩ := hσ
  obtain ⟨c, w, h, hw, hhs, hhd, hh0, hhp, hsq, havoid⟩ := exists_column_avoiding G.diagram
  obtain ⟨F, r, hr, hFs, hFinj, hFloc, hFdraw, hFaxis⟩ := exists_ribbonTube G.diagram ρ hs₀
  obtain ⟨ε₀, hε₀, hst₀⟩ := G.exists_isStraightBelow_outCollar
  set o := outward (G.diagram.graph.dir ρ) with ho
  set z₀ := min ε₀ 1 / 2 with hz₀
  have hz : 0 < z₀ := half_pos (lt_min hε₀ one_pos)
  have hzε : 2 * z₀ ≤ ε₀ := by rw [hz₀]; linarith [min_le_left ε₀ 1]
  have hz1 : 2 * z₀ ≤ 1 := by rw [hz₀]; linarith [min_le_right ε₀ 1]
  set c₀ : E3 := !₂[0, 0, z₀]
  set QC := windowMap c w h
  have hQs : ContDiff ℝ ∞ QC := contDiff_windowMap hhs
  have hhlt : ∀ {u : ℝ}, 0 < u → h u < 1 := fun hu =>
    hh0 ▸ (strictAnti_of_deriv_neg hhd) hu
  have hQcube : ∀ p : E3, 0 < p 2 → QC p ∈ openCube := fun p hp =>
    ⟨hsq (planePart p), hhp _, hhlt hp⟩
  -- the ball
  have hF0 : F 0 = G.diagram.strand ρ s₀ := by
    have h := (hFaxis 0).1
    rw [show (!₂[0, (0 : ℝ), 0] : E3) = 0 by ext i; fin_cases i <;> simp] at h
    simpa using h
  have hsupp : F 0 ∈ G.diagram.support ∩ openCube :=
    ⟨hF0 ▸ G.diagram.strand_mem_support ρ (Ioo_subset_Icc_self hs₀),
      (hFloc 0 (mem_ball_self hr)).2.2.1⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1
    (hFs.continuous.continuousAt.eventually_mem
      (G.isOpen_nhd.mem_nhds (G.support_subset_nhd hsupp)) : ∀ᶠ y in 𝓝 (0 : E3), F y ∈ G.nhd)
  set r₂ := min (min r r₁) z₀
  have hr₂ : 0 < r₂ := lt_min (lt_min hr hr₁) hz
  obtain ⟨β, hβ, hβinj, hβo, hβr, hβ0, hβimg⟩ := exists_ballParam hr₂
  have hβF : ∀ v, β v ∈ ball (0 : E3) r := fun v =>
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hβr v)
  have hβN : ∀ v, F (β v) ∈ G.nhd := fun v =>
    hball₁ (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (hβr v))
  have hβz : ∀ v, (c₀ + β v) 2 ∈ Ioo (0 : ℝ) (2 * z₀) := fun v => by
    have h1 : |β v 2| < z₀ := ((PiLp.norm_apply_le (β v) 2).trans_lt
      (mem_ball_zero_iff.1 (hβr v))).trans_le (min_le_right _ _)
    rw [abs_lt] at h1
    simp only [c₀, PiLp.add_apply, Matrix.cons_val, mem_Ioo]
    constructor <;> linarith [h1.1, h1.2]
  have hβslab : ∀ v, c₀ + β v ∈ slab := fun v => ⟨(hβz v).1, (hβz v).2.trans_le hz1⟩
  -- translations do not matter
  have hτ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun y : E3 => c₀ + y) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
        (fun y : E3 => c₀ + y) := by
    refine ⟨Canon.isLocalDiffeomorph_of_bijective_mfderiv
      (contDiff_const.add contDiff_id).contMDiff fun y => ?_,
      Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun y =>
        Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_⟩
    · rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
      exact bijective_id
    · rw [fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
        LinearMap.det_id]
      exact one_pos
  have hβτ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun v => c₀ + β v) ∧
      ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (fun v => c₀ + β v) v :=
    ⟨fun v => (hβ v).comp (hg := hτ.1 (β v)),
      fun v => (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hτ.2 (β v)).comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hβo v)
        ((hτ.1 _).mdifferentiableAt (by simp)) ((hβ v).mdifferentiableAt (by simp))⟩
  have hQloc : ∀ p : E3, IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ QC p ∧
      (Manifold.Orientation.euclidean 3).PreservesAt spaceReversed QC p := fun p => by
    have h1 := preservesAt_windowMap (c := c) hw hhs (hhd (p 2))
    refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun z => hQs.contMDiff.contMDiffAt) ?_, h1⟩
    obtain ⟨A, hA, -⟩ := h1
    rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) QC p) = A from funext fun v => (hA v).symm]
    exact A.bijective
  -- the move in the cube
  set U := openCube \ ⋃ c, G.diagram.plaque c '' unitSquare
  have hUo : IsOpen U :=
    (((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd)).sdiff (isCompact_iUnion fun c =>
        (isCompact_Icc.prod isCompact_Icc).image (G.diagram.plaque_contDiff c).continuous).isClosed
  have hiU : ∀ v, F (β v) ∈ U := fun v => by
    obtain ⟨-, -, h3, h4, -⟩ := hFloc _ (hβF v)
    refine ⟨h3, fun hm => ?_⟩
    obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hm
    exact h4 c q hq e
  have hiU' : ∀ v, QC (c₀ + β v) ∈ U := fun v => by
    refine ⟨hQcube _ (hβz v).1, fun hm => ?_⟩
    obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hm
    exact havoid _ (Or.inr (mem_iUnion.2 ⟨c, q, hq, e⟩))
  obtain ⟨g, hgo, ⟨K, hK, hKU, hgK⟩, hg⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected
    spaceReversed hUo (isPreconnected_cube_sdiff_plaques G.diagram)
    (fun x _ => BoundarylessManifold.isInteriorPoint)
    (i := F ∘ β) (i' := QC ∘ fun v => c₀ + β v)
    (fun v => (hβ v).comp (hg := (hFloc _ (hβF v)).1))
    (fun x y e => hβinj (hFinj (hβF x) (hβF y) e))
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      (hFloc _ (hβF v)).2.1.comp (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hβo v)
        ((hFloc _ (hβF v)).1.mdifferentiableAt (by simp)) ((hβ v).mdifferentiableAt (by simp)))
    hiU
    (fun v => (hβτ.1 v).comp (hg := (hQloc _).1))
    (fun x y e => hβinj (add_left_cancel
      (injective_windowMap (strictAnti_of_deriv_neg hhd).injective e)))
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      (hQloc _).2.comp (hβτ.2 v) ((hQloc _).1.mdifferentiableAt (by simp))
        ((hβτ.1 v).mdifferentiableAt (by simp)))
    hiU'
  have hm : G.IsDrawingMove g K := ⟨hK, fun x hx => (hKU hx).1,
    fun c q hq hx => (hKU hx).2 (mem_iUnion.2 ⟨c, q, hq, rfl⟩), hgK, hgo⟩
  -- the move in the bordism
  set x := G.chart hne (G.diagram.strand ρ s₀) with hxdef
  have hint : ∀ p ∈ G.nhd, G.chart hne p ∈ (𝓡∂ (2 + 1)).interior M.carrier := fun p hp =>
    MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv (G.mdifferentiableAt_chart hne hp)
      (G.bijective_mfderiv_chart hne hp).surjective BoundarylessManifold.isInteriorPoint
  obtain ⟨V, hVo, hVc, hVi, hVplq, hVmem⟩ := G.exists_interior_domain hne
    (x := x) (hint _ (hF0 ▸ G.support_subset_nhd hsupp))
  have hplqN : ∀ c, ∀ q ∈ unitSquare, G.diagram.plaque c q ∈ G.nhd := fun c q hq =>
    G.support_subset_nhd ⟨G.diagram.plaque_mem_support c hq,
      G.diagram.plaque_mem_openCube c q hq⟩
  have hcoupon : ∀ c, ∀ q ∈ unitSquare,
      G.chart hne (G.diagram.plaque c q) ∉ M.outCollar '' {q | halfLineCoord q.1 < ε₀} := by
    intro c q hq hmem
    exact disjoint_left.1 (hst₀.2.2 _ ((G.mem_figure_snd_iff
      (G.chart hne ∘ unitSquare.domRestrict (G.diagram.plaque c),
        Arrow.mk (G.diagram.colouring.coupon c))).2
          ⟨hne, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩)) ⟨⟨q, hq⟩, rfl⟩ hmem
  have hilocal : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (G.chart hne ∘ F ∘ β) v := by
    intro v
    refine ((hβ v).comp (hg := (hFloc _ (hβF v)).1)).comp (hg := ?_)
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (G.isOpen_nhd.mem_nhds (hβN v)) fun z hz =>
        (G.contMDiffOn_chart hne).contMDiffAt (G.isOpen_nhd.mem_nhds hz))
      (G.bijective_mfderiv_chart hne (hβN v))
  have hicomp : ∀ v, G.chart hne (F (β v)) ∈ connectedComponent x := fun v => by
    refine (isPreconnected_range (continuous_iff_continuousAt.2 fun v =>
      (hilocal v).contMDiffAt.continuousAt)).subset_connectedComponent ⟨0, ?_⟩ (mem_range_self v)
    show G.chart hne (F (β 0)) = x
    rw [hβ0, hF0]
  have hwcomp : ∀ p : E3, σ.outWindow M p ∈ connectedComponent x := fun p => by
    rw [← connectedComponent_eq hcomp]
    refine (isPreconnected_range (σ.continuous_outWindow M)).subset_connectedComponent ⟨0, ?_⟩
      (mem_range_self p)
    show M.outCollar (halfLineMk ((0 : E3) 2), σ.plane (planePart 0)) = _
    rw [map_zero, σ.plane_zero]
    rfl
  have hwint : ∀ p ∈ slab, σ.outWindow M p ∈ (𝓡∂ (2 + 1)).interior M.carrier := fun p hp => by
    obtain ⟨hl, A, hA, -⟩ := σ.isLocalDiffeomorphAt_and_preservesAt_outWindow M hp
    refine MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      (hl.mdifferentiableAt (by simp)) ?_ BoundarylessManifold.isInteriorPoint
    rw [show ⇑(mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow M) p) = A from
      funext fun v => (hA v).symm]
    exact A.surjective
  have hlow : ∀ p : E3, p 2 < ε₀ → σ.outWindow M p ∈ M.outCollar '' {q | halfLineCoord q.1 < ε₀} :=
    fun p hp => ⟨_, show halfLineCoord (halfLineMk (p 2)) < ε₀ by
      rw [halfLineCoord_mk]; exact max_lt hp hε₀, rfl⟩
  obtain ⟨ψ, hψo, ⟨L, hL, hLV, hψL⟩, hψ⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected
    (-M.orientation) hVo hVc (fun y hy => hVi hy)
    (i := G.chart hne ∘ F ∘ β) (i' := σ.outWindow M ∘ fun v => c₀ + β v)
    hilocal
    (fun a b e => hβinj (hFinj (hβF a) (hβF b) (G.injOn_chart hne (hβN a) (hβN b) e)))
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      ((Manifold.Orientation.PreservesAt.neg_neg (G.preservesAt_chart hne _ (hβN v))).comp
        (hFloc _ (hβF v)).2.1 (G.mdifferentiableAt_chart hne (hβN v))
          ((hFloc _ (hβF v)).1.mdifferentiableAt (by simp))).comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hβo v)
        ((G.mdifferentiableAt_chart hne (hβN v)).comp _
          ((hFloc _ (hβF v)).1.mdifferentiableAt (by simp)))
        ((hβ v).mdifferentiableAt (by simp)))
    (fun v => hVmem _ (hint _ (hβN v)) (hicomp v) fun c q hq e =>
      (hFloc _ (hβF v)).2.2.2.1 c q hq (G.injOn_chart hne (hplqN c q hq) (hβN v) e))
    (fun v => (hβτ.1 v).comp
      (hg := (σ.isLocalDiffeomorphAt_and_preservesAt_outWindow M (hβslab v)).1))
    (fun a b e => hβinj (add_left_cancel
      (σ.injOn_outWindow M (hβz a).1.le (hβz b).1.le e)))
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      Manifold.Orientation.PreservesAt.comp (f := fun v => c₀ + β v)
        (σ.isLocalDiffeomorphAt_and_preservesAt_outWindow M (hβslab v)).2 (hβτ.2 v)
        ((σ.isLocalDiffeomorphAt_and_preservesAt_outWindow M (hβslab v)).1.mdifferentiableAt
          (by simp))
        ((hβτ.1 v).mdifferentiableAt (by simp)))
    (fun v => hVmem _ (hwint _ (hβslab v)) (hwcomp _) fun c q hq e =>
      hcoupon c q hq (e ▸ hlow _ ((hβz v).2.trans_le hzε)))
  have hψe : CGP.IsBordismEquiv M M ψ :=
    isBordismEquiv_of_eq_off ψ (hψo _) hL (hLV.trans hVi) hψL
  set T := (G.move hm).map ψ hψe
  have hdiff : (DecoratedCobordism.mk M T k).IsDiffeomorphic ⟨M, G, k⟩ := by
    refine DecoratedCobordism.IsDiffeomorphic.symm ⟨ψ, hψe, ?_, rfl⟩
    show G.figure.map ψ = T.figure
    rw [CobordismGraph.figure_map, CobordismGraph.figure_move]
  -- near the middle of the segment
  have hnear : ∀ᶠ y in 𝓝 (0 : E3), g (F y) = QC (c₀ + y) ∧
      ψ (G.chart hne (F y)) = σ.outWindow M (c₀ + y) ∧ y ∈ ball (0 : E3) r ∧ F y ∈ G.nhd ∧
      (c₀ + y) 2 ∈ Ioo (0 : ℝ) (2 * z₀) := by
    filter_upwards [hβimg] with y hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨hg v hv, hψ v hv, hβF v, hβN v, hβz v⟩
  have haxisc : Continuous fun t : ℝ => (!₂[0, t, 0] : E3) := by fun_prop
  have h00 : (!₂[0, (0 : ℝ), 0] : E3) = 0 := by ext i; fin_cases i <;> simp
  have haxis : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 (!₂[0, t, 0] : E3), g (F y) = QC (c₀ + y) := by
    refine (haxisc.continuousAt (x := 0)).eventually
      (p := fun y₀ => ∀ᶠ y in 𝓝 y₀, g (F y) = QC (c₀ + y)) ?_
    show ∀ᶠ y in 𝓝 (!₂[0, (0 : ℝ), 0] : E3), ∀ᶠ z in 𝓝 y, g (F z) = QC (c₀ + z)
    rw [h00]
    exact eventually_eventually_nhds.2 (hnear.mono fun y hy => hy.1)
  have hbox : ∀ᶠ e in 𝓝 (0 : ℝ × ℝ × ℝ), (fun y => g (F y) = QC (c₀ + y) ∧
      ψ (G.chart hne (F y)) = σ.outWindow M (c₀ + y) ∧ y ∈ ball (0 : E3) r ∧ F y ∈ G.nhd ∧
      (c₀ + y) 2 ∈ Ioo (0 : ℝ) (2 * z₀)) !₂[e.1, e.2.1, e.2.2] := by
    have hc : Continuous fun e : ℝ × ℝ × ℝ => (!₂[e.1, e.2.1, e.2.2] : E3) := by fun_prop
    refine (hc.continuousAt (x := 0)).eventually (p := fun y => g (F y) = QC (c₀ + y) ∧
      ψ (G.chart hne (F y)) = σ.outWindow M (c₀ + y) ∧ y ∈ ball (0 : E3) r ∧ F y ∈ G.nhd ∧
      (c₀ + y) 2 ∈ Ioo (0 : ℝ) (2 * z₀)) ?_
    simp only [Prod.fst_zero, Prod.snd_zero, h00]
    exact hnear
  obtain ⟨a₁, ha₁, hbox⟩ := Metric.eventually_nhds_iff.1 hbox
  obtain ⟨a₂, ha₂, haxis⟩ := Metric.eventually_nhds_iff.1 haxis
  obtain ⟨ε₁, hε₁, hst₁⟩ := T.exists_isStraightBelow_outCollar
  -- a height above which the moved points stay
  obtain ⟨δ₁, hδ₁, hδK⟩ : ∃ δ₁ > 0, ∀ p : E3, p 2 < δ₁ → QC p ∉ K := by
    obtain ⟨b, hb, hbK⟩ : ∃ b < (1 : ℝ), ∀ x ∈ K, x.2.2 < b := by
      rcases K.eq_empty_or_nonempty with rfl | hne'
      · exact ⟨0, one_pos, by simp⟩
      obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne' (f := fun x : ℝ × ℝ × ℝ => x.2.2)
        (by fun_prop)
      refine ⟨(1 + x₀.2.2) / 2, by linarith [(hKU hx₀).1.2.2], fun x hx => ?_⟩
      have h1 : x.2.2 ≤ x₀.2.2 := hmax hx
      linarith [(hKU hx₀).1.2.2]
    have hev := hhs.continuous.continuousAt.eventually_mem
      (Ioi_mem_nhds (show b < h 0 by rwa [hh0]))
    obtain ⟨δ₁, hδ₁, hδ⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ₁, hδ₁, fun p hp hK' => (hbK _ hK').not_ge ?_⟩
    show b ≤ h (p 2)
    rcases le_or_gt (p 2) 0 with h0 | h0
    · have := (strictAnti_of_deriv_neg hhd).antitone h0
      rw [hh0] at this
      linarith
    · exact (hδ (show dist (p 2) 0 < δ₁ by rwa [dist_zero_right, Real.norm_eq_abs,
        abs_of_pos h0])).le
  set η := min (min a₁ a₂) (z₀ / 2)
  have hη : 0 < η := lt_min (lt_min ha₁ ha₂) (half_pos hz)
  have hηz : η ≤ z₀ / 2 := min_le_right _ _
  set δ := min (min ε₁ δ₁) (z₀ / 4)
  have hδ : 0 < δ := lt_min (lt_min hε₁ hδ₁) (by linarith)
  have hB : ∀ p : E3, |p 0| < η → |p 1| < η → |p 2 - z₀| < η →
      c₀ + (p - c₀) = p ∧ g (F (p - c₀)) = QC p ∧
        ψ (G.chart hne (F (p - c₀))) = σ.outWindow M p ∧ p - c₀ ∈ ball (0 : E3) r ∧
        F (p - c₀) ∈ G.nhd := by
    intro p h0 h1 h2
    have e : c₀ + (p - c₀) = p := add_sub_cancel c₀ p
    have hη1 : η ≤ a₁ := (min_le_left _ _).trans (min_le_left _ _)
    have ey : (!₂[p 0, p 1, p 2 - z₀] : E3) = p - c₀ := by
      ext i; fin_cases i <;> simp [c₀]
    have hh := hbox (y := (p 0, p 1, p 2 - z₀)) (by
      rw [dist_zero_right, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
      exact ⟨h0.trans_le hη1, h1.trans_le hη1, h2.trans_le hη1⟩)
    simp only [ey, e] at hh
    exact ⟨e, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
  refine ⟨⟨M, T, k⟩, hdiff, ⟨{
    center := c, width := w, width_pos := hw, height := h, contDiff_height := hhs
    deriv_height_neg := hhd, height_zero := hh0, height_pos := hhp, mem_openSquare := hsq
    level := z₀, radius := η, clear := δ, radius_pos := hη, clear_pos := hδ
    clear_lt := by linarith [min_le_right (min ε₁ δ₁) (z₀ / 4)]
    level_add_lt := by linarith
    nonempty_nhd := ⟨g (F 0), by
      show g.symm (g (F 0)) ∈ G.nhd
      rw [g.symm_apply_apply]
      exact G.support_subset_nhd hsupp⟩
    ribbon := ρ, base := s₀, colour_ribbon := hcol
    base_mem := fun t ht => ?_
    isStraightBelow := ?_
    disjoint_coupon := ?_
    plaque_ne := fun c' q hq p e => ?_
    strand_ne_low := fun r' s hs p hp e => ?_
    chart_window := fun p h0 h1 h2 => ?_
    strand_box := fun p h0 h1 h2 r' s hs e => ?_
    strand_axis := fun t ht => ?_ }⟩⟩
  · have h' := hB !₂[0, t, z₀] (by simpa using hη) (by simpa using ht) (by simpa using hη)
    have h5 := (hFloc _ h'.2.2.2.1).2.2.2.2
    have h6 : s₀ + o * t ∈ Ioo (0 : ℝ) 1 := by simpa [c₀] using h5
    exact h6
  · exact hst₁.mono ((min_le_left _ _).trans (min_le_left _ _))
  · intro w' hw'
    rw [disjoint_left]
    rintro y ⟨q, rfl⟩ hy
    obtain ⟨h', w₀, ⟨c', rfl⟩, -, hsame⟩ := (T.mem_figure_snd_iff w').1 hw'
    obtain ⟨q', hq'⟩ := hsame.range_eq.le (mem_range_self q)
    have e1 : w'.1 q = ψ (G.chart hne (G.diagram.plaque c' q'.1)) := by
      rw [← hq']
      show ψ (G.chart hne (g.symm (g (G.diagram.plaque c' q'.1)))) = _
      rw [g.symm_apply_apply]
    have hnot : G.chart hne (G.diagram.plaque c' q'.1) ∉ L := fun hL' =>
      hVplq c' q'.1 q'.2 (hLV hL')
    rw [e1, hψL _ hnot] at hy
    exact hcoupon c' q'.1 q'.2 (image_mono (fun q hq =>
      lt_of_lt_of_le (show halfLineCoord q.1 < z₀ + η from hq) (by linarith)) hy)
  · have e' : g (G.diagram.plaque c' q) = QC p := e
    rw [hm.eq_off _ (hm.plaque_notMem c' q hq)] at e'
    exact havoid p (e' ▸ G.diagram.plaque_mem_support c' hq)
  · have e' : g (G.diagram.strand r' s) = QC p := e
    have hp' : QC p ∉ K := hδK p (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    refine havoid p ?_
    rw [← g.injective (e'.trans (hgK _ hp').symm)]
    exact G.diagram.strand_mem_support r' hs
  · obtain ⟨-, hgF, hψF, -, hN⟩ := hB p h0 h1 h2
    show QC p ∈ g.symm ⁻¹' G.nhd ∧ ψ (G.chart hne (g.symm (QC p))) = σ.outWindow M p
    rw [← hgF]
    refine ⟨?_, ?_⟩
    · show g.symm (g _) ∈ G.nhd
      rwa [g.symm_apply_apply]
    · show ψ (G.chart hne (g.symm (g _))) = _
      rw [g.symm_apply_apply, hψF]
  · obtain ⟨-, hgF, -, hr', -⟩ := hB p h0 h1 h2
    have e' : G.diagram.strand r' s = F (p - c₀) := g.injective ((show g _ = QC p from e).trans
      hgF.symm)
    obtain ⟨rfl, hy0, hy2, hs'⟩ := hFdraw _ hr' r' s hs e'
    refine ⟨rfl, by simpa [c₀] using hy0, ?_, ?_⟩
    · simpa [c₀, sub_eq_zero] using hy2
    · have hs'' : s = s₀ + o * p 1 := by simpa [c₀] using hs'
      exact hs''
  · have h2 := haxis (y := t) (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have ec : c₀ + !₂[0, t, 0] = !₂[0, t, z₀] := by ext i; fin_cases i <;> simp [c₀]
    obtain ⟨e1, e2⟩ := hFaxis t
    refine ⟨?_, ?_⟩
    · show g (G.diagram.strand ρ (s₀ + o * t)) = _
      rw [← e1, h2.self_of_nhds, ec]
    · show fderiv ℝ g (G.diagram.strand ρ (s₀ + o * t))
        (G.diagram.framing ρ (s₀ + o * t)) = _
      rw [← e1, ← e2]
      have hd := (show (⇑g ∘ F) =ᶠ[𝓝 !₂[0, t, 0]] fun y => QC (c₀ + y) from h2).fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (g.contMDiff.contDiff.differentiable (by simp) _)
        (hFs.differentiable (by simp) _), fderiv_comp_add_left, ec] at hd
      exact DFunLike.congr_fun hd acrossDir

end DGGPR.Finger

end
