/-
The graph of a surgery trade with the knot over the core in the column.
-/
import Canon.Bridge.Proofs.CGP.GraphTriple
import Canon.DGGPR.Proofs.ClosedInvariant.TradeClosed
import Canon.DGGPR.Proofs.ClosedInvariant.TradeShown
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing

/-!
# The graph with the knot in the column

A graph with loops has the points of the ribbons of both.  When the graph of a trade is the right
straight line in the column and the knot over the core the left one, the graph with the knot shows
straight lines there.

## Main results

* `DGGPR.Spanning.exists_of_mem_ribbons_withLoops`, `DGGPR.Spanning.coupons_withLoops`: the
  picture of a graph with loops.
* `DGGPR.Spanning.restrict_withLoops_eq_straightLines`: the column.
* `DGGPR.Spanning.IsSurgeryTrade.place_mem_ribbonSet`,
  `DGGPR.Spanning.IsSurgeryTrade.coupon_notMem_columnBox`: the drawing of the graph there.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function Metric
open RibbonSkein.OtherBridge (frame3 isPictureOf_embedded labelArrow)
open Canon (SpatialFramedLink TangleEnd CouponColour)
open Canon.Skein (RibbonPicture RibbonPoint columnBox straightLines)
open Canon.Skein.RibbonLevel (lineFraming ClosedGraph)

noncomputable section

universe v u

namespace DGGPR.Spanning

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (G : ClosedGraph C) (K : SpatialFramedLink) (c : Fin K.numComponents → C)
  (hd : Disjoint K.toFramedLink.image G.1.image)

private theorem ofGraph_withLoops :
    RibbonPicture.ofGraph (Canon.RibbonValue.withLoops G K.toFramedLink c hd).1 =
      (RibbonPicture.ofGraph (K.toFramedLink.toRibbonGraph (Coupon := CouponColour C) c).1).union
        (RibbonPicture.ofGraph G.1) :=
  RibbonPicture.ofGraph_union _ _
    (hd.mono_left (Canon.FramedLink.image_toRibbonGraph K.toFramedLink c).le)

omit G hd in
private theorem velocity_loop (i : Fin K.numComponents) (t : ℝ) :
    ((K.toFramedLink.toRibbonGraph (Coupon := CouponColour C) c).1.velocity (Sum.inl i) t : E3) =
      deriv (K.curve i) t := by
  show mfderivWithin 𝓘(ℝ) (𝓡 3) (K.curve i) univ t (1 : ℝ) = _
  rw [mfderivWithin_univ, mfderiv_eq_fderiv]
  rfl

/-- A point of the ribbons of a graph with loops is one of a loop or of the graph. -/
theorem exists_of_mem_ribbons_withLoops {q : RibbonPoint C (𝓡 3) E3}
    (hq : q ∈ (RibbonPicture.ofGraph
      (Canon.RibbonValue.withLoops G K.toFramedLink c hd).1).ribbons) :
    (∃ i t, q.framed.proj = K.curve i t ∧ (q.framed.2 : E3) = K.framing i t ∧
      (∃ r : ℝ, 0 < r ∧ (q.direction.2 : E3) = r • deriv (K.curve i) t) ∧ q.colour = c i) ∨
      q ∈ (RibbonPicture.ofGraph G.1).ribbons := by
  rw [ofGraph_withLoops] at hq
  rcases hq with ⟨i | i, t, -, r, hr, rfl⟩ | hq
  · refine Or.inl ⟨i, t, rfl, rfl, ⟨r, hr, ?_⟩, rfl⟩
    exact congrArg (fun y : E3 => r • y) (velocity_loop K c i t)
  · exact i.elim0
  · exact Or.inr hq

/-- Every point of a loop is one of the ribbons of the graph with the loops. -/
theorem exists_ribbon_withLoops (i : Fin K.numComponents) (t : ℝ) :
    ∃ q ∈ (RibbonPicture.ofGraph (Canon.RibbonValue.withLoops G K.toFramedLink c hd).1).ribbons,
      q.framed.proj = K.curve i t ∧ (q.framed.2 : E3) = K.framing i t ∧
      (q.direction.2 : E3) = deriv (K.curve i) t ∧ q.colour = c i := by
  rw [ofGraph_withLoops]
  refine ⟨_, Or.inl ⟨Sum.inl i, t, mem_univ _, 1, one_pos, rfl⟩, rfl, rfl, ?_, rfl⟩
  exact (one_smul ℝ _).trans (velocity_loop K c i t)

/-- The ribbons of a graph are among those of it with loops. -/
theorem ribbons_subset_withLoops : (RibbonPicture.ofGraph G.1).ribbons ⊆
    (RibbonPicture.ofGraph (Canon.RibbonValue.withLoops G K.toFramedLink c hd).1).ribbons := by
  rw [ofGraph_withLoops]
  exact subset_union_right

/-- Loops add no coupon. -/
theorem coupons_withLoops :
    (RibbonPicture.ofGraph (Canon.RibbonValue.withLoops G K.toFramedLink c hd).1).coupons =
      (RibbonPicture.ofGraph G.1).coupons := by
  rw [ofGraph_withLoops]
  refine union_eq_right.2 ?_
  rintro _ ⟨i, -⟩
  exact i.elim0

variable {p : C × Bool}

/-- **Two straight lines in the column**: a graph that is the right one there with a knot that is
the left one. -/
theorem restrict_withLoops_eq_straightLines (X : C)
    (hG : ∀ q ∈ (RibbonPicture.ofGraph G.1).ribbons,
      q.framed.proj ∈ columnBox (-(1 + 1)) (1 + 1) →
        q.framed.proj = !₂[strandPlace, q.framed.proj 1, 0] ∧
        (q.framed.2 : E3) = lineFraming p.2 ∧
        (∃ r : ℝ, 0 < r ∧ (q.direction.2 : E3) =
          (r * outward p.2) • EuclideanSpace.single 1 1) ∧ q.colour = p.1)
    (hGcov : ∀ y : ℝ, |y| ≤ 1 + 1 →
      !₂[strandPlace, y, 0] ∈ (RibbonPicture.ofGraph G.1).ribbonSet)
    (hGcoupon : ∀ b, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, G.1.coupon b q ∉ columnBox (-(1 + 1)) (1 + 1))
    (hK : ∀ i u, K.curve i u ∈ columnBox (-(1 + 1)) (1 + 1) →
      K.curve i u = !₂[-strandPlace, K.curve i u 1, 0] ∧ K.framing i u = lineFraming true ∧
      ∃ r : ℝ, 0 < r ∧ deriv (K.curve i) u = r • EuclideanSpace.single 1 1)
    (hKcov : ∀ y : ℝ, |y| ≤ 1 + 1 → ∃ i, !₂[-strandPlace, y, 0] ∈ range (K.curve i)) :
    (RibbonPicture.ofGraph
        (Canon.RibbonValue.withLoops G K.toFramedLink (fun _ => X) hd).1).restrict
        (columnBox (-(1 + 1)) (1 + 1)) =
      straightLines [(X, true), p] ![-strandPlace, strandPlace] (Icc (-(1 + 1)) (1 + 1)) := by
  obtain ⟨hpos, hlt⟩ := strandPlace_pos_lt
  refine Canon.Skein.restrict_eq_straightLines (fun j => ?_) (fun b q hq => ?_) (fun q hq hm => ?_)
    (fun j y hy => ?_) ?_
  · fin_cases j <;> simpa [abs_of_pos hpos] using hlt
  · obtain ⟨b', hb'⟩ : ((fun z : Icc (0 : ℝ × ℝ) 1 =>
        (Canon.RibbonValue.withLoops G K.toFramedLink (fun _ => X) hd).1.coupon b z),
        (Canon.RibbonValue.withLoops G K.toFramedLink (fun _ => X) hd).1.label b) ∈
        (RibbonPicture.ofGraph G.1).coupons := coupons_withLoops G K _ hd ▸ ⟨b, rfl⟩
    rw [show (Canon.RibbonValue.withLoops G K.toFramedLink (fun _ => X) hd).1.coupon b q =
      G.1.coupon b' q from (congrFun (congrArg Prod.fst hb') ⟨q, hq⟩).symm]
    exact hGcoupon b' q hq
  · rcases exists_of_mem_ribbons_withLoops G K _ hd hq with ⟨i, t, hp, hf, ⟨r, hr, hd'⟩, hc⟩ | hq'
    · obtain ⟨hl, hfr, r', hr', he⟩ := hK i t (hp ▸ hm)
      refine ⟨0, K.curve i t 1, hp.trans hl, hf.trans hfr, ⟨r * r', mul_pos hr hr', ?_⟩, hc⟩
      refine hd'.trans ((congrArg (fun z : E3 => r • z) he).trans ?_)
      simp [smul_smul, Canon.Skein.rowSign]
      rfl
    · obtain ⟨hl, hfr, ⟨r, hr, he⟩, hc⟩ := hG q hq' hm
      refine ⟨1, q.framed.proj 1, hl, hfr, ⟨r, hr, ?_⟩, hc⟩
      refine he.trans ?_
      cases hb : p.2 <;> simp [Canon.Skein.rowSign, outward, hb]
  · have hy' : |y| ≤ 1 + 1 := abs_le.2 hy
    fin_cases j
    · obtain ⟨i, t, ht⟩ := hKcov y hy'
      obtain ⟨q, hq, hp, -⟩ := exists_ribbon_withLoops G K (fun _ => X) hd i t
      exact ⟨q, hq, hp.trans ht⟩
    · obtain ⟨q, hq, hp⟩ := hGcov y hy'
      exact ⟨q, ribbons_subset_withLoops G K _ hd hq, hp⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> linarith

namespace IsSurgeryTrade

variable {S S' : DecoratedSurface C} {G : C}
  {f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
    RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))}
  {V W : DecoratedCobordism S S'} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
  {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
  (h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
    graph rest)
  (hleft : ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
    χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0))
  {g : E3 → V.toBordismB.carrier} {O : Set E3}
  (hg : ∀ x ∈ O, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) g x ∧
    Injective (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x))
  (hginj : InjOn g O)
  (hgerm : ∀ v ∈ ball (0 : E3) 4, v ∈ O ∧ g =ᶠ[𝓝 v] χ ∘ columnCoords)
  (P : InManifold.Drawing C (Manifold.Orientation.euclidean 3))
  (hP : P.chart '' P.diagram.support ⊆ O)
  (hfig : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (g ∘ P.chart) P.diagram.figure = graph)
  (R : P.diagram.Realisation)

include h hg hginj hgerm hP hfig

include hleft in
/-- A drawing of the graph covers the right place. -/
theorem place_mem_ribbonSet (y : ℝ) (hy : |y| ≤ 1 + 1) :
    !₂[strandPlace, y, 0] ∈ (RibbonPicture.ofGraph (R.embedded P.diagram.colourLabelling
      P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).1).ribbonSet := by
  have hcol : (!₂[strandPlace, y, 0] : E3) ∈ columnBox (-(1 + 1)) (1 + 1) :=
    ⟨by simpa [abs_of_pos strandPlace_pos_lt.1] using strandPlace_pos_lt.2.le, by simp,
      by simpa using abs_le.1 hy⟩
  have hb := closedBall_subset_ball (by norm_num : (3 : ℝ) < 4)
    (columnBox_subset_closedBall hcol)
  obtain ⟨ζ, hζ, he⟩ := h.mem_graph_place hleft y
  obtain ⟨⟨x, a, b, c⟩, hz, rfl⟩ := ((image_graph_eq_of_image_eq hg P hP hfig).1.symm ▸ hζ :
    ζ ∈ _ '' P.graph.strands)
  have hx : x = !₂[strandPlace, y, 0] :=
    IsSurgeryTrade.eq_of_reading_eq hginj hgerm (fst_mem_of_mem_strands P hP hz) hb he
  obtain ⟨q, hq, hp, -⟩ := (isPictureOf_embedded P R P.isEmbeddingOn).exists_ribbon hz
  exact ⟨q, hq, hp.trans hx⟩

/-- A drawing of the graph has its coupons outside the column. -/
theorem coupon_notMem_columnBox (b) (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    (R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
      P.diagram.not_isFree_empty).1.coupon b q ∉ columnBox (-(1 + 1)) (1 + 1) := by
  have hpic := isPictureOf_embedded P R P.isEmbeddingOn
  revert b hpic
  generalize R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty = T
  intro b hpic hcol
  have hb := closedBall_subset_ball (by norm_num : (3 : ℝ) < 4)
    (columnBox_subset_closedBall hcol)
  have hw : ((fun z : unitSquare => T.1.coupon b z), labelArrow (T.1.label b)) ∈
      P.graph.coupons :=
    hpic.coupons_eq.superset ⟨b, rfl, .refl _⟩
  have hm := (mem_coupons_iff_of_image_eq hg hginj P hP hfig
    (apply_mem_of_mem_coupons P hP hw)).1 hw
  have hq' : q ∈ unitSquare := by simpa [unitSquare, mem_prod, Prod.le_def, and_assoc,
    and_left_comm] using hq
  have hm' : ((g ∘ fun z : unitSquare => T.1.coupon b z, labelArrow (T.1.label b)) :
      (unitSquare → _) × Arrow C) ∈ rest.2 := h.graph_coupons_eq ▸ hm
  exact h.rest_coupons _ hm' ⟨q, hq'⟩
    ⟨columnCoords (T.1.coupon b q),
      columnSlab_subset_column (columnCoords_mem_columnSlab _),
      ((hgerm _ hb).2.self_of_nhds).symm⟩

end IsSurgeryTrade

end DGGPR.Spanning

end
