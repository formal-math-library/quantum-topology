/-
The coupons of the graphs of a gluing.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.State.Followed
import Canon.Bridge.Proofs.CGP.State.Gluing.Data

/-!
# The coupons of a gluing

Distinct squares of a figure are disjoint, so the coupons of the graph that follows the glued
figure and those of the covering graph correspond, with changes of parameter along horizontal
lines and one label.

## Main results

* `CGP.DecoratedCobordism.GluedGraphs.exists_couponEquiv`: the correspondence.
-/

open scoped Manifold ContDiff
open BordismB QuantumGroup UnrolledSl2 Set

noncomputable section

namespace CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r]

namespace CobordismGraph

variable {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
  (T : CobordismGraph (S := S) (S' := S') W)

/-- The squares of the diagram are in the neighbourhood of the graph. -/
theorem plaque_mem_nhd (c : Fin T.diagram.graph.coupons) (q : RibbonGraphB.unitSquare) :
    T.diagram.plaque c q.1 ∈ T.nhd :=
  T.support_subset_nhd
    ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩), T.diagram.plaque_mem_openCube c _ q.2⟩

/-- A point of a square is on neither end. -/
theorem apply_ne_of_mem_figure_snd
    {w : (RibbonGraphB.unitSquare → W.carrier) × CategoryTheory.Arrow (WeightModuleB r)}
    (hw : w ∈ T.figure.2) (q : RibbonGraphB.unitSquare) :
    (∀ y, w.1 q ≠ W.inEnd y) ∧ ∀ y, w.1 q ≠ W.outEnd y := by
  obtain ⟨h, c, rfl⟩ := T.exists_of_mem_figure_snd hw
  exact ⟨T.chart_ne_inEnd h (T.plaque_mem_nhd c q), T.chart_ne_outEnd h (T.plaque_mem_nhd c q)⟩

end CobordismGraph

namespace DecoratedCobordism.GluedGraphs

variable [r.AtLeastTwo] {S S' S'' : DecoratedSurface r} {M₁ : DecoratedCobordism S S'}
  {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''}
  {j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier}
  {G₁ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    M₁.toBordismB.toOther.carrier}
  {G₂ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    M₂.toBordismB.toOther.carrier}
  {GX G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    X.toBordismB.toOther.carrier}
  (h : GluedGraphs M₁ M₂ X j₁ j₂ G₁ G₂ GX G)
include h

/-- A coupon of the covering graph is a square of the glued figure after a change of parameter,
with the label of its arrow. -/
theorem exists_square (c : Fin G.numCoupons) :
    ∃ w ∈ X.graph.figure.2, (∃ ρ, IsLevelChange ρ ∧
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ∀ hq : ρ q ∈ RibbonGraphB.unitSquare,
        G.coupon c q = X.toBordismB.toOtherDiffeomorph (w.1 ⟨ρ q, hq⟩)) ∧
      ∃ (s t : List (Canon.TangleEnd (WeightModuleB r)))
        (hX : w.2.left = RibbonGraphB.tensorList (s.map (Canon.endObject id)))
        (hY : w.2.right = RibbonGraphB.tensorList (t.map (Canon.endObject id))),
        G.label c = (Bridge.transfer r).boxLabel s t hX hY w.2.hom := by
  have hmem : (G.label c, fun p : Icc (0 : ℝ × ℝ) 1 => id (G.coupon c p)) ∈ G.couponsAlong id :=
    ⟨c, rfl⟩
  rw [h.coupons] at hmem
  rcases hmem with ⟨c₁, e₁⟩ | ⟨c₁, e₁⟩
  · obtain ⟨hl, hc⟩ := Prod.mk.inj e₁
    obtain ⟨w₁, hw₁, ⟨ρ, hρ, hK⟩, s, t, hX, hY, hlab⟩ := h.follows₁.coupon c₁
    refine ⟨(j₁ ∘ w₁.1, w₁.2), h.squares.ge (Or.inl ⟨w₁, hw₁, rfl⟩),
      ⟨ρ, hρ, fun q hq hq' => ?_⟩, s, t, hX, hY, hl.symm.trans hlab⟩
    refine (congrFun hc ⟨q, hq⟩).symm.trans ?_
    dsimp only
    rw [hK q hq hq']
    exact otherLeft_apply _
  · obtain ⟨hl, hc⟩ := Prod.mk.inj e₁
    obtain ⟨w₁, hw₁, ⟨ρ, hρ, hK⟩, s, t, hX, hY, hlab⟩ := h.follows₂.coupon c₁
    refine ⟨(j₂ ∘ w₁.1, w₁.2), h.squares.ge (Or.inr ⟨w₁, hw₁, rfl⟩),
      ⟨ρ, hρ, fun q hq hq' => ?_⟩, s, t, hX, hY, hl.symm.trans hlab⟩
    refine (congrFun hc ⟨q, hq⟩).symm.trans ?_
    dsimp only
    rw [hK q hq hq']
    exact otherRight_apply _

/-- Every square of the glued figure carries a coupon of the covering graph. -/
theorem exists_coupon
    {w : (RibbonGraphB.unitSquare → X.toBordismB.carrier) ×
      CategoryTheory.Arrow (WeightModuleB r)} (hw : w ∈ X.graph.figure.2) :
    ∃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1 = X.toBordismB.toOtherDiffeomorph '' range w.1 := by
  have key : ∀ {q}, q ∈ G.couponsAlong id → ∃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1 = range q.2 := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c, image_eq_range _ _⟩
  rcases h.squares.subset hw with ⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩
  · obtain ⟨c₁, hc₁⟩ := h.follows₁.coupon_surj w₁ hw₁
    obtain ⟨c, hc⟩ := key (h.coupons.ge (Or.inl ⟨c₁, rfl⟩))
    refine ⟨c, hc.trans ?_⟩
    rw [show (range fun p : Icc (0 : ℝ × ℝ) 1 =>
        BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁ (G₁.coupon c₁ p)) =
      BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁ '' range
        (fun p : Icc (0 : ℝ × ℝ) 1 => G₁.coupon c₁ p) from range_comp (f := fun p : Icc (0 : ℝ × ℝ) 1 => G₁.coupon c₁ p) _,
      ← image_eq_range, hc₁, image_image, ← range_comp, ← range_comp]
    exact congrArg range (funext fun q => otherLeft_apply _)
  · obtain ⟨c₁, hc₁⟩ := h.follows₂.coupon_surj w₁ hw₁
    obtain ⟨c, hc⟩ := key (h.coupons.ge (Or.inr ⟨c₁, rfl⟩))
    refine ⟨c, hc.trans ?_⟩
    rw [show (range fun p : Icc (0 : ℝ × ℝ) 1 =>
        BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂ (G₂.coupon c₁ p)) =
      BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂ '' range
        (fun p : Icc (0 : ℝ × ℝ) 1 => G₂.coupon c₁ p) from range_comp (f := fun p : Icc (0 : ℝ × ℝ) 1 => G₂.coupon c₁ p) _,
      ← image_eq_range, hc₁, image_image, ← range_comp, ← range_comp]
    exact congrArg range (funext fun q => otherRight_apply _)

/-- A point of a coupon of either graph is neither on a face nor on the seam. -/
theorem square_apply_ne
    {w : (RibbonGraphB.unitSquare → X.toBordismB.carrier) ×
      CategoryTheory.Arrow (WeightModuleB r)} (hw : w ∈ X.graph.figure.2)
    (q : RibbonGraphB.unitSquare) :
    (∀ y, X.toBordismB.toOtherDiffeomorph (w.1 q) ≠ X.toBordismB.toOther.inFace y) ∧
      (∀ y, X.toBordismB.toOtherDiffeomorph (w.1 q) ≠ X.toBordismB.toOther.outFace y) ∧
      ∀ y, w.1 q ≠ j₁ (M₁.toBordismB.outEnd y) := by
  rcases h.squares.subset hw with ⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩
  · obtain ⟨hi, ho⟩ := M₁.graph.apply_ne_of_mem_figure_snd hw₁ q
    exact h.apply_ne.1 _ hi ho
  · obtain ⟨hi, ho⟩ := M₂.graph.apply_ne_of_mem_figure_snd hw₁ q
    exact h.apply_ne.2 _ hi ho

/-- **The coupons correspond.** -/
theorem exists_couponEquiv :
    ∃ (eC : Fin GX.numCoupons ≃ Fin G.numCoupons) (σ : Fin GX.numCoupons → ℝ × ℝ → ℝ × ℝ),
      (∀ c, IsLevelChange (σ c)) ∧
      (∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, GX.coupon c q = G.coupon (eC c) (σ c q)) ∧
      ∀ c, (G.label (eC c)).bottom = (GX.label c).bottom →
        (G.label (eC c)).top = (GX.label c).top → G.label (eC c) = GX.label c := by
  have hIcc : Icc (0 : ℝ × ℝ) 1 = RibbonGraphB.unitSquare := Icc_prod_eq 0 1
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := by simp
  have hJ := X.toBordismB.toOtherDiffeomorph.injective
  have key : ∀ c, ∃ (c' : Fin G.numCoupons) (σ : ℝ × ℝ → ℝ × ℝ), IsLevelChange σ ∧
      (∀ q ∈ Icc (0 : ℝ × ℝ) 1, GX.coupon c q = G.coupon c' (σ q)) ∧
      ((G.label c').bottom = (GX.label c).bottom → (G.label c').top = (GX.label c).top →
        G.label c' = GX.label c) := by
    intro c
    obtain ⟨w, hw, ⟨ρ, hρ, hK⟩, s, t, hX, hY, hlab⟩ := h.follows.coupon c
    obtain ⟨c', hc'⟩ := h.exists_coupon hw
    obtain ⟨w', hw', ⟨ρ', hρ', hK'⟩, s', t', hX', hY', hlab'⟩ := h.exists_square c'
    have hq : ρ' 0 ∈ RibbonGraphB.unitSquare := hIcc ▸ hρ'.bijOn.mapsTo h0
    obtain ⟨_, ⟨q₁, rfl⟩, e⟩ := hc'.subset ⟨0, h0, hK' 0 h0 hq⟩
    obtain rfl := X.graph.figure_snd_eq hw hw' (p := q₁) (p' := ⟨ρ' 0, hq⟩) (hJ e)
    obtain ⟨σ, hσ, hσρ⟩ := hρ.exists_comp_inverse hρ'
    refine ⟨c', σ, hσ, fun q hq => ?_, fun hb ht => ?_⟩
    · have hσq := hσ.bijOn.mapsTo hq
      rw [hK q hq (hIcc ▸ hρ.bijOn.mapsTo hq), hK' _ hσq (hIcc ▸ hρ'.bijOn.mapsTo hσq)]
      simp only [hσρ q hq]
    · rw [hlab, hlab'] at hb ht ⊢
      have hinj : Function.Injective
          (Prod.map (Bridge.toOtherObj (r := r)) (id : Bool → Bool)) :=
        Function.Injective.prodMap (Bridge.moduleEquiv r).injective Function.injective_id
      exact (Bridge.transfer r).boxLabel_eq (List.map_injective_iff.2 hinj hb)
        (List.map_injective_iff.2 hinj ht) rfl
  choose eC σ hσ hK hbox using key
  refine ⟨Equiv.ofBijective eC ⟨fun c d e => ?_, fun c' => ?_⟩, σ, hσ, hK, hbox⟩
  · obtain ⟨q, hq, he⟩ := (hσ d).bijOn.surjOn ((hσ c).bijOn.mapsTo h0)
    exact (Prod.mk.inj (GX.injOn_coupon (show (c, (0 : ℝ × ℝ)).2 ∈ Icc (0 : ℝ × ℝ) 1 from h0)
      (show (d, q).2 ∈ Icc (0 : ℝ × ℝ) 1 from hq)
      (show GX.coupon c 0 = GX.coupon d q by rw [hK c 0 h0, hK d q hq, he, e]))).1
  · obtain ⟨w, hw, ⟨ρ, hρ, hKw⟩, -⟩ := h.exists_square c'
    have hq : ρ 0 ∈ RibbonGraphB.unitSquare := hIcc ▸ hρ.bijOn.mapsTo h0
    obtain ⟨c, hc⟩ := h.follows.coupon_surj w hw
    obtain ⟨q, hq', e⟩ := hc.superset ⟨_, ⟨⟨ρ 0, hq⟩, rfl⟩, rfl⟩
    refine ⟨c, ?_⟩
    exact (Prod.mk.inj (G.injOn_coupon
      (show (eC c, σ c q).2 ∈ Icc (0 : ℝ × ℝ) 1 from (hσ c).bijOn.mapsTo hq')
      (show (c', (0 : ℝ × ℝ)).2 ∈ Icc (0 : ℝ × ℝ) 1 from h0)
      (show G.coupon (eC c) (σ c q) = G.coupon c' 0 by
        rw [← hK c q hq', e, hKw 0 h0 hq]))).1

end DecoratedCobordism.GluedGraphs

end CGP

end
