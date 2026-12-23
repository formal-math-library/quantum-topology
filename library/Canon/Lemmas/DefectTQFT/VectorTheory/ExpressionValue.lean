import Canon.Lemmas.DefectTQFT.VectorTheory.ArcValue

/-!
# The Reshetikhin–Turaev functor of vector spaces is read off from drawings

The entries of the value of an expression in elementary graphs, coloured by vector spaces, are the
sums over the basis indices of the ribbons of its drawing.

## Main results

* `RibbonDiagramB.VectorSpaces.drawnValue_eq_value`: the entries of an expression.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe u

noncomputable section

namespace RibbonDiagramB.VectorSpaces

variable {k : Type u} [Field k] {X Y : Row k}

/-- The free end of a leg of a coupon. -/
theorem legCurve_free : ∀ p : Leg X Y, legCurve p (level !p.isLeft) =
    Sum.elim (fun j => (1 / 2, rowY X j, 0)) (fun j => (1 / 2, rowY Y j, 1)) p
  | .inl j => (isVerticalEnd_leg false (rowY X j)).1.trans (by simp [level])
  | .inr j => (isVerticalEnd_leg true (rowY Y j)).1.trans (by simp [level])

/-- The values of a coupon. -/
theorem drawnValue_coupon (f : obj X ⟶ obj Y) {D : Diagram (boundary X) (boundary Y)}
    (hD : D.figure = (RibbonDiagramB.coupon X Y f).figure) (a : Index X) (b : Index Y) :
    drawnValue D a b = matrix f b a := by
  rw [drawnValue, Diagram.network_eq_of_figure_eq (hD.trans (figure_couponDrawing f).symm)]
  let D₀ := couponDrawing f
  let e : Leg X Y ≃ Fin D₀.graph.ribbons := legEquivFin X Y
  have hb := DefectTQFT.bijOn_labels_iUnion
    (V := fun r => Module.finrank k (D₀.colouring.ribbon r))
    (x := fun r => D₀.strand r (level !(e.symm r).isLeft)) D₀.isClosed_image_strand
    D₀.isPreconnected_image_strand (fun _ _ h => D₀.disjoint_image_strand h)
    fun r => mem_image_of_mem _ (Diagram.level_mem _)
  rw [← Diagram.points_network] at hb
  have hfree : ∀ p, D₀.strand (e p) (level !p.isLeft) =
      Sum.elim (fun j => (1 / 2, rowY X j, 0)) (fun j => (1 / 2, rowY Y j, 1)) p := fun p => by
    rw [← legCurve_free]
    exact congrArg (fun q : Leg X Y => legCurve q (level !p.isLeft)) (e.symm_apply_apply p)
  -- the labels are determined at the free ends
  have hrow : ∀ c : ℝ × ℝ × ℝ → ℕ,
      ((rowPoints X 0).map c = flat a ∧ (rowPoints Y 1).map c = flat b) ↔
        (fun r => c (D₀.strand r (level !(e.symm r).isLeft))) =
          fun r => Sum.elim (entryIndex a) (entryIndex b) (e.symm r) := fun c => by
    rw [map_rowPoints_eq_flat_iff, map_rowPoints_eq_flat_iff, funext_iff, funext_iff, funext_iff,
      e.surjective.forall]
    simp only [e.symm_apply_apply, hfree, Sum.forall, Function.comp_apply, Sum.elim_inl,
      Sum.elim_inr]
  obtain ⟨c, hc, hc'⟩ := hb.surjOn (show (fun r => Sum.elim (entryIndex a) (entryIndex b)
      (e.symm r)) ∈ {l : Fin D₀.graph.ribbons → ℕ | ∀ r, l r <
        Module.finrank k (D₀.colouring.ribbon r)} from fun r => by
    have h : ∀ p : Leg X Y, Sum.elim (entryIndex a) (entryIndex b) p <
        Module.finrank k (legCol p : FGModuleCat k) := by
      rintro (j | j)
      exacts [entryIndex_lt a j, entryIndex_lt b j]
    exact h _)
  refine (DefectTQFT.Network.value_of_unique hc ((hrow c).2 hc') fun c' h h' =>
    hb.injOn h hc (((hrow c').1 h').trans hc'.symm)).trans ?_
  obtain ⟨ha, hb⟩ := (hrow c).2 hc'
  have hconst : ∀ r t t', c (D₀.strand r (level t)) = c (D₀.strand r (level t')) := fun r t t' =>
    D₀.label_eq (D₀.strand_contDiff r).continuous (by
      rw [D₀.image_fst_points_network]
      exact subset_iUnion (fun r => D₀.strand r '' Icc 0 1) r) hc (Diagram.level_mem t)
      (Diagram.level_mem t')
  have hlegs : ∀ top, ((D₀.graph.legs (0 : Fin 1) top).map fun b => c (D₀.strand b.1 (level b.2))) =
      if top then flat b else flat a := fun top => by
    have : ((D₀.graph.legs (0 : Fin 1) top).map fun b => c (D₀.strand b.1 (level b.2))) =
        (legList X Y top).map fun z => c (D₀.strand (e z.1) (level !z.1.isLeft)) :=
      List.map_map.trans (List.map_congr_left fun z _ => hconst (e z.1) _ _)
    rw [this]
    simp only [hfree]
    cases top
    · simp only [legList, Bool.false_eq_true, if_false, List.map_ofFn]
      exact (map_rowPoints X 0 c).symm.trans ha
    · simp only [legList, if_true, List.map_ofFn]
      exact (map_rowPoints Y 1 c).symm.trans hb
  refine (D₀.weight_network c).trans ((Fin.prod_univ_one _).trans ?_)
  have hq : D₀.couponRow (0 : Fin 1) = (ends X, ends Y,
      Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) :=
    couponRow_mem_couponRows (.coupon X Y f) (figure_couponDrawing f) (0 : Fin 1)
  refine .trans ?_ (couponEntry_eq f a b)
  exact congr (congrArg₂ couponEntry hq (hlegs false)) (hlegs true)

/-- **The Reshetikhin–Turaev functor of vector spaces, read off from drawings**: the entries of the
value of an expression are the sums, over the basis indices of the ribbons of its drawing with given
indices at the ends, of the products of the entries of the coupons. -/
theorem drawnValue_eq_value : ∀ {X Y : Row k} (E : RibbonDiagramB (FGModuleCat.{u} k) X Y)
    {D : Diagram (boundary X) (boundary Y)}, D.figure = E.figure → ∀ (a : Index X) (b : Index Y),
      drawnValue D a b = value E b a
  | _, _, .id X, D, hD, a, b =>
    (drawnValue_tube contDiff_const rfl rfl (hD.trans (boundary X).tubeFigure_one.symm) a b).trans
      (value_id_apply a b).symm
  | _, _, .comp f g, D, hD, a, b => by
    obtain ⟨F, hF⟩ := f.isDrawn
    obtain ⟨G, hG⟩ := g.isDrawn
    rw [figure, ← hF, ← hG] at hD
    rw [drawnValue_stack hD, value_comp, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ => (mul_comm _ _).trans
      (congrArg₂ (· * ·) (drawnValue_eq_value g hG y b) (drawnValue_eq_value f hF a y))
  | _, _, .tensor f g, D, hD, a, b => by
    obtain ⟨F, hF⟩ := f.isDrawn
    obtain ⟨G, hG⟩ := g.isDrawn
    rw [figure, ← hF, ← hG] at hD
    refine (drawnValue_tensor hD a.1 b.1 a.2 b.2).trans ?_
    rw [drawnValue_eq_value f hF, drawnValue_eq_value g hG]
    exact (value_tensor f g a.1 b.1 a.2 b.2).symm
  | _, _, .struct s, D, hD, a, b => (drawnValue_struct s hD a b).trans (value_struct s a b).symm
  | _, _, .crossing X Y, D, hD, a, b => by
    refine (drawnValue_crossing (contDiff_cross _ _ _) (contDiff_cross _ _ _)
      (Block.slide3_zero _ _ _ _) (Block.slide3_one _ _ _ _) (Block.slide3_zero _ _ _ _)
      (Block.slide3_one _ _ _ _) hD a b).trans (.trans ?_ (matrix_crossing a.1 a.2 b.1 b.2).symm)
    exact if_congr (Prod.mk_inj.trans and_comm).symm rfl rfl
  | _, _, .crossingInv X Y, D, hD, a, b => by
    refine (drawnValue_crossing (contDiff_cross _ _ _) (contDiff_cross _ _ _)
      (Block.slide3_zero _ _ _ _) (Block.slide3_one _ _ _ _) (Block.slide3_zero _ _ _ _)
      (Block.slide3_one _ _ _ _) hD a b).trans (.trans ?_ (matrix_crossing a.1 a.2 b.1 b.2).symm)
    exact if_congr (Prod.mk_inj.trans and_comm).symm rfl rfl
  | _, _, .twist X, D, hD, a, b =>
    (drawnValue_tube Block.contDiff_fullTurn Block.fullTurn_zero Block.fullTurn_one hD a b).trans
      (value_id_apply a b).symm
  | _, _, .twistInv X, D, hD, a, b =>
    (drawnValue_tube (P := fun t => Block.fullTurn (1 - t))
      (Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id))
      (by rw [sub_zero, Block.fullTurn_one]) (by rw [sub_self, Block.fullTurn_zero]) hD a b).trans
      (value_id_apply a b).symm
  | _, _, .cup V, D, hD, a, b => (drawnValue_cup V hD a b.1 b.2).trans (matrix_cup V b.1 b.2).symm
  | _, _, .cap V, D, hD, a, b => (drawnValue_cap V hD a.1 a.2 b).trans (matrix_cap V a.1 a.2).symm
  | _, _, .coupon X Y f, D, hD, a, b => drawnValue_coupon f hD a b

end RibbonDiagramB.VectorSpaces

end
