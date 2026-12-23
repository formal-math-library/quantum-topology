/-
The map of a coloured system is linear in the morphism at a tetrahedron.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap
import Canon.DefectTQFT.Proofs.RT.CouponMap

/-!
# Maps of coloured systems are linear in a morphism

## Main definitions

* `DefectTQFT.TetraSystem.DualData.withCoupon`: another morphism at one tetrahedron.

## Main results

* `DefectTQFT.TetraSystem.DualData.IsGraphMap.sum_smul_eq_zero`: linearity.
-/

open CategoryTheory MonoidalCategory Set DGGPR RibbonGraphB DefectTQFT.RT
open scoped Manifold

noncomputable section

universe w' w v u

namespace DefectTQFT.TetraSystem.DualData

section Definition

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {C : Type u}
  [Category.{v} C] [MonoidalCategory C]

/-- The colours `d` with the morphism `f` at the tetrahedron `t`. -/
def withCoupon (d : T.DualData C) (t : Fin T.card)
    (f : d.obj (t, T.port t false 0) ⊗ d.obj (t, T.port t false 1) ⟶
      d.obj (t, T.port t true 0) ⊗ d.obj (t, T.port t true 1)) : T.DualData C :=
  ⟨d.obj, d.obj_mate, Function.update d.coupon t f⟩

variable (d : T.DualData C) (t : Fin T.card)
  (f : d.obj (t, T.port t false 0) ⊗ d.obj (t, T.port t false 1) ⟶
    d.obj (t, T.port t true 0) ⊗ d.obj (t, T.port t true 1))

theorem coupon_withCoupon_self : (d.withCoupon t f).coupon t = f :=
  Function.update_self ..

theorem coupon_withCoupon_ne {t' : Fin T.card} (h : t' ≠ t) :
    (d.withCoupon t f).coupon t' = d.coupon t' :=
  Function.update_of_ne h ..

theorem withCoupon_self : d.withCoupon t (d.coupon t) = d := by
  rw [withCoupon, Function.update_eq_self]

end Definition

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {S S' : DecoratedSurface C}
  {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

omit [Preadditive C] [BraidedCategory C] in
/-- The figure of the dual graph with another morphism at a tetrahedron. -/
theorem figure_withCoupon {G : CobordismGraph (S := S) (S' := S') V} {d : T.DualData C}
    {hT : T.IsRegular} {hd : d.MarksMatch} (hG : G.figure = (d.ribbons hT hd).figure)
    {t : Fin T.card} {c : Fin G.diagram.graph.coupons}
    (hc : couponImage G c = range (unitSquare.domRestrict (T.plaque t)))
    {f : d.obj (t, T.port t false 0) ⊗ d.obj (t, T.port t false 1) ⟶
      d.obj (t, T.port t true 0) ⊗ d.obj (t, T.port t true 1)}
    {f' : G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true}
    (hf : Arrow.mk f' = Arrow.mk f) (hd' : (d.withCoupon t f).MarksMatch) :
    (graphWithCoupon G c f').figure = ((d.withCoupon t f).ribbons hT hd').figure := by
  have key : ∀ t' (w : unitSquare → V.carrier),
      IsSameCoupon (unitSquare.domRestrict (T.plaque t')) w →
        (range w = range (unitSquare.domRestrict (T.plaque t)) ↔ t' = t) := fun t' w hw => by
    rw [hw.range_eq]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    obtain ⟨q, hq⟩ := h.subset
      (mem_range_self (⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ : unitSquare))
    exact (T.plaque_inj q.2 ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ hq).1.symm
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · rw [figure_fst_graphWithCoupon, hG]
    exact Set.ext fun z => (d.figure_ribbons_fst hT hd z).trans
      ((d.withCoupon t f).figure_ribbons_fst hT hd' z).symm
  · rw [figure_snd_graphWithCoupon, hG, hc, hf, (d.withCoupon t f).figure_ribbons_snd hT hd']
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t', h₁, h₂⟩ := (d.figure_ribbons_snd hT hd w).1 hw
      refine ⟨t', ?_, by rwa [recolourSquare_fst]⟩
      by_cases h : t' = t
      · subst h
        rw [recolourSquare, if_pos ((key t' _ h₂).2 rfl), coupon_withCoupon_self]
        rfl
      · rw [recolourSquare, if_neg fun e => h ((key t' _ h₂).1 e), coupon_withCoupon_ne _ _ _ h, h₁]
        rfl
    · rintro ⟨t', h₁, h₂⟩
      refine ⟨(w.1, Arrow.mk (d.coupon t')), (d.figure_ribbons_snd hT hd _).2 ⟨t', rfl, h₂⟩, ?_⟩
      by_cases h : t' = t
      · subst h
        rw [recolourSquare, if_pos ((key t' _ h₂).2 rfl)]
        exact Prod.ext rfl (by rw [h₁, coupon_withCoupon_self]; rfl)
      · rw [recolourSquare, if_neg fun e => h ((key t' _ h₂).1 e)]
        exact Prod.ext rfl (by rw [h₁, coupon_withCoupon_ne _ _ _ h]; rfl)

variable (Z : RTTheory k θ r) {ι : Type w'} [Fintype ι] {c : ι → k} {n : ℤ}

/-- **The map of a coloured system is linear** in the morphism at each tetrahedron. -/
theorem sum_smul_eq_zero {d : T.DualData C} {t : Fin T.card}
    {f : ι → (d.obj (t, T.port t false 0) ⊗ d.obj (t, T.port t false 1) ⟶
      d.obj (t, T.port t true 0) ⊗ d.obj (t, T.port t true 1))} (hf : ∑ i, c i • f i = 0)
    {a : ι → (Z.obj S ⟶ Z.obj S')}
    (ha : ∀ i, (d.withCoupon t (f i)).IsGraphMap Z.map n (a i)) : ∑ i, c i • a i = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact Finset.sum_eq_zero fun i _ => isEmptyElim i
  obtain ⟨e, hB, q, q', hT, hd, G, hq, hq', hin, hout, hG, -⟩ := ha i₀
  obtain ⟨c₀, harr, himg⟩ := exists_coupon_of_mem G
    (z := (unitSquare.domRestrict ((T.map e hB).plaque t), Arrow.mk (f i₀))) <| by
      rw [hG, figure_ribbons_snd]
      exact ⟨t, congrArg Arrow.mk (coupon_withCoupon_self d t (f i₀)).symm, IsSameCoupon.refl _⟩
  obtain ⟨f', hf', hlin⟩ := exists_castFamily (k := k) harr f
  have hmap : ∀ i, ((d.withCoupon t (f i₀)).map e hB).withCoupon t (f i) =
      (d.withCoupon t (f i)).map e hB := fun i => by
    simp only [withCoupon, DualData.map]
    exact congrArg (DualData.mk _ _) (Function.update_idem ..)
  have hd' : ∀ i, ((d.withCoupon t (f i)).map e hB).MarksMatch := fun i =>
    ⟨hd.free, hd.bottom, hd.top⟩
  have key : ∀ i, a i = Z.map (cobordismWithCoupon ⟨V, G, n⟩ c₀ (f' i)) := fun i =>
    (ha i).eq Z.isGraphTQFT.1 ⟨e, hB, q, q', hT, hd' i, graphWithCoupon G c₀ (f' i), hq, hq', hin,
      hout, (figure_withCoupon hG himg (hf' i) (hmap i ▸ hd' i)).trans (by simp only [hmap]), rfl⟩
  simp only [key]
  exact sum_smul_map_withCoupon_eq_zero Z ⟨V, G, n⟩ c₀ (hlin c hf)

end DefectTQFT.TetraSystem.DualData

end
