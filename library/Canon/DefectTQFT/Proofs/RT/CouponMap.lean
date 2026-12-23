/-
The map of a cobordism is linear in the colour of a coupon.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CouponLinearity

/-!
# Maps of cobordisms are linear in a coupon

The vectors of fillings are linear in the colour of each coupon, and so are the maps of cobordisms,
which carry vectors of fillings to vectors of fillings.

## Main results

* `DefectTQFT.RT.exists_isGluing_withCoupon_right`: gluings onto a cobordism with a changed coupon.
* `DefectTQFT.RT.sum_smul_map_withCoupon_eq_zero`: linearity.
-/

open CategoryTheory MonoidalCategory Set DGGPR RibbonGraphB

noncomputable section

universe w w' v u

namespace DefectTQFT.RT

/-- **Gluings onto a cobordism with a changed coupon.** -/
theorem exists_isGluing_withCoupon_right {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {ι : Type w'}
    [Fintype ι] {t : ι → k} {S S' S'' : DecoratedSurface C} {M : DecoratedCobordism S S'}
    {N : DecoratedCobordism S' S''} {V : DecoratedCobordism S S''} (h : M.IsGluing N V)
    (c : Fin N.graph.diagram.graph.coupons)
    {f : ι → (N.graph.diagram.graph.baseColour N.graph.diagram.colouring.ribbon c false ⟶
      N.graph.diagram.graph.baseColour N.graph.diagram.colouring.ribbon c true)}
    (hf : ∑ a, t a • f a = 0) :
    ∃ (cV : Fin V.graph.diagram.graph.coupons)
      (fV : ι → (V.graph.diagram.graph.baseColour V.graph.diagram.colouring.ribbon cV false ⟶
        V.graph.diagram.graph.baseColour V.graph.diagram.colouring.ribbon cV true)),
      ∑ a, t a • fV a = 0 ∧
        ∀ a, M.IsGluing (cobordismWithCoupon N c (f a)) (cobordismWithCoupon V cV (fV a)) := by
  obtain ⟨j₁, j₂, hg, hs, h1, h2, β, hβ, hw⟩ := h
  obtain ⟨z, hz, hzc, hzr⟩ := exists_mem_figure_snd N.graph c
  obtain ⟨cV, harr, himg⟩ := exists_coupon_of_mem V.graph (z := (j₂ ∘ z.1, z.2))
    (h2.superset (Or.inr ⟨z, hz, rfl⟩))
  obtain ⟨fV, hfV, hlin⟩ := exists_castFamily (k := k) (harr.trans hzc) f
  rw [range_comp, hzr] at himg
  refine ⟨cV, fV, hlin t hf, fun a => ⟨j₁, j₂, hg, hs, ?_, ?_, β, hβ, hw⟩⟩
  · show {z ∈ (graphWithCoupon V.graph cV (fV a)).figure.1 | _} = _ ∪ _
    rw [figure_fst_graphWithCoupon]
    refine h1.trans (congrArg (_ ∪ ·) ?_)
    show _ = _ '' (graphWithCoupon N.graph c (f a)).figure.1
    rw [figure_fst_graphWithCoupon]
    rfl
  · show (graphWithCoupon V.graph cV (fV a)).figure.2 = _ ∪ _
    rw [figure_snd_graphWithCoupon, himg, hfV a, h2, image_union]
    refine congrArg₂ (· ∪ ·) (recolourSquare_image_eq_self _ ?_) (map_snd_recolourSquare
      hg.injective_right _ _ (figure_snd_graphWithCoupon N.graph c (f a))).symm
    rintro _ ⟨w, -, rfl⟩ e
    obtain ⟨q, hq⟩ := e.superset (mem_image_of_mem j₂ (mem_image_of_mem _ (mem_range_self
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)))
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 hq
    exact N.graph.chart_ne_inEnd _ (plaque_mem_nhd N.graph c _) y hy

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {ι : Type w'} [Fintype ι] {t : ι → k}

/-- **Cobordisms: linearity in a coupon.** -/
theorem sum_smul_map_withCoupon_eq_zero (Z : RTTheory k θ D) {S S' : DecoratedSurface C}
    (M : DecoratedCobordism S S') (c : Fin M.graph.diagram.graph.coupons)
    {f : ι → (M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c false ⟶
      M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon c true)}
    (hf : ∑ a, t a • f a = 0) : ∑ a, t a • Z.map (cobordismWithCoupon M c (f a)) = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on_range
    (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings Z.isGraphTQFT.2.1 S)
    fun N => ?_
  change _ = (0 : Z.obj S')
  obtain ⟨V, hV⟩ := DecoratedCobordism.exists_isGluing N M
  obtain ⟨cV, fV, hfV, hglue⟩ := exists_isGluing_withCoupon_right hV c hf
  rw [← sum_smul_vector_withCoupon_eq_zero Z V cV hfV]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [Z.vector_of_isGluing (hglue a)]; rfl

end DefectTQFT.RT

end
