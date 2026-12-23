/-
The vector of the ball with an arc is not zero.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.Seam
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Sphere
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereGluing
import Canon.Lemmas.TensorCat.PremodularTrace

/-!
# The vector of the ball with an arc is not zero

The ball with an arc whose coupon is an isomorphism of simple objects glues with a graph outside
to the 3-sphere with the closed straight diagram in one chart.  With the coupons chosen from the
duality and the twist the diagram has the dimension of the colour as its value, so the vector of
the ball is not zero.

## Main results

* `DefectTQFT.ArcBall.exists_isGluing_closedDrawing`: the gluing.
* `DefectTQFT.ArcBall.exists_fillingVector_arcInBall_ne_zero`: the vector is not zero.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat DGGPR
  DGGPR.Spanning
open CGP.UnitBall (ballLift ballFlip ballVal radialTwist)
open DefectTQFT.HandlebodyModel (figure_eq_image upright_of_eq presentedVal_of_empty
  closedValue_plain_sphere_ne_zero)

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

section Gluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The ball with the arc glues to the closed straight diagram in the 3-sphere.** -/
theorem exists_isGluing_closedDrawing :
    ∃ M : CGP.UnitBall.Model, ∀ (c : Bool → C) (e : c true ⟶ (c false)ᘁ)
      (g : 𝟙_ C ⟶ c true ⊗ (c true)ᘁ) (f : (c false)ᘁ ⊗ (c true)ᘁ ⟶ 𝟙_ C)
      (H : Diagram (RibbonDiagramB.boundary
        (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))),
      H.figure = (closingExpr g e f).figure →
      ∃ N : DecoratedCobordism (arcSphere ![c true, c false]) DecoratedSurface.empty,
        (⟨M.W, arcInBall M ![c true, c false] e, 0⟩ :
          DecoratedCobordism DecoratedSurface.empty (arcSphere ![c true, c false])).IsGluing N
            (closedDrawing H) := by
  obtain ⟨M, φ, j₁, j₂, hφ, hd, hR, h0, hglue, hj₁, hj₂, hseam⟩ :=
    CGP.UnitBall.exists_model_halves
  refine ⟨M, fun c e g f H hH => ?_⟩
  obtain ⟨G, hG, -⟩ := exists_outerGraph M g f
  refine ⟨⟨M.W.reverse, G, 0⟩, ?_⟩
  set T := (closedDrawing H).graph
  have hT : T.figure = Figure.image (𝓡∂ (2 + 1)) closingLift
      (closingBands (c true) (c false), ({(unitSquare.domRestrict startSquare, Arrow.mk g),
        (unitSquare.domRestrict middleSquare, Arrow.mk e),
        (unitSquare.domRestrict stopSquare, Arrow.mk f)} :
          Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C))) := by
    refine Eq.trans ?_ (congrArg (Figure.image (𝓡∂ (2 + 1)) closingLift)
      (figure_map_closingMap g e f))
    rw [← hH]
    refine Eq.trans ?_ (Figure.image_map (fun p => contMDiff_closingLift.mdifferentiableAt (by simp))
      (contDiff_closingMap.differentiable (by simp)) H.figure).symm
    exact figure_eq_image T rfl rfl fun _ => rfl
  have hA : (arcInBall M ![c true, c false] e).figure.map j₁ = Figure.image (𝓡∂ (2 + 1)) closingLift
      (curveBand (planeCurve leftHeight) (0, 1, 0) (-1) (Ico (1 / 4) 1) (c true) ∪
        curveBand (planeCurve leftHeight) (0, 1, 0) 1 (Ioc (-1) (-(1 / 4))) (c false),
        {(unitSquare.domRestrict middleSquare, Arrow.mk e)}) := by
    refine Prod.ext (map_arcInBall_fst hφ hd hR h0 hj₁ c e)
      ((map_arcInBall_snd hR hj₁ ![c true, c false] e).trans (Set.ext fun w => ?_))
    exact ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  have hB : G.figure.map j₂ = Figure.image (𝓡∂ (2 + 1)) closingLift
      (⋃ r : Fin 3, curveBand (outerCurve r) (0, 1, 0) (-1)
        (Icc 0 1 ∩ outerCurve r ⁻¹' {v | 1 < radSq v}) ((![c true, c false, c true] : Fin 3 → C) r),
        {(unitSquare.domRestrict startSquare, Arrow.mk g),
          (unitSquare.domRestrict stopSquare, Arrow.mk f)}) := by
    rw [hG]
    refine Prod.ext (map_outerRibbons_fst (M := M) hj₂ g f)
      ((map_outerRibbons_snd (M := M) hj₂ g f).trans ?_)
    ext w
    simp [Figure.image]
  refine FurtherTheory.FRSCorrelator.isGluing_of_image hglue closingLift_injective
    (fun v => (hseam _).trans (closingLift_mem_equator_iff v)) (fun i => ?_) hT hA hB
    (sep_closingBands _ _) (by ext; simp; tauto) fun p => (fst_closingBands_seam _ _).trans ?_
  · rw [hj₁]
    exact congrArg closingLift (FurtherTheory.FRSCorrelator.radialTwist_endPoint M hR h0 i)
  · simp [Fin.exists_fin_two, ribbonSign]

end Gluing

section Value

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : IsModular k θ) (hD : D ^ 2 = premodularDim k θ) (Z : RTTheory k θ D)

include hθ hD in
/-- The number of a drawing of the diagram is its value times that of the sphere without
ribbons. -/
theorem closedValue_closedDrawing {X Y : C} {g : 𝟙_ C ⟶ X ⊗ Xᘁ} {e : X ⟶ Yᘁ}
    {f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C}
    (H : Diagram (RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))))
    (hH : H.figure = (closingExpr g e f).figure) {s : k}
    (hs : RibbonDiagramB.eval θ (closingExpr g e f) = s • 𝟙 (𝟙_ C)) :
    closedValue Z.map Z.unit (closedDrawing H) = s * closedValue Z.map Z.unit
      (DecoratedCobordism.plain (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0) := by
  have hA : (RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).pts = ∅ := rfl
  set V₁ : Diagram _ _ := Diagram.void hA hA
  have hcol : ∀ d : Diagram (RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))),
      RT.drawingColumn (RibbonDiagramB.boundary FreeMonoidalCategory.unit)
        (RibbonDiagramB.boundary FreeMonoidalCategory.unit) d.figure = d.figure := fun d => by
    refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ⟨Or.inl (Or.inr hz), ?_⟩⟩) rfl
    · rintro ⟨(⟨w, ⟨a, ha, -⟩, -⟩ | hz) | ⟨w, ⟨a, ha, -⟩, -⟩, -⟩
      · exact False.elim ha
      · exact hz
      · exact False.elim ha
    · have h : z.1 ∈ openCube := support_subset_openCube_of_pts_eq_empty d hA hA
        (by rw [d.support_eq_figure]; exact Or.inl ⟨z, hz, rfl⟩)
      simp only [openCube, openSquare, mem_prod, mem_Ioo, mem_ofPred_eq] at h
      exact ⟨⟨⟨h.1.1.1.le, h.1.1.2.le⟩, h.1.2.1.le, h.1.2.2.le⟩,
        by linarith [h.2.1], by linarith [h.2.2]⟩
  have hd : ∀ a c, ∀ q ∈ unitSquare, ((![H, V₁] a).plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((![H, V₁] a).plaque c) q (0, 1) = (0, 0, s) := by
    refine Fin.forall_fin_two.2 ⟨fun c q hq => ?_, fun c => c.elim0⟩
    have hm : (unitSquare.domRestrict (H.plaque c), Arrow.mk (H.colouring.coupon c)) ∈
        H.figure.2 := ⟨c, rfl⟩
    rw [hH] at hm
    obtain ⟨a, t, ww, hh, hpos, he⟩ := exists_flatPlaque_closingExpr _ _ _ hm
    exact upright_of_eq ((H.plaque_contDiff c).differentiable (by simp)) hpos he hq
  have key := Z.sum_mul_closedValue_drawings_eq_zero
    (RibbonDiagramB.isCentred_boundary _) (RibbonDiagramB.isCentred_boundary _) hθ hD
    ![H, V₁] hd ![1, -s]
    (by
      have e1 := presentedVal_of_empty hθ.1.2 hA hA (RibbonDiagramB.isCentred_boundary _)
        (RibbonDiagramB.isCentred_boundary _) V₁ (Diagram.void_figure hA hA) rfl
      have e2 := RibbonDiagramB.hasValue_presentedVal hθ.1.2 (closingExpr g e f) H hH
      rw [hs] at e2
      erw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id] at e2
      simp [Fin.sum_univ_two, e1, e2])
    (V := ![closedDrawing H, DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) 0])
    (B := BordismB.sphere 2) (rest := (∅, ∅)) (n := 0)
    isSpaceChart_closingChart (subset_univ _) (fun z hz => hz.elim) (fun w hw => hw.elim)
    (by
      refine Fin.forall_fin_two.2 ⟨⟨Diffeomorph.refl (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞,
          CGP.isBordismEquiv_refl _, rfl, ?_⟩,
        ⟨Diffeomorph.refl (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞,
          CGP.isBordismEquiv_refl _, rfl, ?_⟩⟩
      · simp only [Matrix.cons_val_zero]
        rw [hcol]
        refine (BordismFigure.map_id_eq (X := (BordismB.sphere 2).carrier) _).trans ?_
        refine Eq.trans ?_ (bot_sup_eq _).symm
        exact figure_eq_image (closedDrawing H).graph rfl rfl fun _ => rfl
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hcol]
        refine (congrArg _ (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans ?_
        refine Eq.trans ?_ (bot_sup_eq _).symm
        refine Eq.trans ?_ (congrArg _ (Diagram.void_figure _ _)).symm
        simp [BordismFigure.map, Figure.image]
        exact image_empty _)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    neg_mul, ← sub_eq_add_neg, sub_eq_zero] at key
  exact key

include hθ hD in
/-- **The vector of a ball with one arc of simple colour is not zero.** -/
theorem exists_fillingVector_arcInBall_ne_zero :
    ∃ M : CGP.UnitBall.Model, ∀ (c : Bool → C) [Simple (c true)] (e : c true ≅ (c false)ᘁ),
      fillingVector Z.map Z.unit (⟨M.W, arcInBall M ![c true, c false] e.hom, 0⟩ :
        DecoratedCobordism DecoratedSurface.empty (arcSphere ![c true, c false])) ≠ 0 := by
  have := hθ.1.1
  obtain ⟨M, hM⟩ := exists_isGluing_closedDrawing (C := C)
  refine ⟨M, fun c _ e => ?_⟩
  let f : (c false)ᘁ ⊗ (c true)ᘁ ⟶ 𝟙_ C :=
    ((e.inv ≫ θ.hom.app (c true)) ▷ ((c true)ᘁ : C)) ≫
      ((β_ (c true) ((c true)ᘁ : C)).hom ≫ ε_ (c true) ((c true)ᘁ : C))
  let g : 𝟙_ C ⟶ c true ⊗ (c true)ᘁ := η_ (c true) ((c true)ᘁ : C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  have heval : RibbonDiagramB.eval θ (closingExpr g e.hom f) =
      endScalar k (ribbonDim θ (c true)) • 𝟙 (𝟙_ C) := by
    rw [endScalar_smul_id_eq hu, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
    show g ≫ (e.hom ⊗ₘ 𝟙 ((c true)ᘁ : C)) ≫ 𝟙 ((c false)ᘁ ⊗ (c true)ᘁ) ≫ f = _
    simp only [f, g, tensorHom_id, Category.id_comp]
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  obtain ⟨H, hH⟩ := RibbonDiagramB.isDrawn (closingExpr g e.hom f)
  obtain ⟨N, hN⟩ := hM c e.hom g f H hH
  intro h0
  refine mul_ne_zero (endScalar_ribbonDim_ne_zero k θ (c true))
    (closedValue_plain_sphere_ne_zero hθ hD Z 0) ?_
  rw [← closedValue_closedDrawing hθ hD Z H hH heval, closedValue, Z.vector_of_isGluing hN, h0,
    map_zero, map_zero]

end Value

end DefectTQFT.ArcBall

end
