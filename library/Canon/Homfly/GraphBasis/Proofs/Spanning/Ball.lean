/-
The values of figures that differ in one straight ball.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.BallUpright
import Canon.Homfly.GraphBasis.Proofs.Spanning.Insertion
import Canon.Homfly.GraphBasis.Proofs.Spanning.Moved
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# The value of a straight ball

If a shown figure is a straight ball between two rows in an embedded column, then every diagram
between the rows may take the place of the ball, and a local function depends only on, and
linearly on, the value of the diagram.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.exists_ballMap`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S₀ S : DecoratedSurface C} {M : DecoratedCobordism S₀ S}
  {X Y : FreeMonoidalCategory (C × Bool)} {δ : ℝ} {Γ rest : Figure C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a figure in the column, of a straight ball or a column figure. -/
theorem IsStraightBall.mem_column (hΓ : IsStraightBall X Y δ Γ) :
    (∀ z ∈ Γ.1, z.1 ∈ column) ∧ ∀ w ∈ Γ.2, ∀ q, w.1 q ∈ column :=
  ⟨fun _ hz => columnSlab_subset_column (hΓ.mem_slab hz).2,
    fun w hw q => middleBox_subset_column δ hΓ.pos (hΓ.coupons w hw q)⟩

/-- The points of the figure of a diagram in the column. -/
theorem mem_column_diagramColumnFigure
    (F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) :
    (∀ z ∈ (diagramColumnFigure F).1, z.1 ∈ column) ∧
      ∀ w ∈ (diagramColumnFigure F).2, ∀ q, w.1 q ∈ column := by
  refine ⟨fun z hz => columnSlab_subset_column hz.2, ?_⟩
  rintro _ ⟨c, rfl⟩ q
  have h := F.plaque_mem_openCube c q q.2
  exact ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩,
    le_trans (by norm_num) h.2.1.le, le_trans h.2.2.le (by norm_num)⟩

/-- **A shown straight ball in a box with a place for every diagram.** -/
theorem exists_ball_box (hΓ : IsStraightBall X Y δ Γ) {U : Set (ℝ × ℝ × ℝ)}
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hU : IsOpen U) (hcol : column ⊆ U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hinj : InjOn Ψ U) (hmaps : MapsTo Ψ U (drawingSpace M))
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
      (fderiv ℝ Ψ p (0, 0, 1)))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ Ψ '' columnSlab) (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ Ψ '' column)
    (hshown : IsShown M (rest ⊔ Γ.map Ψ)) :
    ∃ (H g₂ : SpaceDiffeo) (o : ℝ × ℝ × ℝ) (ε : ℝ) (U₀ : Set (ℝ × ℝ × ℝ)),
      0 < ε ∧ IsOpen U₀ ∧ column ⊆ U₀ ∧ IsSupportedIn H (drawingSpace M) ∧
      IsSupportedIn g₂ (drawingSpace M) ∧ MapsTo (boxMap o ε) U₀ (drawingSpace M) ∧
      (∀ z ∈ (rest.map H).1, z.1 ∉ boxMap o ε '' columnSlab) ∧
      (∀ w ∈ (rest.map H).2, ∀ q, w.1 q ∉ boxMap o ε '' column) ∧
      (∀ F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
        (rest ⊔ (diagramColumnFigure F).map Ψ).map H =
          rest.map H ⊔ (diagramColumnFigure F).map (boxMap o ε) ∧
        IsShown M (rest.map H ⊔ (diagramColumnFigure F).map (boxMap o ε))) ∧
      ∃ F₀ : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
        (rest ⊔ Γ.map Ψ).map (H.trans g₂) =
          rest.map H ⊔ (diagramColumnFigure F₀).map (boxMap o ε) := by
  obtain ⟨D, hD, g, hg, he⟩ := hshown
  have hgd : ∀ f : SpaceDiffeo, Differentiable ℝ f := fun f =>
    f.contMDiff.contDiff.differentiable (by simp)
  have hΨd : ∀ p ∈ U, DifferentiableAt ℝ Ψ p := fun p hp =>
    (hΨ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  obtain ⟨φ, o, ε, U₀, hε, hU₀, hcol₀, hU₀U, hφ, hbox, hboxO⟩ := exists_column_box
    (isOpen_drawingSpace M) hU hcol (Ψ := ⇑g ∘ Ψ) (g.contMDiff.contDiff.comp_contDiffOn hΨ)
    (g.injective.comp_injOn hinj) (fun p hp => hg.apply_mem_iff.2 (hmaps hp)) fun p hp => by
      rw [fderiv_comp p (hgd g _) (hΨd p hp)]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [det3_map]
      exact mul_pos (hg.1 _) (hdet p hp)
  have hε0 := hε.ne'
  have hcube : ∀ p ∈ column, boxMap o ε p ∈ openCube := fun p hp => (hboxO (hcol₀ hp)).2
  have hN : ∀ p ∈ column, boxMap o ε p ∈ M.graph.nhd := fun p hp => (hboxO (hcol₀ hp)).1
  have hΨ₀ : ∀ p ∈ U₀, DifferentiableAt ℝ Ψ p := fun p hp => hΨd p (hU₀U hp)
  have hmove : ∀ (G : Figure C), (∀ z ∈ G.1, z.1 ∈ column) → (∀ w ∈ G.2, ∀ q, w.1 q ∈ column) →
      ∀ (h : SpaceDiffeo) {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)}, IsOpen V →
      column ⊆ V → EqOn (⇑((g.trans φ).trans h) ∘ Ψ) f (U₀ ∩ V) →
      (G.map Ψ).map ((g.trans φ).trans h) = G.map f :=
    fun G h₁ h₂ h f V hV hcV heq => map_map_of_eqOn (hU₀.inter hV)
      (fun p hp => hΨ₀ p hp.1) (hgd _) (fun z hz => ⟨hcol₀ (h₁ z hz), hcV (h₁ z hz)⟩)
      (fun w hw q => ⟨hcol₀ (h₂ w hw q), hcV (h₂ w hw q)⟩) heq
  have hfig : (innerFigure D.figure).map φ = rest.map (g.trans φ) ⊔ Γ.map (boxMap o ε) := by
    rw [he, ← map_trans, Figure.map_sup]
    congr 1
    refine map_map_of_eqOn hU₀ hΨ₀ (hgd _) (fun z hz => hcol₀ (hΓ.mem_column.1 z hz))
      (fun w hw q => hcol₀ (hΓ.mem_column.2 w hw q)) fun p hp => hbox hp
  have hrφ : ∀ w ∈ (rest.map (g.trans φ)).2, ∀ q, w.1 q ∉ boxMap o ε '' column := by
    rintro _ ⟨w, hw, rfl⟩ q ⟨p, hp, e⟩
    rw [← hbox (hcol₀ hp)] at e
    exact hrest' w hw q ⟨p, hp, (g.trans φ).injective e⟩
  obtain ⟨g₁, g₂, hg₁, hg₂, ⟨V, hV, hcV, hgV⟩, ⟨K, hK, hKm, hKfix⟩, hup⟩ :=
    exists_upright_box hΓ D (isOpen_drawingSpace M)
      (fun c q hq => ⟨hD ⟨D.plaque_mem_support c hq, D.plaque_mem_openCube c q hq⟩,
        D.plaque_mem_openCube c q hq⟩) hφ hε (fun p hp => hboxO (hcol₀ hp)) hfig hrφ
  obtain ⟨D₂, hD₂, hD₂fig⟩ := exists_moved D hD (g := φ.trans (g₁.trans g₂))
    (hφ.trans (hg₁.trans hg₂)) inter_subset_left inter_subset_right hup
  set H := (g.trans φ).trans g₁ with hH
  set V' := boxMap o ε ⁻¹' V
  have hV' : IsOpen V' := hV.preimage contDiff_boxMap.continuous
  have hcV' : column ⊆ V' := fun p hp => hcV (mem_image_of_mem _ hp)
  have hHbox : EqOn (⇑H ∘ Ψ) (boxMap o ε) (U₀ ∩ V') := fun p hp => by
    show g₁ ((g.trans φ) (Ψ p)) = _
    rw [show (g.trans φ) (Ψ p) = boxMap o ε p from hbox hp.1]
    exact hgV hp.2
  have hslab : ∀ z ∈ (rest.map H).1, z.1 ∉ boxMap o ε '' columnSlab := by
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    rw [← hHbox ⟨hcol₀ (columnSlab_subset_column hp), hcV' (columnSlab_subset_column hp)⟩] at e
    exact hrest z hz ⟨p, hp, H.injective e⟩
  have hslab' : ∀ w ∈ (rest.map H).2, ∀ q, w.1 q ∉ boxMap o ε '' column := by
    rintro _ ⟨w, hw, rfl⟩ q ⟨p, hp, e⟩
    rw [← hHbox ⟨hcol₀ hp, hcV' hp⟩] at e
    exact hrest' w hw q ⟨p, hp, H.injective e⟩
  -- the second move fixes the rest
  have hmid : boxMap o ε '' middleBox δ ⊆ boxMap o ε '' columnSlab :=
    image_mono fun p hp => ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩,
      by linarith [hp.2.1, hΓ.pos], by linarith [hp.2.2, hΓ.pos]⟩
  have hfix : (rest.map H).map g₂ = rest.map H := by
    refine Figure.map_eq_self (fun z hz => ?_) fun w hw q => hKfix _ fun h =>
      hslab' w hw q (image_mono columnSlab_subset_column (hmid (hKm h)))
    have hz' : z.1 ∉ K := fun h => hslab z hz (hmid (hKm h))
    refine ⟨hKfix _ hz', ?_⟩
    rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz')
      fun p hp => hKfix p hp : ⇑g₂ =ᶠ[𝓝 z.1] id), fderiv_id]
  -- the ball in the box
  set η : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => boxInv o ε (g₂ (boxMap o ε p)) with hη
  have hbox2 : ∀ p, g₂ (boxMap o ε p) = boxMap o ε (η p) := fun p =>
    (boxMap_boxInv hε0 _).symm
  have hinvc : Continuous (boxInv o ε) := by unfold boxInv; fun_prop
  have hηd : Differentiable ℝ η := by
    have hi : Differentiable ℝ (boxInv o ε) := by unfold boxInv; fun_prop
    exact hi.comp ((hgd g₂).comp (contDiff_boxMap.differentiable (by simp)))
  have hsm : ∀ x, x ∈ boxMap o ε '' middleBox δ → g₂ x ∈ boxMap o ε '' middleBox δ := fun x hx => by
    by_contra h
    have : g₂ x = x := g₂.injective (hKfix _ fun hh => h (hKm hh))
    exact h (this.symm ▸ hx)
  have hΓ₂ : IsStraightBall X Y δ (Γ.map η) := hΓ.map (K := boxInv o ε '' K)
    (hK.image hinvc).isClosed (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hKm hx
      rwa [boxInv_boxMap hε0])
    (fun p hp => by
      show boxInv o ε (g₂ (boxMap o ε p)) = p
      rw [hKfix _ fun h => hp ⟨_, h, boxInv_boxMap hε0 p⟩, boxInv_boxMap hε0])
    (fun p hp => by
      obtain ⟨q, hq, e⟩ := hsm _ (mem_image_of_mem _ hp)
      show boxInv o ε (g₂ (boxMap o ε p)) ∈ _
      rwa [← e, boxInv_boxMap hε0])
  have hball : (rest ⊔ Γ.map Ψ).map (H.trans g₂) =
      rest.map H ⊔ (Γ.map η).map (boxMap o ε) := by
    rw [map_trans, Figure.map_sup, Figure.map_sup, hfix]
    congr 1
    rw [hmove Γ hΓ.mem_column.1 hΓ.mem_column.2 g₁ hV' hcV' hHbox,
      Figure.map_map (contDiff_boxMap.differentiable (by simp)) (hgd g₂),
      Figure.map_map hηd (contDiff_boxMap.differentiable (by simp))]
    exact congrArg (Γ.map ·) (funext hbox2)
  have hD₂fig' : innerFigure D₂.figure = rest.map H ⊔ (Γ.map η).map (boxMap o ε) := by
    rw [hD₂fig, he, ← hball, ← map_trans]
    rfl
  obtain ⟨F₀, hF₀⟩ := hΓ₂.exists_diagram hε hcube hD₂fig' hslab hslab'
  refine ⟨H, g₂, o, ε, U₀, hε, hU₀, hcol₀, (hg.trans hφ).trans hg₁, hg₂, hboxO, hslab, hslab',
    fun F => ?_, F₀, by rw [hball, hF₀]⟩
  refine ⟨?_, ?_⟩
  · rw [Figure.map_sup, hmove _ (mem_column_diagramColumnFigure F).1
        (mem_column_diagramColumnFigure F).2
      g₁ hV' hcV' hHbox]
  · obtain ⟨D', hD', hfigD'⟩ := hΓ₂.exists_insertion hε hcube hD₂ hN hD₂fig' hslab hslab' F
    exact hfigD' ▸ isShown_innerFigure D' hD'

variable [BraidedCategory C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {N : Type*} [AddCommGroup N] [Module k N] {v : DecoratedCobordism S₀ S → N}

/-- **The value of a straight ball.** -/
theorem IsLocalFunction.exists_ballMap (hv : IsLocalFunction k θ v)
    (hΓ : IsStraightBall X Y δ Γ) {U : Set (ℝ × ℝ × ℝ)}
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hU : IsOpen U) (hcol : column ⊆ U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hinj : InjOn Ψ U) (hmaps : MapsTo Ψ U (drawingSpace M))
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
      (fderiv ℝ Ψ p (0, 0, 1)))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ Ψ '' columnSlab) (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ Ψ '' column)
    (hshown : IsShown M (rest ⊔ Γ.map Ψ)) :
    ∃ L : (RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) →ₗ[k] N,
      (∀ (F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
        (E : RibbonDiagramB C X Y),
        (∃ G : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
          F.IsDeformableTo G ∧ G.figure = E.figure) →
        IsShown M (rest ⊔ (diagramColumnFigure F).map Ψ) ∧
        figureValue v M (rest ⊔ (diagramColumnFigure F).map Ψ) =
          L (RibbonDiagramB.eval θ E)) ∧
      ∃ e, figureValue v M (rest ⊔ Γ.map Ψ) = L e := by
  obtain ⟨H, g₂, o, ε, U₀, hε, hU₀, hcol₀, hH, hg₂, hboxO, hslab, hslab', hF, F₀, hF₀⟩ :=
    exists_ball_box hΓ hU hcol hΨ hinj hmaps hdet hrest hrest' hshown
  set V : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y) → N :=
    fun F => figureValue v M (rest.map H ⊔ (diagramColumnFigure F).map (boxMap o ε)) with hV
  have hdet' : ∀ p ∈ U₀, 0 < det3 (fderiv ℝ (boxMap o ε) p (1, 0, 0))
      (fderiv ℝ (boxMap o ε) p (0, 1, 0)) (fderiv ℝ (boxMap o ε) p (0, 0, 1)) := fun p _ => by
    simp [fderiv_boxMap, det3]
    positivity
  have key : ∀ {ι : Type} [Fintype ι] (F : ι → Diagram (RibbonDiagramB.boundary X)
      (RibbonDiagramB.boundary Y)) (E : ι → RibbonDiagramB C X Y) (c : ι → k),
      (∀ a, ∃ G, (F a).IsDeformableTo G ∧ G.figure = (E a).figure) →
      ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0 → ∑ a, c a • V (F a) = 0 :=
    fun F E c hFE hsum => hv.sum_smul_figureValue_eq_zero F hFE c hsum hU₀ hcol₀
      contDiff_boxMap.contDiffOn (boxMap_injective hε.ne').injOn hboxO hdet' _ hslab hslab' _
      (fun _ => rfl) fun a => (hF (F a)).2
  choose Fc hFc using fun f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y =>
    RibbonDiagramB.isDrawn_coupon X Y f
  have hrefl : ∀ f, ∃ G, (Fc f).IsDeformableTo G ∧
      G.figure = (RibbonDiagramB.coupon X Y f).figure := fun f => ⟨_, .refl _, hFc f⟩
  let L : (RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) →ₗ[k] N :=
    { toFun := fun f => V (Fc f)
      map_add' := fun f g => by
        have h := key ![Fc (f + g), Fc f, Fc g]
          ![RibbonDiagramB.coupon X Y (f + g), RibbonDiagramB.coupon X Y f,
            RibbonDiagramB.coupon X Y g] ![1, -1, -1]
          (fun a => by fin_cases a <;> exact hrefl _)
          (by simp [Fin.sum_univ_three])
        simp [Fin.sum_univ_three] at h
        linear_combination (norm := module) h
      map_smul' := fun a f => by
        have h := key ![Fc (a • f), Fc f] ![RibbonDiagramB.coupon X Y (a • f),
            RibbonDiagramB.coupon X Y f] ![1, -a]
          (fun b => by fin_cases b <;> exact hrefl _)
          (by simp [Fin.sum_univ_two])
        simp [Fin.sum_univ_two] at h
        simp only [RingHom.id_apply]
        linear_combination (norm := module) h }
  have hval : ∀ F E, (∃ G, F.IsDeformableTo G ∧ G.figure = E.figure) →
      V F = L (RibbonDiagramB.eval θ E) := fun F E hFE => by
    have h := key ![F, Fc (RibbonDiagramB.eval θ E)]
      ![E, RibbonDiagramB.coupon X Y (RibbonDiagramB.eval θ E)] ![1, -1]
      (fun b => by fin_cases b <;> [exact hFE; exact hrefl _])
      (by simp [Fin.sum_univ_two])
    simp [Fin.sum_univ_two] at h
    show V F = V (Fc _)
    linear_combination (norm := module) h
  refine ⟨L, fun F E hFE => ?_, ?_⟩
  · obtain ⟨he, hs⟩ := hF F
    rw [← he] at hs
    have hsh : IsShown M (rest ⊔ (diagramColumnFigure F).map Ψ) := by
      have := hs.map hH.symm
      rwa [map_map_symm] at this
    refine ⟨hsh, ?_⟩
    rw [← hval F E hFE, ← hv.figureValue_map hsh hH, he]
  · obtain ⟨E, G, hG, hdef⟩ := Diagram.exists_isDeformableTo_drawn F₀
    refine ⟨RibbonDiagramB.eval θ E, ?_⟩
    rw [← hval F₀ E ⟨G, hdef, hG⟩, ← hv.figureValue_map hshown (hH.trans hg₂), hF₀]

end SkeinStructure.GraphBasis

end
