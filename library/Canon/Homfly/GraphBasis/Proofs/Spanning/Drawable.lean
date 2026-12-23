/-
Figures of the drawing space of a cobordism and their values.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramFamily
import Canon.Homfly.GraphBasis.Proofs.Spanning.DrawnSubstitution
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.StackIsotopy

/-!
# Figures of the drawing space

The drawing space of a cobordism with a graph is the part of the domain of the chart of the graph
in the open cube.  A figure of space is shown by the cobordism if a diffeomorphism with compact
support in the drawing space carries it to the inner part of the figure of a diagram.  The value of
a local function on the cobordism given by this diagram depends only on the figure.

## Main definitions

* `SkeinStructure.GraphBasis.SpaceDiffeo`, `SkeinStructure.GraphBasis.IsSupportedIn`:
  diffeomorphisms of space; positive ones with compact support in a set.
* `SkeinStructure.GraphBasis.drawingSpace`, `SkeinStructure.GraphBasis.IsShown`,
  `SkeinStructure.GraphBasis.figureValue`.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.figureValue_eq`: the value of a figure is that of
  every diagram that shows it.
* `SkeinStructure.GraphBasis.IsLocalFunction.figureValue_map`: it follows supported
  diffeomorphisms.
* `SkeinStructure.GraphBasis.IsLocalFunction.exists_graph`: the graph of a shown figure.
* `SkeinStructure.GraphBasis.IsLocalFunction.sum_smul_figureValue_eq_zero`: substitution in a
  column of the drawing space.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Function
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The diffeomorphisms of space. -/
abbrev SpaceDiffeo : Type :=
  (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)

section Supported

/-- A diffeomorphism of space that keeps the orientation and is the identity outside a compact
subset of `O`. -/
def IsSupportedIn (g : SpaceDiffeo) (O : Set (ℝ × ℝ × ℝ)) : Prop :=
  (∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0)) (fderiv ℝ g p (0, 0, 1))) ∧
    ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, g x = x

variable {g g' : SpaceDiffeo} {O O' : Set (ℝ × ℝ × ℝ)}

/-- The identity is supported everywhere. -/
theorem IsSupportedIn.refl (O : Set (ℝ × ℝ × ℝ)) : IsSupportedIn (Diffeomorph.refl _ _ _) O := by
  refine ⟨fun p => ?_, ∅, isCompact_empty, empty_subset O, fun _ _ => rfl⟩
  rw [Diffeomorph.coe_refl, fderiv_id]
  norm_num [det3]

/-- A larger set supports the same diffeomorphisms. -/
theorem IsSupportedIn.mono (h : IsSupportedIn g O) (hO : O ⊆ O') : IsSupportedIn g O' :=
  ⟨h.1, let ⟨K, hK, hKO, hfix⟩ := h.2; ⟨K, hK, hKO.trans hO, hfix⟩⟩

/-- A supported diffeomorphism fixes the points outside. -/
theorem IsSupportedIn.apply_eq (h : IsSupportedIn g O) {x : ℝ × ℝ × ℝ} (hx : x ∉ O) : g x = x :=
  let ⟨_, _, hKO, hfix⟩ := h.2; hfix x fun h' => hx (hKO h')

/-- A supported diffeomorphism keeps its set. -/
theorem IsSupportedIn.apply_mem_iff (h : IsSupportedIn g O) {x : ℝ × ℝ × ℝ} : g x ∈ O ↔ x ∈ O := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_contra h'
    rw [h.apply_eq h'] at hx
    exact h' hx
  · by_contra h'
    have e : g x = x := g.injective (h.apply_eq h')
    rw [e] at h'
    exact h' hx

/-- The composite of supported diffeomorphisms is supported. -/
theorem IsSupportedIn.trans (h : IsSupportedIn g O) (h' : IsSupportedIn g' O) :
    IsSupportedIn (g.trans g') O := by
  obtain ⟨K, hK, hKO, hfix⟩ := h.2
  obtain ⟨K', hK', hKO', hfix'⟩ := h'.2
  refine ⟨fun p => ?_, K ∪ K', hK.union hK', union_subset hKO hKO', fun x hx => ?_⟩
  · have hd : ∀ f : SpaceDiffeo, Differentiable ℝ f := fun f =>
      f.contMDiff.contDiff.differentiable (by simp)
    rw [Diffeomorph.coe_trans, fderiv_comp p (hd g' _) (hd g _)]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [det3_map]
    exact mul_pos (h'.1 _) (h.1 p)
  · rw [Diffeomorph.coe_trans, Function.comp_apply, hfix x fun hx' => hx (Or.inl hx'),
      hfix' x fun hx' => hx (Or.inr hx')]

/-- The inverse of a supported diffeomorphism is supported. -/
theorem IsSupportedIn.symm (h : IsSupportedIn g O) : IsSupportedIn g.symm O := by
  obtain ⟨K, hK, hKO, hfix⟩ := h.2
  refine ⟨fun p => ?_, K, hK, hKO, fun x hx => ?_⟩
  · have hd : ∀ f : SpaceDiffeo, Differentiable ℝ f := fun f =>
      f.contMDiff.contDiff.differentiable (by simp)
    have e : (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ∘ g.symm = id := funext g.apply_symm_apply
    have key := fderiv_comp p (hd g (g.symm p)) (hd g.symm p)
    rw [e, fderiv_id] at key
    have h1 := det3_map (fderiv ℝ g (g.symm p)) (fderiv ℝ g.symm p (1, 0, 0))
      (fderiv ℝ g.symm p (0, 1, 0)) (fderiv ℝ g.symm p (0, 0, 1))
    have e' : ∀ v, fderiv ℝ g (g.symm p) (fderiv ℝ g.symm p v) = v := fun v =>
      (congrArg (fun L => L v) key).symm
    rw [e', e', e'] at h1
    have h2 : det3 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (0, 1, 0) (0, 0, 1) = 1 := by norm_num [det3]
    rw [h2] at h1
    exact pos_of_mul_pos_right (h1 ▸ one_pos) (h.1 _).le
  · conv_lhs => rw [← hfix x hx, g.symm_apply_apply]

end Supported

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S₀ S : DecoratedSurface C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under the identity. -/
theorem map_refl (F : Figure C) : F.map (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞) = F :=
  Figure.map_eq_self
    (fun z _ => ⟨rfl, by rw [Diffeomorph.coe_refl, fderiv_id]⟩) fun _ _ _ => rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image under a composite of diffeomorphisms. -/
theorem map_trans (F : Figure C) (g g' : SpaceDiffeo) :
    F.map (g.trans g') = (F.map g).map g' :=
  (Figure.map_map (g.contMDiff.contDiff.differentiable (by simp))
    (g'.contMDiff.contDiff.differentiable (by simp)) F).symm

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Moved back. -/
theorem map_map_symm (F : Figure C) (g : SpaceDiffeo) :
    (F.map g).map g.symm = F := by
  rw [← map_trans, Diffeomorph.self_trans_symm, map_refl]

/-- The drawing space of a cobordism: the domain of the chart of its graph in the open cube. -/
def drawingSpace (M : DecoratedCobordism S₀ S) : Set (ℝ × ℝ × ℝ) :=
  M.graph.nhd ∩ openCube

/-- The drawing space is open. -/
theorem isOpen_drawingSpace (M : DecoratedCobordism S₀ S) :
    IsOpen (drawingSpace M) :=
  M.graph.isOpen_nhd.inter isOpen_openCube

/-- A diffeomorphism with compact support in the drawing space carries `G` to the inner part of
the figure of a diagram. -/
def IsShown (M : DecoratedCobordism S₀ S) (G : Figure C) : Prop :=
  ∃ D : Diagram M.graph.bottom M.graph.top, D.support ∩ openCube ⊆ M.graph.nhd ∧
    ∃ g, IsSupportedIn g (drawingSpace M) ∧ innerFigure D.figure = G.map g

variable {M : DecoratedCobordism S₀ S} {G : Figure C}

/-- The figure of a diagram in the drawing space is shown. -/
theorem isShown_innerFigure (D : Diagram M.graph.bottom M.graph.top)
    (hD : D.support ∩ openCube ⊆ M.graph.nhd) : IsShown M (innerFigure D.figure) :=
  ⟨D, hD, _, .refl _, (map_refl _).symm⟩

/-- The points of a shown figure are in the drawing space. -/
theorem IsShown.mem_drawingSpace (h : IsShown M G) :
    (∀ z ∈ G.1, z.1 ∈ drawingSpace M) ∧ ∀ w ∈ G.2, ∀ q, w.1 q ∈ drawingSpace M := by
  obtain ⟨D, hD, g, hg, he⟩ := h
  refine ⟨fun z hz => hg.apply_mem_iff.1 ?_, fun w hw q => hg.apply_mem_iff.1 ?_⟩
  · have hmem : (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2) ∈
        (innerFigure D.figure).1 := by
      rw [he]
      exact ⟨z, hz, rfl⟩
    exact ⟨hD ⟨D.fst_mem_support_of_mem_figure hmem.1, hmem.2⟩, hmem.2⟩
  · have hmem : (g ∘ w.1, w.2) ∈ (innerFigure D.figure).2 := by
      rw [he]
      exact ⟨w, hw, rfl⟩
    obtain ⟨c, hc⟩ := hmem
    have hc' : D.plaque c q = g (w.1 q) := congrFun (congrArg Prod.fst hc) q
    exact hc' ▸ ⟨hD ⟨D.plaque_mem_support c q.2, D.plaque_mem_openCube c q q.2⟩,
      D.plaque_mem_openCube c q q.2⟩

/-- Supported diffeomorphisms keep shown figures. -/
theorem IsShown.map (h : IsShown M G) {g : SpaceDiffeo}
    (hg : IsSupportedIn g (drawingSpace M)) : IsShown M (G.map g) := by
  obtain ⟨D, hD, g₀, hg₀, he⟩ := h
  refine ⟨D, hD, g.symm.trans g₀, hg.symm.trans hg₀, ?_⟩
  rw [map_trans, map_map_symm, he]

/-- The coupons of a shown figure are continuous squares. -/
theorem IsShown.continuous_coupon (h : IsShown M G)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ G.2) : Continuous w.1 := by
  obtain ⟨D, -, g, -, he⟩ := h
  have hmem : (g ∘ w.1, w.2) ∈ (innerFigure D.figure).2 := he ▸ ⟨w, hw, rfl⟩
  obtain ⟨c, hc⟩ := hmem
  have e : w.1 = g.symm ∘ unitSquare.domRestrict (D.plaque c) := funext fun q => by
    have := congrFun (congrArg Prod.fst hc) q
    simp only [Function.comp_apply] at this ⊢
    rw [this, g.symm_apply_apply]
  rw [e]
  exact g.symm.continuous.comp ((D.plaque_contDiff c).continuous.comp continuous_subtype_val)

open Classical in
/-- The value of a function `v` of cobordisms on a shown figure: that on the cobordism given by a
diagram that shows it. -/
def figureValue {N : Type*} [Zero N] (v : DecoratedCobordism S₀ S → N)
    (M : DecoratedCobordism S₀ S) (G : Figure C) : N :=
  if h : IsShown M G then v (drawnFilling M h.choose h.choose_spec.1) else 0

variable [BraidedCategory C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {N : Type*} [AddCommGroup N] [Module k N] {v : DecoratedCobordism S₀ S → N}

/-- **The value of a figure is that of every diagram that shows it.** -/
theorem IsLocalFunction.figureValue_eq (hv : IsLocalFunction k θ v)
    (D : Diagram M.graph.bottom M.graph.top) (hD : D.support ∩ openCube ⊆ M.graph.nhd)
    {g : SpaceDiffeo} (hg : IsSupportedIn g (drawingSpace M))
    (he : innerFigure D.figure = G.map g) :
    figureValue v M G = v (drawnFilling M D hD) := by
  have h : IsShown M G := ⟨D, hD, g, hg, he⟩
  rw [figureValue, dif_pos h]
  obtain ⟨g₀, hg₀, he₀⟩ := h.choose_spec.2
  obtain ⟨K, hK, hKO, hfix⟩ := (hg₀.symm.trans hg).2
  refine hv.congr (isDiffeomorphic_drawnFilling M _ D _ hD (g₀.symm.trans g)
    (hg₀.symm.trans hg).1 hK (hKO.trans inter_subset_left) hfix ?_)
  rw [map_trans, he₀, map_map_symm, he]

/-- **The value follows supported diffeomorphisms.** -/
theorem IsLocalFunction.figureValue_map (hv : IsLocalFunction k θ v) (h : IsShown M G)
    {g : SpaceDiffeo} (hg : IsSupportedIn g (drawingSpace M)) :
    figureValue v M (G.map g) = figureValue v M G := by
  obtain ⟨D, hD, g₀, hg₀, he⟩ := h
  rw [hv.figureValue_eq D hD (hg.symm.trans hg₀) (by rw [map_trans, map_map_symm, he]),
    hv.figureValue_eq D hD hg₀ he]

/-- **The graph of a shown figure**: the image of the figure under the chart is the figure of a
graph in the same bordism, where the function has the value of the figure. -/
theorem IsLocalFunction.exists_graph (hv : IsLocalFunction k θ v) (h : IsShown M G)
    (hne : M.graph.nhd.Nonempty) :
    ∃ T : CobordismGraph (S := S₀) (S' := S) M.toBordismB,
      T.figure = Figure.image (𝓡∂ (2 + 1)) (M.graph.chart hne) G ∧
        figureValue v M G = v ⟨M.toBordismB, T, M.weight⟩ := by
  obtain ⟨D, hD, g, hg, he⟩ := h
  obtain ⟨hdet, K, hK, hKO, hfix⟩ := hg.symm
  have hKU : K ⊆ M.graph.nhd := hKO.trans inter_subset_left
  obtain ⟨H, hH, happ, hgU, hout⟩ := exists_chartDiffeo M.graph.isOpen_nhd
    (M.graph.contMDiffOn_chart hne) (M.graph.injOn_chart hne) (M.graph.preservesAt_chart hne)
    g.symm hdet hK hKU hfix
  refine ⟨(M.graph.redraw D hD).map H hH, ?_, (hv.figureValue_eq D hD hg he).trans
    (hv.congr ⟨H, hH, ((M.graph.redraw D hD).figure_map H hH).symm, rfl⟩)⟩
  have key := map_sup_figureImage M.graph.isOpen_nhd (M.graph.contMDiffOn_chart hne)
    (g.symm.contMDiff.contDiff.differentiable (by simp)) hgU hK hKU H happ hout (∅, ∅)
    (fun z hz => hz.elim) (fun w hw => hw.elim) (innerFigure D.figure)
    (fun z hz => (M.graph.redraw D hD).mem_nhd_of_mem_figure hz.1 hz.2)
    fun w hw q => (M.graph.redraw D hD).mem_nhd_of_mem_coupon hw q
  rw [show ((∅, ∅) : BordismFigure C M.toBordismB.carrier) = ⊥ from rfl, bot_sup_eq, bot_sup_eq]
    at key
  rw [(M.graph.redraw D hD).figure_map, figure_eq_image_innerFigure (M.graph.redraw D hD) hne]
  refine key.trans ?_
  rw [he, map_map_symm]

/-- **Substitution in a column of the drawing space.**  Shown figures that show, in one embedded
column, diagrams deformable to drawings with a vanishing combination of values, and agree
outside, have values with vanishing combination. -/
theorem IsLocalFunction.sum_smul_figureValue_eq_zero (hv : IsLocalFunction k θ v)
    {ι : Type} [Fintype ι]
    {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y}
    (F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (hF : ∀ a, ∃ G : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
      (F a).IsDeformableTo G ∧ G.figure = (E a).figure)
    (c : ι → k) (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0)
    {U : Set (ℝ × ℝ × ℝ)} {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hU : IsOpen U) (hcol : column ⊆ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hinj : InjOn Ψ U) (hmaps : MapsTo Ψ U (drawingSpace M))
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
      (fderiv ℝ Ψ p (0, 0, 1)))
    (rest : Figure C) (hrest : ∀ z ∈ rest.1, z.1 ∉ Ψ '' columnSlab)
    (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ Ψ '' column)
    (G : ι → Figure C) (hG : ∀ a, G a = rest ⊔ (diagramColumnFigure (F a)).map Ψ)
    (hshown : ∀ a, IsShown M (G a)) :
    ∑ a, c a • figureValue v M (G a) = 0 := by
  have hne : M.graph.nhd.Nonempty :=
    ⟨_, (hmaps (hcol (show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ column by simp [column, unitSquare]))).1⟩
  choose T hT hTv using fun a => hv.exists_graph (hshown a) hne
  simp only [hTv]
  have hΨd : ∀ p ∈ U, DifferentiableAt ℝ Ψ p := fun p hp =>
    ((hΨ.contDiffAt (hU.mem_nhds hp))).differentiableAt (by simp)
  have hchart : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart hne) (Ψ p) :=
    fun p hp => M.graph.mdifferentiableAt_chart hne (hmaps hp).1
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a₀⟩⟩
  · simp
  have hmem := (hshown a₀).mem_drawingSpace
  rw [hG a₀] at hmem
  refine hv.substitution F hF c hsum (fun a => ⟨M.toBordismB, T a, M.weight⟩)
    ⟨M.toBordismB, M.graph.chart hne ∘ Ψ, U,
      Figure.image (𝓡∂ (2 + 1)) (M.graph.chart hne) rest, M.weight, hU, hcol,
      (M.graph.contMDiffOn_chart hne).comp hΨ.contMDiffOn (fun p hp => (hmaps hp).1),
      (M.graph.injOn_chart hne).comp hinj (fun p hp => (hmaps hp).1), ?_, ?_, ?_,
      fun a => ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, rfl, ?_⟩⟩
  · exact fun p hp => (M.graph.preservesAt_chart hne _ (hmaps hp).1).comp
      (preservesAt_space_of_det3_pos (hdet p hp)) (hchart p hp) (hΨd p hp).mdifferentiableAt
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    exact hrest z hz ⟨p, hp, M.graph.injOn_chart hne
      (hmaps (hcol (columnSlab_subset_column hp))).1 (hmem.1 z (Or.inl hz)).1 e⟩
  · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q ⟨p, hp, e⟩
    exact hrest' w₀ hw₀ (ρ q) ⟨p, hp, M.graph.injOn_chart hne (hmaps (hcol hp)).1
      (hmem.2 w₀ (Or.inl hw₀) (ρ q)).1 (e.trans (hρ q))⟩
  · refine (BordismFigure.map_id_eq _).trans ((hT a).trans ?_)
    rw [hG a, image_sup, image_map (M.graph.chart hne) (diagramColumnFigure (F a))
      (fun z hz => hΨd _ (hcol (columnSlab_subset_column hz.2)))
      (fun z hz => hchart _ (hcol (columnSlab_subset_column hz.2)))]

end SkeinStructure.GraphBasis

end
