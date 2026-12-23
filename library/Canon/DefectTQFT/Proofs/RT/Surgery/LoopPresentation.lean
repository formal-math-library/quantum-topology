/-
Values of graphs with and without a loop coloured by the unit.
-/
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.DGGPR.Proofs.Local.CommonPresentation
import Canon.DefectTQFT.Proofs.RT.Surgery.CubeLinearity
import Canon.DefectTQFT.Proofs.RT.Surgery.GraphValue
import Canon.DefectTQFT.Proofs.RT.Surgery.LoopGraph

/-!
# A loop coloured by the unit in a surgery presentation

The surgery values of a graph and of the graph with a loop coloured by the unit agree on common
presentations, and every presentation of a graph shows the graph with some loop.

## Main results

* `DefectTQFT.RT.exists_common_value`: a common value for a given loop.
* `DefectTQFT.RT.exists_loop_value`: every value is that of the graph with some loop.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR.Spanning Metric
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe u v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

section Transfer

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The two expressions of the unit strand's closure: none, and the loop. -/
def unitPair (C : Type (v + 1)) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    Fin 2 → RibbonDiagramB C (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
      FreeMonoidalCategory.unit :=
  ![RibbonDiagramB.id FreeMonoidalCategory.unit, unitClosure C]

/-- **One value on a common link.** Presentations that show nothing and the loop in one cube and
agree outside it give the same values. -/
theorem exists_value_pair (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    {T : Fin 2 → InManifold C o}
    (G : Fin 2 → Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : ∀ a, Fin n → Fin (G a).graph.ribbons)
    (Dw : Fin 2 → Diagram (RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (RibbonDiagramB.boundary FreeMonoidalCategory.unit))
    (hDw : ∀ a, (Dw a).figure = RibbonDiagramB.figure (unitPair C a))
    {δ : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hpres : ∀ a, CGP.IsSurgeryPresentation Tb φ (G a) (κ a) (T a))
    (hpic : ∀ {l : ℕ} (f : Fin l → Fin 2),
      SurfaceDiagram.IsCubePicture δ (fun b => (Dw (f b)).figure) fun b => (G (f b)).toSurface)
    (hoff : ∀ a j, ∀ s ∈ Icc (0 : ℝ) 1,
      (((((G a).strand (κ a j) s).1, ((G a).strand (κ a j) s).2.1),
        ((G a).strand (κ a j) s).2.2) : (ℝ × ℝ) × ℝ) ∉ δ '' Icc 0 1)
    (hsame : ∀ a a' j, (G a).strand (κ a j) '' Icc 0 1 = (G a').strand (κ a' j) '' Icc 0 1)
    [Fintype (TensorCat.SimpleClass C)] {F : (Fin n → TensorCat.SimpleClass C) → k}
    (hF : ∀ col : Fin n → TensorCat.SimpleClass C, ∃ Λ' E,
      (G 0).IsRecolouring (κ 0) (fun j => (col j).out) Λ' ∧ Λ'.IsPresentedBy E ∧
        RibbonDiagramB.eval θ E = F col • 𝟙 (𝟙_ C)) (a : Fin 2) :
    ReshetikhinTuraev.IsGraphInvariant k θ D (T a) 0
      (ReshetikhinTuraev.surgeryFactor k θ D ((L.linkingMatrix fun j =>
            (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature n *
          ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * F col) := by
  classical
  have := hθ.1.1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  refine ⟨⟨hθ, fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hD,
    inferInstance, n, L, Tb, φ, G a, κ a, F, hpres a, fun col => ?_, by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩
  have hex : ∀ b, ∃ Λ' E, (G b).IsRecolouring (κ b) (fun j => (col j).out) Λ' ∧
      Λ'.IsPresentedBy E := fun b => by
    obtain ⟨Λ', hΛ'⟩ := (G b).exists_isRecolouring_of_annular (κ b) (hpres b).2.1
      (fun j => ((hpres b).2.2.1 j).1) fun j => (col j).out
    exact ⟨Λ', _, hΛ', Λ'.exists_isPresentedBy_expression.choose_spec⟩
  obtain ⟨Λ₀, E₀, h₀, h₀', h₀''⟩ := hF col
  obtain ⟨Λ₁, E₁, h₁, h₁'⟩ := hex 1
  set f₁ := TensorCat.endScalar k (RibbonDiagramB.eval θ E₁)
  have h₁'' : RibbonDiagramB.eval θ E₁ = f₁ • 𝟙 (𝟙_ C) :=
    (TensorCat.endScalar_smul_id_eq hu _).symm
  have key := sum_mul_recolouring_eq_zero (V := fun j => (col j).out) (F := ![F col, f₁])
    hθ.1.2 hu (unitPair C) ![1, -1] (by
      simp only [Fin.sum_univ_two, unitPair, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, neg_smul]
      rw [show RibbonDiagramB.eval θ (unitClosure C) = _ from eval_closure_unit hθ.1.2]
      exact add_neg_cancel _)
    G κ Dw hDw hpic hoff hsame
    (fun b => by
      fin_cases b
      exacts [⟨Λ₀, E₀, h₀, h₀', h₀''⟩, ⟨Λ₁, E₁, h₁, h₁', h₁''⟩])
  have e : F col = f₁ := by
    simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using key
  fin_cases a
  exacts [⟨Λ₀, E₀, h₀, h₀', h₀''⟩, ⟨Λ₁, E₁, h₁, h₁', h₁''.trans (by rw [e])⟩]

end Transfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {χ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)}

/-- **A common value** of a graph and the graph with a loop off it. -/
theorem exists_common_value (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (T G : InManifold C o) (hχ : IsSpaceChart o χ U)
    (hcol : column ⊆ U) (hT : Disjoint T.support (χ '' column))
    (hG : G.figure = T.figure ⊔ Figure.image (𝓡 3) χ (columnFigure (unitClosure C))) :
    ∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z ∧
      ReshetikhinTuraev.IsGraphInvariant k θ D G 0 z := by
  classical
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  have := hθ.1.1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  let B : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace B.carrier := ‹ConnectedSpace M›
  obtain ⟨n, L, Tb, φ, Λ, κ, Dw, δ, hpres, hDw, hpic, hoff, hsame⟩ :=
    exists_cubePresentation B (unitPair C) ![T, G] hχ.isOpen hcol hχ.contMDiffOn hχ.injOn
      hχ.preservesAt (rest := T.figure)
      (fun z hz h => hT.notMem_of_mem_left (T.fst_mem_support_of_mem_strands hz)
        (image_mono columnSlab_subset_column h))
      (fun w hw q h => hT.notMem_of_mem_left
        (T.range_subset_support_of_mem_coupons hw (mem_range_self q)) h)
      (fun i => by
        fin_cases i
        · show T.figure = T.figure ⊔ Figure.image (𝓡 3) χ (columnFigure
            (RibbonDiagramB.id (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))))
          rw [columnFigure_unit_pair.1, image_bot]
          exact (sup_bot_eq _).symm
        · exact hG)
  choose Λ' hΛ' using fun col : Fin n → TensorCat.SimpleClass C =>
    (Λ 0).exists_isRecolouring_of_annular (κ 0) (hpres 0).2.1
      (fun j => ((hpres 0).2.2.1 j).1) fun j => (col j).out
  choose E hE using fun col => (Λ' col).exists_isPresentedBy_expression
  have h := exists_value_pair hθ hD Λ κ Dw hDw hpres hpic hoff hsame
    (F := fun col => TensorCat.endScalar k (RibbonDiagramB.eval θ (E col)))
    fun col => ⟨Λ' col, E col, hΛ' col, hE col, (TensorCat.endScalar_smul_id_eq hu _).symm⟩
  exact ⟨_, h 0, h 1⟩

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [IsAlgClosed k] [Field k] in
/-- The open cube is more than a compact part of it. -/
private theorem exists_notMem_openCube {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hKc : K ⊆ openCube) : (openCube \ K).Nonempty := by
  by_contra h
  replace h : openCube ⊆ K := Set.sdiff_eq_empty.1 (Set.not_nonempty_iff_eq_empty.1 h)
  have hcl : IsClosed (openCube : Set (ℝ × ℝ × ℝ)) := (hKc.antisymm h) ▸ hK.isClosed
  have h0 : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openCube :=
    ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have := (isClopen_iff.1 ⟨hcl, isOpen_openCube⟩).resolve_left (nonempty_of_mem h0).ne_empty
  have h2 : ((2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ (openCube : Set (ℝ × ℝ × ℝ)) := this ▸ mem_univ _
  exact absurd h2.1.1.2 (by norm_num)

omit [CompactSpace M] [ConnectedSpace M] in
/-- **Every value is the value of the graph with some loop off it**: the loop is drawn in a small
cube of a presentation. -/
theorem exists_loop_value (hθ : TensorCat.IsModular k θ) (T : InManifold C o) {z : k}
    (hz : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z) :
    ∃ (χ : ℝ × ℝ × ℝ → M) (U : Set (ℝ × ℝ × ℝ)) (G : InManifold C o),
      IsSpaceChart o χ U ∧ column ⊆ U ∧ Disjoint T.support (χ '' column) ∧
      G.figure = T.figure ⊔ Figure.image (𝓡 3) χ (columnFigure (unitClosure C)) ∧
      ReshetikhinTuraev.IsGraphInvariant k θ D G 0 z := by
  classical
  obtain ⟨-, hD, -⟩ := id hz
  obtain ⟨hfin, m, L, Tb, φ, Λ, κ, F, h, hF, rfl⟩ := SkeinStructure.IsGraphInvariant.exists_presentation_zero hz
  have hsupp : Λ.support ⊆ openCube := support_subset_openCube_of_pts_eq_empty Λ rfl rfl
  obtain ⟨c, ε, hε, hc⟩ := exists_shrinkTo (isOpen_openCube.sdiff Λ.isCompact_support.isClosed)
    (exists_notMem_openCube Λ.isCompact_support hsupp)
  set γ := shrinkTo c ε with hγ
  have hγd : ∀ p, DifferentiableAt ℝ γ p := fun p =>
    (contDiff_shrinkTo c ε).differentiable (by simp) p
  have hchart : IsSpaceChart o h.drawing.chart h.drawing.nhd :=
    LatticeConjectures.Skein.isSpaceChart_drawing h.drawing
  have hoffK : ∀ p ∉ Λ.support, p ∈ h.drawing.nhd := fun p hp hm => by
    rw [← h.sphereImage_eq, CGP.sphereChart_eq_stereoInv,
      ← Knot.toSphereThree_eq_stereoInv] at hm
    have hm' := Canon.toSphereThree_injective.mem_set_image.1 hm
    obtain ⟨q, hq, e⟩ := h.image_union_rest.le (Or.inl hm')
    exact hp (injective_ofCoords3 e ▸ hq)
  have hcolU : column ⊆ γ ⁻¹' h.drawing.nhd := fun p hp => hoffK _ (hc hp).2
  set χ := h.drawing.chart ∘ γ
  have hχ : IsSpaceChart o χ (γ ⁻¹' h.drawing.nhd) := isSpaceChart_comp_shrinkTo hchart hε
  have hrest : h.rest.support ⊆ Λ.support := fun p hp => by
    obtain ⟨q, hq, e⟩ := h.image_union_rest.le (Or.inr (mem_image_of_mem _ hp))
    exact injective_ofCoords3 e ▸ hq
  have hT : Disjoint T.support (χ '' column) := by
    rw [← h.drawing_graph, InManifold.Drawing.support_graph]
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    refine (hc hp).2 ?_
    show γ p ∈ Λ.support
    rw [hchart.injOn (hcolU hp) (h.drawing.support_subset_nhd hq) e]
    exact hrest hq
  obtain ⟨G, hG, -, -⟩ := exists_withLoop T hχ hcolU hT
  refine ⟨χ, _, G, hχ, hcolU, hT, hG, ?_⟩
  -- the moved loop
  obtain ⟨D₁, hD₁, hcp, -⟩ := exists_drawn_unitClosure (C := C)
  have hD₁c : D₁.support ⊆ openCube := support_subset_openCube_of_pts_eq_empty D₁ rfl rfl
  have hγW : ∀ q ∈ D₁.support, γ q ∈ openCube \ Λ.support := fun q hq =>
    hc (openCube_subset_column (hD₁c hq))
  obtain ⟨A, hA₁, hA₂⟩ := D₁.exists_mapSpace_squares (contDiff_shrinkTo c ε)
    (injective_shrinkTo hε.ne').injOn (fun q hq => (hγW q hq).1)
    (fun q _ => det3_shrinkTo_pos hε q) (κ := fun b => isEmptyElim b)
    (fun b => isEmptyElim b) (fun b => isEmptyElim b) (fun b => isEmptyElim b)
    (fun b => isEmptyElim b)
  have hA : A.figure = D₁.figure.map γ := Prod.ext hA₁ (by
    rw [hA₂, Set.range_eq_empty]
    exact (congrArg (Set.image _) (Set.range_eq_empty _)).trans (Set.image_empty _) |>.symm)
  have hA0 : A.figure.2 = ∅ := hA₂.trans (Set.range_eq_empty _)
  have hAs : ∀ p ∈ A.support, ∃ q ∈ openCube, γ q = p := fun p hp => by
    rw [A.support_eq_figure, hA₁, hA0] at hp
    rcases hp with ⟨_, ⟨w, hw, rfl⟩, rfl⟩ | hp
    · exact ⟨w.1, hD₁c (D₁.mem_support_of_mem_figure_fst hw), rfl⟩
    · simp at hp
  have hdisj : Disjoint Λ.support A.support := disjoint_left.2 fun p hp hpA => by
    obtain ⟨q, hq, rfl⟩ := hAs p hpA
    exact (hc (openCube_subset_column hq)).2 hp
  have hempty : (Boundary.empty : Boundary C).pts =
      (Boundary.empty : Boundary C).pts ∪ (Boundary.empty : Boundary C).pts := by
    simp [Boundary.empty]
  let Λ₁ := Λ.union A hdisj hempty hempty
  have hΛ₁ : Λ₁.figure = Λ.figure ⊔ A.figure := Λ.figure_union A hdisj hempty hempty
  let κ₁ : Fin m → Fin Λ₁.graph.ribbons := fun i => Fin.castAdd _ (κ i)
  have hst : ∀ i, Λ₁.strand (κ₁ i) = Λ.strand (κ i) := fun i => by simp [Λ₁, κ₁, Diagram.union]
  have hfr : ∀ i, Λ₁.framing (κ₁ i) = Λ.framing (κ i) := fun i => by simp [Λ₁, κ₁, Diagram.union]
  have hκs : ∀ i s, Λ.strand (κ i) s ∈ Λ.support := fun i _ =>
    Λ.strand_mem_support_or _ (Or.inl (h.2.2.1 i).1)
  have hfilter : ({z ∈ Λ₁.figure.1 | ∀ i s, z.1 ≠ Λ₁.strand (κ₁ i) s}, Λ₁.figure.2) =
      (({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) : Figure C) ⊔
        A.figure := by
    simp only [hst, hΛ₁]
    refine Prod.ext (Set.ext fun w => ⟨fun hw => hw.1.imp (fun h' => ⟨h', hw.2⟩) id, ?_⟩) rfl
    rintro (⟨hw, hne⟩ | hw)
    · exact ⟨Or.inl hw, hne⟩
    · exact ⟨Or.inr hw, fun i s e => hdisj.notMem_of_mem_right
        (A.mem_support_of_mem_figure_fst hw) (e ▸ hκs i s)⟩
  have hpres₁ : CGP.IsSurgeryPresentation Tb φ Λ₁ κ₁ G := by
    refine ⟨h.1, (Fin.castAdd_injective _ _).comp h.2.1, fun i => ?_, ?_⟩
    · obtain ⟨ha, hd, ε₀, hε₀, he⟩ := h.2.2.1 i
      exact ⟨by simpa [Λ₁, κ₁, Diagram.union] using ha,
        by simpa [Λ₁, κ₁, Diagram.union] using hd, ε₀, hε₀, fun s x hx => by
          rw [hst, hfr]; exact he s x hx⟩
    · rw [hfilter, RibbonGraphB.Figure.image_sup, ← h.2.2.2, hG, columnFigure_unit_pair.2, hA,
        ← hD₁]
      refine congrArg _ (Figure.image_map_of_eventuallyEq D₁.figure (fun w _ => hγd _)
        (fun w hw => hchart.mdifferentiableAt (hoffK _
          (hγW _ (D₁.mem_support_of_mem_figure_fst hw)).2))
        (fun w _ => Filter.EventuallyEq.rfl) fun _ _ _ => rfl).symm
  obtain ⟨D₀, hD₀⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.id (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
  have hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ column :=
    (Icc_subset_shortColumn.trans shortColumn_subset_columnSlab).trans columnSlab_subset_column
  have hderiv : ∀ p w, spaceDeriv (M := ℝ × ℝ) (fun p => surfacePt (γ p)) p w =
      fderiv ℝ γ p w := fun p w => spaceDeriv_plane (hγd p) w
  have hγs := contDiff_shrinkTo c ε
  have hsurf : IsSurfaceCube openSquareOpens fun p => surfacePt (γ p) :=
    ⟨contMDiff_iff_contDiff.2 (hγs.fst.prodMk hγs.snd.fst), hγs.snd.snd,
      fun p _ q _ e => injective_shrinkTo hε.ne' (surfacePt_injective e),
      fun p hp => ⟨(hc (hcube hp)).1.1, Ioo_subset_Icc_self (hc (hcube hp)).1.2, by
        rw [hderiv, hderiv, hderiv]
        exact det3_shrinkTo_pos hε p⟩⟩
  have hmem : ∀ q, surfacePt q ∈ (fun p => surfacePt (γ p)) '' Icc 0 1 ↔
      q ∈ γ '' Icc 0 1 := fun q => by
    rw [← image_image surfacePt γ]
    exact surfacePt_injective.mem_set_image
  have hΛoff : ∀ q ∈ Λ.support, surfacePt q ∉ (fun p => surfacePt (γ p)) '' Icc 0 1 :=
    fun q hq hq' => by
      obtain ⟨p, hp, rfl⟩ := (hmem q).1 hq'
      exact (hc (hcube hp)).2 hq
  have hAin : ∀ w ∈ A.figure.1, surfacePt w.1 ∈ (fun p => surfacePt (γ p)) '' Icc 0 1 :=
    fun w hw => by
      obtain ⟨q, hq, e⟩ := hAs _ (A.mem_support_of_mem_figure_fst hw)
      exact (hmem _).2 ⟨q, openCube_subset_Icc hq, e⟩
  let Gs : Fin 2 → Diagram (Boundary.empty : Boundary C) Boundary.empty := ![Λ, Λ₁]
  let κs : ∀ a, Fin m → Fin (Gs a).graph.ribbons := Fin.cons κ (Fin.cons κ₁ fun a => a.elim0)
  have hΛ₂ : ∀ w ∈ Λ.figure.2, ∀ q, w.1 q ∈ Λ.support := fun w hw q => by
    rw [Λ.support_eq_figure]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)
  have hin : ∀ a, (Gs a).toSurface.figure.inside ((fun p => surfacePt (γ p)) '' Icc 0 1) =
      Figure.push (fun p => surfacePt (γ p)) (![D₀, D₁] a).figure := fun a => by
    rw [Diagram.figure_toSurface]
    fin_cases a
    · show Λ.figure.toSurface.inside _ = Figure.push _ D₀.figure
      rw [hD₀, RibbonGraphB.figure_id_unit]
      refine Prod.ext ?_ ?_
      · refine eq_empty_of_forall_notMem ?_ |>.trans (Set.image_empty _).symm
        rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
        exact hΛoff _ (Λ.mem_support_of_mem_figure_fst hw) hw'
      · refine eq_empty_of_forall_notMem ?_ |>.trans (Set.image_empty _).symm
        rintro _ ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, hw'⟩
        exact hΛoff _ (hΛ₂ w hw q) hw'
    · show Λ₁.figure.toSurface.inside _ = Figure.push _ D₁.figure
      have hpush : Figure.push (M := ℝ × ℝ) (fun p => surfacePt (γ p)) D₁.figure =
          (D₁.figure.map γ).toSurface := by
        simp only [Figure.push, Figure.toSurface, Figure.map, image_image, hderiv]
        rfl
      rw [hpush, ← hA, hΛ₁]
      refine Prod.ext (Set.ext fun w => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
      · rintro ⟨⟨w, hw | hw, rfl⟩, hw'⟩
        exacts [absurd hw' (hΛoff _ (Λ.mem_support_of_mem_figure_fst hw)), ⟨w, hw, rfl⟩]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, Or.inr hw, rfl⟩, hAin w hw⟩
      · rintro ⟨⟨w, hw | hw, rfl⟩, _, ⟨q, rfl⟩, hw'⟩
        exacts [absurd hw' (hΛoff _ (hΛ₂ w hw q)), ⟨w, hw, rfl⟩]
      · rintro ⟨w, hw, rfl⟩
        exact absurd hw (hA0 ▸ notMem_empty w)
  have hout : ∀ a, (Gs a).toSurface.figure.outside ((fun p => surfacePt (γ p)) '' Icc 0 1) =
      Λ.figure.toSurface := fun a => by
    rw [Diagram.figure_toSurface]
    have hs : Λ.figure ≤ (Gs a).figure ∧ (Gs a).figure ≤ Λ.figure ⊔ A.figure := by
      fin_cases a
      · exact ⟨le_rfl, le_sup_left⟩
      · exact ⟨hΛ₁.symm ▸ le_sup_left, hΛ₁.le⟩
    refine Prod.ext (Set.ext fun w => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨⟨w, hw, rfl⟩, hw'⟩
      exact ⟨w, (hs.2.1 hw).resolve_right fun h' => hw' (hAin w h'), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hs.1.1 hw, rfl⟩, hΛoff _ (Λ.mem_support_of_mem_figure_fst hw)⟩
    · rintro ⟨⟨w, hw, rfl⟩, -⟩
      exact ⟨w, (hs.2.2 hw).resolve_right fun h' => hA0.subset h', rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, hs.1.2 hw, rfl⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨q, rfl⟩ hw'
      exact hΛoff _ (hΛ₂ w hw q) hw'
  exact exists_value_pair hθ hD (T := ![T, G]) Gs κs ![D₀, D₁]
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> assumption)
    (fun f => ⟨hsurf, fun b => hin (f b), fun b b' => (hout (f b)).trans (hout (f b')).symm⟩)
    (fun a j s _ => by
      fin_cases a
      · exact hΛoff _ (hκs j s)
      · show surfacePt (Λ₁.strand (κ₁ j) s) ∉ _
        rw [hst]; exact hΛoff _ (hκs j s))
    (fun a a' j => by
      fin_cases a <;> fin_cases a' <;> first | rfl | exact congrArg (· '' _) (hst j) |
        exact congrArg (· '' _) (hst j).symm)
    (fun col => hF col) 1

end DefectTQFT.RT

end
