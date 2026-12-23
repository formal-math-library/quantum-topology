/-
Families of fillings that show diagrams, glued and cut into components.
-/
import Canon.DGGPR.Proofs.Local.FamilyParts
import Canon.DGGPR.Proofs.Local.GluedFamily
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramFamily

/-!
# Diagram families glued and cut into components

Gluings of the members of a diagram family with one cobordism after them form a diagram family,
and the members of a closed diagram family are composites of the members of a connected one with
one closed cobordism.

## Main results

* `SkeinStructure.GraphBasis.IsDiagramFamily.glued_left`.
* `SkeinStructure.GraphBasis.IsDiagramFamily.exists_parts`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function
  Manifold TopologicalSpace DGGPR DGGPR.Spanning

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)} {S S' T : DecoratedSurface C} {ι : Type w}
  {F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A positive chart of a bordism avoids its boundary. -/
private theorem notMem_boundary_of_preservesAt {B : BordismB S.surface S'.surface}
    {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U)
    (hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p) :
    χ p ∉ (𝓡∂ (2 + 1)).boundary B.carrier := by
  obtain ⟨A, hA, -⟩ := hpos
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p : ℝ × ℝ × ℝ → _) = A :=
    funext fun v => (hA v).symm
  exact fun hb => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      ((hχ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) (e ▸ A.surjective)
      BoundarylessManifold.isInteriorPoint) hb

/-- Cobordisms glued from the members and one cobordism after them are a family. -/
theorem IsDiagramFamily.glued_left {W : ι → DecoratedCobordism S S'} (h : IsDiagramFamily W F)
    {N : DecoratedCobordism S' T} {V : ι → DecoratedCobordism S T}
    (hN : ∀ i, (W i).IsGluing N (V i)) : IsDiagramFamily V F := by
  obtain ⟨B, χ, U, rest, n, hU, hcolU, hχ, hinj, hpos, hrest₁, hrest₂, hmem⟩ := h
  obtain ⟨Xb, j, j₂, hg⟩ := BordismB.exists_isGluing B N.toBordismB
  obtain ⟨β, hβ, -⟩ := S'.isLagrangian
  have hne : ∀ {p}, p ∈ U → ∀ y, χ p ≠ B.outEnd y := fun {p} hp y e =>
    notMem_boundary_of_preservesAt hU hχ hp (hpos p hp)
      (by rw [← B.range_boundaryMap]; exact ⟨Sum.inr y, e.symm⟩)
  have hface : ∀ {p}, p ∈ U → χ p ∉ B.outCollar '' {q | q.1.1 0 = 0} := fun {p} hp => by
    rintro ⟨⟨u, y⟩, hu, e⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    exact hne hp y e.symm
  have hjc := hg.continuous_left
  have hji := hg.injective_left
  have hjl : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j (χ p) ∧
      B.orientation.PreservesAt Xb.orientation j (χ p) := fun p hp =>
    ⟨hg.isLocalDiffeomorphAt_left _ (hface hp), hg.preservesAt_left _ (hface hp)⟩
  set R₀ := N.graph.figure.map j₂ with hR₀
  set Fs : Set Xb.carrier := (j ∘ B.outEnd) '' (MarkedPoint.pt '' S'.marks) with hFs'
  set n' := n + N.weight - β.maslovIndexB (B.pushLagrangian S.lagrangian) S'.lagrangian
      (N.toBordismB.pullLagrangian T.lagrangian) with hn'
  have hR₁ : ∀ z ∈ R₀.1, z.1 ∉ j '' (χ '' column) := by
    rintro _ ⟨z, -, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 e
    exact hne (hcolU hp) y hy
  have hR₂ : ∀ w ∈ R₀.2, ∀ q, w.1 q ∉ j '' (χ '' column) := by
    rintro _ ⟨w, -, rfl⟩ q ⟨_, ⟨p, hp, rfl⟩, e⟩
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 e
    exact hne (hcolU hp) y hy
  have hFc : Disjoint Fs (j '' (χ '' column)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, -, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩
    exact hne (hcolU hp) y (hji e)
  have hcompact : IsCompact (χ '' column) :=
    isCompact_column.image_of_continuousOn (hχ.continuousOn.mono hcolU)
  have hV : ∀ i, ∃ ψ : (V i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Xb.carrier,
      CGP.IsBordismEquiv (V i).toBordismB Xb ψ ∧ (V i).weight = n' ∧
      ∃ T₁ : CobordismGraph (S := S) (S' := T) Xb, T₁.figure = (V i).graph.figure.map ψ ∧
        Fs ⊆ T₁.support ∧
        {z ∈ T₁.figure.1 | z.1 ∉ Fs} =
          (BordismFigure.map j
            (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i)))).1 ∪ R₀.1 ∧
        T₁.figure.2 =
          (BordismFigure.map j
            (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i)))).2 ∪ R₀.2 :=
      fun i => by
    obtain ⟨ψ, hψ, hn, hfig⟩ := hmem i
    obtain ⟨k₁, k₂, hk, hsupp, hf₁, hf₂, β', hβ', hw⟩ := hN i
    have hA := hg.congr_left hψ
    obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := hk.exists_isBordismEquiv hA
    obtain ⟨hGs, hG₁, hG₂⟩ :=
      DecoratedCobordism.joined_graph_map hk (V i).graph hsupp hf₁ hf₂ θ hθ hθ₁ hθ₂
    have hd : ∀ z ∈ (W i).graph.figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (ψ z.1) := by
      intro z hz
      have hz' : _ ∈ ((W i).graph.map ψ hψ).figure.1 :=
        ((W i).graph.figure_map ψ hψ).ge.1 ⟨z, hz, rfl⟩
      exact (hg.isLocalDiffeomorphAt_left _
        (((W i).graph.map ψ hψ).fst_mem_of_mem_figure hz').2.2).mdifferentiableAt (by simp)
    have hmap : (W i).graph.figure.map (j ∘ ψ) = BordismFigure.map j
        (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i))) := by
      rw [← hfig, BordismFigure.map_map_of_mem ψ j _ (fun z _ => ψ.mdifferentiable (by simp) _) hd]
    have hseam : (j ∘ ψ) ∘ (W i).toBordismB.outEnd = j ∘ B.outEnd :=
      funext fun y => congrArg j (hψ.apply_outEnd y)
    refine ⟨θ, hθ, ?_, (V i).graph.map θ hθ, (V i).graph.figure_map θ hθ, ?_, ?_, ?_⟩
    · rw [hn', hw, hn, hβ'.eq (k := 1) hβ, hψ.pushLagrangian_eq]
    · rw [hGs]
      rintro _ ⟨y, hy, rfl⟩
      exact .inl ⟨(W i).toBordismB.outEnd y, (((W i).graph.outEnd_mem_support_iff y).2 hy),
        congrFun hseam y⟩
    · rw [← hmap, ← hG₁, hseam]
      ext z
      refine ⟨fun hz => ⟨hz.1, fun hr => hz.2 ?_⟩,
        fun hz => ⟨hz.1, fun hF => hz.2 (image_subset_range _ _ hF)⟩⟩
      rw [hFs', ← hseam]
      rw [← hseam] at hr
      exact DecoratedCobordism.fst_mem_of_mem_range_seam hA _ hGs hz.1 hr
    · rw [← hmap]
      exact hG₂
  choose ψ hψ hn G hT hFT hT₁ hT₂ using hV
  have hsub : columnSlab ⊆ U := columnSlab_subset_column.trans hcolU
  have hcol : ∀ i, BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i))) =
      Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (diagramColumnFigure (F i)) := fun i =>
    map_figureImage χ j _
      (fun z hz => (hχ.contMDiffAt (hU.mem_nhds (hsub hz.2))).mdifferentiableAt (by simp))
      fun z hz => (hjl _ (hsub hz.2)).1.mdifferentiableAt (by simp)
  have hmap₁ : ∀ i, (BordismFigure.map j
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i)))).1 =
        (BordismFigure.map j rest).1 ∪
          (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (diagramColumnFigure (F i))).1 := fun i => by
    rw [← hcol i]
    exact image_union _ _ _
  have hmap₂ : ∀ i, (BordismFigure.map j
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i)))).2 =
        (BordismFigure.map j rest).2 ∪
          (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (diagramColumnFigure (F i))).2 := fun i => by
    rw [← hcol i]
    exact image_union _ _ _
  set K := (j ∘ χ) '' columnSlab
  have hKc : ∀ {x}, x ∈ K → x ∈ j '' (χ '' column) := fun {x} hx => by
    rw [← image_comp]
    exact image_mono columnSlab_subset_column hx
  have hrestK : ∀ z ∈ (BordismFigure.map j rest).1, z.1 ∉ K := by
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, he⟩
    exact hrest₁ z hz ⟨p, hp, hji he⟩
  have hcolK : ∀ i, ∀ z ∈ (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (diagramColumnFigure (F i))).1,
      z.1 ∈ K := by
    rintro i _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ hz.2
  have hFfin : Fs.Finite := ((S'.finite_marks.image MarkedPoint.pt).image _)
  have hoff : ∀ i i', ∀ z ∈ (G i).figure.1, z.1 ∉ Fs → z.1 ∉ K → z ∈ (G i').figure.1 := by
    intro i i' z hz hzF hzK
    have hz' := (hT₁ i).subset ⟨hz, hzF⟩
    rw [hmap₁] at hz'
    refine ((hT₁ i').ge ?_).1
    rw [hmap₁]
    rcases hz' with (hz' | hz') | hz'
    · exact .inl (.inl hz')
    · exact absurd (hcolK i z hz') hzK
    · exact .inr hz'
  have key : ∀ i i', ∀ z ∈ (G i).figure.1, z.1 ∉ K → z ∈ (G i').figure.1 := by
    intro i i' z hz hzK
    by_cases hzF : z.1 ∈ Fs
    · refine CobordismGraph.figure_fst_subset_on (G i) (G i') hFfin
        (O := (j '' (χ '' column))ᶜ)
        ((hcompact.image hjc).isClosed.isOpen_compl)
        (fun x hx => hFT i' hx.2) ?_ ⟨hz, disjoint_left.1 hFc hzF⟩
      rintro z' ⟨hz', hz'F, hz'O⟩
      exact hoff i i' z' hz' hz'F fun hk => hz'O (hKc hk)
    · exact hoff i i' z hz hzF hzK
  have hin : ∀ i, ∀ z ∈ (G i).figure.1, z.1 ∈ K →
      z ∈ (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (diagramColumnFigure (F i))).1 := by
    intro i z hz hzK
    have hz' := (hT₁ i).subset ⟨hz, fun hzF => disjoint_left.1 hFc hzF (hKc hzK)⟩
    rw [hmap₁] at hz'
    rcases hz' with (hz' | hz') | hz'
    · exact absurd hzK (hrestK z hz')
    · exact hz'
    · exact absurd (hKc hzK) (hR₁ z hz')
  let rest' : BordismFigure C Xb.carrier :=
    (⋃ i, {z ∈ (G i).figure.1 | z.1 ∉ K}, (BordismFigure.map j rest).2 ∪ R₀.2)
  refine ⟨Xb, j ∘ χ, U, rest', n',
    hU, hcolU, fun p hp => ?_, hji.comp_injOn hinj, fun p hp => ?_,
      fun z hz => ?_, fun w hw q => ?_, fun i => ⟨ψ i, hψ i, hn i, ?_⟩⟩
  · exact (hjl p hp).1.contMDiffAt.comp_contMDiffWithinAt p (hχ p hp)
  · exact (hjl p hp).2.comp (hpos p hp) ((hjl p hp).1.mdifferentiableAt (by simp))
      ((hχ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact hi.2
  · rw [image_comp]
    rcases hw with ⟨w, hw, rfl⟩ | hw
    · rintro ⟨x, hx, he⟩
      exact hrest₂ w hw q (hji he ▸ hx)
    · exact hR₂ w hw q
  · rw [← hT i]
    refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩) ?_
    · by_cases hzK : z.1 ∈ K
      · exact .inr (hin i z hz hzK)
      · exact .inl (mem_iUnion.2 ⟨i, hz, hzK⟩)
    · rcases hz with hz | hz
      · obtain ⟨i', hi'⟩ := mem_iUnion.1 hz
        exact key i' i z hi'.1 hi'.2
      · exact ((hT₁ i).ge (.inl ((hmap₁ i).ge (.inr hz)))).1
    · rw [hT₂ i, hmap₂ i]
      exact union_right_comm _ _ _

/-- The squares of the figure of a column lie in the open cube. -/
private theorem mem_openCube_of_mem {i : ι} {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (diagramColumnFigure (F i)).2) (q : unitSquare) : w.1 q ∈ openCube := by
  obtain ⟨c, rfl⟩ := hw
  exact (F i).plaque_mem_openCube c q q.2

/-- **The parts of a closed diagram family.** Its members are composites of the members of a
connected one with the same diagrams and one closed cobordism. -/
theorem IsDiagramFamily.exists_parts [Nonempty ι]
    {V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (h : IsDiagramFamily V F) :
    ∃ (P : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty)
      (Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty),
      IsDiagramFamily P F ∧
        ∀ i, ConnectedSpace (P i).toBordismB.carrier ∧ (P i).IsGluing Q (V i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨B, χ, U, rest, n, hU, hcolU, hχ, hinj, hpos, hrest₁, hrest₂, hmem⟩ := h
  have : IsEmpty (EuclideanHalfSpace 1 ×
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) := Prod.isEmpty_right
  have : LocallyConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
  have : LocallyConnectedSpace (EuclideanHalfSpace (2 + 1)) :=
    collarHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace B.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) B.carrier
  choose ψ hψ hn hfig using hmem
  let x₀ : B.carrier := χ (1 / 2, 1 / 2, 1 / 2)
  let K : Set B.carrier := connectedComponent x₀
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hcol : ∀ p ∈ column, χ p ∈ K := fun p hp =>
    (isPreconnected_column.image χ (hχ.continuousOn.mono hcolU))
      |>.subset_connectedComponent (mem_image_of_mem χ (by norm_num [column, unitSquare]))
        (mem_image_of_mem χ hp)
  have hcube : openCube ⊆ column := fun p hp => by
    simp only [openCube, openSquare, mem_prod, mem_Ioo, mem_ofPred_eq] at hp
    simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  have hin : ∀ i, BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i))) K =
      Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i)) := fun i => by
    refine BordismFigure.part_eq_self ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hcol _ (columnSlab_subset_column hz.2)
    · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q
      rw [hρ q]
      exact hcol _ (hcube (mem_openCube_of_mem hw₀ _))
  have hout : ∀ i, BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F i))) Kᶜ =
      ⊥ := fun i => by
    refine BordismFigure.part_eq_bot ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩ hn
      exact hn (hcol _ (columnSlab_subset_column hz.2))
    · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q hn
      rw [hρ q] at hn
      exact hn (hcol _ (hcube (mem_openCube_of_mem hw₀ _)))
  have hrest : ∀ i, (((V i).graph.figure.part (ψ i ⁻¹' Kᶜ)).map (ψ i)) = rest.part Kᶜ := fun i => by
    rw [← BordismFigure.part_map, hfig i, BordismFigure.part_sup, hout, sup_bot_eq]
  have hmd : ∀ i (x : (V i).toBordismB.carrier),
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ i) x :=
    fun i x => (ψ i).mdifferentiable (by simp) x
  have hmd' : ∀ i (x : B.carrier), MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ i).symm x :=
    fun i x => (ψ i).symm.mdifferentiable (by simp) x
  have hclop : ∀ i, IsClopen (ψ i ⁻¹' K) := fun i => hK.preimage (ψ i).continuous
  have hP : ∀ i, ∃ (P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (j : P.toBordismB.carrier → (V i).toBordismB.carrier),
      (V i).IsPart P j ∧ range j = ψ i ⁻¹' K ∧ P.weight = n := fun i => by
    obtain ⟨P, j, hj, hr, hw⟩ := (V i).exists_isPart ⟨_, (hclop i).isOpen⟩ (hclop i).isClosed n
    exact ⟨P, j, hj, hr, hw⟩
  choose P j hPj hPr hPw using hP
  obtain ⟨Q, jQ, hQ, hQr, hQw⟩ := (V i₀).exists_isPart ⟨_, (hclop i₀).compl.isOpen⟩
    (hclop i₀).compl.isClosed 0
  simp only [Opens.coe_mk] at hQr
  -- the common rest
  let jQ' : ∀ i, Q.toBordismB.carrier → (V i).toBordismB.carrier :=
    fun i => (ψ i).symm ∘ ψ i₀ ∘ jQ
  have hrQ : ∀ i, range (jQ' i) = (range (j i))ᶜ := fun i => by
    rw [hPr, ← preimage_compl, range_comp, range_comp, hQr, ← preimage_compl,
      image_preimage_eq (f := ⇑(ψ i₀)) _ (ψ i₀).surjective]
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => by rw [← e, mem_preimage, (ψ i).apply_symm_apply]; exact hy,
      fun hx => ⟨ψ i x, hx, (ψ i).symm_apply_apply x⟩⟩
  have hQi : ∀ i, (V i).IsPart Q (jQ' i) := fun i => by
    refine ⟨fun a => ((hQ.isLocalDiffeomorph a).comp _ _ ((ψ i₀).isLocalDiffeomorph _)).comp _ _
        ((ψ i).symm.isLocalDiffeomorph _),
      (ψ i).symm.injective.comp ((ψ i₀).injective.comp hQ.injective), fun a => ?_, ?_⟩
    · exact (((hψ i).1.diffeomorph_symm) _).comp (((hψ i₀).1 _).comp (hQ.preserves a)
        (hmd i₀ _) (hQ.isLocalDiffeomorph.mdifferentiable (by simp) a)) (hmd' i _)
        ((hmd i₀ _).comp a (hQ.isLocalDiffeomorph.mdifferentiable (by simp) a))
    · have hback : (V i).graph.figure.part (ψ i ⁻¹' Kᶜ) = (rest.part Kᶜ).map (ψ i).symm := by
        rw [← hrest i, BordismFigure.map_map_of_mem (ψ i) (ψ i).symm _
          (fun z _ => hmd i _) (fun z _ => hmd' i _),
          show (ψ i).symm ∘ ψ i = id from funext (ψ i).symm_apply_apply, BordismFigure.map_id_eq]
      rw [hrQ, hPr, ← preimage_compl, hback, ← hrest i₀, preimage_compl, ← hQr, hQ.figure,
        BordismFigure.map_map_of_mem jQ (ψ i₀) _
          (fun z _ => hQ.isLocalDiffeomorph.mdifferentiable (by simp) _) (fun z _ => hmd i₀ _),
        BordismFigure.map_map_of_mem (ψ i₀ ∘ jQ) (ψ i).symm _
          (fun z _ => (hmd i₀ _).comp _ (hQ.isLocalDiffeomorph.mdifferentiable (by simp) _))
          (fun z _ => hmd' i _)]
  -- the family of the components of the column
  have hne : ∀ i, Nonempty (P i).toBordismB.carrier := fun i => by
    have hx : (ψ i).symm x₀ ∈ ψ i ⁻¹' K := by
      rw [mem_preimage, (ψ i).apply_symm_apply]
      exact mem_connectedComponent
    obtain ⟨a, -⟩ := (hPr i).ge hx
    exact ⟨a⟩
  let G : B.carrier → (P i₀).toBordismB.carrier := invFun (j i₀) ∘ (ψ i₀).symm
  have hGmem : ∀ {x : B.carrier}, x ∈ K → (ψ i₀).symm x ∈ range (j i₀) := fun {x} hx => by
    rw [hPr, mem_preimage, (ψ i₀).apply_symm_apply]
    exact hx
  have hGinv : ∀ {x : B.carrier}, x ∈ K → ψ i₀ (j i₀ (G x)) = x := fun {x} hx =>
    (congrArg (ψ i₀) (invFun_eq (hGmem hx))).trans ((ψ i₀).apply_symm_apply x)
  have hGl : ∀ {x : B.carrier}, x ∈ K →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ G x ∧
        B.orientation.PreservesAt (P i₀).toBordismB.orientation G x := fun {x} hx => by
    obtain ⟨h1, h2⟩ := (hPj i₀).invFun_spec (hGmem hx)
    exact ⟨((ψ i₀).symm.isLocalDiffeomorph x).comp _ _ h1,
      h2.comp ((hψ i₀).1.diffeomorph_symm x) (h1.mdifferentiableAt (by simp)) (hmd' i₀ x)⟩
  have hjK : ∀ i a, ψ i (j i a) ∈ K := fun i a => (hPr i).le (mem_range_self a)
  have hj : ∀ i a, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j i) a := fun i a =>
    (hPj i).isLocalDiffeomorph.mdifferentiable (by simp) a
  have hel : ∀ i, IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (G ∘ ψ i ∘ j i) := fun i a =>
    (((hPj i).isLocalDiffeomorph a).comp _ _ ((ψ i).isLocalDiffeomorph _)).comp _ _
      (hGl (hjK i a)).1
  have heb : ∀ i, Bijective (G ∘ ψ i ∘ j i) := fun i => by
    refine ⟨fun a b hab => (hPj i).injective ((ψ i).injective ?_), fun b => ?_⟩
    · show ψ i (j i a) = ψ i (j i b)
      rw [← hGinv (hjK i a), ← hGinv (hjK i b)]
      exact congrArg (fun z => ψ i₀ (j i₀ z)) hab
    · have hb : (ψ i).symm (ψ i₀ (j i₀ b)) ∈ ψ i ⁻¹' K := by
        rw [mem_preimage, (ψ i).apply_symm_apply]
        exact hjK i₀ b
      obtain ⟨a, ha⟩ := (hPr i).ge hb
      refine ⟨a, ?_⟩
      show G (ψ i (j i a)) = b
      rw [ha, (ψ i).apply_symm_apply]
      exact (congrArg (invFun (j i₀)) ((ψ i₀).symm_apply_apply _)).trans
        (leftInverse_invFun (hPj i₀).injective b)
  let U₀ := U ∩ χ ⁻¹' K
  have hfam : IsDiagramFamily P F := by
    refine ⟨(P i₀).toBordismB, G ∘ χ, U₀, (rest.part K).map G, n,
      hχ.continuousOn.isOpen_inter_preimage hU hK.isOpen, fun p hp => ⟨hcolU hp, hcol p hp⟩,
      fun p hp => ((hGl hp.2).1.contMDiffAt.comp p
        (hχ.contMDiffAt (hU.mem_nhds hp.1))).contMDiffWithinAt,
      fun p hp p' hp' he => hinj hp.1 hp'.1
        ((hGinv hp.2).symm.trans ((congrArg (fun z => ψ i₀ (j i₀ z)) he).trans (hGinv hp'.2))),
      fun p hp => (hGl hp.2).2.comp (hpos p hp.1)
        ((hGl hp.2).1.mdifferentiableAt (by simp))
        ((hχ.contMDiffAt (hU.mem_nhds hp.1)).mdifferentiableAt (by simp)), ?_, ?_, fun i => ?_⟩
    · rintro _ ⟨z, ⟨hz, hzK⟩, rfl⟩ ⟨p, hp, he⟩
      exact hrest₁ z hz ⟨p, hp, (hGinv (hcol _ (columnSlab_subset_column hp))).symm.trans
        ((congrArg (fun z => ψ i₀ (j i₀ z)) he).trans (hGinv hzK))⟩
    · rintro _ ⟨w, ⟨hw, hwK⟩, rfl⟩ q ⟨p, hp, he⟩
      exact hrest₂ w hw q ⟨p, hp, (hGinv (hcol _ hp)).symm.trans
        ((congrArg (fun z => ψ i₀ (j i₀ z)) he).trans (hGinv (hwK q)))⟩
    · refine ⟨(hel i).diffeomorphOfBijective (heb i), ⟨fun a => ?_, ⟨1, one_pos, isEmptyElim⟩,
        ⟨1, one_pos, isEmptyElim⟩⟩, hPw i, ?_⟩
      · have h₂ : (P i).toBordismB.orientation.PreservesAt B.orientation (ψ i ∘ j i) a :=
          ((hψ i).1 (j i a)).comp ((hPj i).preserves a) (hmd i _) (hj i a)
        exact Manifold.Orientation.PreservesAt.comp (f := ψ i ∘ j i) (hGl (hjK i a)).2 h₂
          ((hGl (hjK i a)).1.mdifferentiableAt (by simp)) ((hmd i _).comp a (hj i a))
      · show (P i).graph.figure.map (G ∘ ψ i ∘ j i) = _
        have hd : ∀ z ∈ (P i).graph.figure.1,
            MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) G ((ψ i ∘ j i) z.1) := fun z _ =>
          (hGl (hjK i z.1)).1.mdifferentiableAt (by simp)
        rw [← BordismFigure.map_map_of_mem (ψ i ∘ j i) G _
            (fun z _ => (hmd i _).comp _ (hj i _)) hd,
          ← BordismFigure.map_map_of_mem (j i) (ψ i) _ (fun z _ => hj i _) (fun z _ => hmd i _),
          ← (hPj i).figure, hPr i, ← BordismFigure.part_map, hfig i, BordismFigure.part_sup,
          hin, BordismFigure.map_sup,
          map_figureImage χ G (diagramColumnFigure (F i)) (fun z hz => (hχ.contMDiffAt
            (hU.mem_nhds (hcolU (columnSlab_subset_column hz.2))))
              |>.mdifferentiableAt (by simp))
            fun z hz => (hGl (hcol _ (columnSlab_subset_column hz.2))).1.mdifferentiableAt
              (by simp)]
  refine ⟨P, Q, hfam, fun i => ⟨?_, ?_⟩⟩
  · refine connectedSpace_iff_univ.2 ?_
    rw [show (univ : Set (P i).toBordismB.carrier) = (fun a => ψ i (j i a)) ⁻¹' K from
      (eq_univ_of_forall (hjK i)).symm]
    refine isConnected_connectedComponent.preimage_of_isOpenMap
      ((ψ i).injective.comp (hPj i).injective)
      ((ψ i).toHomeomorph.isOpenMap.comp (hPj i).isLocalDiffeomorph.isLocalHomeomorph.isOpenMap)
      fun x hx => ?_
    have hx' : (ψ i).symm x ∈ ψ i ⁻¹' K := by
      rw [mem_preimage, (ψ i).apply_symm_apply]
      exact hx
    obtain ⟨a, ha⟩ := (hPr i).ge hx'
    exact ⟨a, (congrArg (ψ i) ha).trans ((ψ i).apply_symm_apply x)⟩
  · exact DecoratedCobordism.isGluing_of_isPart (hPj i) (hQi i) (hrQ i)
      (by rw [hn i, hPw i, hQw, add_zero])

end SkeinStructure.GraphBasis

end
