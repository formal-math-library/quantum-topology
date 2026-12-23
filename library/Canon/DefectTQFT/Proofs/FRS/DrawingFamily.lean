/-
Fillings that show drawings in one column, glued to a cobordism.
-/
import Canon.DGGPR.Proofs.Local.GluedFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic

/-!
# Drawings in a column of cobordisms, under gluing

A drawing between boundaries `A` and `A'` is continued to the column over the cube by the straight
ribbons over `A` below and over `A'` above.  If decorated cobordisms show such column figures in
one chart of a bordism and agree elsewhere, then so do their gluings with one cobordism.

## Main definitions

* `DefectTQFT.RT.drawingColumn`: a figure of the cube continued to the column.

## Main results

* `DefectTQFT.RT.exists_columnChart_of_isGluing`: the chart and the common figure of the gluings.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function Manifold
  DGGPR DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A figure of the cube, continued in the slab of the column by the straight ribbons over the
boundary `A` below and over the boundary `A'` above. -/
def drawingColumn (A A' : Boundary C) (F : Figure C) : Figure C :=
  ({z ∈ (A.cylinder.map (shift (-1))).1 ∪ F.1 ∪ (A'.cylinder.map (shift 1)).1 |
      z.1 ∈ columnSlab}, F.2)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbons of a column figure lie in the slab. -/
theorem drawingColumn_mem_columnSlab {A A' : Boundary C} {F : Figure C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (drawingColumn A A' F).1) : z.1 ∈ columnSlab :=
  hz.2

/-- The coupons of a drawing lie in the column. -/
theorem drawingColumn_coupon_mem_column {A A' : Boundary C} (D : Diagram A A') {w}
    (hw : w ∈ (drawingColumn A A' D.figure).2) (q : unitSquare) : w.1 q ∈ column := by
  obtain ⟨c, rfl⟩ := hw
  show D.plaque c q ∈ column
  have h := D.plaque_mem_openCube c q q.2
  simp only [openCube, openSquare, mem_prod, mem_Ioo, mem_ofPred_eq] at h
  simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
  exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

variable {S S' R R' T : DecoratedSurface C} {B : BordismB S.surface S'.surface}
  {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} {rest : BordismFigure C B.carrier} {n : ℤ}

/-- A chart avoids the boundary of the manifold. -/
theorem chart_notMem_boundary {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) M} {φ : ℝ × ℝ × ℝ → M} {V : Set (ℝ × ℝ × ℝ)}
    (hφ : IsSpaceChart o φ V) {p : ℝ × ℝ × ℝ} (hp : p ∈ V) :
    φ p ∉ (𝓡∂ (2 + 1)).boundary M := by
  obtain ⟨A, hA, -⟩ := hφ.preservesAt p hp
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p : ℝ × ℝ × ℝ → _) = A :=
    funext fun v => (hA v).symm
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (φ p) :=
    MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv (hφ.mdifferentiableAt hp)
      (e ▸ A.surjective) BoundarylessManifold.isInteriorPoint
  exact fun hb => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hb

variable {ι : Type w} {W : ι → DecoratedCobordism S S'} {Fs : ι → Figure C}

/-- Images in another bordism, united with one figure outside finitely many points, show the same
column figures: at these points the ribbons are determined by continuity away from the column. -/
theorem exists_rest_of_image (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hFs : ∀ i, ∀ z ∈ (Fs i).1, z.1 ∈ columnSlab)
    {B' : BordismB R.surface R'.surface} (j : B.carrier → B'.carrier)
    (hjc : Continuous j) (hji : Injective j)
    (hjl : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j (χ p))
    (R₀ : BordismFigure C B'.carrier) (hR₁ : ∀ z ∈ R₀.1, z.1 ∉ j '' (χ '' column))
    (hR₂ : ∀ w ∈ R₀.2, ∀ q, w.1 q ∉ j '' (χ '' column)) {F : Set B'.carrier} (hF : F.Finite)
    (hFc : Disjoint F (j '' (χ '' column)))
    (G : ι → CobordismGraph (S := R) (S' := R') B') (hFG : ∀ i, F ⊆ (G i).support)
    (hG₁ : ∀ i, {z ∈ (G i).figure.1 | z.1 ∉ F} =
      (BordismFigure.map j (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs i))).1 ∪ R₀.1)
    (hG₂ : ∀ i, (G i).figure.2 =
      (BordismFigure.map j (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs i))).2 ∪ R₀.2) :
    ∃ rest' : BordismFigure C B'.carrier,
      (∀ z ∈ rest'.1, z.1 ∉ (j ∘ χ) '' columnSlab) ∧
      (∀ w ∈ rest'.2, ∀ q, w.1 q ∉ (j ∘ χ) '' column) ∧
      ∀ i, (G i).figure = rest' ⊔ Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (Fs i) := by
  have hsub : columnSlab ⊆ U := columnSlab_subset_column.trans hcU
  have hcol : ∀ i, BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) χ (Fs i)) =
      Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (Fs i) := fun i =>
    map_figureImage χ j _ (fun z hz => hχ.mdifferentiableAt (hsub (hFs i z hz)))
      fun z hz => (hjl _ (hsub (hFs i z hz))).mdifferentiableAt (by simp)
  have hmap₁ : ∀ i,
      (BordismFigure.map j (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs i))).1 =
        (BordismFigure.map j rest).1 ∪ (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (Fs i)).1 :=
    fun i => by
      rw [← hcol i]
      exact image_union _ _ _
  have hmap₂ : ∀ i,
      (BordismFigure.map j (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs i))).2 =
        (BordismFigure.map j rest).2 ∪ (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (Fs i)).2 :=
    fun i => by
      rw [← hcol i]
      exact image_union _ _ _
  set K := (j ∘ χ) '' columnSlab
  have hKc : ∀ {x}, x ∈ K → x ∈ j '' (χ '' column) := fun {x} hx => by
    rw [← image_comp]
    exact image_mono columnSlab_subset_column hx
  have hrestK : ∀ z ∈ (BordismFigure.map j rest).1, z.1 ∉ K := by
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, he⟩
    exact hr₁ z hz ⟨p, hp, hji he⟩
  have hcolK : ∀ i, ∀ z ∈ (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (Fs i)).1, z.1 ∈ K := by
    rintro i _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ (hFs i z hz)
  have hoff : ∀ i i', ∀ z ∈ (G i).figure.1, z.1 ∉ F → z.1 ∉ K → z ∈ (G i').figure.1 := by
    intro i i' z hz hzF hzK
    have hz' := (hG₁ i).subset ⟨hz, hzF⟩
    rw [hmap₁] at hz'
    refine ((hG₁ i').ge ?_).1
    rw [hmap₁]
    rcases hz' with (hz' | hz') | hz'
    · exact .inl (.inl hz')
    · exact absurd (hcolK i z hz') hzK
    · exact .inr hz'
  have hcpt : IsCompact (χ '' column) :=
    isCompact_column.image_of_continuousOn (hχ.contMDiffOn.continuousOn.mono hcU)
  have key : ∀ i i', ∀ z ∈ (G i).figure.1, z.1 ∉ K → z ∈ (G i').figure.1 := by
    intro i i' z hz hzK
    by_cases hzF : z.1 ∈ F
    · refine CobordismGraph.figure_fst_subset_on (G i) (G i') hF
        (O := (j '' (χ '' column))ᶜ) (hcpt.image hjc).isClosed.isOpen_compl
        (fun x hx => hFG i' hx.2) ?_ ⟨hz, disjoint_left.1 hFc hzF⟩
      rintro z' ⟨hz', hz'F, hz'O⟩
      exact hoff i i' z' hz' hz'F fun hk => hz'O (hKc hk)
    · exact hoff i i' z hz hzF hzK
  have hin : ∀ i, ∀ z ∈ (G i).figure.1, z.1 ∈ K →
      z ∈ (Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) (Fs i)).1 := by
    intro i z hz hzK
    have hz' := (hG₁ i).subset ⟨hz, fun hzF => disjoint_left.1 hFc hzF (hKc hzK)⟩
    rw [hmap₁] at hz'
    rcases hz' with (hz' | hz') | hz'
    · exact absurd hzK (hrestK z hz')
    · exact hz'
    · exact absurd (hKc hzK) (hR₁ z hz')
  refine ⟨(⋃ i, {z ∈ (G i).figure.1 | z.1 ∉ K}, (BordismFigure.map j rest).2 ∪ R₀.2),
    fun z hz => ?_, fun w hw q => ?_, fun i => Prod.ext (Set.ext fun z => ⟨fun hz => ?_,
      fun hz => ?_⟩) ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact hi.2
  · rw [image_comp]
    rcases hw with ⟨w, hw, rfl⟩ | hw
    · rintro ⟨x, hx, he⟩
      exact hr₂ w hw q (hji he ▸ hx)
    · exact hR₂ w hw q
  · by_cases hzK : z.1 ∈ K
    · exact .inr (hin i z hz hzK)
    · exact .inl (mem_iUnion.2 ⟨i, hz, hzK⟩)
  · rcases hz with hz | hz
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 hz
      exact key i' i z hi'.1 hi'.2
    · exact ((hG₁ i).ge (.inl ((hmap₁ i).ge (.inr hz)))).1
  · rw [hG₂ i, hmap₂ i]
    exact union_right_comm _ _ _

/-- **Gluing after column figures.** If cobordisms show figures of the column in one chart and
agree elsewhere, then their gluings with one cobordism after them do so too. -/
theorem exists_columnChart_of_isGluing (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hFs : ∀ i, ∀ z ∈ (Fs i).1, z.1 ∈ columnSlab)
    (hW : ∀ i, ∃ ψ : (W i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (W i).toBordismB B ψ ∧ (W i).weight = n ∧
        (W i).graph.figure.map ψ = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs i))
    {N : DecoratedCobordism S' T} {V : ι → DecoratedCobordism S T}
    (hV : ∀ i, (W i).IsGluing N (V i)) :
    ∃ (B' : BordismB S.surface T.surface) (χ' : ℝ × ℝ × ℝ → B'.carrier)
      (rest' : BordismFigure C B'.carrier) (n' : ℤ),
      IsSpaceChart B'.orientation χ' U ∧
      (∀ z ∈ rest'.1, z.1 ∉ χ' '' columnSlab) ∧ (∀ w ∈ rest'.2, ∀ q, w.1 q ∉ χ' '' column) ∧
      ∀ i, ∃ ψ : (V i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B'.carrier,
        CGP.IsBordismEquiv (V i).toBordismB B' ψ ∧ (V i).weight = n' ∧
          (V i).graph.figure.map ψ = rest' ⊔ Figure.image (𝓡∂ (2 + 1)) χ' (Fs i) := by
  obtain ⟨Xb, j₁, j₂, hg⟩ := BordismB.exists_isGluing B N.toBordismB
  obtain ⟨β, hβ, -⟩ := S'.isLagrangian
  have hne : ∀ {p : ℝ × ℝ × ℝ}, p ∈ U → ∀ y, χ p ≠ B.outEnd y := fun {p} hp y e =>
    chart_notMem_boundary hχ hp (by rw [← B.range_boundaryMap]; exact ⟨Sum.inr y, e.symm⟩)
  have hface : ∀ {p : ℝ × ℝ × ℝ}, p ∈ U → χ p ∉ B.outCollar '' {q | q.1.1 0 = 0} := by
    rintro p hp ⟨⟨u, y⟩, hu, e⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    exact hne hp y e.symm
  have hjl := fun p (hp : p ∈ U) => hg.isLocalDiffeomorphAt_left _ (hface hp)
  choose ψ hψ hn hfig using hW
  choose k₁ k₂ hk hsupp hf₁ hf₂ β' hβ' hw using hV
  have hA := fun i => hg.congr_left (hψ i)
  choose θ hθ hθ₁ hθ₂ using fun i => (hk i).exists_isBordismEquiv (hA i)
  have hGmap := fun i => DecoratedCobordism.joined_graph_map (hk i) (V i).graph (hsupp i) (hf₁ i)
    (hf₂ i) (θ i) (hθ i) (hθ₁ i) (hθ₂ i)
  have hmap : ∀ i, (W i).graph.figure.map (j₁ ∘ ψ i) = BordismFigure.map j₁
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs i)) := fun i => by
    have hd : ∀ z ∈ (W i).graph.figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (ψ i z.1) := by
      intro z hz
      have hz' : _ ∈ ((W i).graph.map (ψ i) (hψ i)).figure.1 :=
        ((W i).graph.figure_map (ψ i) (hψ i)).ge.1 ⟨z, hz, rfl⟩
      exact (hg.isLocalDiffeomorphAt_left _
        (((W i).graph.map (ψ i) (hψ i)).fst_mem_of_mem_figure hz').2.2).mdifferentiableAt (by simp)
    rw [← hfig i, BordismFigure.map_map_of_mem (ψ i) j₁ _
      (fun z _ => (ψ i).mdifferentiable (by simp) _) hd]
  have hseam : ∀ i, (j₁ ∘ ψ i) ∘ (W i).toBordismB.outEnd = j₁ ∘ B.outEnd :=
    fun i => funext fun y => congrArg j₁ ((hψ i).apply_outEnd y)
  have hR : ∀ {p : ℝ × ℝ × ℝ}, p ∈ column → ∀ x, j₁ (χ p) ≠ j₂ x := fun {p} hp x e => by
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 e
    exact hne (hcU hp) y hy
  obtain ⟨rest', h₁, h₂, h₃⟩ := exists_rest_of_image hχ hcU hr₁ hr₂ hFs j₁ hg.continuous_left
    hg.injective_left hjl (N.graph.figure.map j₂)
    (by rintro _ ⟨z, -, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩; exact hR hp _ e)
    (by rintro _ ⟨w, -, rfl⟩ q ⟨_, ⟨p, hp, rfl⟩, e⟩; exact hR hp _ e)
    ((S'.finite_marks.image MarkedPoint.pt).image (j₁ ∘ B.outEnd))
    (disjoint_left.2 fun _ ⟨y, _, hy⟩ ⟨_, ⟨p, hp, hp'⟩, e⟩ =>
      hne (hcU hp) y (hp'.trans (hg.injective_left (e.trans hy.symm))))
    (fun i => (V i).graph.map (θ i) (hθ i))
    (fun i => by
      rw [(hGmap i).1]
      rintro _ ⟨y, hy, rfl⟩
      exact .inl ⟨(W i).toBordismB.outEnd y, (((W i).graph.outEnd_mem_support_iff y).2 hy),
        congrFun (hseam i) y⟩)
    (fun i => by
      rw [← hmap i, ← (hGmap i).2.1, hseam i]
      ext z
      refine ⟨fun hz => ⟨hz.1, fun hr => hz.2 ?_⟩,
        fun hz => ⟨hz.1, fun hF => hz.2 (image_subset_range _ _ hF)⟩⟩
      rw [← hseam i] at hr ⊢
      exact DecoratedCobordism.fst_mem_of_mem_range_seam (hA i) _ (hGmap i).1 hz.1 hr)
    (fun i => by rw [← hmap i]; exact (hGmap i).2.2)
  refine ⟨Xb, j₁ ∘ χ, rest',
    n + N.weight - β.maslovIndexB (B.pushLagrangian S.lagrangian) S'.lagrangian
      (N.toBordismB.pullLagrangian T.lagrangian),
    ⟨hχ.isOpen, fun p hp => (hjl p hp).contMDiffAt.comp_contMDiffWithinAt p (hχ.contMDiffOn p hp),
      hg.injective_left.comp_injOn hχ.injOn, fun p hp =>
        (hg.preservesAt_left _ (hface hp)).comp (hχ.preservesAt p hp)
          ((hjl p hp).mdifferentiableAt (by simp)) (hχ.mdifferentiableAt hp)⟩,
    h₁, h₂, fun i => ⟨θ i, hθ i, ?_, ((V i).graph.figure_map (θ i) (hθ i)).symm.trans (h₃ i)⟩⟩
  rw [hw i, hn i, (hβ' i).eq (k := 1) hβ, (hψ i).pushLagrangian_eq]

end DefectTQFT.RT

end
