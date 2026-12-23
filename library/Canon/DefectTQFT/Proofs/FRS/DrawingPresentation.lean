/-
Common surgery presentations of graphs that show drawings in one column.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingFamily
import Canon.DGGPR.Proofs.Local.CommonPresentation
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows

/-!
# Common surgery presentations of graphs with drawings in one column

Graphs in a connected closed 3-manifold that show drawings between centred boundaries in the
column of a chart, and are one figure elsewhere, are presented on one framed link: the closed
diagrams agree outside one cube off the link and show the drawings in it.  The coupons of the
drawings lie in the plane of the centres and stand upright.

## Main results

* `DefectTQFT.RT.exists_cubePresentation_of_drawings`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function Metric DGGPR DGGPR.Spanning

open private mem_cylinder_shift_iff openCube_subset_column gluing_chart eq_of_image_eq
  exists_squares exists_union_annuli toSurface_inside toSurface_outside
  from Canon.DGGPR.Proofs.Local.CommonPresentation

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {A A' : Boundary C}

/-- The drawn part of the figure of the column lies in the cube. -/
private theorem mem_Icc_of_mem_figure (D : Diagram A A')
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
  D.mem_Icc_of_mem_figure.1 z hz

/-- A drawing meets a face in the ends of the vertical ribbons over the boundary on that face. -/
private theorem mem_figure_iff_of_height (D : Diagram A A') (top : Bool)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (h : z.1.2.2 = level top) :
    z ∈ D.figure.1 ↔ z ∈ (if top then A' else A).cylinder.1 := by
  obtain ⟨δ, hδ, -, h1, h2, -⟩ := D.exists_collar_abs
  exact ⟨fun hz => h1 top z hz (by rw [h, sub_self, abs_zero]; exact hδ.le),
    fun hz => h2 top z hz (by rw [h, sub_self, abs_zero]; exact hδ.le)⟩

/-- The part of the figure of the column in the cube is the drawing. -/
private theorem sep_drawingColumn_Icc (D : Diagram A A') :
    {z ∈ (drawingColumn A A' D.figure).1 | z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1} = D.figure.1 := by
  refine Subset.antisymm ?_ fun z hz => ⟨⟨Or.inl (Or.inr hz),
    shortColumn_subset_columnSlab (Icc_subset_shortColumn (mem_Icc_of_mem_figure D hz))⟩,
    mem_Icc_of_mem_figure D hz⟩
  rintro z ⟨⟨(hz | hz) | hz, -⟩, ⟨-, -, h0⟩, -, -, h1⟩
  · rw [mem_cylinder_shift_iff] at hz
    obtain ⟨a, ha, t, ht, x, hx, y, hy, w, e⟩ := hz
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    simp only [Prod.mk.injEq] at e₁
    have hl : z.1.2.2 = level false := by
      simp only [level, Bool.false_eq_true, if_false]
      exact le_antisymm (by linarith [e₁.2.2, ht.2]) h0
    refine (mem_figure_iff_of_height D false hl).2 ?_
    exact ⟨a, ha, 0, ⟨le_rfl, zero_le_one⟩, x, hx, y, hy, w,
      Prod.ext (Prod.ext e₁.1 (Prod.ext e₁.2.1 hl)) e₂⟩
  · exact hz
  · rw [mem_cylinder_shift_iff] at hz
    obtain ⟨a, ha, t, ht, x, hx, y, hy, w, e⟩ := hz
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    simp only [Prod.mk.injEq] at e₁
    have hl : z.1.2.2 = level true := by
      simp only [level, if_true]
      exact le_antisymm h1 (by linarith [e₁.2.2, ht.1])
    refine (mem_figure_iff_of_height D true hl).2 ?_
    exact ⟨a, ha, 1, ⟨zero_le_one, le_rfl⟩, x, hx, y, hy, w,
      Prod.ext (Prod.ext e₁.1 (Prod.ext e₁.2.1 hl)) e₂⟩

/-- Outside the cube the figures of the column are the same for all drawings. -/
private theorem mem_drawingColumn_of_notMem_Icc {D : Diagram A A'}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (drawingColumn A A' D.figure).1)
    (h : z.1 ∉ Icc (0 : ℝ × ℝ × ℝ) 1) (D' : Diagram A A') :
    z ∈ (drawingColumn A A' D'.figure).1 := by
  rcases hz with ⟨(hz | hz) | hz, hs⟩
  exacts [⟨Or.inl (Or.inl hz), hs⟩, absurd (mem_Icc_of_mem_figure D hz) h, ⟨Or.inr hz, hs⟩]

/-- The figure of the column meets the boundary of the short column in the middle plane only. -/
private theorem side_drawingColumn (hA : A.IsCentred) (hA' : A'.IsCentred) (D : Diagram A A')
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (drawingColumn A A' D.figure).1) :
    (z.1.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧
      z.1.2.2 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) ∨ z.1.1 = 1 / 2 := by
  rcases hz with ⟨(hz | hz) | hz, -⟩
  · rw [mem_cylinder_shift_iff] at hz
    exact Or.inr ((isUprightFigure_cylinder hA).2 _ hz).1
  · rcases D.mem_openCube_or_vertical_of_mem_figure hz with h | ⟨-, h, -⟩
    · exact Or.inl ⟨h.1.1, h.1.2, by linarith [h.2.1], by linarith [h.2.2]⟩
    · rcases h with h | h
      · exact Or.inr ((isUprightFigure_cylinder hA).2 _
          ((mem_figure_iff_of_height D false (by simp [level, h])).1 hz)).1
      · exact Or.inr ((isUprightFigure_cylinder hA').2 _
          ((mem_figure_iff_of_height D true (by simp [level, h])).1 hz)).1
  · rw [mem_cylinder_shift_iff] at hz
    exact Or.inr ((isUprightFigure_cylinder hA').2 _ hz).1

/-! ### The presentations -/

/-- One drawing in the manifold carries what graphs with drawings in one column share: it covers
them off the short column, meets the boundary of the short column in the middle plane only, and
has their common coupons. -/
private theorem exists_sharedDrawing (M : BordismB.ClosedOrientedManifold 3) {ι : Type w}
    {A₁ A₂ : Boundary C} (hA₁ : A₁.IsCentred) (hA₂ : A₂.IsCentred) (D : ι → Diagram A₁ A₂)
    (T : ι → InManifold C M.orientation)
    {χ : ℝ × ℝ × ℝ → M.carrier} {U : Set (ℝ × ℝ × ℝ)} (hcU : column ⊆ U) (hinj : InjOn χ U)
    {rest : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ×
      Set ((unitSquare → M.carrier) × Arrow C)}
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hT : ∀ i, (T i).figure =
      rest ⊔ Figure.image (𝓡 3) χ (drawingColumn A₁ A₂ (D i).figure)) :
    ∃ P₀ : InManifold.Drawing C M.orientation,
      (∀ i, (T i).support ⊆ P₀.graph.support ∪ χ '' shortColumn) ∧
      (∀ p ∈ shortColumn, χ p ∈ P₀.graph.support →
        (p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.2 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) ∨
          p.1 = 1 / 2) ∧
      (∀ w ∈ P₀.graph.figure.2,
        (∀ q, w.1 q ∉ χ '' column) ∨ range w.1 ⊆ χ '' shortColumn) ∧
      ∀ i, (T i).figure.2 = {w ∈ P₀.graph.figure.2 | ∀ q, w.1 q ∉ χ '' column} ∪
        (Figure.image (𝓡 3) χ (drawingColumn A₁ A₂ (D i).figure)).2 := by
  set colPts : ι → Set (ℝ × ℝ × ℝ) := fun i => Prod.fst '' (drawingColumn A₁ A₂ (D i).figure).1 ∪
    ⋃ w ∈ (drawingColumn A₁ A₂ (D i).figure).2, range w.1
  set rp : Set M.carrier := Sigma.fst '' rest.1 ∪ ⋃ w ∈ rest.2, range w.1
  have hsup : ∀ i, (T i).support = rp ∪ χ '' colPts i := fun i => by
    rw [InManifold.support_eq_figure, show (T i).strands = (T i).figure.1 from rfl,
      show (T i).coupons = (T i).figure.2 from rfl, hT i]
    simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union, biUnion_union]
    rw [union_union_union_comm, Figure.image_fst_union_iUnion_range]
  have hsq : ∀ i, ∀ w ∈ (D i).figure.2, ∀ q : unitSquare, w.1 q ∈ openCube :=
    fun i w hw q => (D i).range_subset_openCube_of_mem_figure hw ⟨q, rfl⟩
  have hshort : shortColumn ⊆ column :=
    shortColumn_subset_columnSlab.trans columnSlab_subset_column
  have hcol : ∀ i, colPts i ⊆ column := by
    rintro i _ (⟨z, hz, rfl⟩ | hp)
    · exact columnSlab_subset_column (drawingColumn_mem_columnSlab hz)
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp
      exact openCube_subset_column (hsq i w hw q)
  have hrp' : ∀ y ∈ rp, y ∉ χ '' shortColumn := by
    rintro _ (⟨z, hz, rfl⟩ | hy) hm
    · exact hr₁ z hz (image_mono shortColumn_subset_columnSlab hm)
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hy
      exact hr₂ w hw q (image_mono hshort hm)
  have : Nonempty M.carrier := ⟨χ 0⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine ⟨InManifold.Drawing.void M.orientation (χ 0), isEmptyElim, fun p _ hp => ?_,
      fun w hw => ?_, isEmptyElim⟩
    · rw [InManifold.Drawing.void_graph, InManifold.void_support] at hp
      exact hp.elim
    · rw [InManifold.Drawing.void_graph] at hw
      exact hw.elim
  obtain ⟨P, hP⟩ := (T i₀).exists_graph_eq
  have himg₂ : ∀ i, ∀ w ∈ (Figure.image (𝓡 3) χ (drawingColumn A₁ A₂ (D i).figure)).2,
      range w.1 ⊆ χ '' openCube := by
    rintro i w ⟨w₀, hw₀, -, hs⟩ _ hy
    rw [hs.range_eq] at hy
    obtain ⟨q, rfl⟩ := hy
    exact mem_image_of_mem χ (hsq i w₀ hw₀ q)
  refine ⟨P, fun i y hy => ?_, fun p hp hy => ?_, fun w hw => ?_, fun i => ?_⟩
  · rw [hsup i] at hy
    rw [hP, hsup i₀]
    rcases hy with hy | ⟨p, hp, rfl⟩
    · exact Or.inl (Or.inl hy)
    by_cases hps : p ∈ shortColumn
    · exact Or.inr (mem_image_of_mem χ hps)
    refine Or.inl (Or.inr (mem_image_of_mem χ ?_))
    rcases hp with ⟨z, hz, rfl⟩ | hp
    · exact Or.inl ⟨z, mem_drawingColumn_of_notMem_Icc hz
        (fun h => hps (Icc_subset_shortColumn h)) _, rfl⟩
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp
      exact absurd (Icc_subset_shortColumn (openCube_subset_Icc (hsq i w hw q))) hps
  · rw [hP, hsup i₀] at hy
    rcases hy with hy | ⟨p', hp', he'⟩
    · exact absurd (mem_image_of_mem χ hp) (hrp' _ hy)
    obtain rfl : p' = p := hinj (hcU (hcol i₀ hp')) (hcU (hshort hp)) he'
    rcases hp' with ⟨z, hz, rfl⟩ | hp'
    · exact side_drawingColumn hA₁ hA₂ _ hz
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp'
      have h := hsq i₀ w hw q
      exact Or.inl ⟨h.1.1, h.1.2, by linarith [h.2.1], by linarith [h.2.2]⟩
  · rw [hP, hT i₀] at hw
    exact hw.imp (hr₂ w) fun h => (himg₂ i₀ w h).trans
      (image_mono (openCube_subset_Icc.trans Icc_subset_shortColumn))
  · rw [hP, hT i₀, hT i]
    refine congrArg (· ∪ _) (Set.ext fun w => ⟨fun h => ⟨Or.inl h, hr₂ w h⟩, ?_⟩)
    rintro ⟨h | h, hoff⟩
    · exact h
    · exact absurd (image_mono openCube_subset_column
        (himg₂ i₀ w h (mem_range_self (⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ :
          unitSquare)))) (hoff _)

open Canon in
/-- **Common surgery presentations.** Graphs in a connected closed 3-manifold that show drawings
between centred boundaries, with upright coupons in the plane of the centres, in the column of a
chart and are one figure elsewhere have surgery presentations on one framed link that agree
outside a cube off the link and show the drawings in it. -/
theorem exists_cubePresentation_of_drawings (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {ι : Type w} [Finite ι] {A₁ A₂ : Boundary C}
    (hA₁ : A₁.IsCentred) (hA₂ : A₂.IsCentred) (D : ι → Diagram A₁ A₂)
    (hD : ∀ i c, ∀ q ∈ unitSquare, ((D i).plaque c q).1 = 1 / 2 ∧
      ∃ d : ℝ, 0 < d ∧ fderiv ℝ ((D i).plaque c) q (0, 1) = (0, 0, d))
    (T : ι → InManifold C M.orientation)
    {χ : ℝ × ℝ × ℝ → M.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hcU : column ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ U) (hinj : InjOn χ U)
    (hor : ∀ p ∈ U,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt M.orientation χ p)
    {rest : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ×
      Set ((unitSquare → M.carrier) × Arrow C)}
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hT : ∀ i, (T i).figure =
      rest ⊔ Figure.image (𝓡 3) χ (drawingColumn A₁ A₂ (D i).figure)) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier)
      (G : ι → Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : ∀ i, Fin n → Fin (G i).graph.ribbons)
      (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ),
      (∀ i, CGP.IsSurgeryPresentation Tb φ (G i) (κ i) (T i)) ∧
      (∀ {m : ℕ} (f : Fin m → ι),
        SurfaceDiagram.IsCubePicture ε (fun a => (D (f a)).figure) fun a => (G (f a)).toSurface) ∧
      (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1,
        (((((G i).strand (κ i j) s).1, ((G i).strand (κ i j) s).2.1),
          ((G i).strand (κ i j) s).2.2) : (ℝ × ℝ) × ℝ) ∉ ε '' Icc 0 1) ∧
      ∀ i i' j, (G i).strand (κ i j) '' Icc 0 1 = (G i').strand (κ i' j) '' Icc 0 1 := by
  classical
  have hsq : ∀ i, ∀ w ∈ (D i).figure.2, ∀ q : unitSquare, w.1 q ∈ openCube :=
    fun i w hw q => (D i).range_subset_openCube_of_mem_figure hw ⟨q, rfl⟩
  have hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ column :=
    (Icc_subset_shortColumn.trans shortColumn_subset_columnSlab).trans columnSlab_subset_column
  have hshort : shortColumn ⊆ column :=
    shortColumn_subset_columnSlab.trans columnSlab_subset_column
  obtain ⟨P₀, hsupp₀, hside, hcoupon, hcoup⟩ :=
    exists_sharedDrawing M hA₁ hA₂ D T hcU hinj hr₁ hr₂ hT
  -- one surgery
  obtain ⟨X₀, e, he⟩ := CGP.exists_smallModel M.orientation
  obtain ⟨L, τ, ψ, σ, hτ, g, hcov⟩ := exists_surgery_off_column he P₀ hU (hshort.trans hcU) hχ
    hinj hor hside fun c => by
      have hr : range (P₀.chart ∘ unitSquare.domRestrict (P₀.diagram.plaque c)) =
          P₀.chart '' (P₀.diagram.plaque c '' unitSquare) := by
        rw [range_comp, range_domRestrict]
      rw [← hr]
      exact (hcoupon (_, _) ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩).imp
        (fun h => disjoint_left.2 <| by
          rintro _ ⟨q, rfl⟩ hy
          exact h q (image_mono hshort hy)) id
  obtain ⟨Θc, Vc, hΘc, hVc, hsVc, hΘcinj, hΘcdet, hΘcmap⟩ := CGP.exists_pullback_chart he hU hχ
    hinj hor isCompact_Icc (hshort.trans hcU) g
    fun q hq => hcov _ (Or.inr (mem_image_of_mem χ hq))
  choose P hP using fun i => (T i).exists_graph_eq
  have hpull := fun i => CGP.exists_pullback he (P i) g fun q hq => hcov _ <| by
    refine hsupp₀ i ?_
    rw [← hP i, InManifold.Drawing.support_graph]
    exact mem_image_of_mem _ hq
  choose Θ V hΘ hV hsV hΘinj hΘdet hΘmap using hpull
  obtain ⟨Θ₀, V₀, hΘ₀, hV₀, hsV₀, hΘ₀inj, hΘ₀det, hΘ₀map⟩ := CGP.exists_pullback he P₀ g
    fun q hq => hcov _ (Or.inl (by
      rw [InManifold.Drawing.support_graph]
      exact mem_image_of_mem _ hq))
  -- the slice of the column and the shared coupons
  let J := {c : Fin P₀.diagram.graph.coupons //
    ∀ q ∈ unitSquare, P₀.chart (P₀.diagram.plaque c q) ∉ χ '' column}
  let L₀ : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => ((1 / 2 : ℝ), q)
  have hL₀ : ∀ q, HasFDerivAt L₀
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q := fun q =>
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id q)
  have hL₀m : ∀ q ∈ unitSquare, L₀ q ∈ shortColumn := fun q hq => by
    refine mem_shortColumn_iff.2 ⟨⟨⟨?_, ?_⟩, hq.1⟩, ?_, ?_⟩ <;>
      simp only [L₀] <;> linarith [hq.2.1, hq.2.2]
  let enum := (Fintype.equivFin J).symm
  let fam : Fin (Fintype.card J + 1) → ℝ × ℝ → ℝ × ℝ × ℝ :=
    Fin.cons (fun q => Θc (L₀ q)) fun a q => Θ₀ (P₀.diagram.plaque (enum a).1 q)
  have hpm : ∀ (c : Fin P₀.diagram.graph.coupons), ∀ q ∈ unitSquare,
      P₀.diagram.plaque c q ∈ V₀ := fun c q hq => hsV₀ (P₀.diagram.plaque_mem_support c hq)
  obtain ⟨a, ha, v, e₁, Dm, τ', ε₀, ψ', σ', hε₀, hFcube, hline, hpos, hg', hDL, hDψ, hDS, hup⟩ :=
    CGP.exists_placed_gluing hτ g (f := fam)
      (Fin.cases (hΘc.comp (contDiff_const.prodMk contDiff_id))
        fun a => hΘ₀.comp (P₀.diagram.plaque_contDiff _))
      (Fin.cases
        (fun q hq x y hxy => by
          simp only [fam, Fin.cons_zero] at hxy
          rw [fderiv_comp_space (hΘc.differentiable (by simp) _) (hL₀ q).differentiableAt,
            fderiv_comp_space (hΘc.differentiable (by simp) _) (hL₀ q).differentiableAt] at hxy
          have h := injective_of_det3_pos _ (hΘcdet _ (hsVc (hL₀m q hq))) hxy
          simp only [(hL₀ q).fderiv] at h
          exact congrArg Prod.snd h)
        fun a q hq x y hxy => by
          simp only [fam, Fin.cons_succ] at hxy
          rw [fderiv_comp_space (hΘ₀.differentiable (by simp) _)
              ((P₀.diagram.plaque_contDiff _).differentiable (by simp) q),
            fderiv_comp_space (hΘ₀.differentiable (by simp) _)
              ((P₀.diagram.plaque_contDiff _).differentiable (by simp) q)] at hxy
          exact P₀.diagram.plaque_immersion _ q hq
            (injective_of_det3_pos _ (hΘ₀det _ (hpm _ q hq)) hxy))
      (by
        have hx : ∀ (q : ℝ × ℝ), q ∈ unitSquare → ∀ (j : J), ∀ q' ∈ unitSquare,
            Θc (L₀ q) ≠ Θ₀ (P₀.diagram.plaque j.1 q') := fun q hq j q' hq' h => by
          refine j.2 q' hq' ⟨L₀ q, hshort (hL₀m q hq), ?_⟩
          rw [← (hΘcmap _ (hsVc (hL₀m q hq))).2, ← (hΘ₀map _ (hpm j.1 q' hq')).2, h]
        refine Fin.cases (Fin.cases (fun q hq q' hq' h => ⟨rfl, ?_⟩) fun a' q hq q' hq' h => ?_)
          fun a => Fin.cases (fun q hq q' hq' h => ?_) fun a' q hq q' hq' h => ?_
        · simp only [fam, Fin.cons_zero] at h
          exact congrArg Prod.snd (hΘcinj (hsVc (hL₀m q hq)) (hsVc (hL₀m q' hq')) h)
        · simp only [fam, Fin.cons_zero, Fin.cons_succ] at h
          exact absurd h (hx q hq _ q' hq')
        · simp only [fam, Fin.cons_zero, Fin.cons_succ] at h
          exact absurd h.symm (hx q' hq' _ q hq)
        · simp only [fam, Fin.cons_succ] at h
          obtain ⟨h1, h2⟩ := P₀.diagram.plaque_injective _ _ q q' hq hq'
            (hΘ₀inj (hpm _ q hq) (hpm _ q' hq') h)
          exact ⟨congrArg Fin.succ (enum.injective (Subtype.ext h1)), h2⟩)
      (Fin.cases (fun q hq => (hΘcmap _ (hsVc (hL₀m q hq))).1)
        fun a q hq => (hΘ₀map _ (hpm _ q hq)).1)
      ((((isCompact_Icc (a := ((0, 0, -(1 / 2)) : ℝ × ℝ × ℝ)) (b := (1, 1, 3 / 2))).image
        hΘc.continuous).union (isCompact_iUnion fun i =>
          (P i).diagram.isCompact_support.image (hΘ i).continuous)).image
            Skein.ofCoords3.continuous)
  set F := L.moved ha v
  -- moved maps
  set mv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p => Knot.coords3 (Dm.toFun 1 (Skein.ofCoords3 p)) with hmv
  set O := Skein.ofCoords3 ⁻¹' F.toLink.imageᶜ with hO
  set Φ := (fun y => e (ψ' y)) ∘ CGP.sphereChart
  obtain ⟨hΦinj, hΦd⟩ := gluing_chart he hg'
  have hDFimg : ∀ x, Dm.toFun 1 x ∈ F.toLink.image ↔ x ∈ L.toLink.image := fun x => by
    simp only [Link.image, mem_iUnion, mem_range]
    refine ⟨fun ⟨k, t, hk⟩ => ?_, fun ⟨k, t, hk⟩ => ⟨e₁ k, t, by rw [← hDL k t, hk]⟩⟩
    obtain ⟨k, rfl⟩ := e₁.surjective k
    exact ⟨k, t, Dm.injective_at 1 ((hDL k t).trans hk)⟩
  have moved : ∀ {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {W : Set (ℝ × ℝ × ℝ)} {ch : ℝ × ℝ × ℝ → M.carrier},
      ContDiff ℝ ∞ θ → InjOn θ W →
      (∀ q ∈ W, 0 < det3 (fderiv ℝ θ q (1, 0, 0)) (fderiv ℝ θ q (0, 1, 0))
        (fderiv ℝ θ q (0, 0, 1))) →
      (∀ q ∈ W, Skein.ofCoords3 (θ q) ∉ L.toLink.image ∧
        e (ψ (toSphereThree (Skein.ofCoords3 (θ q)))) = ch q) →
      ContDiff ℝ ∞ (mv ∘ θ) ∧ InjOn (mv ∘ θ) W ∧
      (∀ q ∈ W, 0 < det3 (fderiv ℝ (mv ∘ θ) q (1, 0, 0)) (fderiv ℝ (mv ∘ θ) q (0, 1, 0))
        (fderiv ℝ (mv ∘ θ) q (0, 0, 1))) ∧
      ∀ q ∈ W, (mv ∘ θ) q ∈ O ∧ Φ ((mv ∘ θ) q) = ch q := fun {θ W ch} hθ hθi hθd hθm => by
    have hDs : ContDiff ℝ ∞ (Dm.toFun 1) := Dm.smooth_at 1
    refine ⟨Knot.coords3.contDiff.comp (hDs.comp (Skein.ofCoords3.contDiff.comp hθ)),
      fun q hq q' hq' h => hθi hq hq'
        (injective_ofCoords3 (Dm.injective_at 1 (Knot.coords3_injective h))),
      fun q hq => ?_, fun q hq => ⟨?_, ?_⟩⟩
    · have hd : fderiv ℝ (mv ∘ θ) q =
          (Knot.coords3.comp ((fderiv ℝ (Dm.toFun 1) (Skein.ofCoords3 (θ q))).comp
            (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)))).comp (fderiv ℝ θ q) :=
        ((Knot.coords3.hasFDerivAt.comp _ (((hDs.differentiable (by simp) _).hasFDerivAt).comp _
          (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt)).comp q
            (hθ.differentiable (by simp) q).hasFDerivAt).fderiv
      rw [hd]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      have h := det3_map (Knot.coords3.comp ((fderiv ℝ (Dm.toFun 1) (Skein.ofCoords3 (θ q))).comp
        (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)))) (fderiv ℝ θ q (1, 0, 0))
        (fderiv ℝ θ q (0, 1, 0)) (fderiv ℝ θ q (0, 0, 1))
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h
      rw [h]
      refine mul_pos ?_ (hθd q hq)
      exact (Dm.det_fderiv_pos 1 _).trans_eq (Skein.det3_coords3_eq_det _).symm
    · rw [hO, mem_preimage, hmv, Function.comp_apply, Skein.ofCoords3_coords3]
      exact fun h => (hθm q hq).1 ((hDFimg _).1 h)
    · show e (ψ' (CGP.sphereChart (mv (θ q)))) = ch q
      rw [CGP.sphereChart_eq_stereoInv, hmv, Skein.ofCoords3_coords3,
        ← Knot.toSphereThree_eq_stereoInv, hDψ _ (hθm q hq).1]
      exact (hθm q hq).2
  set Θc' := mv ∘ Θc
  obtain ⟨hcs, hci, hcd, hcm⟩ := moved hΘc hΘcinj hΘcdet hΘcmap
  obtain ⟨h₀s, h₀i, h₀d, h₀m⟩ := moved hΘ₀ hΘ₀inj hΘ₀det hΘ₀map
  have hQV : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ Vc := Icc_subset_shortColumn.trans hsVc
  have hQcube : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Θc' p ∈ openCube := fun p hp =>
    hDS _ (mem_image_of_mem _ (Or.inl (mem_image_of_mem _ (Icc_subset_shortColumn hp))))
  set Q := Θc' '' Icc (0 : ℝ × ℝ × ℝ) 1
  have hQO : Q ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hcm p (hQV hp)).1
  have hQiff : ∀ y ∈ O, (y ∈ Q ↔ Φ y ∈ χ '' Icc (0 : ℝ × ℝ × ℝ) 1) := fun y hy => by
    refine ⟨fun ⟨p, hp, hpy⟩ => ⟨p, hp, ?_⟩, fun ⟨p, hp, hpy⟩ => ⟨p, hp, ?_⟩⟩
    · rw [← hpy, (hcm p (hQV hp)).2]
    · exact hΦinj (hcm p (hQV hp)).1 hy ((hcm p (hQV hp)).2.trans hpy)
  let K₀ : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C) := range fun j : J =>
    (unitSquare.domRestrict ((mv ∘ Θ₀) ∘ P₀.diagram.plaque j.1),
      Arrow.mk (P₀.diagram.colouring.coupon j.1))
  have hmapE : ∀ i, Figure.image (𝓡 3) Φ ((D i).figure.map Θc') =
      Figure.image (𝓡 3) χ (D i).figure := fun i =>
    Figure.image_map_of_eventuallyEq (D i).figure (fun z _ => hcs.differentiable (by simp) _)
      (fun z hz => (hΦd _ (hcm _ (hQV (mem_Icc_of_mem_figure _ hz))).1).1)
      (fun z hz => by
        filter_upwards [hVc.mem_nhds (hQV (mem_Icc_of_mem_figure _ hz))] with p hp
        exact (hcm p hp).2)
      fun w hw q => (hcm _ (hQV (openCube_subset_Icc (hsq i w hw q)))).2
  have hK₀out : ∀ k ∈ K₀, Disjoint (range k.1) Q := by
    rintro _ ⟨j, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ hq
    have h := (hQiff _ (h₀m _ (hpm j.1 q q.2)).1).1 hq
    rw [show Φ _ = _ from (h₀m _ (hpm j.1 q q.2)).2] at h
    exact j.2 q q.2 (image_mono hcube h)
  have hKEin : ∀ i, ∀ k ∈ ((D i).figure.map Θc').2, ∀ q, k.1 q ∈ Q := by
    rintro i _ ⟨w, hw, rfl⟩ q
    exact mem_image_of_mem _ (openCube_subset_Icc (hsq i w hw q))
  have hex : ∀ i, ∃ R : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      R.figure.2 = ((D i).figure.map Θc').2 ∪ K₀ ∧
      (T i).figure = Figure.image (𝓡 3) Φ R.figure ∧ ∀ p ∈ R.support, p ∈ O := fun i => by
    obtain ⟨hs, hi, hd, hm⟩ := moved (hΘ i) (hΘinj i) (hΘdet i) (hΘmap i)
    rw [← hP i]
    refine exists_squares (P i) hΦinj (fun y hy => (hΦd y hy).1) hs (hV i) (hsV i) hi hd hm
      (fun q hq => hDS _ (mem_image_of_mem _
        (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩)))) ?_ ?_ ?_
    · rintro k (⟨w, hw, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨c, rfl⟩ := hw
        refine ⟨Θc' ∘ (D i).plaque c, hcs.comp ((D i).plaque_contDiff c), fun q hq => ?_, rfl⟩
        have hp := (D i).plaque_mem_openCube c q hq
        have hpV := hQV (openCube_subset_Icc hp)
        have hdd := fderiv_comp_space (hcs.differentiable (by simp) _)
          (((D i).plaque_contDiff c).differentiable (by simp) q)
        refine ⟨fun x y hxy => (D i).plaque_immersion c q hq (injective_of_det3_pos _ (hcd _ hpV)
          ((hdd x).symm.trans (hxy.trans (hdd y)))), ?_, (hcm _ hpV).1⟩
        obtain ⟨h₁, d, hd₀, hd₁⟩ := hD i c q hq
        show 0 < (fderiv ℝ (fun r => Θc' ((D i).plaque c r)) q (0, 1)).2.2
        rw [hdd, hd₁, show ((0 : ℝ), (0 : ℝ), d) = d • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
          map_smul]
        have hq' : ((D i).plaque c q).2 ∈ unitSquare :=
          ⟨Ioo_subset_Icc_self hp.1.2, Ioo_subset_Icc_self hp.2⟩
        have h := hup 0 _ hq'
        simp only [fam, Fin.cons_zero] at h
        change 0 < (fderiv ℝ (fun r => Θc' (L₀ r)) _ (0, 1)).2.2 at h
        rw [fderiv_comp_space (Θ := Θc') (κ := L₀) (hcs.differentiable (by simp) _)
          (hL₀ _).differentiableAt, (hL₀ _).fderiv,
          show L₀ ((D i).plaque c q).2 = (D i).plaque c q from Prod.ext h₁.symm rfl] at h
        simpa using mul_pos hd₀ h
      · refine ⟨(mv ∘ Θ₀) ∘ P₀.diagram.plaque j.1,
          h₀s.comp (P₀.diagram.plaque_contDiff _), fun q hq => ⟨fun x y hxy => ?_, ?_,
            (h₀m _ (hpm j.1 q hq)).1⟩, rfl⟩
        · have hdd := fderiv_comp_space (h₀s.differentiable (by simp) _)
            ((P₀.diagram.plaque_contDiff j.1).differentiable (by simp) q)
          exact P₀.diagram.plaque_immersion j.1 q hq (injective_of_det3_pos _
            (h₀d _ (hpm j.1 q hq)) ((hdd x).symm.trans (hxy.trans (hdd y))))
        · have h := hup (Fintype.equivFin J j).succ q hq
          simp only [fam, Fin.cons_succ, enum, Equiv.symm_apply_apply] at h
          exact h
    · intro k hk k' hk' q q' h
      rcases hk with hk | hk <;> rcases hk' with hk' | hk'
      · obtain ⟨w, hw, rfl⟩ := hk
        obtain ⟨w', hw', rfl⟩ := hk'
        have hww : w.1 q = w'.1 q' :=
          hci (hQV (openCube_subset_Icc (hsq i w hw q)))
            (hQV (openCube_subset_Icc (hsq i w' hw' q'))) h
        obtain ⟨c, rfl⟩ := hw
        obtain ⟨c', rfl⟩ := hw'
        obtain ⟨rfl, -⟩ := (D i).plaque_injective c c' q q' q.2 q'.2 hww
        rfl
      · exact absurd (h ▸ hKEin i k hk q) (disjoint_left.1 (hK₀out k' hk') (mem_range_self q'))
      · exact absurd (h ▸ hKEin i k' hk' q') (disjoint_left.1 (hK₀out k hk) (mem_range_self q))
      · obtain ⟨j, rfl⟩ := hk
        obtain ⟨j', rfl⟩ := hk'
        obtain ⟨hj, -⟩ := P₀.diagram.plaque_injective j.1 j'.1 q q' q.2 q'.2
          (h₀i (hpm _ q q.2) (hpm _ q' q'.2) h)
        rw [Subtype.ext hj]
    · rw [hP i, hcoup i]
      have hu : (Figure.image (𝓡 3) Φ
          ((∅, ((D i).figure.map Θc').2 ∪ K₀) : Figure C)).2 =
          (Figure.image (𝓡 3) Φ ((∅, K₀) : Figure C)).2 ∪
            (Figure.image (𝓡 3) Φ ((D i).figure.map Θc')).2 := by
        ext w
        simp only [Figure.image, mem_ofPred_eq, mem_union, or_and_right, exists_or]
        exact or_comm
      rw [hu, hmapE]
      refine congrArg (· ∪ _) (Set.ext fun w => ?_)
      have hpl : ∀ j : J, Φ ∘ unitSquare.domRestrict ((mv ∘ Θ₀) ∘ P₀.diagram.plaque j.1) =
          P₀.chart ∘ unitSquare.domRestrict (P₀.diagram.plaque j.1) := fun j =>
        funext fun q => (h₀m _ (hpm j.1 q q.2)).2
      constructor
      · rintro ⟨⟨_, ⟨c, rfl⟩, h2, hs⟩, hoff⟩
        have hj : ∀ q ∈ unitSquare, P₀.chart (P₀.diagram.plaque c q) ∉ χ '' column :=
          fun q hq hm => by
            obtain ⟨q', hq'⟩ : P₀.chart (P₀.diagram.plaque c q) ∈ range w.1 := by
              rw [hs.range_eq]
              exact ⟨⟨q, hq⟩, rfl⟩
            exact hoff q' (hq' ▸ hm)
        refine ⟨_, ⟨⟨c, hj⟩, rfl⟩, h2, ?_⟩
        rw [hpl ⟨c, hj⟩]
        exact hs
      · rintro ⟨_, ⟨j, rfl⟩, h2, hs⟩
        rw [hpl j] at hs
        refine ⟨⟨_, ⟨j.1, rfl⟩, h2, hs⟩, fun q hm => ?_⟩
        obtain ⟨q', hq'⟩ := hs.range_eq.le (mem_range_self q)
        have e' : P₀.chart (P₀.diagram.plaque j.1 q') = w.1 q := hq'
        exact j.2 q' q'.2 (e'.symm ▸ hm)
  choose R hR₂ hRT hRO using hex
  -- the annuli
  obtain ⟨A, κa, hκa, hAc, hann, hcsA⟩ := Diagram.exists_annuli F (𝟙_ C) hFcube
  have hG := fun i => exists_union_annuli hκa hAc hann (fun k t => (hcsA k t).1) (R i) (hRO i)
  choose G κ hκ hst hGfig hfilter using hG
  set o₀ := Manifold.Orientation.ofOther X₀.orientation
  have hg'' : F.toLink.IsSurgeryGluing o₀.toOther τ' ψ' σ' := by
    rwa [Manifold.Orientation.toOther_ofOther]
  have he' : o₀.Preserves M.orientation e :=
    (Manifold.Orientation.preserves_toOther_iff o₀ M.orientation e).1
      (by rwa [Manifold.Orientation.toOther_ofOther])
  have hmap := (SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing hg'' hpos).comp_diffeomorph
    e he'
  -- the parts inside and outside the cube
  have hRfst : ∀ i, ∀ z ∈ (R i).figure.1, z.1 ∈ O := fun i z hz => hRO i _ (by
    rw [(R i).support_eq_figure]
    exact Or.inl ⟨z, hz, rfl⟩)
  have hAO : ∀ z ∈ A.figure.1, z.1 ∉ O := by
    rintro _ ⟨ρ, t, -, c₁, -, c₂, -, c₃, rfl⟩ h
    obtain ⟨k, rfl⟩ := hκa.2 ρ
    exact h (mem_iUnion.2 ⟨k, t, ((hcsA k t).1).symm⟩)
  have hsep : ∀ i (B : Set M.carrier), (Figure.image (𝓡 3) Φ
      (({z ∈ (R i).figure.1 | Φ z.1 ∈ B}, ∅) : Figure C)).1 =
      {y ∈ (T i).figure.1 | y.1 ∈ B} := fun i B => by
    rw [hRT i]
    ext y
    simp only [Figure.image, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hB⟩
    · rintro ⟨⟨z, hz, rfl⟩, hB⟩
      exact ⟨z, ⟨hz, hB⟩, rfl⟩
  have hin₁ : ∀ i, {z ∈ (R i).figure.1 | z.1 ∈ Q} = ((D i).figure.map Θc').1 := fun i => by
    have h : {z ∈ (R i).figure.1 | z.1 ∈ Q} =
        {z ∈ (R i).figure.1 | Φ z.1 ∈ χ '' Icc (0 : ℝ × ℝ × ℝ) 1} :=
      Set.ext fun z => and_congr_right fun hz => hQiff _ (hRfst i z hz)
    refine eq_of_image_eq hΦinj (fun y hy => (hΦd y hy).2) (fun z hz => hRfst i z hz.1)
      (fun _ ⟨z, hz, e⟩ => e ▸ (hcm _ (hQV (mem_Icc_of_mem_figure _ hz))).1) ?_
    rw [h, hsep i]
    refine Eq.trans ?_ (congrArg Prod.fst (hmapE i).symm :)
    rw [hT i]
    ext y
    constructor
    · rintro ⟨hy | ⟨z, hz, rfl⟩, p, hp, hpy⟩
      · exact absurd ⟨p, shortColumn_subset_columnSlab (Icc_subset_shortColumn hp), hpy⟩
          (hr₁ y hy)
      · obtain rfl : p = z.1 := hinj (hcU (hcube hp))
          (hcU (columnSlab_subset_column (drawingColumn_mem_columnSlab hz))) hpy
        exact ⟨z, (sep_drawingColumn_Icc (D i)).le ⟨hz, hp⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz, hp⟩ := (sep_drawingColumn_Icc (D i)).ge hz
      exact ⟨Or.inr ⟨z, hz, rfl⟩, mem_image_of_mem χ hp⟩
  have hout₁ : ∀ i j,
      {z ∈ (R i).figure.1 | z.1 ∉ Q} = {z ∈ (R j).figure.1 | z.1 ∉ Q} := fun i j => by
    have h : ∀ i, {z ∈ (R i).figure.1 | z.1 ∉ Q} =
        {z ∈ (R i).figure.1 | Φ z.1 ∈ (χ '' Icc (0 : ℝ × ℝ × ℝ) 1)ᶜ} := fun i =>
      Set.ext fun z => and_congr_right fun hz => not_congr (hQiff _ (hRfst i z hz))
    refine eq_of_image_eq hΦinj (fun y hy => (hΦd y hy).2) (fun z hz => hRfst i z hz.1)
      (fun z hz => hRfst j z hz.1) ?_
    rw [h i, h j, hsep i, hsep j, hT i, hT j]
    have aux : ∀ i j, ∀ y ∈ (rest ⊔ Figure.image (𝓡 3) χ (drawingColumn A₁ A₂ (D i).figure)).1,
        y.1 ∉ χ '' Icc (0 : ℝ × ℝ × ℝ) 1 →
          y ∈ (rest ⊔ Figure.image (𝓡 3) χ (drawingColumn A₁ A₂ (D j).figure)).1 := by
      rintro i j y (hy | ⟨z, hz, rfl⟩) hn
      · exact Or.inl hy
      · exact Or.inr ⟨z, mem_drawingColumn_of_notMem_Icc hz
          (fun hp => hn (mem_image_of_mem χ hp)) _, rfl⟩
    exact Set.ext fun y => ⟨fun hy => ⟨aux i j y hy.1 hy.2, hy.2⟩,
      fun hy => ⟨aux j i y hy.1 hy.2, hy.2⟩⟩
  have hG₂ : ∀ i, (G i).figure.2 = ((D i).figure.map Θc').2 ∪ K₀ := fun i => by
    rw [← hR₂ i]
    exact (congrArg Prod.snd (hfilter i) :)
  have hGin : ∀ i, (({z ∈ (G i).figure.1 | z.1 ∈ Q},
      {w ∈ (G i).figure.2 | (range w.1 ∩ Q).Nonempty}) : Figure C) = (D i).figure.map Θc' :=
    fun i => by
      refine Prod.ext ?_ ?_
      · show {z ∈ (G i).figure.1 | z.1 ∈ Q} = _
        rw [← hin₁ i, hGfig i]
        exact Set.ext fun z => ⟨fun hz => ⟨hz.1.resolve_right fun h => hAO z h (hQO hz.2), hz.2⟩,
          fun hz => ⟨Or.inl hz.1, hz.2⟩⟩
      · show {w ∈ (G i).figure.2 | (range w.1 ∩ Q).Nonempty} = _
        rw [hG₂ i]
        refine Set.ext fun w => ⟨fun hw => hw.1.resolve_right fun h =>
          not_disjoint_iff_nonempty_inter.2 hw.2 (hK₀out w h), fun hw => ⟨Or.inl hw, ?_⟩⟩
        let q : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
        exact ⟨_, mem_range_self q, hKEin i w hw q⟩
  have hGout : ∀ i, (({z ∈ (G i).figure.1 | z.1 ∉ Q},
      {w ∈ (G i).figure.2 | Disjoint (range w.1) Q}) : Figure C) =
      ({z ∈ (R i).figure.1 | z.1 ∉ Q} ∪ A.figure.1, K₀) := fun i => by
    refine Prod.ext ?_ ?_
    · show {z ∈ (G i).figure.1 | z.1 ∉ Q} = _
      rw [hGfig i]
      exact Set.ext fun z => ⟨fun hz => hz.1.imp (fun h => ⟨h, hz.2⟩) id,
        fun hz => hz.elim (fun h => ⟨Or.inl h.1, h.2⟩)
          fun h => ⟨Or.inr h, fun hq => hAO z h (hQO hq)⟩⟩
    · show {w ∈ (G i).figure.2 | Disjoint (range w.1) Q} = _
      rw [hG₂ i]
      refine Set.ext fun w => ⟨fun hw => hw.1.resolve_left fun h => ?_,
        fun hw => ⟨Or.inr hw, hK₀out w hw⟩⟩
      let q : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact disjoint_left.1 hw.2 (mem_range_self q) (hKEin i w h q)
  have hεimg : (fun p => surfacePt (Θc' p)) '' Icc 0 1 = surfacePt '' Q :=
    image_comp surfacePt Θc' _
  have hεd : ∀ p w, spaceDeriv (M := ℝ × ℝ) (fun p => surfacePt (Θc' p)) p w =
      fderiv ℝ Θc' p w := fun p w => spaceDeriv_plane (hcs.differentiable (by simp) p) w
  have hεcube : IsSurfaceCube openSquareOpens fun p => surfacePt (Θc' p) :=
    ⟨contMDiff_iff_contDiff.2 (hcs.fst.prodMk hcs.snd.fst), hcs.snd.snd,
      fun p hp p' hp' h => hci (hQV hp) (hQV hp') (surfacePt_injective h),
      fun p hp => ⟨(hQcube p hp).1, Ioo_subset_Icc_self (hQcube p hp).2, by
        rw [hεd, hεd, hεd]
        exact hcd p (hQV hp)⟩⟩
  have hpush : ∀ T : Figure C, Figure.push (M := ℝ × ℝ) (fun p => surfacePt (Θc' p)) T =
      (T.map Θc').toSurface := fun T => by
    simp only [Figure.push, Figure.toSurface, Figure.map, image_image, hεd]
    rfl
  refine ⟨_, _, (Knot.Tube.ofPeriodOne hg''.tubes (Equiv.refl _)).toSphere, fun y => e (ψ' y),
    G, κ, fun p => surfacePt (Θc' p), fun i => ?_, fun {m} f => ⟨hεcube, fun a => ?_,
      fun a b => ?_⟩, fun i k s _ hmem => ?_, fun i i' k => by rw [(hst i k).1, (hst i' k).1]⟩
  · refine ⟨hmap, hκ i, fun k => ⟨(hst i k).2.2.1, (hst i k).2.2.2, ε₀, hε₀, fun s c hc => ?_⟩, ?_⟩
    · rw [CGP.sphereChart_eq_stereoInv, map_add, map_smul, (hst i k).1, (hst i k).2.1,
        (hcsA k s).1, (hcsA k s).2, ← hline k s c hc]
      show _ = Knot.stereoInv (τ' k ((2 * Real.pi)⁻¹ * (2 * Real.pi * s), (c : ℂ)))
      rw [inv_mul_cancel_left₀ (by positivity)]
    · rw [hfilter i]
      exact hRT i
  · rw [Diagram.figure_toSurface, hεimg, toSurface_inside, hGin (f a), hpush]
  · rw [Diagram.figure_toSurface, Diagram.figure_toSurface, hεimg, toSurface_outside,
      toSurface_outside, hGout (f a), hGout (f b), hout₁ (f a) (f b)]
  · rw [hεimg] at hmem
    have h := hQO (surfacePt_injective.mem_set_image.1 hmem)
    rw [(hst i k).1] at h
    exact h (mem_iUnion.2 ⟨k, s, ((hcsA k s).1).symm⟩)

end DefectTQFT.RT

end
