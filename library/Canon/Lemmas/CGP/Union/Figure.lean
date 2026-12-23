/-
The points and the figure of a juxtaposition of two ribbon graphs.
-/
import Canon.Lemmas.CGP.Union.Graph

/-!
# The points and the figure of a juxtaposition of two ribbon graphs

The juxtaposition of ribbon graphs in two bordisms has, in the disjoint union, the points of the
two graphs and the union of their figures.

## Main results

* `CGP.CobordismGraph.support_juxtapose`: the points of a juxtaposition.
* `CGP.CobordismGraph.figure_juxtapose_fst`, `CGP.CobordismGraph.figure_juxtapose_snd`: its
  figure.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace RibbonGraphB

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The points of a figure of a diagram are points of the diagram. -/
theorem Diagram.mem_support_of_mem_figure_fst (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    z.1 ∈ D.support := by
  obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := hz
  exact D.strand_mem_support ρ hs

end RibbonGraphB

namespace Manifold

/-- The differential of the inclusion of the first summand of a disjoint union is the
identity. -/
theorem mfderiv_sumInl_apply {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) B] (y : A) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inl : A → A ⊕ B) y v = v := by
  have h := Manifold.mfderiv_inl_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1)) (M' := B)
    (id : A → A) y
  rw [mfderiv_id] at h
  exact congrArg (fun L => L v) h

end Manifold

namespace CGP

variable {r : ℕ}

/-- An element of the point set of the image of a figure of space under an embedding, moved by a
block and by an inclusion of manifolds with identical differential, when the second embedding
is the first one followed by the inclusion. -/
theorem figurePoint_move {X X' : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X'] {φ : ℝ × ℝ × ℝ → X} {φ' : ℝ × ℝ × ℝ → X'}
    {ι : X → X'} {m : Block} {w : ℝ × ℝ × ℝ}
    (hι : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ι (φ w) v = v)
    (hιφ : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ι ∘ φ) w v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w v)
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' (Block.tube (fun _ => m) w))
    (heq : φ' ∘ Block.tube (fun _ => m) =ᶠ[𝓝 w] ι ∘ φ) (v₁ v₂ : ℝ × ℝ × ℝ)
    (col : WeightModuleB r) :
    (⟨φ' (Block.tube (fun _ => m) w),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' (Block.tube (fun _ => m) w) (m.linTube v₁),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' (Block.tube (fun _ => m) w) (m.linTube v₂), col⟩ :
        Σ x : X', TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
    ⟨ι (φ w),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ι (φ w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w v₁),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ι (φ w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w v₂), col⟩ := by
  have htube : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (Block.tube fun _ => m) w :=
    (Block.hasFDerivAt_tube_const m w).differentiableAt.mdifferentiableAt
  have key : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' (Block.tube (fun _ => m) w)
      (m.linTube v) = (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ι (φ w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w v) : EuclideanSpace ℝ (Fin (2 + 1))) := by
    intro v
    have h1 := congrArg (fun L => L v) (mfderiv_comp w hd htube)
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (Block.tube fun _ => m) w v =
        m.linTube v := by
      rw [mfderiv_eq_fderiv]
      exact Block.fderiv_tube_const m w v
    have h3 := congrArg (fun L => L v) (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (I' := 𝓡∂ (2 + 1)))
    refine ((congrArg _ h2.symm).trans h1.symm).trans (h3.trans ((hιφ v).trans (hι _).symm))
  exact MarkDiscs.figurePoint_ext heq.self_of_nhds (key v₁) (key v₂) col

namespace CobordismGraph

variable [NeZero r] {S₁ S₁' S₂ S₂' : DecoratedSurface r}
  {W₁ : BordismB S₁.surface S₁'.surface} {W₂ : BordismB S₂.surface S₂'.surface}

/-- The points of the figure of a ribbon graph in a bordism. -/
theorem mem_figure_fst_iff {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W)
    (z : Σ x : W.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) :
    z ∈ T.figure.1 ↔ ∃ h, ∃ w ∈ T.diagram.figure.1, w.1 ∈ openCube ∧
      (⟨T.chart h w.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w.1 w.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w.1 w.2.2.1, w.2.2.2⟩ :
        Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
          WeightModuleB r) = z := by
  simp only [figure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, ManifoldFigure.ofChart,
    mem_image, mem_ofPred_eq, and_assoc]

/-- The squares of the figure of a ribbon graph in a bordism. -/
theorem mem_figure_snd_iff {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W)
    (z : (unitSquare → W.carrier) × Arrow (WeightModuleB r)) :
    z ∈ T.figure.2 ↔ ∃ h, ∃ w ∈ T.diagram.figure.2, (T.chart h ∘ w.1, w.2) = z := by
  simp only [figure, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, ManifoldFigure.ofChart,
    mem_image]

variable (T₁ : CobordismGraph (S := S₁) (S' := S₁') W₁)
  (T₂ : CobordismGraph (S := S₂) (S' := S₂') W₂) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
include hδ

/-- A point of the first drawing in the cube gives a point of the domain of a juxtaposition. -/
theorem tube_low_mem_nhd {w : ℝ × ℝ × ℝ} (hw : w ∈ T₁.diagram.support) (hc : w ∈ openCube) :
    Block.tube (fun _ => Block.shrinkLow δ) w ∈ (T₁.juxtapose T₂ hδ).nhd :=
  Or.inl (T₁.tube_mem_lowNhd hδ (T₁.support_subset_nhd ⟨hw, hc⟩)
    (mul_lt_of_mem_openSquare hδ hc.1).1)

/-- A point of the second drawing in the cube gives a point of the domain of a
juxtaposition. -/
theorem tube_high_mem_nhd {w : ℝ × ℝ × ℝ} (hw : w ∈ T₂.diagram.support) (hc : w ∈ openCube) :
    Block.tube (fun _ => Block.shrinkHigh δ) w ∈ (T₁.juxtapose T₂ hδ).nhd :=
  Or.inr (T₂.tube_mem_highNhd hδ (T₂.support_subset_nhd ⟨hw, hc⟩)
    (mul_lt_of_mem_openSquare hδ hc.1).2)

/-- The drawing of a juxtaposition has the figures of the two drawings, shrunk. -/
theorem diagram_figure_juxtapose : (T₁.juxtapose T₂ hδ).diagram.figure =
    T₁.diagram.figure.map (Block.tube fun _ => Block.shrinkLow δ) ⊔
      T₂.diagram.figure.map (Block.tube fun _ => Block.shrinkHigh δ) := by
  refine (Diagram.figure_union _ _ (T₁.disjoint_support_moveBy T₂ hδ) (Boundary.union_pts _ _ _)
    (Boundary.union_pts _ _ _)).trans ?_
  rw [Diagram.figure_moveBy, Diagram.figure_moveBy]

/-- The drawing of a juxtaposition has the points of the two drawings, shrunk. -/
theorem diagram_support_juxtapose : (T₁.juxtapose T₂ hδ).diagram.support =
    Block.tube (fun _ => Block.shrinkLow δ) '' T₁.diagram.support ∪
      Block.tube (fun _ => Block.shrinkHigh δ) '' T₂.diagram.support := by
  refine (Diagram.support_union _ _ (T₁.disjoint_support_moveBy T₂ hδ) (Boundary.union_pts _ _ _)
    (Boundary.union_pts _ _ _)).trans ?_
  rw [Diagram.support_moveBy, Diagram.support_moveBy]

/-- The embedding of a juxtaposition on the shrunk first drawing. -/
theorem chart_juxtapose_tube_low (h : (T₁.juxtapose T₂ hδ).nhd.Nonempty) (h₁ : T₁.nhd.Nonempty)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ T₁.nhd) (hy : δ * w.2.1 < 1 / 4) :
    (T₁.juxtapose T₂ hδ).chart h (Block.tube (fun _ => Block.shrinkLow δ) w) =
      Sum.inl (T₁.chart h₁ w) :=
  T₁.juxtaposeChart_tube_low T₂ h hδ hw hy h₁

/-- The embedding of a juxtaposition on the shrunk second drawing. -/
theorem chart_juxtapose_tube_high (h : (T₁.juxtapose T₂ hδ).nhd.Nonempty)
    (h₂ : T₂.nhd.Nonempty) {w : ℝ × ℝ × ℝ} (hw : w ∈ T₂.nhd) (hy : -(1 / 4) < δ * w.2.1) :
    (T₁.juxtapose T₂ hδ).chart h (Block.tube (fun _ => Block.shrinkHigh δ) w) =
      Sum.inr (T₂.chart h₂ w) :=
  T₁.juxtaposeChart_tube_high T₂ h hδ hw hy h₂

/-- The colour of a ribbon of the first graph in a juxtaposition. -/
theorem colour_juxtapose_castAdd (ρ : Fin T₁.diagram.graph.ribbons) :
    (T₁.juxtapose T₂ hδ).diagram.colouring.ribbon (Fin.castAdd _ ρ) =
      T₁.diagram.colouring.ribbon ρ :=
  Fin.addCases_left (motive := fun _ => WeightModuleB r) (left := T₁.diagram.colouring.ribbon)
    (right := T₂.diagram.colouring.ribbon) ρ

/-- A ribbon of the first graph in the drawing of a juxtaposition. -/
theorem strand_juxtapose_castAdd (ρ : Fin T₁.diagram.graph.ribbons) (s : ℝ) :
    (T₁.juxtapose T₂ hδ).diagram.strand (Fin.castAdd _ ρ) s =
      Block.tube (fun _ => Block.shrinkLow δ) (T₁.diagram.strand ρ s) :=
  congrFun (Fin.addCases_left (motive := fun _ => ℝ → ℝ × ℝ × ℝ)
    (left := fun r s => Block.tube (fun _ => Block.shrinkLow δ) (T₁.diagram.strand r s))
    (right := fun r s => Block.tube (fun _ => Block.shrinkHigh δ) (T₂.diagram.strand r s)) ρ) s

/-- The colour of a ribbon of the second graph in a juxtaposition. -/
theorem colour_juxtapose_natAdd (ρ : Fin T₂.diagram.graph.ribbons) :
    (T₁.juxtapose T₂ hδ).diagram.colouring.ribbon (Fin.natAdd _ ρ) =
      T₂.diagram.colouring.ribbon ρ :=
  Fin.addCases_right (motive := fun _ => WeightModuleB r) (left := T₁.diagram.colouring.ribbon)
    (right := T₂.diagram.colouring.ribbon) ρ

/-- A ribbon of the second graph in the drawing of a juxtaposition. -/
theorem strand_juxtapose_natAdd (ρ : Fin T₂.diagram.graph.ribbons) (s : ℝ) :
    (T₁.juxtapose T₂ hδ).diagram.strand (Fin.natAdd _ ρ) s =
      Block.tube (fun _ => Block.shrinkHigh δ) (T₂.diagram.strand ρ s) :=
  congrFun (Fin.addCases_right (motive := fun _ => ℝ → ℝ × ℝ × ℝ)
    (left := fun r s => Block.tube (fun _ => Block.shrinkLow δ) (T₁.diagram.strand r s))
    (right := fun r s => Block.tube (fun _ => Block.shrinkHigh δ) (T₂.diagram.strand r s)) ρ) s

/-- The point of the figure of a juxtaposition that comes from a point of the first figure. -/
theorem figurePoint_juxtapose_low (h : (T₁.juxtapose T₂ hδ).nhd.Nonempty)
    (h₁ : T₁.nhd.Nonempty) {w : ℝ × ℝ × ℝ} (hw : w ∈ T₁.nhd) (hsq : (w.1, w.2.1) ∈ openSquare)
    (v₁ v₂ : ℝ × ℝ × ℝ) (col : WeightModuleB r) :
    (⟨(T₁.juxtapose T₂ hδ).chart h (Block.tube (fun _ => Block.shrinkLow δ) w),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((T₁.juxtapose T₂ hδ).chart h)
        (Block.tube (fun _ => Block.shrinkLow δ) w) ((Block.shrinkLow δ).linTube v₁),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((T₁.juxtapose T₂ hδ).chart h)
        (Block.tube (fun _ => Block.shrinkLow δ) w) ((Block.shrinkLow δ).linTube v₂), col⟩ :
        Σ x : (W₁.sum W₂).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
    ⟨Sum.inl (T₁.chart h₁ w),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inl : W₁.carrier → (W₁.sum W₂).carrier)
        (T₁.chart h₁ w) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T₁.chart h₁) w v₁),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inl : W₁.carrier → (W₁.sum W₂).carrier)
        (T₁.chart h₁ w) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T₁.chart h₁) w v₂), col⟩ := by
  refine figurePoint_move (fun v => Manifold.mfderiv_sumInl_apply _ v)
    (fun v => congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L v)
      (Manifold.mfderiv_inl_comp (T₁.chart h₁) w))
    (((T₁.juxtapose T₂ hδ).contMDiffOn_chart h).contMDiffAt
      ((T₁.juxtapose T₂ hδ).isOpen_nhd.mem_nhds ?_) |>.mdifferentiableAt (by simp)) ?_ v₁ v₂ col
  · exact Or.inl (T₁.tube_mem_lowNhd hδ hw (mul_lt_of_mem_openSquare hδ hsq).1)
  · have ho : IsOpen {x : ℝ × ℝ × ℝ | δ * x.2.1 < 1 / 4} :=
      isOpen_lt (continuous_const.mul (continuous_fst.comp continuous_snd)) continuous_const
    filter_upwards [(T₁.isOpen_nhd.inter ho).mem_nhds
      ⟨hw, (mul_lt_of_mem_openSquare hδ hsq).1⟩] with x hx
    exact T₁.chart_juxtapose_tube_low T₂ hδ h h₁ hx.1 hx.2

/-- The point of the figure of a juxtaposition that comes from a point of the second figure. -/
theorem figurePoint_juxtapose_high (h : (T₁.juxtapose T₂ hδ).nhd.Nonempty)
    (h₂ : T₂.nhd.Nonempty) {w : ℝ × ℝ × ℝ} (hw : w ∈ T₂.nhd) (hsq : (w.1, w.2.1) ∈ openSquare)
    (v₁ v₂ : ℝ × ℝ × ℝ) (col : WeightModuleB r) :
    (⟨(T₁.juxtapose T₂ hδ).chart h (Block.tube (fun _ => Block.shrinkHigh δ) w),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((T₁.juxtapose T₂ hδ).chart h)
        (Block.tube (fun _ => Block.shrinkHigh δ) w) ((Block.shrinkHigh δ).linTube v₁),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((T₁.juxtapose T₂ hδ).chart h)
        (Block.tube (fun _ => Block.shrinkHigh δ) w) ((Block.shrinkHigh δ).linTube v₂), col⟩ :
        Σ x : (W₁.sum W₂).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
    ⟨Sum.inr (T₂.chart h₂ w),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)
        (T₂.chart h₂ w) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T₂.chart h₂) w v₁),
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)
        (T₂.chart h₂ w) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T₂.chart h₂) w v₂), col⟩ := by
  refine figurePoint_move (fun v => Manifold.mfderiv_sumInr_apply _ v)
    (fun v => congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L v)
      (Manifold.mfderiv_inr_comp (T₂.chart h₂) w))
    (((T₁.juxtapose T₂ hδ).contMDiffOn_chart h).contMDiffAt
      ((T₁.juxtapose T₂ hδ).isOpen_nhd.mem_nhds ?_) |>.mdifferentiableAt (by simp)) ?_ v₁ v₂ col
  · exact Or.inr (T₂.tube_mem_highNhd hδ hw (mul_lt_of_mem_openSquare hδ hsq).2)
  · have ho : IsOpen {x : ℝ × ℝ × ℝ | -(1 / 4) < δ * x.2.1} :=
      isOpen_lt continuous_const (continuous_const.mul (continuous_fst.comp continuous_snd))
    filter_upwards [(T₂.isOpen_nhd.inter ho).mem_nhds
      ⟨hw, (mul_lt_of_mem_openSquare hδ hsq).2⟩] with x hx
    exact T₁.chart_juxtapose_tube_high T₂ hδ h h₂ hx.1 hx.2

/-- **The points of the figure of a juxtaposition** are those of the two figures. -/
theorem figure_juxtapose_fst : (T₁.juxtapose T₂ hδ).figure.1 =
    (T₁.figure.map (Sum.inl : W₁.carrier → (W₁.sum W₂).carrier)).1 ∪
      (T₂.figure.map (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)).1 := by
  ext z
  refine (mem_figure_fst_iff (T₁.juxtapose T₂ hδ) z).trans ?_
  rw [diagram_figure_juxtapose]
  constructor
  · rintro ⟨h, w, ⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩, hc, rfl⟩
    · have hs := T₁.diagram.mem_support_of_mem_figure_fst hw₀
      have hsq := T₁.diagram.fst_mem_openSquare_of_mem_support hs
      have hm := T₁.support_subset_nhd ⟨hs, hsq, hc.2⟩
      refine Or.inl ⟨_, (mem_figure_fst_iff T₁ _).2 ⟨⟨_, hm⟩, w₀, hw₀, ⟨hsq, hc.2⟩, rfl⟩, ?_⟩
      simp only [Block.fderiv_tube_const]
      exact (T₁.figurePoint_juxtapose_low T₂ hδ h ⟨_, hm⟩ hm hsq _ _ _).symm
    · have hs := T₂.diagram.mem_support_of_mem_figure_fst hw₀
      have hsq := T₂.diagram.fst_mem_openSquare_of_mem_support hs
      have hm := T₂.support_subset_nhd ⟨hs, hsq, hc.2⟩
      refine Or.inr ⟨_, (mem_figure_fst_iff T₂ _).2 ⟨⟨_, hm⟩, w₀, hw₀, ⟨hsq, hc.2⟩, rfl⟩, ?_⟩
      simp only [Block.fderiv_tube_const]
      exact (T₁.figurePoint_juxtapose_high T₂ hδ h ⟨_, hm⟩ hm hsq _ _ _).symm
  · rintro (⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩)
    · obtain ⟨h₁, w, hw, hc, rfl⟩ := (mem_figure_fst_iff T₁ _).1 hz₀
      have hs := T₁.diagram.mem_support_of_mem_figure_fst hw
      refine ⟨⟨_, T₁.tube_low_mem_nhd T₂ hδ hs hc⟩, _, Or.inl ⟨w, hw, rfl⟩,
        Block.tube_const_mem_openCube (Block.shrinkLow_mem_openSquare hδ) hc, ?_⟩
      simp only [Block.fderiv_tube_const]
      exact T₁.figurePoint_juxtapose_low T₂ hδ _ h₁ (T₁.support_subset_nhd ⟨hs, hc⟩) hc.1 _ _ _
    · obtain ⟨h₂, w, hw, hc, rfl⟩ := (mem_figure_fst_iff T₂ _).1 hz₀
      have hs := T₂.diagram.mem_support_of_mem_figure_fst hw
      refine ⟨⟨_, T₁.tube_high_mem_nhd T₂ hδ hs hc⟩, _, Or.inr ⟨w, hw, rfl⟩,
        Block.tube_const_mem_openCube (Block.shrinkHigh_mem_openSquare hδ) hc, ?_⟩
      simp only [Block.fderiv_tube_const]
      exact T₁.figurePoint_juxtapose_high T₂ hδ _ h₂ (T₂.support_subset_nhd ⟨hs, hc⟩) hc.1 _ _ _

/-- **The squares of the figure of a juxtaposition** are those of the two figures. -/
theorem figure_juxtapose_snd : (T₁.juxtapose T₂ hδ).figure.2 =
    (T₁.figure.map (Sum.inl : W₁.carrier → (W₁.sum W₂).carrier)).2 ∪
      (T₂.figure.map (Sum.inr : W₂.carrier → (W₁.sum W₂).carrier)).2 := by
  have hq : (⟨(0, 0), by simp [unitSquare]⟩ : unitSquare).1 ∈ unitSquare := by simp [unitSquare]
  have key₁ : ∀ c : Fin T₁.diagram.graph.coupons, ∀ q : unitSquare,
      T₁.diagram.plaque c q.1 ∈ T₁.nhd ∧ δ * (T₁.diagram.plaque c q.1).2.1 < 1 / 4 :=
    fun c q => ⟨T₁.support_subset_nhd ⟨T₁.diagram.plaque_mem_support c q.2,
      T₁.diagram.plaque_mem_openCube c q.1 q.2⟩,
      (mul_lt_of_mem_openSquare hδ (T₁.diagram.plaque_mem_openCube c q.1 q.2).1).1⟩
  have key₂ : ∀ c : Fin T₂.diagram.graph.coupons, ∀ q : unitSquare,
      T₂.diagram.plaque c q.1 ∈ T₂.nhd ∧ -(1 / 4) < δ * (T₂.diagram.plaque c q.1).2.1 :=
    fun c q => ⟨T₂.support_subset_nhd ⟨T₂.diagram.plaque_mem_support c q.2,
      T₂.diagram.plaque_mem_openCube c q.1 q.2⟩,
      (mul_lt_of_mem_openSquare hδ (T₂.diagram.plaque_mem_openCube c q.1 q.2).1).2⟩
  ext z
  refine (mem_figure_snd_iff (T₁.juxtapose T₂ hδ) z).trans ?_
  rw [diagram_figure_juxtapose]
  constructor
  · rintro ⟨h, w, ⟨w₀, ⟨c, rfl⟩, rfl⟩ | ⟨w₀, ⟨c, rfl⟩, rfl⟩, rfl⟩
    · refine Or.inl ⟨_, (mem_figure_snd_iff T₁ _).2
        ⟨⟨_, (key₁ c ⟨_, hq⟩).1⟩, _, ⟨c, rfl⟩, rfl⟩, ?_⟩
      refine Prod.ext (funext fun q => ?_) rfl
      exact (T₁.chart_juxtapose_tube_low T₂ hδ h _ (key₁ c q).1 (key₁ c q).2).symm
    · refine Or.inr ⟨_, (mem_figure_snd_iff T₂ _).2
        ⟨⟨_, (key₂ c ⟨_, hq⟩).1⟩, _, ⟨c, rfl⟩, rfl⟩, ?_⟩
      refine Prod.ext (funext fun q => ?_) rfl
      exact (T₁.chart_juxtapose_tube_high T₂ hδ h _ (key₂ c q).1 (key₂ c q).2).symm
  · rintro (⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩)
    · obtain ⟨h₁, w, ⟨c, rfl⟩, rfl⟩ := (mem_figure_snd_iff T₁ _).1 hz₀
      have hne : (T₁.juxtapose T₂ hδ).nhd.Nonempty :=
        ⟨_, Or.inl (T₁.tube_mem_lowNhd hδ (key₁ c ⟨_, hq⟩).1 (key₁ c ⟨_, hq⟩).2)⟩
      refine ⟨hne, _, Or.inl ⟨_, ⟨c, rfl⟩, rfl⟩, ?_⟩
      refine Prod.ext (funext fun q => ?_) rfl
      exact T₁.chart_juxtapose_tube_low T₂ hδ hne h₁ (key₁ c q).1 (key₁ c q).2
    · obtain ⟨h₂, w, ⟨c, rfl⟩, rfl⟩ := (mem_figure_snd_iff T₂ _).1 hz₀
      have hne : (T₁.juxtapose T₂ hδ).nhd.Nonempty :=
        ⟨_, Or.inr (T₂.tube_mem_highNhd hδ (key₂ c ⟨_, hq⟩).1 (key₂ c ⟨_, hq⟩).2)⟩
      refine ⟨hne, _, Or.inr ⟨_, ⟨c, rfl⟩, rfl⟩, ?_⟩
      refine Prod.ext (funext fun q => ?_) rfl
      exact T₁.chart_juxtapose_tube_high T₂ hδ hne h₂ (key₂ c q).1 (key₂ c q).2

/-- **The points of a juxtaposition** are the points of the two graphs. -/
theorem support_juxtapose : (T₁.juxtapose T₂ hδ).support =
    Sum.inl '' T₁.support ∪ Sum.inr '' T₂.support := by
  ext x
  constructor
  · rintro ((hx | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩)
    · obtain ⟨h, y, ⟨hy, hcube⟩, rfl⟩ := mem_iUnion.1 hx
      rw [diagram_support_juxtapose] at hy
      rcases hy with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · have hc : w ∈ openCube :=
          ⟨T₁.diagram.fst_mem_openSquare_of_mem_support hw, hcube.2⟩
        have hm := T₁.support_subset_nhd ⟨hw, hc⟩
        exact Or.inl ⟨_, Or.inl (Or.inl (mem_iUnion.2 ⟨⟨_, hm⟩, w, ⟨hw, hc⟩, rfl⟩)),
          (T₁.chart_juxtapose_tube_low T₂ hδ h _ hm (mul_lt_of_mem_openSquare hδ hc.1).1).symm⟩
      · have hc : w ∈ openCube :=
          ⟨T₂.diagram.fst_mem_openSquare_of_mem_support hw, hcube.2⟩
        have hm := T₂.support_subset_nhd ⟨hw, hc⟩
        exact Or.inr ⟨_, Or.inl (Or.inl (mem_iUnion.2 ⟨⟨_, hm⟩, w, ⟨hw, hc⟩, rfl⟩)),
          (T₁.chart_juxtapose_tube_high T₂ hδ h _ hm (mul_lt_of_mem_openSquare hδ hc.1).2).symm⟩
    · obtain ⟨p, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩ := hb
      · exact Or.inl ⟨_, Or.inl (Or.inr ⟨q.pt, ⟨q, hq, rfl⟩, rfl⟩), rfl⟩
      · exact Or.inr ⟨_, Or.inl (Or.inr ⟨q.pt, ⟨q, hq, rfl⟩, rfl⟩), rfl⟩
    · obtain ⟨p, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩ := hb
      · exact Or.inl ⟨_, Or.inr ⟨q.pt, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, Or.inr ⟨q.pt, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
  · rintro (⟨y, (hy | ⟨_, ⟨q, hq, rfl⟩, rfl⟩) | ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ |
      ⟨y, (hy | ⟨_, ⟨q, hq, rfl⟩, rfl⟩) | ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩)
    · obtain ⟨h₁, w, ⟨hw, hc⟩, rfl⟩ := mem_iUnion.1 hy
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨_, T₁.tube_low_mem_nhd T₂ hδ hw hc⟩, _,
        ⟨?_, Block.tube_const_mem_openCube (Block.shrinkLow_mem_openSquare hδ) hc⟩,
        T₁.chart_juxtapose_tube_low T₂ hδ _ h₁ (T₁.support_subset_nhd ⟨hw, hc⟩)
          (mul_lt_of_mem_openSquare hδ hc.1).1⟩))
      rw [diagram_support_juxtapose]
      exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inl (Or.inr ⟨_, ⟨q.inl, Or.inl ⟨q, hq, rfl⟩, rfl⟩, rfl⟩)
    · exact Or.inr ⟨_, ⟨q.inl, Or.inl ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    · obtain ⟨h₂, w, ⟨hw, hc⟩, rfl⟩ := mem_iUnion.1 hy
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨_, T₁.tube_high_mem_nhd T₂ hδ hw hc⟩, _,
        ⟨?_, Block.tube_const_mem_openCube (Block.shrinkHigh_mem_openSquare hδ) hc⟩,
        T₁.chart_juxtapose_tube_high T₂ hδ _ h₂ (T₂.support_subset_nhd ⟨hw, hc⟩)
          (mul_lt_of_mem_openSquare hδ hc.1).2⟩))
      rw [diagram_support_juxtapose]
      exact Or.inr ⟨w, hw, rfl⟩
    · exact Or.inl (Or.inr ⟨_, ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, rfl⟩, rfl⟩)
    · exact Or.inr ⟨_, ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, rfl⟩, rfl⟩

end CobordismGraph

end CGP
