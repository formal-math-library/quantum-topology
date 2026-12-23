/-
Substitution of deformable diagrams for the graph invariant.
-/
import Canon.Homfly.GraphBasis.Proofs.Theory.ClosedValue
import Canon.Homfly.GraphBasis.Proofs.Theory.DiagramGluing
import Canon.Homfly.GraphBasis.Proofs.Theory.DiagramPresentation
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PictureValue

/-!
# Substitution of deformable diagrams

Graphs that show diagrams in a column and agree outside have presentations in which one cube shows
these diagrams.  The value of such a presentation is linear in the value of the part, and
diagrams deformable to drawings of expressions have the values of the expressions.  So a
vanishing combination of the evaluations of the expressions is one of the invariants of the
graphs, and of the values of closed cobordisms that form such families.

## Main results

* `SkeinStructure.GraphBasis.exists_isGraphInvariant_sum_eq_zero_of_deformable`.
* `SkeinStructure.GraphBasis.sum_mul_closedValue_eq_zero`: substitution in closed families.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning BordismB RibbonGraphB Set Function
  TopologicalSpace TensorCat Metric
open ReshetikhinTuraev (IsGraphInvariant)
open scoped Manifold ContDiff

noncomputable section

universe x w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Substitution.**  Graphs in a connected closed manifold that show, in a column, diagrams
deformable to the drawings of expressions and agree outside have invariants in the relations of
the evaluations of the expressions. -/
theorem exists_isGraphInvariant_sum_eq_zero_of_deformable (hmod : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ)
    {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {ι : Type x} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
    {E : ι → RibbonDiagramB C X Y}
    (F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (hF : ∀ a, ∃ G : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
      (F a).IsDeformableTo G ∧ G.figure = (E a).figure)
    (T : ι → InManifold C M.orientation)
    {χ : ℝ × ℝ × ℝ → M.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hcU : column ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ U) (hinj : InjOn χ U)
    (hor : ∀ p ∈ U,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt M.orientation χ p)
    {rest : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ×
      Set ((unitSquare → M.carrier) × Arrow C)}
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hT : ∀ i, (T i).figure = rest ⊔ Figure.image (𝓡 3) χ (diagramColumnFigure (F i)))
    (c : ι → k) (hsum : ∑ i, c i • RibbonDiagramB.eval θ (E i) = 0) :
    ∃ z : ι → k, (∀ i, IsGraphInvariant k θ D (T i) 0 (z i)) ∧ ∑ i, c i * z i = 0 := by
  obtain ⟨hfin, -⟩ := hmod.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  have := hmod.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu := hmod.1.1.unit_end
  have hθ : TensorCat.IsRibbon θ := hmod.1.2
  obtain ⟨Ψ, hΨ, l, L, Tb, φ, G, κ, δ, hG, hpic, hoff, hsame⟩ :=
    exists_diagramPresentation M F T hU hcU hχ hinj hor hr₁ hr₂ hT
  choose E' hE' using fun (a : ι) (col : Fin l → TensorCat.SimpleClass C) =>
    ((G a).recolourAnnuli (fun j => ((hG a).2.2.1 j).1)
      fun j => (col j).out).exists_isPresentedBy_expression
  refine ⟨_, fun a => isGraphInvariant_of_mapDiffeomorph Ψ hΨ
    (isGraphInvariant_of_presentation hmod hS hD (hG a) (E' a) (hE' a)), ?_⟩
  simp only [Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun col _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  refine (Finset.sum_congr rfl fun a _ => (endScalar_smul hu (c a) _).symm).trans ?_
  refine (endScalar_sum hu Finset.univ _).symm.trans ((endScalar_eq_zero_iff hu _).2 ?_)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
  let e := Fintype.equivFin ι
  obtain ⟨W, A, B, hAB⟩ := Diagram.exists_presentedVal_eq_of_isCubePicture hθ
    Boundary.isCentred_empty Boundary.isCentred_empty (RibbonDiagramB.isCentred_boundary X)
    (RibbonDiagramB.isCentred_boundary Y) (e a₀)
    (fun b => (G (e.symm b)).recolourAnnuli (fun j => ((hG _).2.2.1 j).1) fun j => (col j).out)
    (fun b => F (e.symm b))
    (isCubePicture_recolourAnnuli_each (fun b => κ (e.symm b)) (fun b => (hG _).2.1)
      (fun b j => ((hG _).2.2.1 j).1) _ (hpic _) (fun b => hoff _) fun b b' => hsame _ _)
  let p : (Boundary.empty : Boundary C).evalObj ≅ 𝟙_ C :=
    RibbonDiagramB.rowEval (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
  let L : (RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) → (𝟙_ C ⟶ 𝟙_ C) := fun m =>
    p.inv ≫ (A ≫ (W ◁ (RibbonDiagramB.rowEval X).hom) ≫ (W ◁ m) ≫
      (W ◁ (RibbonDiagramB.rowEval Y).inv) ≫ B) ≫ p.hom
  have hval : ∀ a, RibbonDiagramB.eval θ (E' a col) = L (RibbonDiagramB.eval θ (E a)) := fun a => by
    obtain ⟨T₀, hT₀, hdef⟩ := hE' a col
    obtain ⟨G', hdef', hG'⟩ := hF a
    have h := hAB (e a)
    rw [e.symm_apply_apply] at h
    have h₀ : p.hom ≫ RibbonDiagramB.eval θ (E' a col) ≫ p.inv =
        A ≫ (W ◁ ((RibbonDiagramB.rowEval X).hom ≫ RibbonDiagramB.eval θ (E a) ≫
          (RibbonDiagramB.rowEval Y).inv)) ≫ B := by
      refine (RibbonDiagramB.hasValue_presentedVal hθ (E' a col) T₀ hT₀).symm.trans ?_
      refine (hdef.presentedVal_eq hθ Boundary.isCentred_empty Boundary.isCentred_empty).trans
        (h.trans ?_)
      exact congrArg (fun m => A ≫ (W ◁ m) ≫ B)
        ((hdef'.presentedVal_eq hθ (RibbonDiagramB.isCentred_boundary X)
          (RibbonDiagramB.isCentred_boundary Y)).trans
          (RibbonDiagramB.hasValue_presentedVal hθ (E a) G' hG'))
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp] at h₀
    refine ((Iso.comp_inv_eq p).1 ((Iso.eq_inv_comp p).2 h₀)).trans ?_
    simp only [L, Category.assoc]
  have hzero : L 0 = 0 := by
    simp only [L, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
  have hlin : ∀ (r : k) x y, L (r • x + y) = r • L x + L y := fun r x y => by
    simp only [L, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]
  have hadd : ∀ (t : Finset ι), L (∑ a ∈ t, c a • RibbonDiagramB.eval θ (E a)) =
      ∑ a ∈ t, c a • L (RibbonDiagramB.eval θ (E a)) := fun t => by
    classical
    induction t using Finset.induction with
    | empty => simpa using hzero
    | insert b t hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, hlin, ih]
  exact (Finset.sum_congr rfl fun a _ => by rw [hval a]).trans
    ((hadd Finset.univ).symm.trans ((congrArg L hsum).trans hzero))

variable (hmod : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = premodularDim k θ) (huniq : HasUniqueInvariant k θ D)

include hmod hS hD huniq in
/-- A connected closed diagram family has values in the relations of the evaluations. -/
theorem sum_mul_closedValue_eq_zero_of_connected {ι : Type x} [Fintype ι] [Nonempty ι]
    {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y}
    {F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    (hF : ∀ a, ∃ G : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
      (F a).IsDeformableTo G ∧ G.figure = (E a).figure)
    {P : ι → Closed C} (h : IsDiagramFamily P F) (hc : ∀ a, ConnectedSpace (P a).toBordismB.carrier)
    (c : ι → k)
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0) :
    ∑ a, c a * closedValue k θ D (P a) = 0 := by
  obtain ⟨B, χ, U, rest, n, hU, hcolU, hχ, hinj, hpos, hrest₁, hrest₂, hmem⟩ := h
  choose ψ hψ hn hfig using hmem
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have hB : ConnectedSpace B.carrier :=
    have := hc (Classical.arbitrary ι)
    (ψ _).surjective.connectedSpace (ψ (Classical.arbitrary ι)).continuous
  obtain ⟨N, hN, f, hf⟩ := B.exists_partModel ⊤ isClosed_univ
    (show IsConnected (univ : Set B.carrier) from isConnected_univ)
  let d : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (⊤ : Opens B.carrier) :=
    { toFun := fun p => ⟨p, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := Manifold.contMDiff_opens_iff.2 contMDiff_id
      contMDiff_invFun := contMDiff_subtype_val }
  let g : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier := d.trans f
  have hg : B.orientation.Preserves N.orientation g :=
    (B.orientation.restrictOpens_preserves ⊤).diffeomorph_symm (f := d.symm) |>.diffeomorph_trans hf
  choose Tc hTc hex hval using fun a => exists_closedValue_eq hmod hS hD huniq (P a) (hc a)
  let S : ∀ a, InManifold C B.orientation := fun a => (Tc a).mapDiffeomorph (ψ a) (hψ a).1
  have hSfig : ∀ a, (S a).figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F a)) :=
    fun a => (congrArg (BordismFigure.map (ψ a)) (hTc a)).trans (hfig a)
  obtain ⟨z, hz, hzero⟩ := exists_isGraphInvariant_sum_eq_zero_of_deformable hmod hS hD F hF
    (fun a => (S a).mapDiffeomorph g hg) (χ := g ∘ χ) hU hcolU
    (fun p hp => g.contMDiff.contMDiffAt.comp_contMDiffWithinAt p (hχ p hp))
    (fun p hp q hq e => hinj hp hq (g.injective e))
    (fun p hp => (hg (χ p)).comp (hpos p hp) (g.mdifferentiable (by simp) _)
      ((hχ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)))
    (rest := ((fun z => ⟨g z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.2.1, z.2.2.2⟩) '' rest.1,
      (fun w => (g ∘ w.1, w.2)) '' rest.2))
    (by rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩; exact hrest₁ z hz ⟨p, hp, g.injective e⟩)
    (by rintro _ ⟨w, hw, rfl⟩ q ⟨p, hp, e⟩; exact hrest₂ w hw q ⟨p, hp, g.injective e⟩)
    (fun a => by
      rw [Figure.image_diffeomorph_comp]
      refine Prod.ext ?_ ?_
      · show _ '' (S a).figure.1 = _
        rw [hSfig a]
        exact image_union _ _ _
      · show _ '' (S a).figure.2 = _
        rw [hSfig a]
        exact image_union _ _ _)
    c hsum
  have key : ∀ a, closedValue k θ D (P a) = (D / gaussSum k θ (-1)) ^ n * z a := fun a => by
    rw [← hn a]
    exact hval a _ (isGraphInvariant_of_mapDiffeomorph _ _
      (isGraphInvariant_of_mapDiffeomorph g hg (hz a)))
  simp only [key, mul_left_comm (c _), ← Finset.mul_sum, hzero, mul_zero]

include hmod hS hD huniq in
/-- **Substitution.** A vanishing combination of the evaluations of expressions is one of the
values of every closed diagram family that shows them. -/
theorem sum_mul_closedValue_eq_zero (hδ : D / gaussSum k θ (-1) ≠ 0) {ι : Type x} [Fintype ι]
    {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y}
    {F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    (hF : ∀ a, ∃ G : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
      (F a).IsDeformableTo G ∧ G.figure = (E a).figure)
    {V : ι → Closed C} (h : IsDiagramFamily V F) (c : ι → k)
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0) :
    ∑ a, c a * closedValue k θ D (V a) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact Finset.sum_eq_zero fun a _ => isEmptyElim a
  obtain ⟨P, Q, hP, hPQ⟩ := h.exists_parts
  calc ∑ a, c a * closedValue k θ D (V a)
      = (∑ a, c a * closedValue k θ D (P a)) * closedValue k θ D Q := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by
          rw [closedValue_mul hδ (hPQ a).2, mul_assoc]
    _ = 0 := by
        rw [sum_mul_closedValue_eq_zero_of_connected hmod hS hD huniq hF hP (fun a => (hPQ a).1) c
          hsum, zero_mul]

end SkeinStructure.GraphBasis

end
