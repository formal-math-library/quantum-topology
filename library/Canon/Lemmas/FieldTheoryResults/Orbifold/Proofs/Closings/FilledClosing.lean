/-
Closings of lists as closed bordisms with the graphs of the fillings.
-/
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Fillings

/-!
# Closings of fillings

A bordism from the union of a list to the empty surface glued to the filling of the list is a
closed bordism, connected when the bordism and the fillings of the atoms are.  The number of the
vector of a graph in the filling under the bordism is the number of this closed bordism with one
graph: the union of the images of the graph of the bordism and of that in the filling.

## Main results

* `FieldTheoryResults.Orbifold.connectedSpace_of_isGluing_listFilling`: the closed bordism is connected.
* `FieldTheoryResults.Orbifold.exists_graph_closing`: the graph of the closed bordism.
* `FieldTheoryResults.Orbifold.closedValue_eq_map`: its number.
* `FieldTheoryResults.Orbifold.exists_graph_plainClosing`, `closedValue_eq_plainMap`: without marks.
* `FieldTheoryResults.Orbifold.IsStateSum.number_fillingVector`: the number in a state sum.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT Set Function

noncomputable section

universe v u w

namespace FieldTheoryResults.Orbifold

variable {I : Type w} {A : I → BordismB.ExtendedSurface}
  {N : ∀ a, ExtendedBordismB BordismB.ExtendedSurface.empty (A a)}
  {l : FreeMagma (Option I)}
  {W : ExtendedBordismB (listSurface A l) BordismB.ExtendedSurface.empty}
  {X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty}
  {j₁ : (listFilling N l).toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}

/-- **The closed bordism is connected** when the bordism and the fillings of the atoms are. -/
theorem connectedSpace_of_isGluing_listFilling (h : (listFilling N l).IsGluing W X j₁ j₂)
    [ConnectedSpace W.toBordismB.carrier] (hA : ∀ a, Nonempty (A a).surface.carrier)
    (hN : ∀ a, PreconnectedSpace (N a).toBordismB.carrier) :
    ConnectedSpace X.toBordismB.carrier := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W.toBordismB.carrier)
  have hg := h.1
  have hj : ∀ w, j₂ w ∈ connectedComponent (j₂ w₀) := fun w =>
    (isPreconnected_range hg.continuous_right).subset_connectedComponent (mem_range_self w₀)
      (mem_range_self w)
  refine connectedSpace_iff_connectedComponent.2 ⟨j₂ w₀, eq_univ_of_forall fun z => ?_⟩
  obtain ⟨x, rfl⟩ | ⟨w, rfl⟩ := (hg.range_union ▸ mem_univ z : z ∈ range j₁ ∪ range j₂)
  · obtain ⟨i, ⟨x, rfl⟩, -⟩ := ListLeaf.existsUnique_mem_range N l x
    have := hN i.label
    obtain ⟨y⟩ := hA i.label
    have he : j₁ (ListLeaf.map N l i ((N i.label).toBordismB.outEnd y)) =
        j₂ (W.toBordismB.inEnd (ListLeaf.surfaceMap A l i y)) :=
      (hg.eq_iff _ _).2 ⟨_, ListLeaf.map_outCollar N l i (Manifold.halfLineMk 0, y), rfl⟩
    have hmem := (isPreconnected_range (hg.continuous_left.comp
      (ListLeaf.mdifferentiable_map N l i).continuous)).subset_connectedComponent
        ⟨(N i.label).toBordismB.outEnd y, he⟩ (mem_range_self x)
    rwa [connectedComponent_eq (hj _)]
  · exact hj w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {mS : Set (MarkedPoint C (listSurface A l).surface)} {fS : mS.Finite}
  {iS : mS.InjOn MarkedPoint.pt}
  {mE : Set (MarkedPoint C BordismB.ExtendedSurface.empty.surface)} {fE : mE.Finite}
  {iE : mE.InjOn MarkedPoint.pt}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The empty surface has no marks. -/
theorem marks_eq_empty_of_empty (m : Set (MarkedPoint C BordismB.ExtendedSurface.empty.surface)) :
    m = ∅ :=
  eq_empty_of_forall_notMem fun p _ =>
    isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.pt

/-- A bordism without ribbons gives the empty figure. -/
theorem map_figure_plainBordism {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S')
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
    (j : (plainBordism (C := C) W).toBordismB.carrier → Y) :
    ((plainBordism (C := C) W).graph.figure.map j) = (∅, ∅) := by
  have hf : (plainBordism (C := C) W).graph.figure = (∅, ∅) :=
    CobordismGraph.figure_withoutRibbons (S := DecoratedSurface.ofExtended _)
      (S' := DecoratedSurface.ofExtended _) rfl rfl W.toBordismB
  rw [hf]
  exact Prod.ext (image_empty _) (image_empty _)

/-- A graph to the empty surface with any marks, to the empty decorated surface. -/
theorem support_copyMarks_empty
    (G : CobordismGraph (S := ⟨listSurface A l, mS, fS, iS⟩)
      (S' := ⟨BordismB.ExtendedSurface.empty, mE, fE, iE⟩) W.toBordismB) :
    (copyMarks (fn := fS) (jn := iS) (fn' := finite_empty) (jn' := injOn_empty _) G rfl
      (marks_eq_empty_of_empty mE)).support = G.support := by
  obtain rfl := marks_eq_empty_of_empty mE
  rfl

/-- **The graph of the closed bordism**: off the seam the union of the images of a graph in the
filling and of one in the bordism. -/
theorem exists_graph_closing (h : (listFilling N l).IsGluing W X j₁ j₂)
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨listSurface A l, mS, fS, iS⟩)
      (listFilling N l).toBordismB)
    (G' : CobordismGraph (S := ⟨listSurface A l, mS, fS, iS⟩)
      (S' := ⟨BordismB.ExtendedSurface.empty, mE, fE, iE⟩) W.toBordismB) :
    ∃ T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := DecoratedSurface.empty) X.toBordismB,
      T.support = j₁ '' G.support ∪ j₂ '' G'.support ∧
      {z ∈ T.figure.1 | z.1 ∉ range (j₁ ∘ (listFilling N l).toBordismB.outEnd)} =
        (G.figure.map j₁).1 ∪ (G'.figure.map j₂).1 ∧
      T.figure.2 = (G.figure.map j₁).2 ∪ (G'.figure.map j₂).2 := by
  obtain ⟨S⟩ := Gluing.exists_seams (T := DecoratedSurface.empty) h.1 G
    (copyMarks (fn := fS) (jn := iS) (fn' := finite_empty) (jn' := injOn_empty _) G' rfl
      (marks_eq_empty_of_empty mE))
  exact ⟨S.graph h.1, (S.support_graph h.1).trans
      (congrArg (fun s => _ ∪ j₂ '' s) (support_copyMarks_empty G')),
    S.figure_graph_fst h.1, S.figure_graph_snd h.1⟩

variable {k : Type v} [Field k] [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : k} (Z : RTTheory k θ r)

/-- **The number of the closed bordism**: the bordism at the vector of the filling. -/
theorem closedValue_eq_map (h : (listFilling N l).IsGluing W X j₁ j₂)
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨listSurface A l, mS, fS, iS⟩)
      (listFilling N l).toBordismB)
    (G' : CobordismGraph (S := ⟨listSurface A l, mS, fS, iS⟩)
      (S' := ⟨BordismB.ExtendedSurface.empty, mE, fE, iE⟩) W.toBordismB)
    (hE : DecoratedSurface.empty =
      (⟨BordismB.ExtendedSurface.empty, mE, fE, iE⟩ : DecoratedSurface C))
    (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) X.toBordismB)
    (hs : T.support = j₁ '' G.support ∪ j₂ '' G'.support)
    (h₁ : {z ∈ T.figure.1 | z.1 ∉ range (j₁ ∘ (listFilling N l).toBordismB.outEnd)} =
        (G.figure.map j₁).1 ∪ (G'.figure.map j₂).1)
    (h₂ : T.figure.2 = (G.figure.map j₁).2 ∪ (G'.figure.map j₂).2) :
    closedValue Z.map Z.unit ⟨_, T, X.weight⟩ =
      (eqToHom (congrArg Z.obj hE.symm) ≫ Z.unit.inv).hom
        ((Z.map (⟨_, G', W.weight⟩ : DecoratedCobordism
            (⟨listSurface A l, mS, fS, iS⟩ : DecoratedSurface C)
            ⟨BordismB.ExtendedSurface.empty, mE, fE, iE⟩)).hom
          (fillingVector Z.map Z.unit (S := ⟨listSurface A l, mS, fS, iS⟩)
            ⟨_, G, (listFilling N l).weight⟩)) := by
  let M : DecoratedCobordism DecoratedSurface.empty
      (⟨listSurface A l, mS, fS, iS⟩ : DecoratedSurface C) := ⟨_, G, (listFilling N l).weight⟩
  let G₁ := copyMarks (fn := fS) (jn := iS) (fn' := finite_empty) (jn' := injOn_empty _) G' rfl
    (marks_eq_empty_of_empty mE)
  let M₁ : DecoratedCobordism (⟨listSurface A l, mS, fS, iS⟩ : DecoratedSurface C)
      DecoratedSurface.empty := ⟨W.toBordismB, G₁, W.weight⟩
  have hc := Z.isGraphTQFT.1.map_comp M M₁ ⟨_, T, X.weight⟩
    ⟨j₁, j₂, h.1, hs.trans (congrArg (fun s => _ ∪ j₂ '' s) (support_copyMarks_empty G').symm),
      h₁, h₂, h.2⟩
  have e := map_copyMarks Z (E := listSurface A l) (E' := BordismB.ExtendedSurface.empty) G'
    (fn := fS) (jn := iS) (fn' := DecoratedSurface.empty.finite_marks)
    (jn' := DecoratedSurface.empty.injOn_pt) rfl (marks_eq_empty_of_empty mE) rfl hE.symm W.weight
  have e₁ : Z.map M₁ = Z.map (⟨_, G', W.weight⟩ : DecoratedCobordism
      (⟨listSurface A l, mS, fS, iS⟩ : DecoratedSurface C)
      ⟨BordismB.ExtendedSurface.empty, mE, fE, iE⟩) ≫ eqToHom (congrArg Z.obj hE.symm) :=
    (Category.id_comp _).symm.trans e.symm
  exact congrArg (fun f => Z.unit.inv.hom ((ModuleCat.Hom.hom (Z.unit.hom ≫ f)) (1 : k)))
    (hc.trans (congrArg (Z.map M ≫ ·) e₁))

omit [Field k] [BraidedCategory C] [Preadditive C] in
/-- **The graph of the closed bordism without marks**: the image of the figure of the filling. -/
theorem exists_graph_plainClosing (h : (listFilling N l).IsGluing W X j₁ j₂)
    (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C) (listSurface A l))
      (listFilling N l).toBordismB) :
    ∃ T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := DecoratedSurface.empty) X.toBordismB,
      T.figure = G.figure.map j₁ ∧ T.support = j₁ '' G.support ∧
      {z ∈ T.figure.1 | z.1 ∉ range (j₁ ∘ (listFilling N l).toBordismB.outEnd)} =
        (G.figure.map j₁).1 := by
  obtain ⟨T, hs, h₁, h₂⟩ := exists_graph_closing h G (plainBordism (C := C) W).graph
  have hsW := CobordismGraph.support_withoutRibbons (C := C)
    (S := DecoratedSurface.ofExtended (listSurface A l))
    (S' := DecoratedSurface.ofExtended BordismB.ExtendedSurface.empty) rfl rfl W.toBordismB
  have hs' : T.support = j₁ '' G.support :=
    hs.trans ((congrArg (fun s => _ ∪ j₂ '' s) hsW).trans
      ((congrArg (fun s => _ ∪ s) (image_empty j₂)).trans (union_empty _)))
  have e₀ := map_figure_plainBordism (C := C) W j₂
  replace h₁ := h₁.trans ((congrArg (fun F => _ ∪ Prod.fst F) e₀).trans (union_empty _))
  replace h₂ := h₂.trans ((congrArg (fun F => _ ∪ Prod.snd F) e₀).trans (union_empty _))
  refine ⟨T, Prod.ext ?_ h₂, hs', h₁⟩
  refine Eq.trans ?_ h₁
  refine (sep_eq_self_iff_mem_true.2 fun z hz => ?_).symm
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, hxy⟩ := hs' ▸ (T.fst_mem_of_mem_figure hz).1
  obtain rfl : x = (listFilling N l).toBordismB.outEnd y := h.1.injective_left (hxy.trans hy.symm)
  obtain ⟨p, hp, -⟩ := (G.outEnd_mem_support_iff y).1 hx
  exact hp

/-- **A bordism at the vector of a filling without marks gives the number of the closed bordism**
with the image of its figure. -/
theorem closedValue_eq_plainMap (h : (listFilling N l).IsGluing W X j₁ j₂)
    (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C) (listSurface A l))
      (listFilling N l).toBordismB)
    (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) X.toBordismB)
    (hT : T.figure = G.figure.map j₁) :
    closedValue Z.map Z.unit ⟨_, T, X.weight⟩ =
      Z.unit.inv.hom ((Z.map (plainBordism W)).hom
        (fillingVector Z.map Z.unit ⟨_, G, (listFilling N l).weight⟩)) := by
  obtain ⟨T₀, hT₀, hs, h₁⟩ := exists_graph_plainClosing (C := C) h G
  have hsW := CobordismGraph.support_withoutRibbons (C := C)
    (S := DecoratedSurface.ofExtended (listSurface A l))
    (S' := DecoratedSurface.ofExtended BordismB.ExtendedSurface.empty) rfl rfl W.toBordismB
  have hc : Z.map (⟨_, T, X.weight⟩ : DecoratedCobordism
      (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty) =
      Z.map ⟨_, T₀, X.weight⟩ :=
    Z.isGraphTQFT.1.map_congr _ _ ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
      (BordismFigure.map_id_eq _).trans (hT.trans hT₀.symm), rfl⟩
  have e₀ := map_figure_plainBordism (C := C) W j₂
  refine (congrArg (fun f => Z.unit.inv.hom ((ModuleCat.Hom.hom (Z.unit.hom ≫ f)) (1 : k)))
    hc).trans ((closedValue_eq_map Z h G (plainBordism W).graph rfl T₀ ?_ ?_ ?_).trans ?_)
  · exact hs.trans (((congrArg (fun s => _ ∪ j₂ '' s) hsW).trans
      ((congrArg (fun s => _ ∪ s) (image_empty j₂)).trans (union_empty _))).symm)
  · exact h₁.trans ((congrArg (fun F => _ ∪ Prod.fst F) e₀).trans (union_empty _)).symm
  · exact (congrArg Prod.snd hT₀).trans
      ((congrArg (fun F => _ ∪ Prod.snd F) e₀).trans (union_empty _)).symm
  · exact congrArg (fun f => ModuleCat.Hom.hom f _) (Category.id_comp Z.unit.inv)

variable [MonoidalPreadditive C] [MonoidalLinear k C] {D : SpecialOrbifoldDatum k θ}
  {V : StateValues D Z}

/-- **A state sum at the vector of a filling** is the volume factor times the number of the closed
bordism with the dual graph and the figure of the filling. -/
theorem IsStateSum.number_fillingVector (hV : IsStateSum D Z V)
    (h : (listFilling N l).IsGluing W X j₁ j₂) {ρ : OrderedTriangulation (listSurface A l).surface}
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := D.dualSurface (listSurface A l) ρ)
      (listFilling N l).toBordismB)
    {τ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface}
    (hτ : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ)
    {t : BordismTriangulation W.toBordismB ρ τ}
    {G' : CobordismGraph (S := D.dualSurface (listSurface A l) ρ)
      (S' := D.dualSurface BordismB.ExtendedSurface.empty τ) W.toBordismB}
    (hG' : D.IsDualGraph t G')
    (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) X.toBordismB)
    (hs : T.support = j₁ '' G.support ∪ j₂ '' G'.support)
    (h₁ : {z ∈ T.figure.1 | z.1 ∉ range (j₁ ∘ (listFilling N l).toBordismB.outEnd)} =
        (G.figure.map j₁).1 ∪ (G'.figure.map j₂).1)
    (h₂ : T.figure.2 = (G.figure.map j₁).2 ∪ (G'.figure.map j₂).2) :
    (eqToHom (congrArg Z.obj hτ.symm) ≫ Z.unit.inv).hom ((V W ρ τ).hom
        (fillingVector Z.map Z.unit ⟨_, G, (listFilling N l).weight⟩)) =
      D.volumeFactor t * closedValue Z.map Z.unit ⟨_, T, X.weight⟩ := by
  rw [← hV.eq_value W _ τ t G' hG']
  refine Eq.trans ?_ (congrArg (D.volumeFactor t * ·)
    (closedValue_eq_map Z h G G' hτ T hs h₁ h₂)).symm
  exact ((eqToHom (congrArg Z.obj hτ.symm) ≫ Z.unit.inv).hom.map_smul _ _).trans
    (smul_eq_mul _ _)

end FieldTheoryResults.Orbifold

end
