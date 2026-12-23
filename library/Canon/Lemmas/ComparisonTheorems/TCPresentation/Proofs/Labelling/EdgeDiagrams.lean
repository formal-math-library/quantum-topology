/-
Edges of spaces of algebras as diagrams and transformations.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.DiagramEdges

/-!
# Edges of spaces of algebras as diagrams

An edge between two points of a space of algebras is a diagram over a cylinder whose 1-cells along
the cylinder are equivalences over identities.  If the points are single algebras, it is a
transformation between their diagrams.

## Main results

* `ComparisonTheorems.TCPresentation.exists_diagram_of_edge`: the diagram of an edge.
* `ComparisonTheorems.TCPresentation.IsUnitCell.isEquivalence`: the functors of equivalences over
  identities.
* `ComparisonTheorems.TCPresentation.exists_constDiagram_eq`: the diagram of a single algebra.
* `ComparisonTheorems.TCPresentation.exists_trans_of_diagram`: the transformation of a diagram.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits Bicategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge CobordismLow.DualLink Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

section Nerve

variable {B : Type v} [Bicategory.{w, w'} B]

/-- A 1-cell whose edge is an equivalence has an inverse up to isomorphism. -/
theorem exists_inverse_of_isEquivalenceEdge {x y : B} {f : x ⟶ y}
    (hf : IsEquivalenceEdge_o (Edge.mk' (X := duskinNerve B) (cellEdge f))) :
    ∃ g : y ⟶ x, Nonempty (f ≫ g ≅ 𝟙 x) ∧ Nonempty (g ≫ f ≅ 𝟙 y) := by
  obtain ⟨i⟩ := isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
    (e' := .mk (cellEdge f) (δ_one_cellEdge f) (δ_zero_cellEdge f)) rfl hf
  obtain ⟨g, hg⟩ := exists_cellEdge_eq i.inv.src_eq i.inv.tgt_eq
  obtain ⟨η, -⟩ := exists_cellTriangle_eq i.homInvId.d₂ (i.homInvId.d₀.trans hg.symm)
    (i.homInvId.d₁.trans (σ_cellVertex x))
  obtain ⟨ε, -⟩ := exists_cellTriangle_eq (i.invHomId.d₂.trans hg.symm) i.invHomId.d₀
    (i.invHomId.d₁.trans (σ_cellVertex y))
  exact ⟨g, ⟨η⟩, ⟨ε⟩⟩

end Nerve

variable {k : Type w} [Field k] {l : SimplexCategory}

/-- The functor of a 1-cell of families whose edge is an equivalence is an equivalence. -/
theorem isEquivalence_functor {x y : RexOp.{w} k} {f : x ⟶ y}
    (hf : IsEquivalenceEdge_o (Edge.mk' (X := duskinNerve (RexOp.{w} k)) (cellEdge f))) :
    f.functor.IsEquivalence := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isEquivalenceEdge hf
  exact (CategoryTheory.Equivalence.mk f.functor g.functor (natIso η).symm
    (natIso ε)).isEquivalence_functor

namespace IsUnitCell

variable {a b : Chains (RexOp.{w} k) l} {f : a ⟶ b} (hf : IsUnitCell f)

include hf

/-- The first functor of an equivalence over an identity is an equivalence. -/
theorem isEquivalence : (f.obj 0).functor.IsEquivalence :=
  isEquivalence_functor (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
    (firstNerve_app_cellEdge f) (isEquivalenceEdge_mk'_app hf.1 (firstNerve _ _)))

/-- The first 1-cell of an equivalence over an identity keeps the indices. -/
theorem index_eq (i : Fin a.as.size) : ((f.obj 0).index i).map Fin.val = some (i : ℕ) :=
  map_val_eq_of_mk₁_eq hf.2 rfl

/-- An equivalence over an identity is between families of the same size. -/
theorem size_eq : a.as.size = b.as.size :=
  (congrArg (fun F => FinPtd.card (ComposableArrows.obj' F 1)) hf.2).symm

end IsUnitCell

/-- A degenerate edge of a nerve is an identity. -/
theorem eq_mk₁_id_of_eq_σ {D : Type u} [Category.{0} D] {X Y : D} {f : X ⟶ Y} {v : (nerve D) _⦋0⦌}
    (h : ComposableArrows.mk₁ f = (nerve D).σ 0 v) :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 X) := by
  have hv : v = ComposableArrows.mk₀ X := by
    refine (SSet.δ_comp_σ_succ_apply (S := nerve D) (i := 0) v).symm.trans
      ((congrArg ((nerve D).δ 1) h.symm).trans ?_)
    exact ComposableArrows.ext₀ rfl
  rw [h, hv]
  exact nerve.σ₀_mk₀_eq X

section Product

/-- A diagram of chains of length zero over a product with a point is one of 1-cells. -/
theorem exists_constDiagram_eq {C : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]
    (H : Diagram (MonoidalCategoryStruct.tensorObj C Δ[0]) (Chains B ⦋0⦌)) :
    ∃ X : Diagrams C B, H = Chains.constDiagram ⦋0⦌ (X.as.comap (fst C Δ[0])) := by
  have h : fst C Δ[0] ≫ inclAt C (stdSimplex.obj₀Equiv.symm 0) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ rfl (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨⟨(Chains.eval 0 H).comap (inclAt C (stdSimplex.obj₀Equiv.symm 0))⟩,
    Chains.eval_bijective.1 (congrArg (fun f => (Chains.eval (l := ⦋0⦌) 0 H).comap f) h.symm)⟩

/-- The properties of an equivalence that keeps the indices, for an equal 1-cell. -/
theorem isUnit_of_heq {x y x' y' : RexOp.{w} k} (hx : x = x') (hy : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : f ≍ f') (hf : (∀ i, (f.index i).map Fin.val = some (i : ℕ)) ∧
      f.functor.IsEquivalence ∧ x.size = y.size) :
    (∀ i, (f'.index i).map Fin.val = some (i : ℕ)) ∧
      f'.functor.IsEquivalence ∧ x'.size = y'.size := by
  subst hx hy h
  exact hf

variable {C : SSet.{w + 2}} {X X' : Diagrams C (RexOp.{w} k)}

/-- A diagram of chains of length zero over a cylinder, with 1-cells along the cylinder that are
equivalences over identities, is a transformation between the diagrams at its ends. -/
theorem exists_trans_of_diagram {Z : Diagram (MonoidalCategoryStruct.tensorObj
      (MonoidalCategoryStruct.tensorObj C Δ[0]) Δ[1]) (Chains (RexOp.{w} k) ⦋0⦌)}
    (h₀ : Z.comap ι₀ = Chains.constDiagram ⦋0⦌ (X.as.comap (fst C Δ[0])))
    (h₁ : Z.comap ι₁ = Chains.constDiagram ⦋0⦌ (X'.as.comap (fst C Δ[0])))
    (hZ : ∀ x, IsUnitCell (Z.map (prodEdge (.id x) edge₁))) :
    ∃ σ : X ⟶ X', KeepsIndices σ ∧ (∀ s, (σ.app s).functor.IsEquivalence) ∧
      ∀ s, (X.as.obj s).size = (X'.as.obj s).size := by
  let t : C ⟶ MonoidalCategoryStruct.tensorObj C Δ[0] := inclAt C (stdSimplex.obj₀Equiv.symm 0)
  let W : Diagram (MonoidalCategoryStruct.tensorObj C Δ[1]) (RexOp.{w} k) :=
    (Chains.eval 0 Z).comap (MonoidalCategoryStruct.whiskerRight t Δ[1])
  have hW₀ : W.comap ι₀ = X.as := congrArg (fun Z => (Chains.eval (l := ⦋0⦌) 0 Z).comap t) h₀
  have hW₁ : W.comap ι₁ = X'.as := congrArg (fun Z => (Chains.eval (l := ⦋0⦌) 0 Z).comap t) h₁
  obtain ⟨σ, hσ⟩ := exists_arrowDiagram_eq (W := curry W) (x := X) (y := X')
    (congrArg Diagrams.mk ((comap_ι₀_eq W).symm.trans hW₀))
    (congrArg Diagrams.mk ((comap_ι₁_eq W).symm.trans hW₁))
  have key (s : C _⦋0⦌) : (∀ i, ((σ.app s).index i).map Fin.val = some (i : ℕ)) ∧
      (σ.app s).functor.IsEquivalence ∧ (X.as.obj s).size = (X'.as.obj s).size := by
    have hs : W.map (prodEdge (.id s) edge₁) ≍ σ.app s :=
      congr_arg_heq (fun W : Diagram Δ[1] (Diagrams C (RexOp.{w} k)) => (W.map edge₁).app s) hσ
    have hE : (prodEdge (.id s) edge₁).map (MonoidalCategoryStruct.whiskerRight t Δ[1]) =
        prodEdge (.id (t.app _ s)) edge₁ :=
      Edge.ext (Prod.ext (SSet.σ_naturality_apply t 0 s) rfl)
    have hu : IsUnitCell (Z.map ((prodEdge (.id s) edge₁).map
        (MonoidalCategoryStruct.whiskerRight t Δ[1]))) := hE ▸ hZ (t.app _ s)
    exact isUnit_of_heq (congrArg (fun X => Diagram.obj X s) hW₀)
      (congrArg (fun X => Diagram.obj X s) hW₁) hs ⟨hu.index_eq, hu.isEquivalence, hu.size_eq⟩
  exact ⟨σ, fun s => (key s).1, fun s => (key s).2.1, fun s => (key s).2.2⟩

end Product

variable {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι) {i : T ⟶ Y}
  {K : Fin (1 + 1 + 1) → SimplexCategory}

include hι

/-- An edge between two points of a part of the space of algebras is a diagram over a cylinder, with
1-cells along the cylinder that are equivalences over identities. -/
theorem exists_diagram_of_edge {y y' : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌} (e : Edge y y') :
    ∃ Z : Diagram (MonoidalCategoryStruct.tensorObj (cellShape K) Δ[1])
        (Chains (RexOp.{w} k) (K 2)), Z.comap ι₀ = partDiagram ι i y ∧
      Z.comap ι₁ = partDiagram ι i y' ∧ ∀ x, IsUnitCell (Z.map (prodEdge (.id x) edge₁)) := by
  let G : Δ[1] ⟶ (Y.obj (1 : ℕ)).obj (op K) :=
    SSet.yonedaEquiv.symm e.edge ≫ (i.app (1 : ℕ)).app (op K)
  let V := levelValue (G ≫ (ι.app (1 : ℕ)).app (op K))
  let φ : MonoidalCategoryStruct.tensorObj (cellShape.{w + 2} K) Δ[1] ⟶
    duskinNerve (Chains (RexOp.{w} k) (K 2)) := (cellIncl K).hom ▷ Δ[1] ≫ V
  have hφ : Diagram.homEquiv (Diagram.homEquiv.symm φ) = φ := Equiv.apply_symm_apply _ _
  have hπ := RexOp.isSymmetricMonoidal_rowsProj k
  have he₀ : (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = y :=
    (congrArg ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) (by ext i; fin_cases i; rfl :
      stdSimplex.obj₀Equiv.symm 0 = stdSimplex.objEquiv.symm (SimplexCategory.δ 1))).trans e.src_eq
  have he₁ : (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = y' :=
    (congrArg ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) (by ext i; fin_cases i; rfl :
      stdSimplex.obj₀Equiv.symm 1 = stdSimplex.objEquiv.symm (SimplexCategory.δ 0))).trans e.tgt_eq
  have hV (t : (Δ[1] : SSet.{w + 2}) _⦋0⦌) : lift (𝟙 _) (SSet.const t) ≫ φ =
      (cellIncl K).hom ≫ partValue ι i ((SSet.yonedaEquiv.symm e.edge).app _ t) := by
    have h : lift (𝟙 (cellShape K)) (SSet.const t) ≫ (cellIncl K).hom ▷ Δ[1] =
        (cellIncl K).hom ≫ lift (𝟙 _) (SSet.const t) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · simp
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V) h).trans
      ((Category.assoc _ _ _).trans
        (congrArg ((cellIncl K).hom ≫ ·) (lift_const_comp_levelValue _ t))))
  refine ⟨Diagram.homEquiv.symm φ, ?_, ?_, fun x => ?_⟩
  · refine (homEquiv_symm_comp ι₀ φ).symm.trans (congrArg Diagram.homEquiv.symm ?_)
    exact (hV _).trans (congrArg (fun y => (cellIncl K).hom ≫ partValue ι i y) he₀)
  · refine (homEquiv_symm_comp ι₁ φ).symm.trans (congrArg Diagram.homEquiv.symm ?_)
    exact (hV _).trans (congrArg (fun y => (cellIncl K).hom ≫ partValue ι i y) he₁)
  · let x' := (cellIncl K).hom.app _ x
    let l := op ((dropFunctor (1 + 1) 1).obj K)
    have key {a b : Chains (RexOp.{w} k) (K 2)} (F : a ⟶ b)
        (hF : cellEdge F = V.app _ ((chainDomain 1 1 K).σ 0 x', stdSimplex.objMk₁ 1)) :
        IsUnitCell F := by
      refine ⟨?_, ?_⟩
      · rw [hF]
        exact isEquivalenceEdge_levelValue hπ hι G _ _
      · have h₀ : ((rexProj k).app l).app _ (cellEdge F) =
            ComposableArrows.mk₁ (baseMap (RexOp.proj k) (F.obj 0)) := rowsProj_app_cellEdge _ l F
        have h₁ := congrArg (fun ψ : chainDomain 1 1 K ⊗ Δ[1] ⟶ NFin.{w + 2} => ψ.app (op ⦋1⦌)
          ((chainDomain 1 1 K).σ 0 x', stdSimplex.objMk₁ 1)) (levelValue_comp_proj hπ hι G)
        have h₂ : (fst _ _ ≫ valueBase (1 : ℕ) _).app _ ((chainDomain.{w + 2} 1 1 K).σ 0 x') =
            NFin.{w + 2}.σ 0 ((fst _ _ ≫ valueBase (1 : ℕ) _).app _ x') :=
          SSet.σ_naturality_apply _ 0 x'
        have h₃ := congrArg (((rexProj k).app l).app _) hF
        exact eq_mk₁_id_of_eq_σ (h₀.symm.trans (h₃.trans (h₁.trans h₂)))
    have h₀ := congrArg (fun φ => φ.app (op ⦋1⦌) ((cellShape K).σ 0 x, stdSimplex.objMk₁ 1)) hφ
    have h₁ := congrArg (fun z => V.app _ (z, stdSimplex.objMk₁ 1))
      (SSet.σ_naturality_apply (cellIncl K).hom 0 x)
    exact key _ ((homEquiv_app_cylinder _ x).symm.trans (h₀.trans h₁))

end ComparisonTheorems.TCPresentation
