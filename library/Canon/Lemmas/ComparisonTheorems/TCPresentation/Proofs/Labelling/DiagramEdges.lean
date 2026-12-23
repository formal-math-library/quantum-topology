/-
Edges of spaces of algebras from diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.CellDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.PointEdges
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.EquivalentAlgebras

/-!
# Edges of spaces of algebras from diagrams

A diagram over a cylinder whose 1-cells along the cylinder are equivalences over identities is the
diagram of an edge of a space of algebras.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.IsUnitCell`: an equivalence over an identity.
* `ComparisonTheorems.TCPresentation.exists_edge_of_diagram`: the edge, constant on the faces where the
  diagram is constant along the cylinder.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits Bicategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge CobordismLow.DualLink Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {l : SimplexCategory}

/-- An edge over an identity lies over the degenerate edge at its start. -/
theorem app_eq_σ_of_eq_id {V : SSet.{u}} {D : Type u} [Category.{0} D] {p : V ⟶ nerve D}
    {e : V _⦋1⦌} {X : D} (h : p.app _ e = ComposableArrows.mk₁ (𝟙 X)) :
    p.app _ e = (nerve D).σ 0 (p.app _ (V.δ 1 e)) := by
  have h' : ComposableArrows.mk₁ (𝟙 X) = (nerve D).σ 0 (ComposableArrows.mk₀ X) :=
    (nerve.σ₀_mk₀_eq X).symm
  have h₁ : p.app _ (V.δ 1 e) = ComposableArrows.mk₀ X := by
    refine (SSet.δ_naturality_apply p 1 e).trans ((congrArg _ (h.trans h')).trans ?_)
    exact SSet.δ_comp_σ_succ_apply (S := nerve D) (i := 0) _
  rw [h₁, h, h']

/-- The start of an edge of a cylinder. -/
theorem δ_cylinder {C V : SSet.{u}} (h : C ⊗ Δ[1] ⟶ V) (x : C _⦋0⦌) :
    V.δ 1 (h.app _ (C.σ 0 x, stdSimplex.objMk₁ 1)) = (ι₀ ≫ h).app _ x := by
  refine (SSet.δ_naturality_apply h 1 _).symm.trans (congrArg (h.app _) (Prod.ext ?_ ?_))
  · exact SSet.δ_comp_σ_succ_apply (S := C) (i := 0) x
  · ext i
    fin_cases i
    rfl

/-- A 1-cell between chains is an equivalence over an identity. -/
def IsUnitCell {a b : Chains (RexOp.{w} k) l} (f : a ⟶ b) : Prop :=
  IsEquivalenceEdge_o (Edge.mk' (X := duskinNerve (Chains (RexOp.{w} k) l)) (cellEdge f)) ∧
    ComposableArrows.mk₁ (baseMap (RexOp.proj k) (f.obj 0)) =
      ComposableArrows.mk₁ (𝟙 ((RexOp.proj k).obj a.as).as)

/-- The value of a map to the Duskin nerve on the edge of a cylinder at a vertex. -/
theorem homEquiv_app_cylinder {B : Type v} [Bicategory.{w, w'} B] {C : SSet.{max v w w'}}
    (Z : Diagram (MonoidalCategoryStruct.tensorObj C Δ[1]) B) (x : C _⦋0⦌) :
    (Diagram.homEquiv Z).app _ (C.σ 0 x, stdSimplex.objMk₁ 1) =
      cellEdge (Z.map (prodEdge (.id x) edge₁)) := by
  have hE : (prodEdge (.id x) edge₁).edge = (C.σ 0 x, stdSimplex.objMk₁ 1) :=
    Prod.ext rfl (by ext i; fin_cases i <;> rfl)
  exact (congrArg ((Diagram.homEquiv Z).app _) hE.symm).trans
    (toHom_app_edge Z (prodEdge (.id x) edge₁))

variable {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι) {i : T ⟶ Y}
  (hi : ∀ K, IsComponentInclusion ((i.app (1 : ℕ)).app K))
  {K : Fin (1 + 1 + 1) → SimplexCategory}

/-- The diagram of the values of a point of a part of the space of algebras. -/
abbrev partDiagram (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1) (i : T ⟶ Y)
    (y : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌) : Diagram (cellShape K) (Chains (RexOp.{w} k) (K 2)) :=
  cellDiagram (((i ≫ ι).app (1 : ℕ)).app (op K) |>.app _ y)

include hι hi

/-- A diagram over a cylinder with trivial 1-cells is an edge between the points at its ends. -/
theorem exists_edge_of_diagram {y y' : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {Z : Diagram (MonoidalCategoryStruct.tensorObj (cellShape K) Δ[1]) (Chains (RexOp.{w} k) (K 2))}
    (h₀ : Z.comap ι₀ = partDiagram ι i y) (h₁ : Z.comap ι₁ = partDiagram ι i y')
    (hZ : ∀ x, IsUnitCell (Z.map (prodEdge (.id x) edge₁))) :
    ∃ e : Edge y y', ∀ {K' : Fin (1 + 1 + 1) → SimplexCategory} (w : K' ⟶ K) [IsIso (w 2)]
        (Z' : Diagram (cellShape K') (Chains (RexOp.{w} k) (K 2))),
        ((T.obj (1 : ℕ)).map w.op).app _ y = ((T.obj (1 : ℕ)).map w.op).app _ y' →
          Z.comap (cellShapeMap w ▷ Δ[1]) = Z'.comap (fst _ _) →
            SSet.yonedaEquiv.symm e.edge ≫ (T.obj (1 : ℕ)).map w.op =
              SSet.const (((T.obj (1 : ℕ)).map w.op).app _ y) := by
  let e := cellIncl.{w + 2} K
  let h : chainDomain 1 1 K ⊗ Δ[1] ⟶ duskinNerve (Chains (RexOp.{w} k) (K 2)) :=
    e.inv ▷ Δ[1] ≫ Diagram.homEquiv Z
  have hy : ∀ y, e.inv ≫ Diagram.homEquiv (partDiagram ι i y) = partValue ι i (K := K) y :=
    fun y => (congrArg (e.inv ≫ ·) (Equiv.apply_symm_apply _ _)).trans (e.inv_hom_id_assoc _)
  have h₀' : ι₀ ≫ h = partValue ι i y :=
    Eq.trans (congrArg (e.inv ≫ ·) (homEquiv_comap ι₀ Z).symm)
      ((congrArg (fun X => e.inv ≫ Diagram.homEquiv X) h₀).trans (hy y))
  have h₁' : ι₁ ≫ h = partValue ι i y' :=
    Eq.trans (congrArg (e.inv ≫ ·) (homEquiv_comap ι₁ Z).symm)
      ((congrArg (fun X => e.inv ≫ Diagram.homEquiv X) h₁).trans (hy y'))
  have hx : ∀ x : (chainDomain 1 1 K) _⦋0⦌, h.app _ ((chainDomain 1 1 K).σ 0 x,
      stdSimplex.objMk₁ 1) = cellEdge (Z.map (prodEdge (.id (e.inv.app _ x)) edge₁)) := fun x =>
    (congrArg (fun z => (Diagram.homEquiv Z).app _ (z, stdSimplex.objMk₁ 1))
      (SSet.σ_naturality_apply e.inv 0 x)).trans (homEquiv_app_cylinder Z _)
  obtain ⟨e', he'⟩ := exists_edge_of_homotopy (RexOp.isSymmetricMonoidal_rowsProj k) hι hi h₀' h₁'
    (fun x => ((app_eq_σ_of_eq_id ((congrArg _ (hx x)).trans
      ((rowsProj_app_cellEdge _ _ _).trans (hZ _).2))).trans
        (congrArg (fun v => NFin.σ 0 ((rowsProj (RexOp.proj k)).app _ |>.app _ v))
          ((δ_cylinder h x).trans (congrArg (fun φ => φ.app _ x) h₀')))))
    fun x => by
      have := (hZ (e.inv.app _ x)).1
      rw [← hx x] at this
      exact this
  refine ⟨e', fun {K'} w _ Z' hw hZ' => ?_⟩
  have hw' : IsIso ((dropFunctor (1 + 1) 1).map w) :=
    (isIso_pi_iff _).2 fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact inferInstanceAs (IsIso (w 2))
  have hc : chainDomainMap w ≫ e.inv = (cellIncl K').inv ≫ cellShapeMap w :=
    (Iso.comp_inv_eq _).2 ((Iso.eq_inv_comp _).2 (cellIncl_naturality w) |>.trans
      (Category.assoc _ _ _).symm)
  refine he' w ((cellIncl K').inv ≫ Diagram.homEquiv Z') hw ?_
  have h₂ : chainDomainMap w ▷ Δ[1] ≫ e.inv ▷ Δ[1] =
      (cellIncl K').inv ▷ Δ[1] ≫ cellShapeMap w ▷ Δ[1] :=
    (MonoidalCategory.comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ Δ[1]) hc).trans
      (MonoidalCategory.comp_whiskerRight _ _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Diagram.homEquiv Z) h₂).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·) ((homEquiv_comap _ _).symm.trans ((congrArg _ hZ').trans
    (homEquiv_comap _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Diagram.homEquiv Z')
    (whiskerRight_fst _ _)).trans (Category.assoc _ _ _))

end ComparisonTheorems.TCPresentation
