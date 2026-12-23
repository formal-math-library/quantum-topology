/-
The maps of indices of the diagrams of points of spaces of algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.EdgeDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomDiagrams

/-!
# The indices of the diagrams of points

The diagram of a point of a space of algebras lies over the pointed finite sets of cells of the
simplices of its shape, so its 1-cells along the chains keep the indices.

## Main results

* `ComparisonTheorems.TCPresentation.toHom_partDiagram_comp`: the diagram of a point lies over the base.
* `ComparisonTheorems.TCPresentation.index_eq_of_toHom_comp`: the maps of indices.
-/

universe w u v

noncomputable section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits Bicategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge CobordismLow.DualLink Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k]

/-- The 1-cells of a diagram along a factor on which the sets of indices do not depend keep the
indices. -/
theorem index_eq_of_toHom_comp {C L : SSet.{w + 2}} {l : Fin 1 → SimplexCategory}
    {D : Diagram (MonoidalCategoryStruct.tensorObj C L) (Chains (RexOp.{w} k) (l 0))}
    {b : C ⟶ NFin.{w + 2}} (h : D.toHom ≫ (rowsProj (RexOp.proj k)).app (op l) = fst _ _ ≫ b)
    (s : C _⦋0⦌) {x y : L _⦋0⦌} (e : Edge x y) (j : Fin (D.obj (s, x)).as.size) :
    (((D.map (prodEdge (.id s) e)).obj 0).index j).map Fin.val = some (j : ℕ) := by
  have h' : ComposableArrows.mk₁ (baseMap (RexOp.proj k) ((D.map (prodEdge (.id s) e)).obj 0)) =
      NFin.σ 0 (b.app _ s) :=
    (rowsProj_app_cellEdge _ _ _).symm.trans
      ((congrArg (((rowsProj (RexOp.proj k)).app (op l)).app _) (toHom_app_edge D _)).symm.trans
        ((congrArg (fun φ => φ.app _ (prodEdge (.id s) e).edge) h).trans
          (σ_naturality_apply b 0 s)))
  exact map_val_eq_of_mk₁_eq (eq_mk₁_id_of_eq_σ h') rfl

variable {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι) {i : T ⟶ Y}
  {K : Fin (1 + 1 + 1) → SimplexCategory}

include hι

/-- The diagram of a point lies over the base. -/
theorem toHom_partDiagram_comp (y : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (partDiagram ι i y).toHom ≫ (rowsProj (RexOp.proj k)).app (op ((dropFunctor (1 + 1) 1).obj K)) =
      fst _ _ ≫ (NDelta.overFunctor.{w + 2} 1).map (firstIndex K).hom ≫ valueBase (1 : ℕ) _ := by
  let q := (rowsProj (RexOp.proj k)).app (op ((dropFunctor (1 + 1) 1).obj K))
  have hv : partValue ι i y ≫ q = fst _ _ ≫ valueBase (1 : ℕ) _ :=
    pointValue_comp_proj (RexOp.isSymmetricMonoidal_rowsProj k) hι
      (((i.app (1 : ℕ)).app (op K)).app _ y)
  refine (congrArg (· ≫ q)
      (Equiv.apply_symm_apply Diagram.homEquiv ((cellIncl K).hom ≫ partValue ι i y))).trans
        ((Category.assoc _ _ _).trans ((congrArg ((cellIncl K).hom ≫ ·) hv).trans ?_))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ valueBase (1 : ℕ) _)
    (CartesianMonoidalCategory.tensorHom_fst _ _)).trans (Category.assoc _ _ _))

end ComparisonTheorems.TCPresentation
