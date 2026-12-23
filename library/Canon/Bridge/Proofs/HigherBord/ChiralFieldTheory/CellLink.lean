import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.ChainVertex
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.MoritaCellConst
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit

/-!
# Cells in the image of the truncation are cells of constant chains

Collapsing the last index at the vertex `0` turns a point of a level of chains of algebras into
the constant chain at its algebra at that vertex, and fixes the image of the truncation.

## Main results

* `HigherCat.Bridge.collapseVertex`, `HigherCat.Bridge.algAmbient_map_collapseVertex`
* `HigherCat.Bridge.map_collapseVertex_truncation`
* `HigherCat.Bridge.algAmbient_map_algCell`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace InfinityCat

/-- Restriction along a constant map of the source gives the constant map at the value. -/
theorem pre_const_app {A B X : SSet.{u}} (v : A _⦋0⦌) (z : ((ihom A).obj X) _⦋0⦌) :
    ((MonoidalClosed.pre (SSet.const v : B ⟶ A)).app X).app _ z =
      InfinityCat.homVertexEquiv B X (SSet.const ((valueAtVertex v X).app _ z)) := by
  obtain ⟨F, rfl⟩ := (InfinityCat.homVertexEquiv A X).surjective z
  rw [evalVertex_app_homVertexEquiv]
  refine (ihomVertexEquiv B X).injective ?_
  rw [ihomVertexEquiv_pre,
    show ihomVertexEquiv A X (InfinityCat.homVertexEquiv A X F) = F from
      SSet.hom_ext (congrFun rfl),
    show ihomVertexEquiv B X (InfinityCat.homVertexEquiv B X (SSet.const (F.app _ v))) =
      SSet.const (F.app _ v) from SSet.hom_ext (congrFun rfl), SSet.const_comp]

end InfinityCat

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The endomorphism of a multi-index that collapses the last entry at its vertex `0`. -/
def collapseVertex (K : Fin (n + 1) → SimplexCategory) : K ⟶ K :=
  Fin.lastCases (motive := fun j => K j ⟶ K j)
    ((K (Fin.last n)).const (K (Fin.last n)) 0) fun _ => 𝟙 _

/-- It does nothing to the first entries. -/
theorem initFunctor_map_collapseVertex (K : Fin (n + 1) → SimplexCategory) :
    (initFunctor n).map (collapseVertex K) = 𝟙 ((initFunctor n).obj K) :=
  funext fun _ => Fin.lastCases_castSucc (motive := fun j => K j ⟶ K j) ..

/-- It is absorbed by forgetting the last entry. -/
theorem collapseVertex_collapseLast (K : Fin (n + 1) → SimplexCategory) :
    collapseVertex K ≫ (collapseLast n).app K = (collapseLast n).app K := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    have : Subsingleton (K (Fin.last n) ⟶
        ((initFunctor n ⋙ appendZeroFunctor n 1).obj K) (Fin.last n)) := by
      rw [Functor.comp_obj, appendZeroFunctor_obj_last]
      exact ⟨fun a b => SimplexCategory.isTerminalZero.hom_ext a b⟩
    exact this.elim _ _
  | cast j =>
    show Fin.lastCases (motive := fun j => K j ⟶ K j) _ _ j.castSucc ≫ _ = _
    rw [Fin.lastCases_castSucc]
    exact Category.id_comp _

/-- Collapsing the last entry gives the constant chain at the algebra at the vertex `0`. -/
theorem algAmbient_map_collapseVertex {C : SSet.{u}} (K : Fin (n + 1) → SimplexCategory)
    (z : (((algAmbient n).obj C).obj (op K)) _⦋0⦌) :
    (((algAmbient n).obj C).map (collapseVertex K).op).app _ z =
      algCell K (fst _ _ ≫ chainVertex z 0) := by
  rw [algCell_fst_comp]
  show (((ihom _).map ((MonoidalClosed.pre
      ((NDelta.overFunctor.{u} n).map ((initFunctor n).map (collapseVertex K)))).app C) ≫
    (MonoidalClosed.pre (stdSimplex.{u}.map (collapseVertex K (Fin.last n)))).app _).app _ z) = _
  rw [initFunctor_map_collapseVertex, CategoryTheory.Functor.map_id, MonoidalClosed.pre_id,
    NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have hc : stdSimplex.{u}.map (collapseVertex K (Fin.last n)) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin ((K (Fin.last n)).len + 1))) := by
    rw [show collapseVertex K (Fin.last n) = (K (Fin.last n)).const (K (Fin.last n)) 0 from
      Fin.lastCases_last (motive := fun j => K j ⟶ K j) ..]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      stdSimplex.ext _ _ fun _ => rfl
  rw [hc]
  refine (pre_const_app _ _).trans
    (congrArg (fun w => InfinityCat.homVertexEquiv _ _ (SSet.const w)) ?_)
  exact (Equiv.apply_symm_apply _ _).symm

/-- Collapsing the last entry fixes the image of the truncation. -/
theorem map_collapseVertex_truncation (X : NUpleSimplicialSpace.{u} (n + 1))
    (K : Fin (n + 1) → SimplexCategory)
    (w : (((NUpleSimplicialSpace.truncation n 1).obj X).obj (op ((initFunctor n).obj K))) _⦋0⦌) :
    (X.map (collapseVertex K).op).app _
        ((((NUpleSimplicialSpace.truncation.ι n).app X).app (op K)).app (op ⦋0⦌) w) =
      (((NUpleSimplicialSpace.truncation.ι n).app X).app (op K)).app (op ⦋0⦌) w := by
  show (X.map (collapseVertex K).op).app _ ((X.map ((collapseLast n).app K).op).app _ w) =
    (X.map ((collapseLast n).app K).op).app _ w
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (X.map_comp ((collapseLast n).app K).op (collapseVertex K).op) (op ⦋0⦌)) w).symm.trans ?_
  rw [← op_comp, collapseVertex_collapseLast]

/-- Composition with a map carries the point given by a chain to the point given by its
composite. -/
theorem algAmbient_map_algCell {E C : SSet.{u}} (φ : E ⟶ C) (K : Fin (n + 1) → SimplexCategory)
    (c : NDelta.over.{u} ((initFunctor n).obj K) ⊗
      SSet.stdSimplex.{u}.obj (K (Fin.last n)) ⟶ E) :
    (((algAmbient n).map φ).app (op K)).app (op ⦋0⦌) (algCell K c) = algCell K (c ≫ φ) := by
  have h0 : (((algAmbient n).map φ).app (op K)).app (op ⦋0⦌) (algCell K c) =
      homVertexEquiv _ _ (MonoidalClosed.curry c ≫
        (ihom (NDelta.over.{u} ((initFunctor n).obj K))).map φ) := rfl
  exact h0.trans (congrArg (homVertexEquiv _ _) (MonoidalClosed.curry_natural_right c φ).symm)

end HigherCat.Bridge
