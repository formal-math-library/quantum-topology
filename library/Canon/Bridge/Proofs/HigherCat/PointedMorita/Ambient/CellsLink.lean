import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.TrailingNatural
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalNatural

/-!
# The cells at trailing directions of length zero

The cells of degree `j < k` of composite algebras in `k + r` directions only see indices with the
last `r` of them of length zero, so they are those of composite algebras in `k` directions of the
algebras of the trailing shape, naturally in finite pointed sets and in the ambient.

## Main definitions

* `HigherCat.Bridge.trailingCellsIso`

## Main results

* `HigherCat.Bridge.trailingCellsIso_naturality`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex GammaSpace)

namespace HigherCat.Bridge

variable {j k N N' : ℕ}

/-- The indices of the cells of a degree below `k` have trailing zeros from the direction `k`. -/
theorem cellIndexFunctor_comp_trailingIndex (r : ℕ) (hj : j < k) :
    cellIndexFunctor j (k + 1) ⋙ MultiSimplex.trailingIndex k r =
      cellIndexFunctor j (k + r + 1) := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine Fin.lastCases ?_ (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
  · rw [Functor.assoc, MultiSimplex.trailingIndex_eval_last]
    simp only [cellIndexFunctor, Functor.pi'_eval, Fin.val_last]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  · rw [Functor.assoc, MultiSimplex.trailingIndex_eval_castAdd]
    simp only [cellIndexFunctor, Functor.pi'_eval, Fin.val_castSucc, Fin.val_castAdd]
  · rw [Functor.assoc, MultiSimplex.trailingIndex_eval_natAdd]
    simp only [cellIndexFunctor, Functor.pi'_eval, Fin.val_castSucc, Fin.val_natAdd]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rfl

/-- The cells of a `Γ`-space at reindexed indices are its cells where the indices of the cells
correspond. -/
noncomputable def reindexCellsIso (T : MultiSimplex N ⥤ MultiSimplex N')
    (e : cellIndexFunctor j N ⋙ T = cellIndexFunctor j N') (A : GammaSpace.{u} N') :
    ofGammaSpace ((𝟭 Canon.SegalGamma).prod T.op ⋙ A) ⋙ cellsFunctor j N ≅
      ofGammaSpace A ⋙ cellsFunctor j N' :=
  NatIso.ofComponents
    (fun m => Functor.curry.mapIso (Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight (NatIso.op (eqToIso e.symm)) (A.levels.obj (toCanonGamma.obj m)))))
    fun {m m'} f => by
      refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
      let v := (cellIndexFunctor j N).obj (a.unop, b.unop)
      let η : op (T.obj v) ⟶ op ((cellIndexFunctor j N').obj (a.unop, b.unop)) :=
        ((eqToIso e.symm).hom.app (a.unop, b.unop)).op
      show A.map (Prod.mkHom (toCanonGamma.map f) (T.op.map (𝟙 (op v)))) ≫
          A.map (Prod.mkHom (𝟙 _) η) =
        A.map (Prod.mkHom (𝟙 _) η) ≫ A.map (Prod.mkHom (toCanonGamma.map f) (𝟙 _))
      rw [← A.map_comp, ← A.map_comp]
      exact congrArg A.map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((congrArg (· ≫ η) (T.op.map_id _)).trans ((Category.id_comp η).trans
          (Category.comp_id η).symm)))

/-- Reindexing cells commutes with maps of `Γ`-spaces. -/
theorem reindexCellsIso_naturality (T : MultiSimplex N ⥤ MultiSimplex N')
    (e : cellIndexFunctor j N ⋙ T = cellIndexFunctor j N') {A B : GammaSpace.{u} N'}
    (g : A ⟶ B) :
    gammaCellsMap j (Functor.whiskerLeft ((𝟭 Canon.SegalGamma).prod T.op) g) ≫
        (reindexCellsIso T e B).hom =
      (reindexCellsIso T e A).hom ≫ gammaCellsMap j g :=
  NatTrans.ext (funext fun m => NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
    ((Functor.curry.map g).app (toCanonGamma.obj m)).naturality
      ((eqToIso e.symm).hom.app (a.unop, b.unop)).op |>.symm)))

/-- The maps of cells of composable maps of `Γ`-spaces compose. -/
theorem gammaCellsMap_comp {A B C : GammaSpace.{u} N} (g : A ⟶ B) (g' : B ⟶ C) :
    gammaCellsMap j (g ≫ g') = gammaCellsMap j g ≫ gammaCellsMap j g' :=
  rfl

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) (k) (r : ℕ) (hk : 1 ≤ k)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (hj : j < k)

/-- The cells of degree `j < k` of composite algebras in `k + r` directions are those of
composite algebras in `k` directions of the algebras of the trailing shape. -/
noncomputable def trailingCellsIso :
    moritaCells (S.shapeAlgebras (Canon.SymmetricMonoidalQuasicategory.trailingShape r)) k j ≅
      moritaCells S (k + r) j :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft toCanonGamma
      (Functor.curry.mapIso (S.trailingLink k r hk hgood))) _ ≪≫
    reindexCellsIso _ (cellIndexFunctor_comp_trailingIndex r hj) _

variable {S}

open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap ambientShapeMap trailingShape
  isMoritaFamily_push_ambientShapeMap trailingLink_naturality)

/-- The cells at trailing zeros are natural in maps of ambient diagrams, such as restriction along
a map of shapes. -/
theorem trailingCellsIso_naturality {S' : Canon.SymmetricMonoidalQuasicategory.{u}}
    (β : S.diagram ⟶ S'.diagram)
    (hgood' : Canon.HasGoodEnRelativeTensorProducts (S'.underlyingEn 1))
    (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : MultiSimplex (k + r + 1)⦄ ⦃q : SimplexCategory⦄
      (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram (k + r)).obj p)),
        Canon.IsMoritaFamily (S.gridDiagram (k + r)) s →
          Canon.IsMoritaFamily (S'.gridDiagram (k + r))
            (s.push ((gridDiagramMap S S' β (k + r)).app p))) :
    gammaCellsMap j (Canon.moritaSpaceMap
        (gridDiagramMap (S.shapeAlgebras _) (S'.shapeAlgebras _)
          (ambientShapeMap β (trailingShape r)) k)
        (isMoritaFamily_push_ambientShapeMap β k r hk hgood hgood' h)) ≫
        (trailingCellsIso k S' r hk hgood' hj).hom =
      (trailingCellsIso k S r hk hgood hj).hom ≫
        gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' β (k + r)) h) := by
  have e := ((gammaCellsMap_comp (j := j) _ _).symm.trans (congrArg (gammaCellsMap j)
    (trailingLink_naturality β k r hk hgood hgood' h))).trans (gammaCellsMap_comp _ _)
  refine (Category.assoc (gammaCellsMap j _) (gammaCellsMap j (S'.trailingLink k r hk hgood').hom)
    (reindexCellsIso _ (cellIndexFunctor_comp_trailingIndex r hj)
      (S'.moritaGamma (k + r))).hom).symm.trans ?_
  refine (congrArg (· ≫ (reindexCellsIso _ (cellIndexFunctor_comp_trailingIndex r hj)
    (S'.moritaGamma (k + r))).hom) e).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·)
    (reindexCellsIso_naturality _ _ _)) (Category.assoc _ _ _).symm)

end HigherCat.Bridge
