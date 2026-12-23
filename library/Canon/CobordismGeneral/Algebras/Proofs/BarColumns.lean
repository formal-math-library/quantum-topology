import Canon.CobordismGeneral.Algebras.Proofs.ColumnArrows
import Canon.CobordismGeneral.Algebras.Proofs.Nerve
import Canon.CobordismGeneral.Algebras.Proofs.VertexLift
import Canon.HigherCat.Adjoints
import Canon.HigherCat.Duals

/-!
# The columns of the bar construction of the nerve

The bisimplicial space of 1- and 2-morphisms of the bar construction of the nerve of a functor
`G` from Segal's category to simplicial categories has as its row at `[a]` the column of the
simplicial category of `G` at `⟨a⟩`.

## Main definitions and results

* `CobordismGeneral.Algebras.barColumns G`, `CobordismGeneral.Algebras.deloopingCellsIso G`.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismGeneral.Algebras

variable (G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{v, u})

/-- The columns of the values of `G`, as the rows of a bisimplicial space. -/
abbrev barColumns : SimplicialObject (SimplicialObject SSet.{max u v}) :=
  SegalGamma.ofSimplex ⋙ G ⋙ (Functor.whiskeringRight _ _ _).obj
    (isoNerveFunctor ⋙ (evaluation _ _).obj (op ⦋0⦌))

/-- The structure maps of the nerve in terms of restriction and of the classification diagrams. -/
theorem doubleNerve_map (S : SimplexCategoryᵒᵖ ⥤ Cat.{v, u})
    {k l : (Fin 2 → SimplexCategory)ᵒᵖ} (f : k ⟶ l) :
    (doubleNerve S).map f =
      (isoNerveMap (S.map (f.unop 0).op).toFunctor).app (op (k.unop 1)) ≫
        (isoNerve _).map (f.unop 1).op :=
  rfl

/-- An operator of the second direction acts on a row by restriction. -/
theorem deloopingCells_row_map (a : SimplexCategoryᵒᵖ) {b b' : SimplexCategoryᵒᵖ} (θ : b ⟶ b') :
    (((deloopingSpace (gammaDoubleNerve G)).cells 1).obj a).map θ =
      ((barColumns G).obj a).map θ := by
  simp only [deloopingSpace, deloopingSpaceFunctor, NUpleSimplicialSpace.cells, gammaDoubleNerve]
  dsimp
  rw [show ((unconsFunctor 2).map ((cellIndexFunctor 1 3).map (Prod.mkHom (𝟙 (unop a)) θ.unop))).1 =
    𝟙 (unop a) from rfl]
  erw [SegalGamma.ofSimplex.map_id, G.map_id, doubleNerveFunctor.map_id]
  refine (Category.id_comp _).trans ((doubleNerve_map _ _).trans ?_)
  erw [(isoNerve _).map_id]
  exact Category.comp_id _

/-- An operator of the first direction acts by the pointed map of labels. -/
theorem deloopingCells_map_app {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (b : SimplexCategoryᵒᵖ) :
    (((deloopingSpace (gammaDoubleNerve G)).cells 1).map θ).app b =
      ((barColumns G).map θ).app b := by
  simp only [deloopingSpace, deloopingSpaceFunctor, NUpleSimplicialSpace.cells, gammaDoubleNerve]
  dsimp
  erw [doubleNerve_map, CategoryTheory.Functor.map_id]
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.comp_id _)
  erw [(isoNerve _).map_id]
  exact Category.comp_id _

/-- The 1- and 2-morphisms of the bar construction of the nerve are the columns. -/
def deloopingCellsIso :
    (deloopingSpace (gammaDoubleNerve G)).cells 1 ≅ barColumns G :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun _ => Iso.refl _) fun θ => by
      exact (Category.comp_id _).trans
        ((deloopingCells_row_map G a θ).trans (Category.id_comp _).symm))
    fun θ => NatTrans.ext (funext fun b => (Category.comp_id _).trans
      ((deloopingCells_map_app G θ b).trans (Category.id_comp _).symm))

end CobordismGeneral.Algebras
