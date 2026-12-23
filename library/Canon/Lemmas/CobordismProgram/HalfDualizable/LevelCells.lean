import Canon.HigherCat.Adjoints
import Canon.Lemmas.CobordismProgram.TwoObjectsLevels

/-!
# The levels of a 2-uple simplicial space as its cells

For a 2-uple simplicial space the bisimplicial space of its levels is that of its 1-morphisms and
2-morphisms.

## Main definitions

* `CobordismProgram.pairLevelsCellsIso X`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismProgram

/-- The multi-index of the level `(a, b)` as that of a cell. -/
def cellIndexConsIso :
    cellIndexFunctor 1 2 ≅
      (CategoryTheory.Functor.prod (𝟭 SimplexCategory)
        (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory)) ⋙ consFunctor 1 :=
  NatIso.ofComponents (fun p => CategoryTheory.Pi.isoMk fun j => eqToIso (by
      revert j; exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    fun f => by
      funext j
      revert j
      exact Fin.forall_fin_two.2
        ⟨(Category.comp_id (obj := SimplexCategory) _).trans
          (Category.id_comp (obj := SimplexCategory) _).symm,
        (Category.comp_id (obj := SimplexCategory) _).trans
          (Category.id_comp (obj := SimplexCategory) _).symm⟩

/-- The levels are the cells of degree `1`. -/
def pairLevelsCellsIso (X : NUpleSimplicialSpace.{0} 2) : pairLevels X ≅ X.cells 1 :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents
      (fun b => X.mapIso (cellIndexConsIso.app (a.unop, b.unop)).op)
      (fun {b b'} g => by
        change X.map ((Functor.prod (𝟭 SimplexCategory)
            (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory) ⋙ consFunctor 1).map
              (Prod.mkHom (𝟙 a.unop) g.unop)).op ≫ X.map (cellIndexConsIso.hom.app _).op =
          X.map (cellIndexConsIso.hom.app _).op ≫
            X.map ((cellIndexFunctor 1 2).map (Prod.mkHom (𝟙 a.unop) g.unop)).op
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
          cellIndexConsIso.hom.naturality]))
    (fun {a a'} f => by
      refine NatTrans.ext (funext fun b => ?_)
      change X.map ((Functor.prod (𝟭 SimplexCategory)
          (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory) ⋙ consFunctor 1).map
            (Prod.mkHom f.unop (𝟙 b.unop))).op ≫ X.map (cellIndexConsIso.hom.app _).op =
        X.map (cellIndexConsIso.hom.app _).op ≫
          X.map ((cellIndexFunctor 1 2).map (Prod.mkHom f.unop (𝟙 b.unop))).op
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
        cellIndexConsIso.hom.naturality])

end CobordismProgram
