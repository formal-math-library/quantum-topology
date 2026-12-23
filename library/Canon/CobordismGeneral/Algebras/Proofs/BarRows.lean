import Canon.CobordismGeneral.Algebras.Proofs.NamedReflection
import Canon.HigherCat.DualizableObject
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# The rows of the bar construction

The bisimplicial space of 1- and 2-morphisms of the bar construction of a `Γ`-object of
`(n + 1)`-uple simplicial spaces has as its row at `[a]` the simplicial space of the levels
`(m, 0, …, 0)` of the value at `⟨a⟩`, naturally in the `Γ`-object.  A map that is a weak
equivalence on the spaces of arrows reflects the arrows of these rows.

## Main definitions and results

* `CobordismGeneral.Algebras.barRows C`, `CobordismGeneral.Algebras.barRowsIso C`.
* `CobordismGeneral.Algebras.reflectsArrows_zeroSliceFunctor_map`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace CobordismGeneral.Algebras

variable {n : ℕ}

/-- The simplicial space of the levels `(m, 0, …, 0)`, as a functor. -/
abbrev zeroSliceFunctor (n : ℕ) :
    NUpleSimplicialSpace.{u} (n + 1) ⥤ SimplicialObject SSet.{u} :=
  splitFirst n ⋙ (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op (zeroIndex n)))

/-- The multi-index of a level of the bar construction, without its first entry. -/
abbrev barTail (n : ℕ) : SimplexCategory × SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory) :=
  cellIndexFunctor 1 (n + 2) ⋙
    Functor.pi' fun j : Fin (n + 1) => Pi.eval (fun _ : Fin (n + 2) => SimplexCategory) j.succ

/-- The same as the index of a level `(b, 0, …, 0)`. -/
def barTailIso (n : ℕ) :
    barTail n ≅ CategoryTheory.Prod.snd _ _ ⋙
      CategoryTheory.Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n :=
  eqToIso (Functor.pi_ext _ _ fun j => by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rfl)

/-- The simplicial spaces of the values over the simplex category. -/
abbrev barRows (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  SegalGamma.ofSimplex ⋙ C ⋙ zeroSliceFunctor n

/-- The map of rows of a map of `Γ`-objects. -/
abbrev barRowsMap {C D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (F : C ⟶ D) :
    barRows C ⟶ barRows D :=
  Functor.whiskerLeft SegalGamma.ofSimplex (Functor.whiskerRight F (zeroSliceFunctor n))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))

/-- The 1- and 2-morphisms of the bar construction are the rows. -/
def barRowsIso : (deloopingSpace C).cells 1 ≅ barRows C :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents
      (fun b => ((C.obj (SegalGamma.ofSimplex.obj a)).mapIso
        (((barTailIso n).app (a.unop, b.unop)).op)).symm)
      (by
        intro b b' g
        change (((C.map (SegalGamma.ofSimplex.map (𝟙 a))).app _) ≫
            (C.obj (SegalGamma.ofSimplex.obj a)).map
              ((barTail n).map (Prod.mkHom (𝟙 a.unop) g.unop)).op) ≫
            (C.obj (SegalGamma.ofSimplex.obj a)).map
              (((barTailIso n).app (a.unop, b'.unop)).inv).op =
          (C.obj (SegalGamma.ofSimplex.obj a)).map
              (((barTailIso n).app (a.unop, b.unop)).inv).op ≫
            (C.obj (SegalGamma.ofSimplex.obj a)).map
              ((Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n).map g.unop).op
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
        exact congrArg (fun t => (C.obj (SegalGamma.ofSimplex.obj a)).map t.op)
          ((barTailIso n).inv.naturality (Prod.mkHom (𝟙 a.unop) g.unop)).symm))
    (by
      intro a a' f
      refine NatTrans.ext (funext fun b => ?_)
      change (((C.map (SegalGamma.ofSimplex.map f)).app _) ≫
          (C.obj (SegalGamma.ofSimplex.obj a')).map
            ((barTail n).map (Prod.mkHom f.unop (𝟙 b.unop))).op) ≫
          (C.obj (SegalGamma.ofSimplex.obj a')).map
            (((barTailIso n).app (a'.unop, b.unop)).inv).op =
        (C.obj (SegalGamma.ofSimplex.obj a)).map (((barTailIso n).app (a.unop, b.unop)).inv).op ≫
          (C.map (SegalGamma.ofSimplex.map f)).app _
      rw [Category.assoc, ← Functor.map_comp, ← op_comp, ← NatTrans.naturality]
      refine congrArg (fun t => (C.obj (SegalGamma.ofSimplex.obj a)).map (Quiver.Hom.op t) ≫
        (C.map (SegalGamma.ofSimplex.map f)).app _) ?_
      refine ((barTailIso n).inv.naturality (Prod.mkHom f.unop (𝟙 b.unop))).symm.trans ?_
      exact (congrArg (· ≫ _) ((Prod.sectL SimplexCategory (zeroIndex n) ⋙
        consFunctor n).map_id _)).trans (Category.id_comp _))

/-- The identification sends the 1-morphism of an object to its point. -/
theorem barRowsIso_deloopingArrow (x : (C.obj (1 : ℕ)).Obj) :
    (((barRowsIso C).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (deloopingArrow C x) = (C.obj (1 : ℕ)).objZero x :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (((C.obj (1 : ℕ)).map_comp (toZero ((barTail n).obj (⦋1⦌, ⦋0⦌))).op
      ((barTailIso n).app (⦋1⦌, ⦋0⦌)).inv.op).symm.trans
      (congrArg (fun t => (C.obj (1 : ℕ)).map t)
        (congrArg Quiver.Hom.op (hom_zeroIndex_ext _ _))))

variable {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The point of an image is the image of the point. -/
theorem zeroSliceFunctor_map_objZero (f : X ⟶ Y) (x : X.Obj) :
    (((zeroSliceFunctor n).map f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) =
      Y.objZero (objMap f x) :=
  (objZero_objMap f x).symm

/-- A map of fold Segal spaces that is a weak equivalence on the spaces of arrows reflects the
arrows of the levels `(m, 0, …, 0)`. -/
theorem reflectsArrows_zeroSliceFunctor_map (f : X ⟶ Y) (hX : IsNFoldSegal X)
    (hY : IsNFoldSegal Y)
    (h : ∀ x y, IsWeakEquivalence ((homSpaceMap f x y).app (op (zeroIndex n)))) :
    ReflectsArrows ((zeroSliceFunctor n).map f) :=
  .of_isSegalSpace hX.isSegalSpace_zeroSlice hY.isSegalSpace_zeroSlice fun p q => by
    obtain ⟨x, rfl⟩ := objZero_surjective X p
    obtain ⟨y, rfl⟩ := objZero_surjective X q
    exact (isWeakEquivalence_mapSpace_map_of_homSpaceMap f x y (h x y)).bijective_mapπ₀

end CobordismGeneral.Algebras
