import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Lines
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisationBase

/-!
# The line of top cells in the total spaces of a family

A cell of a horizontal line is degenerated along the second direction to a square and restricted
to the triangle, so the line of top cells of a family maps to its total spaces.

## Main definitions

* `FusionFieldTheory.CosliceTwo.topLine`: the horizontal line of a target in its total space.
* `FusionFieldTheory.CosliceTwo.topTotal`: the line of top cells in the total spaces of a family.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index model)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The square of a simplex projected to the horizontal line. -/
def topHom (n : SimplexCategory) :
    Codiagonal.plane n ⟶ (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj n :=
  Codiagonal.entriesHom (k := Codiagonal.plane n)
    (k' := (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj n) (𝟙 n)
      (SimplexCategory.const n ⦋0⦌ 0)

/-- The projection to the horizontal line is natural. -/
theorem topHom_naturality {n n' : SimplexCategory} (θ : n ⟶ n') :
    (fun _ ↦ θ : Codiagonal.plane n ⟶ Codiagonal.plane n') ≫ topHom n' =
      topHom n ≫ (sliceFunctor (0 : Fin 2) (zeroIndex 2)).map θ :=
  Codiagonal.entries_ext ((Category.comp_id θ).trans (Category.id_comp θ).symm)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- **The horizontal line of a target in its total simplicial space**: squares degenerate in the
second direction, restricted to triangles. -/
def topLine (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    (C.obj (r : SegalGamma)).slice 0 (zeroIndex 2) ⟶ Codiagonal.total C r where
  app n := (C.obj (r : SegalGamma)).map (topHom n.unop).op ≫
    ((Codiagonal.ofSquares C).app (r : SegalGamma)).app (op (Codiagonal.lineFunctor.obj n.unop))
  naturality n n' θ := by
    let X := C.obj (r : SegalGamma)
    have h : X.map ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).map θ.unop).op ≫
        X.map (topHom n'.unop).op = X.map (topHom n.unop).op ≫
          ((Codiagonal.squares C).obj (r : SegalGamma)).map
            (Codiagonal.lineFunctor.map θ.unop).op := by
      refine ((X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op
        (topHom_naturality θ.unop).symm)).trans (X.map_comp (topHom n.unop).op
          (Quiver.Hom.op (fun _ ↦ θ.unop :
            Codiagonal.plane n'.unop ⟶ Codiagonal.plane n.unop))))).trans
              (congrArg (X.map (topHom n.unop).op ≫ ·) ?_)
      change _ = (C.map (𝟙 _)).app _ ≫ X.map _
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
      exact (Category.id_comp _).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (((Codiagonal.ofSquares C).app
        (r : SegalGamma)).naturality (Codiagonal.lineFunctor.map θ.unop).op)).trans
          (Category.assoc _ _ _).symm)))

/-- The horizontal line in the total spaces is natural in the target. -/
theorem topLine_naturality {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D)
    (r : ℕ) (n : SimplexCategory) :
    (α.app (r : SegalGamma)).app (op ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj n)) ≫
        (topLine D r).app (op n) =
      (topLine C r).app (op n) ≫ (Codiagonal.diagramMap α).app
        (Codiagonal.lineIndex r n) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((α.app (r : SegalGamma)).naturality (topHom n).op).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
  exact (congrArg (fun t ↦ (t.app (r : SegalGamma)).app (op (Codiagonal.lineFunctor.obj n)))
    (Codiagonal.ofSquares_map α)).symm

/-- **The line of top cells in the total spaces of a family.** -/
def topTotal (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : ℕ) :
    lineCells T (r : SegalGamma) 0 ⟶ ((familyObj T).obj (r : SegalGamma)).cells 1 where
  app n :=
    { app := fun m ↦ (topLine (T.obj n) r).app m
      naturality := fun m m' u ↦ by
        refine ((topLine (T.obj n) r).naturality u).trans
          (congrArg ((topLine (T.obj n) r).app m ≫ ·) ?_)
        refine Eq.trans ?_ (congrArg (· ≫ ((T ⋙ diagramFunctor).obj n).map
          (Codiagonal.lineMap r u.unop)) (NatTrans.congr_app ((T ⋙ diagramFunctor).map_id n)
            (Codiagonal.lineIndex r m.unop)).symm)
        exact (Category.id_comp _).symm }
  naturality n n' u := by
    refine NatTrans.ext (funext fun m ↦ ?_)
    refine (topLine_naturality (T.map u) r m.unop).trans
      (congrArg ((topLine (T.obj n) r).app m ≫ ·) ?_)
    refine Eq.trans ?_ (congrArg (((T ⋙ diagramFunctor).map u).app
      (Codiagonal.lineIndex r m.unop) ≫ ·)
        (((T ⋙ diagramFunctor).obj n').map_id (Codiagonal.lineIndex r m.unop))).symm
    exact (Category.comp_id _).symm

end FusionFieldTheory.CosliceTwo
