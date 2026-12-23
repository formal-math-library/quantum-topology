import Canon.CobordismLow.DimensionOne.Proofs.Power.EdgeTransformation
import Canon.CobordismLow.DimensionOne.Proofs.Power.MonoidalTransformation
import Canon.CobordismLow.DimensionOne.Proofs.Power.Simplices

/-!
# Families of edges at dualizable objects

A family of edges between symmetric monoidal Segal spaces, natural in the index, gives a monoidal
transformation between the maps at its two ends.  A monoidal transformation is invertible at
objects with duals, so the edge of the family at a dualizable object is invertible.

## Main definitions and results

* `CobordismLow.Powers.EdgeFamily`: the families of edges.
* `CobordismLow.Powers.EdgeFamily.isInvertibleEdge_of_isDualizable`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismLow.Powers

open Canon Canon.GammaSpace HigherCat.Bridge
open DimensionOne (lineIndex fromCore familyEdge familyEnd endsTransformation)

/-- A family of edges from `Y` to `X`: for every index and simplex of the interval on its only
coordinate a map of the values, natural in the index. -/
structure EdgeFamily (Y X : GammaSpace.{0} 1) where
  /-- The map at an index and a simplex of the interval. -/
  app (p : SegalGamma × (MultiSimplex 1)ᵒᵖ) : (p.2.unop 0 ⟶ ⦋1⦌) → (Y.obj p ⟶ X.obj p)
  /-- The maps are natural in the index. -/
  map_comp_app {p p' : SegalGamma × (MultiSimplex 1)ᵒᵖ} (u : p ⟶ p') (θ : p.2.unop 0 ⟶ ⦋1⦌) :
    Y.map u ≫ app p' (u.2.unop 0 ≫ θ) = app p θ ≫ X.map u

namespace EdgeFamily

variable {Y X : GammaSpace.{0} 1} (h : EdgeFamily Y X)

/-- An end of a family, as a map of diagrams. -/
noncomputable def endMap (i : Fin 2) : Y ⟶ X where
  app p := h.app p (SimplexCategory.const _ ⦋1⦌ i)
  naturality p _ u := h.map_comp_app u (SimplexCategory.const (p.2.unop 0) ⦋1⦌ i)

/-- The family at a finite pointed set. -/
noncomputable def simplices (m : SegalGamma) (a : SimplexCategory) (θ : a ⟶ ⦋1⦌) :
    (Y.segalSpaces.obj m).obj (op a) ⟶ (X.segalSpaces.obj m).obj (op a) :=
  h.app (m, op (lineIndex a)) θ

/-- The family at a finite pointed set is natural in the simplices. -/
theorem map_comp_simplices (m : SegalGamma) {a b : SimplexCategory} (g : a ⟶ b)
    (θ : b ⟶ ⦋1⦌) :
    (Y.segalSpaces.obj m).map g.op ≫ h.simplices m a (g ≫ θ) =
      h.simplices m b θ ≫ (X.segalSpaces.obj m).map g.op :=
  h.map_comp_app (p := (m, op (lineIndex b))) (p' := (m, op (lineIndex a)))
    (𝟙 m, ((MultiSimplicialSpace.directionFunctor 0 fun _ => ⦋0⦌).map g).op) θ

/-- The family commutes with maps of finite pointed sets. -/
theorem segalSpaces_map_comp_simplices {m m' : SegalGamma} (f : m ⟶ m') (a : SimplexCategory)
    (θ : a ⟶ ⦋1⦌) :
    (Y.segalSpaces.map f).app (op a) ≫ h.simplices m' a θ =
      h.simplices m a θ ≫ (X.segalSpaces.map f).app (op a) :=
  (congrArg (_ ≫ h.app _ ·) (Category.id_comp θ).symm).trans
    (h.map_comp_app (p := (m, op (lineIndex a))) (p' := (m', op (lineIndex a))) (f, 𝟙 _) θ)

variable (hX : X.IsSymmetricMonoidalNFoldSegalSpace) (hY : Y.IsSymmetricMonoidalNFoldSegalSpace)

/-- An end, as a map of diagrams of homotopy categories. -/
noncomputable abbrev endHoMap (i : Fin 2) :
    (Y.homotopyGammaCategory hY).diagram ⟶ (X.homotopyGammaCategory hX).diagram :=
  homotopyGammaMap (h.endMap i)

/-- The family gives a natural transformation between the ends at every finite pointed set. -/
noncomputable def transformation (m : ℕ) :
    GammaCategory.levelMap (h.endHoMap hX hY 0) m ⟶
      GammaCategory.levelMap (h.endHoMap hX hY 1) m :=
  endsTransformation (hX := hX.isSegalSpace_segalSpaces (SegalGamma.mk m))
    (hY := hY.isSegalSpace_segalSpaces (SegalGamma.mk m))
    (h.simplices (SegalGamma.mk m)) (h.map_comp_simplices _)

/-- The transformation at `⟨1⟩`. -/
noncomputable def transformation₁ :
    GammaCategory.underlyingMap (h.endHoMap hX hY 0) ⟶
      GammaCategory.underlyingMap (h.endHoMap hX hY 1) :=
  h.transformation hX hY 1

/-- The transformations are compatible with the maps to `⟨1⟩`. -/
theorem pr_map_transformation {m : ℕ} (a : SegalGamma.mk m ⟶ SegalGamma.mk 1)
    (w : (Y.homotopyGammaCategory hY).Level m) :
    ((X.homotopyGammaCategory hX).pr a).map ((h.transformation hX hY m).app w) ≫
        (GammaCategory.mapCmp (h.endHoMap hX hY 1) a w).hom =
      (GammaCategory.mapCmp (h.endHoMap hX hY 0) a w).hom ≫
        (h.transformation₁ hX hY).app (((Y.homotopyGammaCategory hY).pr a).obj w) := by
  obtain ⟨p, q, e⟩ := DimensionOne.endsTransformation_natural (h.simplices (SegalGamma.mk m))
    (h.map_comp_simplices _) (hX := hX.isSegalSpace_segalSpaces _)
    (hX' := hX.isSegalSpace_segalSpaces _) (hY' := hY.isSegalSpace_segalSpaces _)
    (h.map_comp_simplices _) (X.segalSpaces.map a) (Y.segalSpaces.map a)
    (fun b θ => h.segalSpaces_map_comp_simplices a b θ) w
  refine (congrArg (· ≫ _) e).trans ?_
  have key : ∀ {x y z z' : (X.homotopyGammaCategory hX).Underlying} (p : x = y) (f : y ⟶ z)
      (q : z = z') (r : z' = z) (p' : x = y),
      (eqToHom p ≫ f ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ f := by
    intro x y z z' p f q r p'
    subst p q
    simp
  exact key p _ q (Functor.congr_obj (GammaCategory.levelMap_comp_pr (h.endHoMap hX hY 1) a) w)
    (Functor.congr_obj (GammaCategory.levelMap_comp_pr (h.endHoMap hX hY 0) a) w)

include hX in
/-- The edge of a family at a dualizable object is invertible. -/
theorem isInvertibleEdge_of_isDualizable {x : ((ofGammaSpace Y).obj (1 : ℕ)).Obj}
    (hx : IsDualizable (isSymmetricMonoidal_ofGammaSpace hY) x) :
    (X.segalSpaces.obj (SegalGamma.mk 1)).IsInvertibleEdge
      (familyEdge (h.simplices (SegalGamma.mk 1))
        ((fromCore Y (SegalGamma.mk 1) ⦋0⦌).app (op ⦋0⦌) x)) := by
  obtain ⟨d⟩ := DimensionOne.nonempty_hasRightDual_toOtherHo hY hx
  have := d.exact
  have : NatTrans.IsMonoidal (h.transformation₁ hX hY) :=
    DimensionOne.isMonoidal_of_levelwise _ _ fun a w => h.pr_map_transformation hX hY a w
  rw [← DimensionOne.toOtherHo_obj_pt hY x]
  exact DimensionOne.isInvertibleEdge_of_isIso_edgeHom (hX := hX.isSegalSpace_segalSpaces _) _
    (DimensionOne.familyEnd_app_eq _ (h.map_comp_simplices _) 0 _)
    (DimensionOne.familyEnd_app_eq _ (h.map_comp_simplices _) 1 _)
    (NatTrans.IsMonoidal.isIso_app_of_exactPairing (h.transformation₁ hX hY) _ d.rightDual)

end EdgeFamily

end CobordismLow.Powers
