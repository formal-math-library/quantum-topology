import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerComplete
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.AdjunctionOver
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.PowerAdjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectivelyFibrantLines

/-!
# The adjunctions of columns

An adjunction over a base with two indices restricts at every first index to an adjunction of
columns, naturally in that index and compatibly with the projections to the base.

## Main definitions

* `HigherFusion.AdjunctionOver.column`
* `HigherFusion.AdjunctionOver.columnMap`, `HigherFusion.AdjunctionOver.columnToBase`

## Main results

* `HigherFusion.isCompleteSegalSpace_innerColumn`, `HigherFusion.isDiscretelyFibrant_innerColumn`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

namespace HigherFusion

open Canon Canon.SimplicialSpace Canon.MultiSimplicialSpace HigherFusion.Condensation

/-- The second direction with a given first index is the column. -/
def columnIndexIso (a : SimplexCategory) :
    directionFunctor (1 : Fin 2) (fun _ => a) ≅ columnIndex a :=
  NatIso.pi' (Fin.cases (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl) fun j =>
    NatIso.ofComponents (fun _ => eqToIso (by obtain rfl := Subsingleton.elim j 0; rfl))
      fun {b b'} f => by
        obtain rfl := Subsingleton.elim j 0
        exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The map of columns given by a map of first indices. -/
def columnIndexMap {a' a : SimplexCategory} (θ : a' ⟶ a) : columnIndex a' ⟶ columnIndex a where
  app b := Fin.cases θ fun _ => 𝟙 b
  naturality b b' f := by
    funext j
    cases j using Fin.cases with
    | zero => exact (Category.id_comp θ).trans (Category.comp_id θ).symm
    | succ j => exact (Category.comp_id f).trans (Category.id_comp f).symm

/-- The map of columns of a diagram. -/
abbrev innerColumnMap (X : MultiSimplicialSpace.{0} 2) {a' a : SimplexCategory} (θ : a' ⟶ a) :
    innerColumn X a ⟶ innerColumn X a' :=
  Functor.whiskerRight (NatTrans.op (columnIndexMap θ)) X

variable {X : MultiSimplicialSpace.{0} 2}

/-- The column is the second direction. -/
def innerColumnIso (X : MultiSimplicialSpace.{0} 2) (a : SimplexCategory) :
    innerColumn X a ≅ X.direction (1 : Fin 2) fun _ => a :=
  Functor.isoWhiskerRight (NatIso.op (columnIndexIso a)) X

/-- The columns of an injectively fibrant diagram are discretely fibrant. -/
theorem isDiscretelyFibrant_innerColumn (hX : IsInjectivelyFibrant X) (a : SimplexCategory) :
    (innerColumn X a).IsDiscretelyFibrant :=
  fun _ _ c _ =>
    have := mono_discreteSpaceMap c
    mapSpace.fibration_precomp _
      ((isInjectivelyFibrant_direction hX 1 _).of_diagramIso (innerColumnIso X a).symm)

/-- The columns of a right fibration with complete fibres over a complete base are complete. -/
theorem isCompleteSegalSpace_innerColumn {B E : MultiSimplicialSpace.{0} 2} {p : E ⟶ B}
    (hB : IsInjectivelyFibrant B) (hBc : B.IsCompleteNFoldSegalSpace) (hp : IsRightFibration p)
    (hfib : ∀ z, ((Limits.pullback p (constSection z)).slice.obj
      (op ⦋0⦌)).IsCompleteNFoldSegalSpace)
    (a : SimplexCategory) : (innerColumn E a).IsCompleteSegalSpace :=
  (hp.isCompleteSegalSpace_direction_succ hB hBc hfib (0 : Fin 1) fun _ => a).of_levelwise
    (F := (innerColumnIso E a).inv)
    (fun _ => Canon.IsWeakEquivalence.of_isIso _)
    fun _ => (hp.isInjectiveFibration.isInjectivelyFibrant hB).kanComplex_obj _

theorem innerSection_column (X : MultiSimplicialSpace.{0} 2) {K : SSet.{0}} (x : K _⦋0⦌)
    (a : SimplexCategory) :
    Functor.whiskerLeft (columnIndex a).op (innerSection X x) =
      pointSection (innerColumn X a) x :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => rfl)

theorem innerEdge_eq_cylinderSimplex {X Y : MultiSimplicialSpace.{0} 2}
    (u : X ⊗ innerCylinder Δ[1] ⟶ Y) (a : SimplexCategory)
    (x : ((innerColumn X a) _⦋0⦌) _⦋0⦌) :
    innerEdge u a x = (cylinderSimplex (X := innerColumn X a) (Y := innerColumn Y a)
      (Functor.whiskerLeft (columnIndex a).op u)).app (op ⦋0⦌) x := by
  refine congrArg ((u.app (op ((columnIndex a).obj ⦋1⦌))).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · exact congrArg (fun η : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
      (((innerColumn X a).map η.op).app (op ⦋0⦌)) x) (Subsingleton.elim _ _)
  · rfl

namespace AdjunctionOver

variable {B : MultiSimplicialSpace.{0} 2} {E₀ E₁ : Over B} (A : AdjunctionOver E₀ E₁)

/-- The adjunction of the columns at a first index. -/
def column (a : SimplexCategory) :
    SegalAdjunction (innerColumn E₀.left a) (innerColumn E₁.left a) where
  left := Functor.whiskerLeft (columnIndex a).op A.left.left
  right := Functor.whiskerLeft (columnIndex a).op A.right.left
  unit := Functor.whiskerLeft (columnIndex a).op A.unit.app
  unit_src := by
    rw [← innerSection_column]
    exact congrArg (Functor.whiskerLeft (columnIndex a).op) A.unit.app_src
  unit_tgt := by
    rw [← innerSection_column]
    exact congrArg (Functor.whiskerLeft (columnIndex a).op) A.unit.app_tgt
  counit := Functor.whiskerLeft (columnIndex a).op A.counit.app
  counit_src := by
    rw [← innerSection_column]
    exact congrArg (Functor.whiskerLeft (columnIndex a).op) A.counit.app_src
  counit_tgt := by
    rw [← innerSection_column]
    exact congrArg (Functor.whiskerLeft (columnIndex a).op) A.counit.app_tgt
  triangle₁ := Functor.whiskerLeft (columnIndex a).op A.triangle₁
  triangle₁_first := congrArg (Functor.whiskerLeft (columnIndex a).op) A.triangle₁_first
  triangle₁_second := congrArg (Functor.whiskerLeft (columnIndex a).op) A.triangle₁_second
  triangle₁_isInvertible x :=
    Eq.mp (congrArg (innerColumn E₁.left a).IsInvertibleEdge
      (innerEdge_eq_cylinderSimplex (E₀.left ◁ innerFace 1 ≫ A.triangle₁) a x))
        (A.triangle₁_isInvertible a x)
  triangle₂ := Functor.whiskerLeft (columnIndex a).op A.triangle₂
  triangle₂_first := congrArg (Functor.whiskerLeft (columnIndex a).op) A.triangle₂_first
  triangle₂_second := congrArg (Functor.whiskerLeft (columnIndex a).op) A.triangle₂_second
  triangle₂_isInvertible x :=
    Eq.mp (congrArg (innerColumn E₀.left a).IsInvertibleEdge
      (innerEdge_eq_cylinderSimplex (E₁.left ◁ innerFace 1 ≫ A.triangle₂) a x))
        (A.triangle₂_isInvertible a x)

/-- The columns are natural in the first index. -/
def columnMap {a' a : SimplexCategory} (θ : a' ⟶ a) :
    AdjunctionMap (A.column a) (A.column a') where
  app₀ := innerColumnMap E₀.left θ
  app₁ := innerColumnMap E₁.left θ
  left_comm := NatTrans.ext (funext fun _ => (A.left.left.naturality _).symm)
  right_comm := NatTrans.ext (funext fun _ => (A.right.left.naturality _).symm)
  unit_comm := NatTrans.ext (funext fun b => by
    refine (A.unit.app.naturality ((NatTrans.op (columnIndexMap θ)).app b)).symm.trans
      (congrArg (· ≫ _) ?_)
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => Prod.ext rfl ?_
    exact ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_id b) y)

/-- The columns map to those of the base. -/
def columnToBase (a : SimplexCategory) :
    AdjunctionMap (A.column a) (SegalAdjunction.id (innerColumn B a)) where
  app₀ := Functor.whiskerLeft (columnIndex a).op E₀.hom
  app₁ := Functor.whiskerLeft (columnIndex a).op E₁.hom
  left_comm := ((Functor.whiskerLeft_comp _ _ _).symm.trans
    (congrArg (Functor.whiskerLeft (columnIndex a).op) (Over.w A.left))).trans
      (Category.comp_id _).symm
  right_comm := ((Functor.whiskerLeft_comp _ _ _).symm.trans
    (congrArg (Functor.whiskerLeft (columnIndex a).op) (Over.w A.right))).trans
      (Category.comp_id _).symm
  unit_comm := (congrArg (Functor.whiskerLeft (columnIndex a).op) A.unit.app_w).trans
    (NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => rfl))

end AdjunctionOver

end HigherFusion
