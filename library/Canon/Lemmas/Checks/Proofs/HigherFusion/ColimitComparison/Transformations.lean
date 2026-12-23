import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ArrowCell
import Canon.Lemmas.Checks.Proofs.HigherFusion.ColimitComparison.Restriction

/-!
# Transformations as diagrams on a product with the interval

An arrow of the space of diagrams on the chains of a category `A` gives a diagram on the chains of
the product of `A` with the interval, whose restrictions to the two ends are the source and the
target of the arrow.

## Main definitions

* `Checks.ColimitComparison.diagram w`

## Main results

* `Checks.ColimitComparison.diagram_end`
* `Checks.ColimitComparison.diagram_σ`
* `Checks.ColimitComparison.diagram_map`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherFusion HigherFusion.SplitColimits NUpleSimplicialSpace

namespace Checks.ColimitComparison

/-- A chain of the interval, as a map of indices. -/
def intervalHom {b : SimplexCategory} (z : ComposableArrows (Fin 2) b.len) : b ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨z.obj, z.monotone⟩

/-- The map from the chains of the interval to the walking arrow. -/
def interval : chainShape (Fin 2) ⟶ cellAt (zeroIndex 1) 1 where
  app b :=
    { app := fun m => ↾fun z =>
        ⟨Quot.mk _ (pairHom (zeroIndex 1) (intervalHom z) (SimplexCategory.const _ _ 0))⟩
      naturality := fun _ _ _ => rfl }
  naturality b b' f := by
    refine SSet.hom_ext fun m => ?_
    ext z
    refine ULift.ext _ _ (congrArg (Quot.mk _) (funext fun i => ?_))
    fin_cases i <;> rfl

/-- The map from a shape to the walking object. -/
def toObject (S : NUpleSimplicialSpace.{0} 2) : S ⟶ cellAt (zeroIndex 1) 0 where
  app b :=
    { app := fun m => ↾fun _ => ⟨Quot.mk _ (pairHom (zeroIndex 1) (SimplexCategory.const _ _ 0)
        (SimplexCategory.const _ _ 0))⟩
      naturality := fun _ _ _ => rfl }
  naturality b b' f := by
    refine SSet.hom_ext fun m => ?_
    ext z
    exact cellAt_zero_subsingleton _ _ _

/-- There is only one map from a shape to the walking object. -/
theorem toObject_unique {S : NUpleSimplicialSpace.{0} 2} (f g : S ⟶ cellAt (zeroIndex 1) 0) :
    f = g := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext z
  exact cellAt_zero_subsingleton _ _ _

variable (A : Type) [SmallCategory A]

/-- The map from the chains of the product with the interval to the product with the walking arrow.
-/
def transformationShape : chainShape (A × Fin 2) ⟶ chainShape A ⊗ cellAt (zeroIndex 1) 1 :=
  lift (chainShapeMap (CategoryTheory.Prod.fst _ _))
    (chainShapeMap (CategoryTheory.Prod.snd _ _) ≫ interval)

/-- The map from the chains of a category to their product with the walking object. -/
abbrev objectShape : chainShape A ⟶ chainShape A ⊗ cellAt (zeroIndex 1) 0 :=
  lift (𝟙 _) (toObject _)

variable {A} {B : Type} [SmallCategory B]

/-- The maps to the products with the walking arrow are natural in functors. -/
theorem transformationShape_naturality (F : A ⥤ B) :
    chainShapeMap (F.prod (𝟭 (Fin 2))) ≫ transformationShape B =
      transformationShape A ≫ chainShapeMap F ▷ cellAt (zeroIndex 1) 1 := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext z
  rfl

/-- The ends of the product with the interval go to the ends of the walking arrow. -/
theorem transformationShape_end (v : Fin 2) :
    chainShapeMap (CategoryTheory.Prod.sectL A v) ≫ transformationShape A =
      objectShape A ≫ chainShape A ◁ endCell (zeroIndex 1) v := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext z
  refine Prod.ext rfl (ULift.ext _ _ (congrArg (Quot.mk _) (funext fun i => ?_)))
  fin_cases i <;> rfl

/-- Collapsing the walking arrow collapses the interval. -/
theorem transformationShape_collapse (f : cellAt (zeroIndex 1) 1 ⟶ cellAt (zeroIndex 1) 0) :
    transformationShape A ≫ chainShape A ◁ f =
      chainShapeMap (CategoryTheory.Prod.fst A (Fin 2)) ≫ objectShape A := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (toObject_unique _ _)
  simp [transformationShape]

variable {Y : NUpleSimplicialSpace.{0} 2}

/-- An arrow of the space of diagrams, as a diagram on the product with the interval. -/
def diagram (w : ((coherentHom (𝟭 _) (chainShape A) Y).zeroSlice _⦋1⦌) _⦋0⦌) :
    CoherentMap (chainShape (A × Fin 2)) Y :=
  pull (transformationShape A) w

/-- The ends of an arrow are the restrictions of its diagram. -/
theorem diagram_end (w : ((coherentHom (𝟭 _) (chainShape A) Y).zeroSlice _⦋1⦌) _⦋0⦌) (v : Fin 2) :
    pull (chainShapeMap (CategoryTheory.Prod.sectL A v)) (diagram w) =
      pull (objectShape A) (((coherentHom (𝟭 _) (chainShape A) Y).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) w) := by
  refine (pull_pull _ _ _).trans ?_
  rw [transformationShape_end]
  exact (pull_pull _ _ _).symm

/-- The diagram of a degenerate arrow does not depend on the interval. -/
theorem diagram_σ (z : ((coherentHom (𝟭 _) (chainShape A) Y).zeroSlice _⦋0⦌) _⦋0⦌) :
    diagram (((coherentHom (𝟭 _) (chainShape A) Y).zeroSlice.σ 0).app (op ⦋0⦌) z) =
      pull (chainShapeMap (CategoryTheory.Prod.fst A (Fin 2))) (pull (objectShape A) z) := by
  refine (pull_pull _ _ _).trans (Eq.trans ?_ (pull_pull _ _ _).symm)
  exact congrArg (fun t => pull t z) (transformationShape_collapse _)

/-- The diagram of an object of the space of diagrams. -/
theorem pull_objZero (c : CoherentMap (chainShape A) Y) :
    pull (objectShape A) ((coherentHom (𝟭 _) (chainShape A) Y).objZero (functorObj c)) = c := by
  refine (pull_pull _ _ _).trans ((pull_pull _ _ _).trans ?_)
  have h : ∀ f : chainShape A ⟶ chainShape A, f = 𝟙 _ → pull f c = c := by
    rintro _ rfl
    rw [pull, coherentNat.precomp_id]
    rfl
  refine h _ ?_
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext z
  rfl

/-- The diagram of the restriction of an arrow. -/
theorem diagram_map (F : A ⥤ B)
    (w : ((coherentHom (𝟭 _) (chainShape B) Y).zeroSlice _⦋1⦌) _⦋0⦌) :
    diagram ((((NUpleSimplicialSpace.curryMap (restrictDiagrams (chainShapeMap F) Y)).app
      (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌) w) =
      pull (chainShapeMap (F.prod (𝟭 (Fin 2)))) (diagram w) := by
  refine Eq.trans ?_ (pull_pull _ _ _).symm
  rw [transformationShape_naturality]
  refine Eq.trans ?_ (pull_pull _ _ _)
  refine congrArg (pull (transformationShape A)) ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) w) (coherentHom_map_app (chainShapeMap F) _)

end Checks.ColimitComparison
