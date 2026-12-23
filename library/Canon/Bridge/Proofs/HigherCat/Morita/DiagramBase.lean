import Canon.Bridge.Proofs.FactorizationHomology.Finality.ConePaths
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.RelativeNerve
import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Chains of maps as diagrams over a relative nerve

The categories of simplices over a simplex of `Δⁿ` as bases of diagrams, and the values of a relative
nerve on them.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat SSet.modelCategoryQuillen
open Canon (MultiSimplex relativeNerve)

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}} {X X' : SSet.{0}} {p : X ⟶ nerve I}

/-- The map into a value given by a map into the relative nerve over one object. -/
def valueMap {P : SSet.{u}} (ψ : P ⟶ relativeNerve F) (c : I)
    (h : ∀ m x, (ψ.app m x).base = (Functor.const _).obj c) : P ⟶ F.obj c where
  app m := ↾fun x => toFibre (ψ.app m x) (h m x)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x =>
    (toFibre_congr (NatTrans.naturality_apply ψ g x) (h m' _)
      ((congrArg Simplex.base (NatTrans.naturality_apply ψ g x)).symm.trans (h m' _))).trans
      (toFibre_pull g.unop _ (h m x) _)

end Canon.RelativeNerve

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The functor forgetting the universe of the objects of `Δⁿ`. -/
def downFunctor (n : ℕ) : DeltaN.{u} n ⥤ MultiSimplex n where
  obj X := X.shape
  map f := f

/-- The projection of the relative nerve of a diagram on `(Δ^op)^n`. -/
def diagramBase (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) : relativeNerve F ⟶ NDelta.{u} n where
  app m := ↾fun s => (s.base ⋙ (DeltaN.lift.{u} n).op :
    ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- For quasicategories as values the projection is an inner fibration. -/
theorem innerFibration_diagramBase {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) : SSet.InnerFibration (diagramBase F) :=
  have := Canon.RelativeNerve.quasicategory_relativeNerve F hF
  innerFibration_of_quasicategory_nerve (D := (DeltaN.{u} n)ᵒᵖ) _

section Shapes

variable (I : Fin n → SimplexCategory) (b q : SimplexCategory)

/-- The maps into `I`, without the universe of the objects. -/
def overDown : Over (DeltaN.of.{u} I) ⥤ Over (I : MultiSimplex n) where
  obj X := Over.mk (Y := X.left.shape) X.hom
  map f := Over.homMk f.left (Over.w f)

/-- The maps into `I`, with their objects lifted. -/
def overUp : Over (I : MultiSimplex n) ⥤ Over (DeltaN.of.{u} I) where
  obj X := Over.mk (Y := DeltaN.of.{u} X.left) X.hom
  map f := Over.homMk f.left (Over.w f)

/-- The chains of maps into `I` in the two universes. -/
def overChainIso : NDelta.over.{u} I ≅
    SSet.uliftFunctor.{u, 0}.obj (nerve (Over (I : MultiSimplex n))ᵒᵖ) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨x ⋙ (overDown I).op⟩
      invFun := fun y => y.down ⋙ (overUp I).op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

end Shapes

/-! ### Stably composite sections -/

variable (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})

variable {F} {I : Fin n → SimplexCategory} {b q : SimplexCategory}

/-- A map into the relative nerve over one vertex has constant chains. -/
theorem base_eq_const {P : SSet.{u}} (ψ : P ⟶ relativeNerve F) (v : (NDelta.{u} n) _⦋0⦌)
    (hψ : ψ ≫ diagramBase F = SSet.const v) (m : SimplexCategoryᵒᵖ) (x : P.obj m) :
    (ψ.app m x).base =
      (Functor.const _).obj ((downFunctor.{u} n).op.obj (nerveEquiv v)) := by
  refine (congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len =>
    y ⋙ (downFunctor.{u} n).op) (ConcreteCategory.congr_hom (NatTrans.congr_app hψ m) x)).trans ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine (congrArg (downFunctor.{u} n).op.map ?_).trans ((downFunctor.{u} n).op.map_id _)
  exact (v : ComposableArrows (DeltaN.{u} n)ᵒᵖ 0).map_id 0

end HigherCat.Bridge
