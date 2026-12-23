import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexCocone
import Canon.Lemmas.InfinityCat.ReflectedBaseChange

/-!
# Subalgebras of finite type are reflective among the reduced algebras over an algebra

An algebra of finite type over `A` maps to its image, a subalgebra of finite type.  So a left
fibration over the reduced algebras of finite type over a reduced algebra is weakly equivalent to
its restriction to the subalgebras of finite type.

## Main definitions

* `ReducedPoints.rangeFunctor A`: the image of an algebra of finite type over `A`.
* `ReducedPoints.rangeHomotopy A`: the deformation of the indices onto the subalgebras.

## Main results

* `ReducedPoints.isWeakEquivalence_fst_subMap`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace ReducedPoints

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The image of an algebra of finite type over `A`. -/
def rangeObj (B : Index A) : FGSubalgebra A :=
  ⟨B.obj.hom.hom.range, by
    have := B.property.1
    exact (Subalgebra.fg_iff_finiteType _).mpr
      (this.of_surjective B.obj.hom.hom.rangeRestrict (AlgHom.rangeRestrict_surjective _))⟩

/-- Images grow along maps over `A`. -/
theorem rangeObj_le {B C : Index A} (f : B ⟶ C) : rangeObj A B ≤ rangeObj A C := by
  rintro _ ⟨b, rfl⟩
  exact ⟨f.hom.left.hom b, congr(($(Over.w f.hom)).hom b)⟩

/-- The image, as a functor to the subalgebras of finite type. -/
def rangeFunctor : Index A ⥤ SubIndex A where
  obj B := AsSmall.up.obj (rangeObj A B)
  map f := AsSmall.up.map (homOfLE (rangeObj_le A f))

variable [IsReduced A]

/-- Maps into a subalgebra over `A` are unique. -/
theorem hom_subObj_ext (X : Index A) (S : FGSubalgebra A) (f g : X ⟶ subObj A S) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (CommAlgCat.hom_ext (AlgHom.ext fun b =>
    Subtype.ext (congr(($(Over.w f.hom)).hom b).trans congr(($(Over.w g.hom)).hom b).symm))))

/-- A subalgebra is its own image. -/
theorem rangeObj_subObj (S : FGSubalgebra A) : rangeObj A (subObj A S) = S :=
  Subtype.ext (Subalgebra.range_val S.1)

/-- An algebra over `A` maps to its image. -/
def toRange : 𝟭 (Index A) ⟶ rangeFunctor A ⋙ subFunctor A where
  app B := ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom B.obj.hom.hom.rangeRestrict)
    (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)))
  naturality _ _ _ := hom_subObj_ext A _ _ _ _

/-- The image, on nerves. -/
def rangeMap : (nerve (Index A) : SSet.{u + 1}) ⟶ nerve (SubIndex A) where
  app _ := ↾fun σ => σ ⋙ rangeFunctor A
  naturality _ _ _ := rfl

/-- The deformation of the reduced algebras over `A` onto their images. -/
def rangeHomotopy : (nerve (Index A) : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (Index A) :=
  InfinityCat.nerveHomotopy (toRange A)

/-- The image of a subalgebra is itself. -/
theorem subMap_rangeMap : subMap A ≫ rangeMap A = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine Functor.hext (fun i => ?_) fun i j f => ?_
  · exact congrArg AsSmall.up.obj (rangeObj_subObj A _)
  · have key : ∀ {X Y X' Y' : SubIndex A} (g : X ⟶ Y) (g' : X' ⟶ Y'), X = X' → Y = Y' →
        g ≍ g' := by
      rintro X Y _ _ g g' rfl rfl
      exact heq_of_eq (ULift.ext _ _ (Subsingleton.elim _ _))
    exact key _ _ (congrArg AsSmall.up.obj (rangeObj_subObj A _))
      (congrArg AsSmall.up.obj (rangeObj_subObj A _))

/-- The deformation starts at the identity. -/
theorem ι₀_rangeHomotopy : SSet.ι₀ ≫ rangeHomotopy A = 𝟙 _ :=
  InfinityCat.ι₀_nerveHomotopy _

/-- The deformation ends at the images. -/
theorem ι₁_rangeHomotopy : SSet.ι₁ ≫ rangeHomotopy A = rangeMap A ≫ subMap A := by
  rw [rangeHomotopy, InfinityCat.ι₁_nerveHomotopy]
  rfl

/-- The deformation fixes the subalgebras. -/
theorem whiskerRight_rangeHomotopy :
    subMap A ▷ Δ[1] ≫ rangeHomotopy A = fst _ _ ≫ subMap A := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σt => ?_)
  let a := ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv σt.2)).toFunctor.prod'
    (σt.1 ⋙ subFunctor A)) ⋙ InfinityCat.transformationFunctor (toRange A)
  change a = σt.1 ⋙ subFunctor A
  have hobj : ∀ i, a.obj i = (σt.1 ⋙ subFunctor A).obj i := fun i => by
    change ((ComposableArrows.mk₁ (toRange A)).obj
      ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv σt.2)).toFunctor.obj i)).obj
        (subObj A (AsSmall.down.obj (σt.1.obj i))) = subObj A (AsSmall.down.obj (σt.1.obj i))
    generalize (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv σt.2)).toFunctor.obj i = t
    change Fin 2 at t
    fin_cases t
    · rfl
    · exact congrArg (subObj A) (rangeObj_subObj A _)
  refine Functor.hext hobj fun i j f => ?_
  have key : ∀ {X Y : Index A} {X' : Index A} {S : FGSubalgebra A} (_ : X = X')
      (_ : Y = subObj A S) (g : X ⟶ Y) (g' : X' ⟶ subObj A S), g ≍ g' := by
    rintro X _ _ S rfl rfl g g'
    exact heq_of_eq (hom_subObj_ext A X S g g')
  exact key (hobj i) (hobj j) (a.map f) ((σt.1 ⋙ subFunctor A).map f)

/-- A left fibration over the reduced algebras of finite type over `A` is weakly equivalent to its
restriction to the subalgebras of finite type. -/
theorem isWeakEquivalence_fst_subMap {P : SSet.{u + 1}}
    {π : P ⟶ nerve (Index A)} (hπ : SSet.leftFibrations π) :
    HigherCat.IsWeakEquivalence (pullback.fst π (subMap A)) :=
  SSet.leftFibrations.isWeakEquivalence_fst_of_reflection hπ (subMap_rangeMap A) (rangeHomotopy A)
    (ι₀_rangeHomotopy A) (ι₁_rangeHomotopy A) (whiskerRight_rangeHomotopy A)

end ReducedPoints
