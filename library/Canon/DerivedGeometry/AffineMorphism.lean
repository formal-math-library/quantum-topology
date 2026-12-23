import Canon.InfinityCat.AltSlice
import Canon.InfinityCat.StronglyInitial

/-!
# Affine morphisms of prestacks

A prestack is given by its simplicial set of points, the total space of a left fibration over
animated algebras, and a map of prestacks by the map of points.  For a point `y` of `Y` over an
algebra `A`, the slice `Y_{y/}` is a model of `Spec A` over `Y`: it has the initial vertex
`id_y`.  So the fibre product of `f : X ⟶ Y` with that point is the pullback of `Y_{y/}` along
`f`, and it is affine exactly when it has an initial vertex.

## Main definitions

* `DerivedGeometry.pointFibreProduct f y`: the fibre product of `X` with the affine of `y`.
* `DerivedGeometry.IsAffineMorphism f`: all these fibre products are affine.
* `DerivedGeometry.HasAffineDiagonal q`: the diagonal of `q : Y ⟶ B` is affine.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace DerivedGeometry

variable {X Y B : SSet.{u}}

/-- The pairs of simplices of `X` and `Z` with the same image in `Y`: the strict fibre product,
as a simplicial subset of the product. -/
def fibreProduct {Z : SSet.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) : (X ⊗ Z).Subcomplex where
  obj _ := {p | f.app _ p.1 = g.app _ p.2}
  map {n m} φ p hp := by
    change f.app m (X.map φ p.1) = g.app m (Z.map φ p.2)
    rw [NatTrans.naturality_apply f φ, NatTrans.naturality_apply g φ]
    exact congrArg (Y.map φ) hp

/-- The fibre product of `f : X ⟶ Y` with the affine point `y` of `Y`: a point of it is a point
`x` of `X` with a map `y ⟶ f x` in the points of `Y`.  The projection `Y_{y/} ⟶ Y` is a left
fibration, so for prestacks this strict pullback is the fibre product of prestacks. -/
noncomputable def pointFibreProduct (f : X ⟶ Y) (y : Y _⦋0⦌) :
    (X ⊗ InfinityCat.altSlice (const y : Δ[0] ⟶ Y)).Subcomplex :=
  fibreProduct f (InfinityCat.altSlice.forget (const y : Δ[0] ⟶ Y))

/-- The map `y ⟶ f x` carried by a vertex of the fibre product of `f` with the point `y`, as an
edge of `Y`. -/
noncomputable def pointFibreProduct.edge {f : X ⟶ Y} {y : Y _⦋0⦌}
    (p : (pointFibreProduct f y : SSet.{u}) _⦋0⦌) : Y _⦋1⦌ :=
  yonedaEquiv (lift (lift (const (stdSimplex.obj₀Equiv.symm 0))
    (const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ p.1.2.1.1)

/-- The morphism of prestacks `f : X ⟶ Y` is *affine* if its fibre product with every affine
point of `Y` is affine: for every vertex `y` of `Y` the pullback of `Y_{y/} ⟶ Y` along `f` has
an initial vertex, whose image in the base is the algebra that corepresents it.

See more: gaitsgory-rozenblyum-vol1 p.137
See more: gaitsgory-rozenblyum-vol1 p.158
Convention: a morphism of prestacks is given by its map of points, the total spaces of left fibrations over animated algebras; a left fibration over them is affine exactly when its total space has an initial vertex, read as a strongly initial one. The notion is stated for any map of simplicial sets. -/
def IsAffineMorphism (f : X ⟶ Y) : Prop :=
  ∀ y : Y _⦋0⦌, ∃ c : (pointFibreProduct f y : SSet.{u}) _⦋0⦌, InfinityCat.IsStronglyInitial c

/-- The diagonal `Y ⟶ Y ×_B Y` of a prestack `q : Y ⟶ B`; the strict fibre product over the
base is the product of prestacks. -/
def diagonal (q : Y ⟶ B) : Y ⟶ (fibreProduct q q : SSet.{u}) where
  app _ := ↾fun y ↦ ⟨(y, y), rfl⟩
  naturality _ _ _ := rfl

/-- The prestack `q : Y ⟶ B` *has affine diagonal* if the diagonal `Y ⟶ Y ×_B Y` is an affine
morphism: the fibre product with any two points of `Y` over one algebra is affine.

See more: gaitsgory-rozenblyum-vol1 p.158
Convention: the product of prestacks is the strict fibre product of their left fibrations over the base. -/
def HasAffineDiagonal (q : Y ⟶ B) : Prop :=
  IsAffineMorphism (diagonal q)

end DerivedGeometry
