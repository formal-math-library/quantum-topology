import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.SchemePoints
import Canon.InfinityCat.Equivalence
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The scheme underlying a prestack and proper maps

The points of a prestack on ordinary algebras form a simplicial set over the nerve of the category
of commutative algebras. A scheme underlies the prestack when these points are, over algebras, the
discrete left fibration of its functor of points, and a map of prestacks is proper when the map of
underlying schemes is.

## Main definitions

* `DerivedGeometry.IsUnderlyingScheme X X₀ e`: `e` exhibits `X₀` as the underlying scheme.
* `DerivedGeometry.IsUnderlyingMap φ e e' f`: `f` is the map of underlying schemes of `φ`.
* `DerivedGeometry.IsProperMap φ`: the map of underlying schemes is proper.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X Y : Over (animatedAlgebras k)}

/-- The algebra over which a point on ordinary algebras lies. -/
noncomputable abbrev classicalPointsAlgebra (X : Over (animatedAlgebras k)) :
    (classicalPoints X).left ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  (fibreProduct X.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ snd _ _

/-- The simplicial set over algebras of the points of a scheme over `k`. -/
noncomputable abbrev schemePointsNerve (X₀ : Over (Spec (CommRingCat.of k))) : SSet.{u + 1} :=
  nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements

/-- The projection of the points of a scheme to algebras. -/
noncomputable abbrev schemePointsProjection (X₀ : Over (Spec (CommRingCat.of k))) :
    schemePointsNerve X₀ ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X₀))

/-- The map `e` exhibits `X₀` as the scheme underlying the prestack `X`: it is an equivalence,
over the nerve of algebras, from the points of `X` on ordinary algebras to the points of `X₀`.
So the space of points over each algebra `R` is the discrete set of maps `Spec R ⟶ X₀` over
`k`.

See more: standard textbooks
Convention: stated for every simplicial set over animated algebras, the prestacks being the left fibrations among them; existence of an underlying scheme is a condition and is not assumed. -/
def IsUnderlyingScheme (X : Over (animatedAlgebras k)) (X₀ : Over (Spec (CommRingCat.of k)))
    (e : (classicalPoints X).left ⟶ schemePointsNerve X₀) : Prop :=
  e ≫ schemePointsProjection X₀ = classicalPointsAlgebra X ∧ InfinityCat.IsEquivalence e

/-- A map over animated algebras carries points on ordinary algebras to such points. -/
theorem range_classicalPointsMap_le (φ : X ⟶ Y) :
    SSet.Subcomplex.range ((fibreProduct X.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫
        φ.left ▷ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) ≤
      fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k) := by
  rintro d _ ⟨⟨⟨x, R⟩, hx⟩, rfl⟩
  change Y.hom.app d (φ.left.app d x) = (animatedAlgebras.ofAlgebraFunctor k).app d R
  rw [← NatTrans.comp_app_apply, Over.w φ]
  exact hx

/-- The map on points on ordinary algebras of a map over animated algebras. -/
noncomputable def classicalPointsMap (φ : X ⟶ Y) :
    (classicalPoints X).left ⟶ (classicalPoints Y).left :=
  SSet.Subcomplex.lift ((fibreProduct X.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫
    φ.left ▷ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) (range_classicalPointsMap_le φ)

/-- The morphism of schemes `f` is the map that `φ` induces on the underlying schemes: through the
identifications `e` and `e'` it acts on points as `φ` does.

See more: standard textbooks
Convention: the square commutes strictly, which for maps over algebras into a discrete left fibration is the same as commuting up to equivalence over algebras. -/
def IsUnderlyingMap (φ : X ⟶ Y) {X₀ Y₀ : Over (Spec (CommRingCat.of k))}
    (e : (classicalPoints X).left ⟶ schemePointsNerve X₀)
    (e' : (classicalPoints Y).left ⟶ schemePointsNerve Y₀) (f : X₀ ⟶ Y₀) : Prop :=
  classicalPointsMap φ ≫ e' =
    e ≫ nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f))

/-- A map of prestacks is proper if its source and target have underlying schemes and the map
that it induces on them is proper.

See more: gaitsgory-rozenblyum-vol1 p.232
Convention: the source says so for maps of quasi-compact separated derived schemes almost of finite type; for others the same condition is the default, false where a scheme is missing. -/
def IsProperMap (φ : X ⟶ Y) : Prop :=
  ∃ (X₀ Y₀ : Over (Spec (CommRingCat.of k)))
    (e : (classicalPoints X).left ⟶ schemePointsNerve X₀)
    (e' : (classicalPoints Y).left ⟶ schemePointsNerve Y₀) (f : X₀ ⟶ Y₀),
    IsUnderlyingScheme X X₀ e ∧ IsUnderlyingScheme Y Y₀ e' ∧ IsUnderlyingMap φ e e' f ∧
      IsProper f.left

end DerivedGeometry
