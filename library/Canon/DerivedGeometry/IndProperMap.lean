import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.DerivedGeometry.RestrictedPoints
import Canon.DerivedGeometry.SchemePoints
import Canon.InfinityCat.EquivalenceOver
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Ind-proper maps on reduced algebras

D-modules see a prestack only through its points over reduced finitely generated algebras.  For
pushforward along a map `f : Y ⟶ Z` the useful hypothesis is that over these algebras the base
change of `f` to every reduced affine scheme `S` of finite type is ind-proper over `S`.

## Main definitions

* `DerivedGeometry.reducedFiniteTypeAlgebras k`: the reduced finitely generated algebras as a
  diagram of animated algebras.
* `DerivedGeometry.Prestack.IsIndProperOnReduced f`: the condition.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The finitely generated reduced commutative algebras. -/
abbrev reducedFiniteType : ObjectProperty (CommAlgCat.{u} k) :=
  fun B => Algebra.FiniteType k B ∧ IsReduced B

/-- The finitely generated reduced algebras, as a diagram of discrete animated algebras. -/
def reducedFiniteTypeAlgebras :
    nerve (reducedFiniteType k).FullSubcategory ⟶ animatedAlgebras k :=
  nerveMap (reducedFiniteType k).ι ≫ animatedAlgebras.ofAlgebraFunctor k

namespace Prestack

variable {k}

/-- A map of prestacks carries restricted points to restricted points. -/
theorem range_restrictedPointsMap_le {X Y : Prestack k} (φ : X ⟶ Y) {N : SSet.{u + 1}}
    (g : N ⟶ animatedAlgebras k) :
    Subcomplex.range ((restrictedPoints X g).ι ≫ Hom.points φ ▷ N) ≤ restrictedPoints Y g := by
  rintro d _ ⟨⟨⟨x, n⟩, hx⟩, rfl⟩
  change Y.proj.app d ((Hom.points φ).app d x) = _
  rw [← NatTrans.comp_app_apply, Hom.points_proj]
  exact hx

/-- The map on restricted points of a map of prestacks. -/
def restrictedPointsMap {X Y : Prestack k} (φ : X ⟶ Y) {N : SSet.{u + 1}}
    (g : N ⟶ animatedAlgebras k) :
    (restrictedPoints X g : SSet.{u + 1}) ⟶ restrictedPoints Y g :=
  Subcomplex.lift _ (range_restrictedPointsMap_le φ g)

/-- The points of a functor on algebras over the reduced finitely generated ones, as a simplicial
set over these algebras. -/
abbrev elementsProjection (F : CommAlgCat.{u} k ⥤ Type u) :
    (nerve ((reducedFiniteType k).ι ⋙ F).Elements : SSet.{u + 1}) ⟶
      nerve (reducedFiniteType k).FullSubcategory :=
  nerveMap (CategoryOfElements.π ((reducedFiniteType k).ι ⋙ F))

/-- The identity point of `Spec R`, among its points over reduced finitely generated algebras. -/
def identityRestrictedPoint (R : (reducedFiniteType k).FullSubcategory) :
    (restrictedPoints (Spec ((reducedFiniteTypeAlgebras k).app _ (ComposableArrows.mk₀ R)))
      (reducedFiniteTypeAlgebras k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(Spec.identityPoint ((reducedFiniteTypeAlgebras k).app _ (ComposableArrows.mk₀ R)),
      ComposableArrows.mk₀ R),
    Spec.proj_identityPoint ((reducedFiniteTypeAlgebras k).app _ (ComposableArrows.mk₀ R))⟩

/-- A map `f : Y ⟶ Z` of prestacks is *ind-proper on reduced algebras* if for every map to `Z`
of a reduced affine scheme `S = Spec R` of finite type, on reduced finitely generated algebras
`Y ×_Z S` is, over `S`, a filtered colimit of schemes proper over `S` along closed immersions.

Precisely, there are such schemes `D j` over `k` with maps `q` to `S` and an equivalence `e`,
over these algebras, from the points of `Y ×_Z S` to those of the colimit of the `D j`; it
commutes with the maps to `S`, the points of `S` being identified by the equivalence `e₀` that
takes the identity point to the identity.

See more: standard notion (Gaitsgory, The contractibility of the space of rational maps, 1.1.5)
Convention: the colimit is pointwise in functors to sets; a functor to sets on these algebras is given by the nerve of its category of elements, and equivalence with it says that the spaces of points are discrete. -/
def IsIndProperOnReduced {Y Z : Prestack k} (f : Y ⟶ Z) : Prop :=
  let j := reducedFiniteTypeAlgebras k
  let h := Scheme.schemePoints (CommRingCat.of k)
  ∀ (R : (reducedFiniteType k).FullSubcategory)
    (s : Spec (j.app _ (ComposableArrows.mk₀ R)) ⟶ Z),
    let S : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) :=
      (algSpec (CommRingCat.of k)).obj (op R.obj)
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (D : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (q : D ⟶ (Functor.const J).obj S),
      (∀ {a b : J} (t : a ⟶ b), IsClosedImmersion (D.map t).left) ∧
      (∀ a, IsProper (q.app a).left) ∧
      ∃ (e₀ : (restrictedPoints (Spec (j.app _ (ComposableArrows.mk₀ R))) j : SSet.{u + 1}) ⟶
          nerve ((reducedFiniteType k).ι ⋙ h.obj S).Elements)
        (e : (restrictedPoints (fibreProduct f s) j : SSet.{u + 1}) ⟶
          nerve ((reducedFiniteType k).ι ⋙ colimit (D ⋙ h)).Elements),
        InfinityCat.IsEquivalenceOver (restrictedPoints.base _ j) (elementsProjection (h.obj S))
          e₀ ∧
        e₀.app _ (identityRestrictedPoint R) = ComposableArrows.mk₀
          (Functor.elementsMk ((reducedFiniteType k).ι ⋙ h.obj S) R (𝟙 S)) ∧
        InfinityCat.IsEquivalenceOver (restrictedPoints.base _ j)
          (elementsProjection (colimit (D ⋙ h))) e ∧
        e ≫ nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedFiniteType k).ι
            (colimit.desc (D ⋙ h) (h.mapCocone (Cocone.mk S q))))) =
          restrictedPointsMap (fibreProduct.snd f s) j ≫ e₀

end Prestack

end DerivedGeometry

end
