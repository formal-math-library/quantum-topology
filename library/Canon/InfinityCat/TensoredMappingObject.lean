import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.OppositeEdge
import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.StableRelativeTensor
import Canon.InfinityCat.UnitTransformation
import Canon.InfinityFoundations.Spectra

/-!
# The action of spectra and mapping objects

Spectra are the unit for the tensor product of presentable stable infinity-categories, so they act
on each such `C`.  The action is the unitor `Sp ⊗ C ≃ C`, seen as a functor `a : Sp × C ⟶ C` that
preserves colimits in each variable and is the identity at the sphere spectrum.  The mapping object
of `x` and `y` represents the functor sending `N` to the maps from `a (N, x)` to `y`; for the action
of spectra it is the mapping spectrum.

## Main definitions

* `InfinityCat.IsUnitor S a η`: `a` is the action of spectra on `C`, with unit constraint `η`.
* `InfinityCat.IsMappingObject a x ev`: `ev : a (M, x) ⟶ y` exhibits `M` as the mapping object.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityFoundations (spectra omegaInfinity)

namespace InfinityCat

variable {U C : SSet.{u}}

/-- The transformation `η` is invertible and runs from the functor `c ↦ a (S, c)` to the identity
of `C`. -/
def IsUnitConstraint (S : U _⦋0⦌) (a : U ⊗ C ⟶ C) (η : C ⊗ Δ[1] ⟶ C) : Prop :=
  ι₀ ≫ η = lift (SSet.const S) (𝟙 C) ≫ a ∧ ι₁ ≫ η = 𝟙 C ∧ IsInvertibleTransformation η

/-- Let `C` be a presentable stable infinity-category and `S` the sphere spectrum, which
corepresents `Ω^∞`: some arrow from the point to the space `Ω^∞ S` is universal.  A functor
`a : Sp × C ⟶ C` with a transformation `η` is the *unitor* of `C`, the canonical action of spectra,
when `a` preserves small colimits separately in each variable and `η` is an invertible
transformation from the functor `c ↦ a (S, c)` to the identity of `C`.

See more: gaitsgory-rozenblyum-vol1 p.94 ; gaitsgory-rozenblyum-vol1 p.96 ; gaitsgory-rozenblyum-vol1 p.97
Convention: the module structure is given by its action functor and unit constraint, which determine it up to equivalence, as colimit-preserving functors out of spectra are determined at the sphere (GR 6.2.6); cocomplete means presentable, as on GR p.88; `S` is any sphere spectrum; small means `w`-small. -/
def IsUnitor {C : SSet.{w + 1}} (S : spectra.{w} _⦋0⦌) (a : spectra.{w} ⊗ C ⟶ C)
    (η : C ⊗ Δ[1] ⟶ C) : Prop :=
  PreservesColimitsInEachVariable.{w} a ∧ IsUnitConstraint S a η ∧
    (∃ e : Edge SSet.kanComplexNerve.point.{w} (omegaInfinity.{w}.app _ S),
      IsUniversalArrow omegaInfinity.{w} e) ∧
    (∃ _ : C.Quasicategory, IsPresentable.{w} C) ∧ IsStableCategory C

/-- The functor `N ↦ a (N, x)` of tensoring with the object `x`. -/
def tensorWith (a : U ⊗ C ⟶ C) (x : C _⦋0⦌) : U ⟶ C :=
  lift (𝟙 U) (SSet.const x) ≫ a

/-- The functor of tensoring with `x` has value `a (M, x)` at `M`. -/
theorem tensorWith_app (a : U ⊗ C ⟶ C) (x : C _⦋0⦌) (M : U _⦋0⦌) :
    (tensorWith a x).app (Opposite.op ⦋0⦌) M = a.app (Opposite.op ⦋0⦌) (M, x) :=
  congrArg (fun z => a.app (Opposite.op ⦋0⦌) (M, z))
    (show C.map _ x = x from by
      conv_rhs => rw [← Functor.map_id_apply C (Opposite.op ⦋0⦌) x]
      exact congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => C.map f.op x) (Subsingleton.elim _ _))

/-- An edge out of `a (M, x)` as an edge out of the value of tensoring with `x` at `M`. -/
def tensorWithEdge (a : U ⊗ C ⟶ C) (x : C _⦋0⦌) {M : U _⦋0⦌} {y : C _⦋0⦌}
    (ev : Edge (a.app (Opposite.op ⦋0⦌) (M, x)) y) : Edge ((tensorWith a x).app _ M) y :=
  Edge.mk ev.edge (ev.src_eq.trans (tensorWith_app a x M).symm) ev.tgt_eq

/-- A morphism `ev : a (M, x) ⟶ y` *exhibits `M` as the mapping object from `x` to `y`* when for
every object `N` of `U` sending `g : N ⟶ M` to the composite of `a (g, x)` with `ev` is a homotopy
equivalence from `Map(N, M)` to `Map(a (N, x), y)`.

See more: gaitsgory-rozenblyum-vol1 p.97
Convention: stated for any functor `a`; for the unitor of a presentable stable infinity-category over spectra this is the source's mapping spectrum. The two mapping spaces are read in the opposite infinity-categories, where the morphism is a universal arrow. -/
def IsMappingObject (a : U ⊗ C ⟶ C) (x : C _⦋0⦌) {M : U _⦋0⦌} {y : C _⦋0⦌}
    (ev : Edge (a.app (Opposite.op ⦋0⦌) (M, x)) y) : Prop :=
  IsUniversalArrow (d := opObjEquiv.symm M) (opFunctor.map (tensorWith a x))
    (opEdge (tensorWithEdge a x ev))

end InfinityCat
