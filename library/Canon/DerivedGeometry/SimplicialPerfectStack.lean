import Canon.DerivedGeometry.AffineMorphism
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.TStructure
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCValue

/-!
# Perfect stacks over an arbitrary commutative ring

A module over a simplicial commutative algebra is perfect if it is built from the algebra by
finite colimits, shifts and retracts.  A quasi-coherent sheaf is a perfect complex if its
restrictions to affines are perfect modules.  A stack with affine diagonal is perfect if its
quasi-coherent sheaves are the Ind-completion of the perfect complexes.

## Main definitions

* `FurtherNotions.IsPerfectModule A M`: `M` is a perfect module over `A`.
* `FurtherNotions.perfectComplexes Y`: the infinity-category `Perf(Y)` of perfect complexes on `Y`.
* `DerivedGeometry.Prestack.IsPerfectQC Y`: `Y` is a perfect stack.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat

namespace FurtherNotions

open DerivedGeometry DerivedGeometry.Prestack

/-- A class `Q` of objects of a stable infinity-category is *thick* if it contains the colimits of
the finite diagrams with values in `Q`, the shifts `x[n]` of its objects for all integers `n`, and
the retracts of its objects. -/
def IsThick (C : SSet.{u}) (Q : Set (C _⦋0⦌)) : Prop :=
  (∀ {K : SSet.{u}} [K.Finite] {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌},
      InfinityCat.IsColimitCocone h x → (∀ i : K _⦋0⦌, (ι₀ ≫ h).app _ i ∈ Q) → x ∈ Q) ∧
    (∀ {n : ℤ} {x y : C _⦋0⦌}, IsShift C n x y → x ∈ Q → y ∈ Q) ∧
      ∀ {x y : C _⦋0⦌}, Retract (hoObj y) (hoObj x) → x ∈ Q → y ∈ Q

variable {k : Type u} [CommRing k]

/-- A module `M` over a simplicial commutative algebra `A` is *perfect* if it lies in the smallest
class of `A`-modules that contains `A` and is closed under finite colimits, shifts and retracts.
The perfect modules are the dualisable ones: `FurtherNotions.isDualisable_iff_isPerfectModule`.

See more: ben-zvi-francis-nadler-integral-transforms p.17 ; lurie-ha p.1260
Convention: closed under finite colimits is read as for a stable subcategory, so with shifts in both directions, without which A[-1] would not be perfect; derived algebras are simplicial ones. -/
def IsPerfectModule (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (M : (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) _⦋0⦌) :
    Prop :=
  ∀ Q, IsThick (underlying (familyFibreProj (simplicialModuleFamilyProj k) A)) Q →
    (∀ N, IsUnitVertex (familyFibreProj (simplicialModuleFamilyProj k) A) N.1 → N ∈ Q) → M ∈ Q

/-- The infinity-category `Perf(Y)` of *perfect complexes* on `Y`: the full subcategory of the
quasi-coherent sheaves whose restriction to every affine over `Y` is a perfect module. These are the
dualisable sheaves (`FurtherNotions.mem_perfectComplexes_iff_isDualisable`), and on a perfect stack the
compact ones (`DerivedGeometry.Prestack.IsPerfectQC.tfae_mem_perfectComplexes`).

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: an affine over Y is a simplicial point of Y, and the restriction of a sheaf to it is its value there; Y may be any prestack over any commutative ring. -/
noncomputable def perfectComplexes (Y : Prestack k) : (QC Y : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex (QC Y : SSet.{u + 1})
    {x | ∀ y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌,
      IsPerfectModule ((simplicialPointsOf.algebra Y).app _ y)
        ((DerivedGeometry.FurtherTheory.qcValue Y y).app _ x)}

end FurtherNotions

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A prestack `Y` over a commutative ring is a *perfect stack* if it has affine diagonal and the
infinity-category of quasi-coherent sheaves on it is the Ind-completion of the full subcategory
`Perf(Y)` of perfect complexes. Equivalently the diagonal is affine, the quasi-coherent sheaves are
compactly generated, and the compact ones are the dualisable ones
(`DerivedGeometry.Prestack.isPerfectQC_iff`). Over a ring that contains the rational numbers these
are the perfect stacks for sheaves over dg algebras
(`DerivedGeometry.Prestack.isPerfectStack_iff_isPerfectQC`).

See more: ben-zvi-francis-nadler-integral-transforms p.17 ; ben-zvi-francis-nadler-integral-transforms p.20
Convention: k is any commutative ring; Perf(Y) is required to be essentially small, as Ind is formed of small infinity-categories; small means u-small; prestacks that are no stacks are allowed. -/
def IsPerfectQC (Y : Prestack k) : Prop :=
  HasAffineDiagonal Y.proj ∧
    (∃ (P : SSet.{u + 1}) (_ : ∀ n, Small.{u} (P.obj n))
      (F : P ⟶ (FurtherNotions.perfectComplexes Y : SSet.{u + 1})), InfinityCat.IsEquivalence F) ∧
      InfinityCat.IsIndCompletion.{u} (FurtherNotions.perfectComplexes Y).ι

end DerivedGeometry.Prestack
