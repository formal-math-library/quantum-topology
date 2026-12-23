import Canon.DerivedGeometry.CotangentSpace
import Mathlib.CategoryTheory.Abelian.Ext

/-!
# Tangent complexes

The tangent complex of a prestack at a point over an algebra `K` is the dual of the cotangent
space there.

## Main definitions

* `DerivedGeometry.Prestack.IsTangentComplex Y σ K T`: `T` is the tangent complex of `Y` at `σ`.
* `DerivedGeometry.Prestack.IsTangentCohomology Y σ K W`: `W` is its cohomology.
-/

noncomputable section

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The dual complex `Hom_K(L, K)` of a chain complex `L`: in degree `i` it consists of the maps
from `L i` to `K`. -/
abbrev dualComplex {K : CommAlgCat.{u} k} (L : ChainComplex (ModuleCat.{u} K) ℤ) :
    CochainComplex (ModuleCat.{u} K) ℤ :=
  L.linearYonedaObj K (ModuleCat.of K K)

/-- The cohomology of the dual complex. -/
abbrev dualCohomology {K : CommAlgCat.{u} k} (L : ChainComplex (ModuleCat.{u} K) ℤ) (i : ℤ) :
    ModuleCat.{u} K :=
  (dualComplex L).homology i

namespace Prestack

variable (Y : Prestack k) (σ : Y.points _⦋0⦌)

/-- The complex `T` is the *tangent complex* of `Y` at the point `σ` over the algebra `K`: `Y` has a
perfect cotangent space `L` at `σ`, a bounded complex of finitely generated projective modules, and
`T` is its dual `Hom_K(L, K)`, up to quasi-isomorphism.

See more: arinkin-gaitsgory-singular-support p.20 ; arinkin-gaitsgory-singular-support p.130
Convention: T(Y) is read at one point σ, as T(Y)|_S for S = Spec K: the naive dual of the cotangent space T*(Y)|_S, which must be perfect, as in the source. T is a complex up to quasi-isomorphism, as the objects of QCoh(S) are. -/
def IsTangentComplex (K : CommAlgCat.{u} k) (T : CochainComplex (ModuleCat.{u} K) ℤ) : Prop :=
  ∃ L : ChainComplex (ModuleCat.{u} K) ℤ, IsCotangentSpace K Y σ L ∧
    (∀ i, Module.Finite K (L.X i) ∧ Module.Projective K (L.X i)) ∧
      {i | Nontrivial (L.X i)}.Finite ∧ ∃ f : dualComplex L ⟶ T, QuasiIso f

/-- `W` is the *cohomology of the tangent complex* of `Y` at the point `σ` over the algebra `K`: the
module `W i` is its cohomology in degree `i`.

See more: arinkin-gaitsgory-singular-support p.20 ; arinkin-gaitsgory-singular-support p.130
Convention: cohomological degrees; W is the cohomology alone, and the complex is IsTangentComplex. T(Y) is read at one point σ, as T(Y)|_S for S = Spec K: the naive dual of the cotangent space T*(Y)|_S, which must be perfect, as in the source. -/
def IsTangentCohomology (K : CommAlgCat.{u} k) (W : ℤ → ModuleCat.{u} K) : Prop :=
  ∃ T : CochainComplex (ModuleCat.{u} K) ℤ, IsTangentComplex Y σ K T ∧
    ∀ i, Nonempty (W i ≅ T.homology i)

end Prestack

end DerivedGeometry

end
