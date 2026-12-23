/-
Affine symplectic varieties in the sense used for Hamiltonian varieties.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Affine symplectic varieties

## Main definitions

* `PoissonAlgebra.IsNondegenerateAt`: nondegeneracy at a closed point.
* `PoissonAlgebra.IsHolomorphicSymplecticVariety`: symplectic on the whole smooth locus.
* `PoissonAlgebra.IsGenericallySymplecticNormalVariety`: normal, symplectic on a dense open set.
-/

noncomputable section

namespace PoissonAlgebra

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The bracket is nondegenerate on the cotangent space `𝔪 / 𝔪²` at a maximal ideal: a function
in `𝔪` whose brackets all lie in `𝔪` lies in `𝔪²`. -/
def IsNondegenerateAt (P : PoissonAlgebra ℂ A) (m : Ideal A) : Prop :=
  ∀ a ∈ m, (∀ b, P.bracket a b ∈ m) → a ∈ m ^ 2

/-- The Poisson algebra is the coordinate ring of an affine **holomorphic symplectic variety**: a
reduced algebra of finite type over `ℂ` whose bracket is nondegenerate at every smooth closed
point, that is, at every maximal ideal with regular local ring it induces a nondegenerate pairing
on `𝔪 / 𝔪²`.  These are the brackets of the symplectic forms on the smooth locus
(`PoissonAlgebra.isHolomorphicSymplecticVariety_iff`).  On a normal variety every symplectic form on
the smooth locus comes from exactly one such bracket:
`PoissonAlgebra.SymplecticForm.existsUnique_isHolomorphicSymplecticVariety`.

Convention: varieties are affine and reduced and may be singular or reducible, and need not be normal; smooth points are the regular ones, as `ℂ` is perfect. 

The page does not say how singular its varieties may be, and no statement depends on it.  Take any
class that contains the smooth varieties and is closed under isomorphisms, products and composition.
If it contains the closure of the smallest nilpotent orbit of `E₆`, then it contains all values of
the theory of `SL₃` (`Supplements.MooreTachikawa.exists_scaled_theory_specialLinear_three`).
These values also have the action of `ℂ^×` that the page asks for.  The cone over a smooth plane
cubic, which is allowed here, has no such action (`PoissonAlgebra.isEmpty_scaling_cubicCone`), so it
is no value on the page.

The variety need not be normal.  On the page, as we read it, two varieties that share a group are composed by
symplectic reduction, and with this reading a composite of smooth ones can fail to be normal: four symplectic planes
reduced by `SL₂` are two cones that meet in a point.

See more: moore-tachikawa-2d-tqfts-whose p.5 -/
structure IsHolomorphicSymplecticVariety (P : PoissonAlgebra ℂ A) : Prop where
  /-- The algebra is of finite type. -/
  finiteType : Algebra.FiniteType ℂ A
  /-- The algebra is reduced. -/
  isReduced : IsReduced A
  /-- The bracket is nondegenerate at the smooth closed points. -/
  nondegenerate : ∀ (m : Ideal A) [m.IsMaximal],
    IsRegularLocalRing (Localization.AtPrime m) → P.IsNondegenerateAt m

/-- The Poisson algebra is the coordinate ring of a normal affine complex variety whose Poisson
structure is nondegenerate on a dense open set: it is reduced and of finite type, its local
rings at maximal ideals are integrally closed domains, and some dense open subset of the
spectrum has all its closed points smooth with nondegenerate bracket, so that the bracket is there
that of a symplectic form (`PoissonAlgebra.isGenericallySymplecticNormalVariety_iff`).

See more: Ginzburg–Kazhdan, construction of symplectic varieties arising in Sicilian theories (2018)
Convention: a normal variety may be disconnected. -/
structure IsGenericallySymplecticNormalVariety (P : PoissonAlgebra ℂ A) : Prop where
  /-- The algebra is of finite type. -/
  finiteType : Algebra.FiniteType ℂ A
  /-- The algebra is reduced. -/
  isReduced : IsReduced A
  /-- The local rings at closed points are domains. -/
  isDomain : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m)
  /-- The local rings at closed points are integrally closed. -/
  isIntegrallyClosed : ∀ (m : Ideal A) [m.IsMaximal],
    IsIntegrallyClosed (Localization.AtPrime m)
  /-- A dense open set consists of smooth points with nondegenerate bracket. -/
  exists_dense_open : ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ Dense U ∧
    ∀ (m : Ideal A) [hm : m.IsMaximal], (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ U →
      IsRegularLocalRing (Localization.AtPrime m) ∧ P.IsNondegenerateAt m

end PoissonAlgebra
