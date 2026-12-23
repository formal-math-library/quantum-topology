/-
Families of bundles on the formal disc and the punctured disc, with connections.
-/
import Canon.AffineGroup.GaugeTransform
import Canon.CharacterStack.Torsor
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.RingHom.Etale

/-!
# Connections on families of bundles on the formal disc

Let `k` be a field, `G = Spec H` an affine group scheme over `k` and `R` a commutative
`k`-algebra; for connections `G` is of finite type.  Fix the coordinate `t` of the formal disc, so that the functions on the
disc with parameters in `R` are `R⟦t⟧` and those on the punctured disc are `R⸨t⸩`.  A bundle on
either is a torsor over the corresponding ring; on the punctured disc it must in addition become
trivial after an étale cover of the parameters.  A connection on the trivial bundle is `∇₀ + φ`
for a one-form `φ` with values in the Lie algebra of `G`; the form `f dt` is recorded by its
coefficient `f`, and `d` by `d/dt`.

## Main definitions

* `FormalDisc.Bundle k H R`: families of bundles on the disc.
* `FormalDisc.PuncturedBundle k H R`: families of bundles on the punctured disc.
* `FormalDisc.Connection k H R`, `FormalDisc.PuncturedConnection k H R`: connections on the
  trivial families.
* `FormalDisc.Connection.gauge`: gauge transformations on the disc.  Those on the punctured disc
  are `AffineGroup.gauge (LaurentSeries.derivationT k R)`, by the same formula.
-/

open scoped LaurentSeries PowerSeries

noncomputable section

universe u

namespace FormalDisc

open AffineGroup

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (R : Type u) [CommRing R] [Algebra k R]

/-- An **`R`-family of `G`-bundles on the formal disc** `D = Spec k⟦t⟧`, for `G = Spec H`: a
principal `G`-bundle over `Spec R⟦t⟧`, that is a torsor under `G` over this affine scheme.

See more: frenkel-gaitsgory-local-geometric-langlands p.16
See more: frenkel-gaitsgory-local-geometric-langlands p.15
Convention: `G` is any affine group scheme over a field `k`, given by its coordinate ring; bundles are torsors in the sense of `AffineGroup.Torsor`, with `G` acting on the right. -/
abbrev Bundle : Type (u + 1) :=
  Torsor k H R⟦X⟧

/-- An **`R`-family of `G`-bundles on the punctured disc** `D× = Spec k⸨t⸩`: a principal
`G`-bundle over `Spec R⸨t⸩` that becomes trivial étale locally on `Spec R`.  The latter means
that for some faithfully flat étale `R → R'` the bundle has a section over `Spec R'⸨t⸩`, which
is the same as a trivialisation there.

See more: frenkel-gaitsgory-local-geometric-langlands p.16
See more: frenkel-gaitsgory-local-geometric-langlands p.15
Convention: the parameter cover is a single affine scheme, which is enough as `Spec R` is quasi-compact. -/
structure PuncturedBundle : Type (u + 1) where
  /-- The bundle over `Spec R⸨t⸩`. -/
  torsor : Torsor k H R⸨X⸩
  /-- The bundle has a section after an étale cover of the parameters. -/
  etale_locally_trivial : ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (f : R →ₐ[k] R'),
    f.toRingHom.Etale ∧ f.toRingHom.FaithfullyFlat ∧
      ∃ p : torsor.carrier →ₐ[k] R'⸨X⸩, p.comp torsor.str = LaurentSeries.mapCoeffAlgHom f

/-- A **connection on the trivial `R`-family on the formal disc**, `∇₀ + φ` with `∇₀` the
tautological connection: it is given by `φ ∈ 𝔤 ⊗ R⟦t⟧ dt`.

See more: frenkel-gaitsgory-local-geometric-langlands p.16
See more: frenkel-gaitsgory-local-geometric-langlands p.15
Convention: `φ = f dt` is recorded by `f`, a linear map `H → R⟦t⟧` obeying the Leibniz rule at the unit of `G`; as `G` is of finite type these maps are the elements of `𝔤 ⊗ R⟦t⟧`. -/
abbrev Connection [Algebra.FiniteType k H] : Type u :=
  lieForms k H R⟦X⟧

/-- A **connection on the trivial `R`-family on the punctured disc**, `∇₀ + φ` with
`φ ∈ 𝔤 ⊗ R⸨t⸩ dt`.

See more: frenkel-gaitsgory-local-geometric-langlands p.16
See more: frenkel-gaitsgory-local-geometric-langlands p.15
Convention: `φ = f dt` is recorded by `f`, a linear map `H → R⸨t⸩` obeying the Leibniz rule at the unit of `G`; as `G` is of finite type these maps are the elements of `𝔤 ⊗ R⸨t⸩`. -/
abbrev PuncturedConnection [Algebra.FiniteType k H] : Type u :=
  lieForms k H R⸨X⸩

variable {k H R}

/-- The **gauge transformation** of a connection on the trivial family on the disc by
`g ∈ G(R⟦t⟧)`: it takes `∇₀ + φ` to `∇₀ + Ad_g φ - (dg) g⁻¹`, with `d` the `R`-linear
differential in `t`.

See more: frenkel-gaitsgory-local-geometric-langlands p.16
See more: frenkel-gaitsgory-local-geometric-langlands p.15
Convention: `Ad_g φ` and `(dg) g⁻¹` are computed by convolution in `Hom(H, R⟦t⟧)`, in which the latter is the pullback along `g` of the right-invariant Maurer–Cartan form; this is the order for which gauge transformations compose as a left action. -/
def Connection.gauge [Algebra.FiniteType k H] (g : Points k H R⟦X⟧) (φ : Connection k H R) : Connection k H R :=
  AffineGroup.gauge (PowerSeries.derivationT k R) g φ

end FormalDisc
