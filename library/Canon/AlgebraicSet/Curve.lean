/-
Irreducible curves in an algebraic set, their function fields, the points of the smooth
projective model as discrete valuation rings, and ideal points.
-/
import Canon.AlgebraicSet.Zariski
import Canon.Lemmas.AlgebraicSet.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Curves in an algebraic set and their ideal points

Let `V` be a set with an algebra `A` of regular functions with values in an algebraically
closed field `k`, and the Zariski topology that `A` defines (see `Canon.AlgebraicSet.Zariski`).

* `AlgebraicSet.Curve A`: an irreducible affine curve in `V`, that is a Zariski closed,
  irreducible subset of dimension one which is an affine variety for the restrictions of the
  regular functions: its coordinate ring is finitely generated and its points are the
  `k`-points of the coordinate ring.
* `AlgebraicSet.Curve.functionField`: its field of rational functions `k(C)`, the fraction
  field of the coordinate ring `A ⧸ I(C)`, where `I(C)` is the ideal
  `AlgebraicSet.vanishingIdeal` of the regular functions that vanish on `C`.
* `AlgebraicSet.Place k K`: a discrete valuation ring of a field `K` over `k`. The closed
  points of the smooth projective model of a curve `C` are the places of `k(C)`, a point `x`
  being given by its local ring `𝒪ₓ`; a rational function is regular at `x` when it lies
  in `𝒪ₓ`.
* `AlgebraicSet.Curve.IsIdealPoint`: the points of the smooth projective model at which the
  birational map to `C` is not defined.
-/

open Topology

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*}

/-- The vanishing ideal of an irreducible subset is prime. -/
theorem vanishingIdeal_isPrime (A : Subalgebra k (V → k)) (Z : Set V)
    (hZ : @IsIrreducible V (zariskiTopology A) Z) : (vanishingIdeal A Z).IsPrime := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hZ.1
    have h1 : (1 : A) ∈ vanishingIdeal A Z := by rw [h]; trivial
    simpa using h1 x hx
  · intro f g hfg
    have h1 : IsClosed[zariskiTopology A] (zeroLocus A {f}) := (isClosed_iff A _).2 ⟨_, rfl⟩
    have h2 : IsClosed[zariskiTopology A] (zeroLocus A {g}) := (isClosed_iff A _).2 ⟨_, rfl⟩
    have h3 := (@isPreirreducible_iff_isClosed_union_isClosed V (zariskiTopology A) Z).1 hZ.2
      _ _ h1 h2 (by
        intro x hx
        have h4 := hfg x hx
        simp only [MulMemClass.coe_mul, Pi.mul_apply, mul_eq_zero] at h4
        simpa [zeroLocus] using h4)
    rcases h3 with h | h
    · left; intro x hx; simpa [zeroLocus] using h hx
    · right; intro x hx; simpa [zeroLocus] using h hx

/-- An irreducible affine curve over an algebraically closed field `k`, lying in a set `V`
with an algebra `A` of regular functions: a Zariski closed, irreducible subset `C` of `V` of
dimension one which, with the restrictions of the regular functions, is an affine variety.
That is, its coordinate ring `A ⧸ I(C)` is a finitely generated `k`-algebra, and the points of
`C` are exactly the `k`-points of the coordinate ring: every homomorphism of `k`-algebras
`A → k` that kills the functions vanishing on `C` is the evaluation at one and only one point
of `C`. For a Zariski closed subset of an affine space `kⁿ`, with the polynomial functions, these
two conditions always hold, and the curves are the irreducible closed subsets of dimension one
(`AlgebraicSet.exists_curve_affineSpace_iff`). In the character variety of a finitely generated
group, too, the curves are the irreducible closed subsets of dimension one
(`CharacterVariety.exists_curve_characterSet_iff`).

See more: chesebro-closed-surfaces-character-varieties p.6; chesebro-closed-surfaces-character-varieties p.5; hara-kitayama-character-varieties-splittings p.20
Convention: a curve is an irreducible affine curve, as in these sources, over an algebraically closed field; an affine variety is coordinate-free: a point set with a finitely generated algebra of functions, each homomorphism of which to `k` is evaluation at a unique point; the curve is a closed subset. -/
structure Curve [IsAlgClosed k] (A : Subalgebra k (V → k)) where
  /-- The set of points of the curve. -/
  carrier : Set V
  /-- The curve is an algebraic subset. -/
  isClosed : IsClosed[zariskiTopology A] carrier
  /-- The curve has dimension one. -/
  dim_eq_one : dim A carrier = 1
  /-- The curve is irreducible (in particular non-empty). -/
  isIrreducible : @IsIrreducible V (zariskiTopology A) carrier
  /-- The coordinate ring of the curve is a finitely generated algebra. -/
  finiteType : Algebra.FiniteType k (A ⧸ vanishingIdeal A carrier)
  /-- The points of the curve are the `k`-points of its coordinate ring. -/
  existsUnique_eval : ∀ φ : A →ₐ[k] k, (∀ f ∈ vanishingIdeal A carrier, φ f = 0) →
    ∃! x, x ∈ carrier ∧ ∀ f : A, φ f = (f : V → k) x

namespace Curve

variable [IsAlgClosed k] {A : Subalgebra k (V → k)}

/-- The ideal `I(C)` of the regular functions that vanish on a curve `C` is prime. -/
instance instIsPrimeVanishingIdeal (C : Curve A) : (vanishingIdeal A C.carrier).IsPrime :=
  vanishingIdeal_isPrime A _ C.isIrreducible

/-- The field of rational functions `k(C)` of an irreducible curve `C`: the field of fractions
of its coordinate ring `A ⧸ I(C)`, where `I(C)` is the ideal of the regular functions on the
ambient algebraic set that vanish at every point of `C`; it is realised as the residue field of
`A` at the prime ideal `I(C)`. The algebra map `A → k(C)` sends a regular function to its
restriction to `C`. Every rational function is a quotient of regular ones
(`AlgebraicSet.Curve.exists_eq_algebraMap_div`), and a regular function is zero in `k(C)` exactly if
it vanishes on `C` (`AlgebraicSet.Curve.algebraMap_functionField_eq_zero_iff`).

See more: chesebro-closed-surfaces-character-varieties p.6 -/
abbrev functionField (C : Curve A) : Type _ :=
  (vanishingIdeal A C.carrier).ResidueField

/-- The restriction to a curve `C` of a regular function `f` on the ambient algebraic set, as a
rational function on `C`: the image of `f` under the algebra map `A → k(C)`. -/
noncomputable abbrev restrict (C : Curve A) (f : A) : C.functionField :=
  algebraMap A C.functionField f

end Curve

/-- A place of a field `K` over a subfield `k`: a discrete valuation ring of `K` that contains
`k`, given as a valuation subring. When `K` is the function field of an irreducible affine curve
`C`, the places of `K` are the closed points of the smooth projective model of `C`, which is a
smooth projective curve with the normalisation of `C` as an open subset, and the ring of a point
`x` is its local ring `𝒪ₓ`, the rational functions regular at `x`
(`Checks.SmoothModel.exists_smoothProjectiveModel`; for every such smooth projective curve
`Checks.IdealPointModel.exists_equiv_isIdealPoint_iff`).

See more: chesebro-closed-surfaces-character-varieties p.6 -/
structure Place (k K : Type*) [Field k] [Field K] [Algebra k K] where
  /-- The valuation ring of the place: the elements of `K` without a pole at it. -/
  ring : ValuationSubring K
  /-- The valuation ring contains the constants. -/
  algebraMap_mem : ∀ c : k, algebraMap k K c ∈ ring
  /-- The valuation ring is a discrete valuation ring. -/
  isDiscreteValuationRing : IsDiscreteValuationRing ring

namespace Place

instance instIsDiscreteValuationRing (k K : Type*) [Field k] [Field K] [Algebra k K]
    (x : Place k K) : IsDiscreteValuationRing x.ring :=
  x.isDiscreteValuationRing

end Place

/-- A point `x` of the smooth projective model of a curve `C` is an ideal point of `C` when
the birational map from the smooth projective model to `C` is not defined at `x`: some
regular function on the ambient algebraic set, restricted to `C`, has a pole at `x`.  These are
the closed points of the model outside the normalisation of `C`
(`Checks.IdealPointModel.exists_equiv_isIdealPoint_iff`).

See more: chesebro-closed-surfaces-character-varieties p.6; hara-kitayama-character-varieties-splittings p.20 -/
def Curve.IsIdealPoint [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A)
    (x : Place k C.functionField) : Prop :=
  ∃ f : A, C.restrict f ∉ x.ring

end AlgebraicSet
