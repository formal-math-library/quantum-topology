/-
Systems of orientations carried along maps of symmetric products, and signs of strips of families.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.HeegaardFloer.IntegralHomology

/-!
# Carried orientations and signs of strips

A map of symmetric products that respects the tori carries the representatives of classes of
disks, with their operators, from the one side to the other; so a system of orientations on the
one side is compared with one on the other.  The comparison allows a change of orientation at
each generator and a path of almost complex structures along which the operators are deformed.

A strip of index zero that is holomorphic for a family of almost complex structures has a sign:
the family is cut off at an earlier and earlier time until it is the path at the incoming end,
and the orientation of that path is transported to the linearised operator of the strip.

## Main definitions

* `FarFloer.ContactIndependence.CarriesOrientation`: one system of orientations is carried to
  another, with signs at the generators.
* `FarFloer.ContactIndependence.HasStripSign`: the sign of a strip of index zero of a family.
* `FarFloer.ContactIndependence.signedStripCount`: the signed count of such strips.
-/

open scoped Manifold ContDiff
open Set SingularInstanton HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.ContactIndependence

variable {d d' : ℕ}

/-- A vector of `ℂ^d` placed in `ℂ^{d'}` along an embedding of the index sets, zero elsewhere. -/
def extendCoord (e : Fin d ↪ Fin d') (v : Fin d → ℂ) : Fin d' → ℂ :=
  Function.extend e v 0

/-- The coordinates of a vector of `ℂ^{d'}` at the indices in the image of an embedding. -/
def restrictCoord (e : Fin d ↪ Fin d') (w : Fin d' → ℂ) : Fin d → ℂ :=
  w ∘ e

/-- The border of the larger operator that extends the vectors of `b` by zero and applies its
functions to the restricted sections. -/
def extendBorder (e : Fin d ↪ Fin d') : StripBorder d → StripBorder d'
  | ⟨m, n, ψ, Q, M⟩ =>
    ⟨m, n, fun j => extendCoord e ∘ ψ j, fun ξ => Q (restrictCoord e ∘ ξ), M⟩

/-- The border with no unknown and no equation, the framing of an invertible operator. -/
def emptyBorder (d : ℕ) : StripBorder d :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {X' : Type*} [TopologicalSpace X']
  [ChartedSpace (Fin d' → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']

/-- The representative `r'` is the image of `r` under the map `F` on the set `U`: the map of `r`
stays in `U`, that of `r'` is its composite with `F`, and on the coordinates along `e` the frame of
`r'` is the image of that of `r` under the differential of `F`. -/
def IsImageRep (U : Set X) (F : X → X') (e : Fin d ↪ Fin d') (r : StripRep d X)
    (r' : StripRep d' X') : Prop :=
  ∀ p ∈ HeegaardFloer.strip, r.map p ∈ U ∧ r'.map p = F (r.map p) ∧
    ∀ v, r'.frame p (extendCoord e v) =
      (show Fin d' → ℂ from
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) F (r.map p) (r.frame p v))

/-- The operator `D'` is the operator `D` on the coordinates along `e`, and these split off: it
commutes with the inclusion of the sections and with their restriction.  On the coordinates away
from `e` it does not depend on the time: it commutes with translations there. -/
def IsSplitOff (e : Fin d ↪ Fin d') (D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ)
    (D' : (ℝ × ℝ → Fin d' → ℂ) → ℝ × ℝ → Fin d' → ℂ) : Prop :=
  (∀ ξ ∈ stripSections d, D' (extendCoord e ∘ ξ) = extendCoord e ∘ D ξ) ∧
    (∀ ξ' ∈ stripSections d', restrictCoord e ∘ D' ξ' = D (restrictCoord e ∘ ξ')) ∧
    ∀ ξ' ∈ stripSections d', restrictCoord e ∘ ξ' = 0 →
      ∀ c : ℝ, D' (stripShift c ξ') = stripShift c (D' ξ')

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

/-- The system of orientations `o'` is *induced* from `o` by the map `F` of symmetric products, up
to the signs `ε` at the generators: it is then the image `d_*` under a diffeomorphism, or a system
on a stabilisation, where `F` appends the crossing to a tuple.  The orientation of a
determinant line is pushed forward by the differential of `F`: the operator over the image class
is that over the class, transported along the paths `L τ` from the path `L 0` of `o` to `L 1`,
plus the summand in the added coordinates.  A framing of the first is one of the sum only when
that summand is invertible, and its empty framing orients it by one.  So the framing carried over
has `ε x ε y` times the sign that transport along `L` gives.
A diffeomorphism has `U` everything and equal dimensions `d' = d`; a stabilisation has `d' = d + 1`
and adds the crossing point on the tuples off the disc.

This notion, which no theorem uses, treats as one what are three notions: use
`IsImageOrientation` for a diffeomorphism, `IsStabilisedOrientation` for a stabilisation and
`StatementNotions.IsTransportAlong` for a path of structures.  What is wrong with it: nothing is asked
of `F`, of the paths `L τ` or of the dimensions.  Where these do not fit together, as for `d' < d`
or for an `F` that does not carry `L 1` to `J'`, there may be no operators to compare, and then
every system is carried to every other one.

See more: ozsvath-szabo-holomorphic-disks p.92 ; ozsvath-szabo-holomorphic-disks p.29 ; jtz-naturality-mapping-class p.109
Convention: for `d ≤ d' ≤ d + 1` (for `d' < d` nothing is asked); one pair of paths; `F` read on `U` alone; the split-off part is invertible (forced by an extended framing), constant in time, oriented by one; coordinates numbered in any way; nothing is said of classes lacking such a representative and image. -/
def CarriesOrientation (U : Set X) (F : X → X')
    (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')
    (o : CoherentOrientation 𝒥 Tα Tβ) (o' : CoherentOrientation 𝒥' Tα' Tβ')
    (ε : ↥(Tα ∩ Tβ) → ℤˣ) : Prop :=
  L 0 ∈ 𝒥 ∧ J' ∈ 𝒥' ∧
    ∀ (x y : ↥(Tα ∩ Tβ)) (x' y' : ↥(Tα' ∩ Tβ')), F x = x' → F y = y' →
    ∀ (φ : WhitneyClass Tα Tβ (x : X) y) (φ' : WhitneyClass Tα' Tβ' (x' : X') y')
      (e : Fin d ↪ Fin d') (r : StripRep d X) (r' : StripRep d' X') (f b : StripBorder d) (σ : ℤ),
      r.IsOver φ → r'.IsOver φ' → IsImageRep U F e r r' →
      IsSplitOff e (r.operator (L 1)) (r'.operator J') →
      f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d) →
      TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d) (stripForms d)
        f b σ →
      (extendBorder e b).IsFraming (r'.operator J')
        (stripSections d') (stripTargets d') (stripForms d') →
        o'.sign φ' J' r' (extendBorder e b) =
          (ε x * ε y : ℤˣ) * (σ * o.sign φ (L 0) r f)

/-- The family over the strip cut off smoothly at the time `c`: the times up to `c` keep their
structures and those after `c + 1` have the structures of `c`. -/
def cutFamily (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) (c : ℝ) : StripFamily 𝓘(ℝ, Fin d → ℂ) X :=
  fun s t => K s (t + Real.smoothTransition (t - c) * (c - t))

/-- The times from `-(|T| + 2)` at `τ = 0` to `|T| + 2` at `τ = 1`, at uniform speed: they pass
over the interval between `-T` and `T`. -/
def sweepTime (T τ : ℝ) : ℝ :=
  (2 * τ - 1) * (|T| + 2)

/-- The path of families from `K` cut off before the time `-T` to `K` cut off after `T`: at `τ` it
is cut off at the time `sweepTime T τ`. -/
def cutPath (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) (T τ : ℝ) : StripFamily 𝓘(ℝ, Fin d → ℂ) X :=
  cutFamily K (sweepTime T τ)

/-- The strip `u` of index zero in the class `φ`, holomorphic for the family `K` that is the path
`J` before the time `-T` and constant after `T`, *has the sign* `ε` for the orientations `o`: for
a linearisation along it the orientation that `o` gives to the operator of `J` is carried, along
the families cut off at times from before `-T` to after `T`, to the empty framing with this sign.
By `FarFloer.ContactIndependence.hasStripSign_iff_exists_ray` this is the transport of an
orientation of the determinant line to the isomorphism at the end, which is compared with the
canonical orientation there. A strip of a family of a Heegaard diagram whose linearisation is
invertible has exactly one sign, and this is one or minus one
(`FloerTheory.OrientationTransport.existsUnique_hasStripSign`).

See more: ozsvath-szabo-holomorphic-disks p.48 ; ozsvath-szabo-holomorphic-disks p.29
Convention: o is the system at the incoming end and J one of its paths; cut families keep both ends nondegenerate; a strip with no invertible linearisation has no sign; users take K equal to J before -T and constant after T, which is not asked; for such strip families the sign is unique and ±1. -/
def HasStripSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) (T : ℝ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (u : C(Metric.closedBall (0 : ℂ) 1, X)) (ε : ℤ) : Prop :=
  J ∈ 𝒥 ∧ u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ (x : X) y φ ∧
    ∃ (r : StripRep d X) (f : StripBorder d) (σ : ℤ),
      r.IsOver φ ∧ (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p)) ∧
      IsFamilyLinearization r K ∧
      (emptyBorder d).IsFraming (familyOperator r K) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      f.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
      TransportSign (fun τ => familyOperator r (cutPath K T τ))
        (stripSections d) (stripTargets d) (stripForms d) f (emptyBorder d) σ ∧
      ε = σ * o.sign φ J r f

/-- The sum of the signs of a strip of a family: its sign, as it has one at most, and zero if it
has none. -/
def stripSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) (T : ℝ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (u : C(Metric.closedBall (0 : ℂ) 1, X)) : ℤ :=
  ∑ᶠ ε ∈ {ε : ℤ | HasStripSign o J K T φ u ε}, ε

section Count

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b : Fin d → Set S}
  {𝒥s : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

open Classical in
/-- The *signed count of the strips of index zero* of the family `K` from `x` to `y` with
multiplicity `n` at `z`: the sum of their signs for the orientations `o`. For a regular family
between two generic paths, on a diagram admissible for the `Spin^c` structure of `x` and `y`, these
strips are finitely many, each of them has exactly one sign, `1` or `-1`, and the count is the sum
of these signs: `FarFloer.ContactIndependence.signedStripCount_eq_sum_of_mem_genericPaths`. Modulo
two it is the count without signs:
`FarFloer.ContactIndependence.intCast_signedStripCount_of_mem_genericPaths`. For a transverse family
between two generic paths these counts are the coefficients of a chain map over the integers that
induces an isomorphism on homology
(`FarFloer.ContactIndependence.exists_inducesOnHomology_signedStripCount`).

See more: ozsvath-szabo-holomorphic-disks p.48
Convention: the count of `continuationCount` with signs over ℤ; a class is counted when zero is its one index and `n` its one multiplicity; a strip without a sign adds zero and an infinite sum is zero. -/
def signedStripCount (z : S) (o : CoherentOrientation 𝒥s (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ)
    (x y : ↥(torus a ∩ torus b)) (n : ℤ) : ℤ :=
  ∑ᶠ φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y,
    if (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
        ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n then
      ∑ᶠ u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b)
          (x : SymmetricProductSpace S d) y φ,
        stripSign o J K T φ u
    else 0

end Count

end FarFloer.ContactIndependence

end
