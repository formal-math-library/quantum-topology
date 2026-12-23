import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.Lemmas.StableHomotopy.Fiber
import Canon.Lemmas.StableHomotopy.FibreSphere
import Mathlib.Analysis.Complex.Exponential

/-!
# The partition function on the sphere and its Type

Freed–Hopkins, Remark 7.28 and Example B.5: a continuous invertible field theory assigns a
`ℤ(1)`-torsor to a closed manifold, where `ℤ(1) = 2π√-1 ℤ` is the kernel of the exponential, and
an equivariant theory `F : Σᵐ MTH_m^β → Σᵐ⁺¹ Iℤ(1)^γ` assigns to the sphere `Sᵐ`, which is
diffeomorphic to `βSᵐ`, a `ℤ(1)`-torsor `F(Sᵐ)` with involution. Such a torsor has Type P when it
is isomorphic to a fibre of `exp : ℂ → ℂˣ` over a positive real number, with complex conjugation,
and Type N for a negative real number.

Here the torsor is made from a map of `ℤ/2`-spectra `p` that represents the composite of `F` with
the collapse map `Σᵐ (BH_{m+1}^β)₊ → Σᵐ MTH_m^β` of the universal family of `m`-spheres. The
sphere is a fibre of that family; its class `s` lies in `π_m` of the source. The classes in `π_m`
of the homotopy fibre of `p` that lie over `s` are the classes of null-homotopies of `p` on the
sphere; the group `π_m` of the loops of the target, which is `π_{m+1}` of the target, acts on
them through the inclusion of the loops in the homotopy fibre, and the generator of `ℤ/2` acts on
them through its action on the homotopy fibre.

## Main definitions

* `Complex.IsTypePTorsor d θ L`: the set `L`, with the action of a group through `d` and the map
  `θ`, is a `ℤ(1)`-torsor with involution of Type P.
* `GSpectrum.Hom.HasTypePAt p m s`: the torsor with involution that an equivariant map `p` assigns
  to a class `s` in `π_m` of its source has Type P.
* `SymmetryType.Stabilization.sphereClass T k`: the class of the fibre sphere of the universal
  family of `m`-spheres, `m = n + k`.
* `SymmetryType.Stabilization.HasTypePOnSphere T k F`: the partition function of `F` on the sphere
  has Type P.
-/

universe u

open Matrix CategoryTheory StiefelThom
open scoped unitInterval

/-- A `ℤ(1)`-torsor with involution of Type P, where `ℤ(1) = 2π√-1 ℤ` is the kernel of the
exponential `exp : ℂ → ℂˣ`: the torsor is isomorphic to a fibre `exp⁻¹(r)` of the exponential over
a positive real number `r`, on which `ℤ(1)` acts by addition, with complex conjugation as the
involution. The torsor is given as a set `L` of elements of a group `M`, on which a group `K`
acts by `a • x = d a * x` through a homomorphism `d : K → M`, with a map `θ : M → M`. The
definition asks for an isomorphism `κ` of `K` with `ℤ(1)`, a homomorphism `K → ℂ` that is
injective with image the kernel of the exponential, and for a function `e` that takes `L`
bijectively to `exp⁻¹(r)`, such that `L` is closed under the action and under `θ`, the action of
`a` corresponds to the addition of `κ a`, and `θ` corresponds to complex conjugation.

See more: freed-hopkins-reflection-positivity-invertible-phases p.117
See more: freed-hopkins-reflection-positivity-invertible-phases p.60
Convention: the groups `K` and `M` are written multiplicatively, as the homotopy groups of spectra are; the source's torsor is the case of the group `K = ℤ(1)`, and an isomorphism `κ` of `K` with `ℤ(1)` is asked to exist; the set `L` need not be all of `M`, and nothing is asked of `θ` or `e` outside `L`. -/
def Complex.IsTypePTorsor {K M : Type*} [Group K] [Group M] (d : K →* M) (θ : M → M)
    (L : Set M) : Prop :=
  ∃ (r : ℝ) (κ : K →* Multiplicative ℂ) (e : M → ℂ), 0 < r ∧ Function.Injective κ ∧
    Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} ∧
    Set.BijOn e L {z | Complex.exp z = r} ∧
    ∀ x ∈ L, (θ x ∈ L ∧ e (θ x) = (starRingEnd ℂ) (e x)) ∧
      ∀ a : K, d a * x ∈ L ∧ e (d a * x) = Multiplicative.toAdd (κ a) + e x

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The action of an element `g` of `G` on the homotopy fibre of an equivariant map `f : X → Y`
of naive `G`-spectra: `g` acts on the points of `X` and on the paths in `Y`. -/
def Hom.fiberAct {X Y : GSpectrum.{u} G} (f : X ⟶ Y) (g : G) :
    SequentialSpectrum.fiber f.hom ⟶ SequentialSpectrum.fiber f.hom :=
  SequentialSpectrum.fiberMap (X.actMap g) (Y.actMap g)
    (SequentialSpectrum.hom_ext fun n x => (f.hom_act n g x).symm)

/-- The partition function of an equivariant map `p : A → Y` of naive `ℤ/2`-spectra on a class
`s` in `π_m A` has Type P. A theory `p` with values in `Y = Σᵐ⁺¹ Iℤ(1)^γ` assigns to a closed
manifold a `ℤ(1)`-torsor, the classes of null-homotopies of `p` on the manifold, and to a family
of closed manifolds a `ℤ(1)`-torsor over the base of the family, with an involution when the
family has one. The class `s` is taken with the family of all its representatives, whose base is
connected: the classes in `π_m` of the homotopy fibre of `p` that lie over `s` are the components
of the total space of the torsor over that family, that is, the torsor of one representative
modulo the monodromy of the family, which is the image of `π_{m+1} A → π_{m+1} Y`. The group
`π_m (ΩY)`, which is `π_{m+1} Y = ℤ(1)`, acts on these classes through the inclusion
`ΩY → fib p` of the loops, and the involution is the action of `-1` on the homotopy fibre, on the
points of `A` and on the paths in `Y`. The condition is that the classes over `s`, with this
action and this involution, form a `ℤ(1)`-torsor with involution that is isomorphic to a fibre of
`exp : ℂ → ℂˣ` over a positive real number, with complex conjugation (`Complex.IsTypePTorsor`):
the torsor over the family is then constant, with fibre of Type P. This is the case of the
partition function of the universal family of spheres, a torsor with involution over a connected
base with the trivial involution (proof of Theorem 7.30); for a family with monodromy the classes
over `s` are not a `ℤ(1)`-torsor, and the condition fails. There is no monodromy when every
element of `π_{m+1} A` has finite order, since `ℤ(1)` has no such element but zero: this is so for
one manifold, where `A` is `Σᵐ` of the sphere spectrum and `s` the unit class, and for the
universal family of spheres of a compact Lie group. The notion is stated for every equivariant map
`p`, every degree `m` and every class `s`: it also fails when the group `π_m (ΩY)` is not
isomorphic to `ℤ(1)`, or when no class of the homotopy fibre lies over `s`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.60
See more: freed-hopkins-reflection-positivity-invertible-phases p.38
Convention: the source's torsor of a `β`-fixed manifold, or fibre of a family, is the case `A = Σᵐ S`, `s` the unit class, `p` the theory composed with its map: there, as for the sphere family, `π_{m+1} A` is torsion: no monodromy, the classes over `s` are `E_λ`. With monodromy, or if `π_m (ΩY) ≇ ℤ(1)`: false. -/
def Hom.HasTypePAt {A Y : GSpectrum.{0} ℤˣ} (p : A ⟶ Y) (m : ℤ)
    (s : A.toSequentialSpectrum.homotopyGroup m) : Prop :=
  Complex.IsTypePTorsor
    (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m)
    (SequentialSpectrum.Hom.homotopyGroupMap (p.fiberAct (-1)) m)
    {x | SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p.hom) m x = s}

end GSpectrum

namespace SymmetryType.Stabilization

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The class of the sphere `Sᵐ`, `m = n + k`, in `π_m` of the source `Σᵐ (BH_{m+1}^β)₊` of the
collapse map of the universal family of `H_m`-spheres: the class of the fibre sphere over the point
of `BH_{m+1}^β` given by the vertex `1` of Milnor's join and the sheet `1`. The fibre of the
family over that point is the sphere `H_{m+1}/H_m = Sᵐ`, the boundary of the disc `Dᵐ⁺¹`, and the
collapse map takes the class to the class of that sphere, with the `H_m`-structure that it has as
the boundary of the disc. -/
noncomputable def sphereClass (k : ℕ) :
    (reflectionSpectrum (sign (T.extendedRep (k + 1))) (rotation (T.extendedRep (k + 1)))
      (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k)).toSequentialSpectrum.homotopyGroup
        (n + k : ℕ) :=
  fibreClass (rotation (T.extendedRep (k + 1)))
    ((MilnorJoin.vertex 1, 1) : ReflectionJoin (sign (T.extendedRep (k + 1)))
      (MonoidHom.id (T.extendedGroup (k + 1))))

/-- A class `F : Σᵐ MTH_m^β → Y` of maps of Borel `ℤ/2`-spectra, for `m = n + k`, has partition
function of Type P on the sphere `Sᵐ`. For `Y = Σᵐ⁺¹ Iℤ(1)^γ` the value `F(Sᵐ)` is a
`ℤ(1)`-torsor with involution, and the condition is that it is isomorphic to a fibre of
`exp : ℂ → ℂˣ` over a positive real number, with complex conjugation.

The torsor is formed from a representative of `F` on the universal family of `H_m`-spheres, of
which `Sᵐ` is the fibre: an equivariant map `p : A' → Y'` of naive `ℤ/2`-spectra with Borel weak
equivalences `w : A' → Σᵐ (BH_{m+1}^β)₊` and `v : Y → Y'` such that `p` represents the composite
of `w`, the collapse map of the family, `F` and `v`, and the class `s` in `π_m A'` that `w` takes
to the class of the fibre sphere. The condition is that the value of `p` on `s` has Type P,
`GSpectrum.Hom.HasTypePAt`, for one such representative; it then holds for every representative
of `F`. For a compact Lie group `H_{m+1}`, as in the source, the universal family of spheres has no
monodromy, since every element of `π_{m+1}` of its source `Σᵐ (BH_{m+1}^β)₊` has finite order.

See more: freed-hopkins-reflection-positivity-invertible-phases p.60
See more: freed-hopkins-reflection-positivity-invertible-phases p.61
Convention: the sphere `Sᵐ`, with the `H_m`-structure that it has as the boundary of the disc, is the fibre of the universal family of `H_m`-spheres over `BH_{m+1}`, and `F(Sᵐ)` is read, as in the source's proof of Theorem 7.30, from the composite of `F` with the collapse map of that family, at the class of the fibre sphere. The classes of Borel `ℤ/2`-spectra are morphisms of the localization, so the torsor is formed from a representing map `p` between spectra weakly equivalent to the source and the target, and the condition asks for one representative whose torsor has Type P. For a target `Y` whose group `π_{m+1}` is not isomorphic to `ℤ(1)` no class has the property. -/
def HasTypePOnSphere (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y) : Prop :=
  ∃ (A' Y' : GSpectrum.{0} ℤˣ)
    (w : A' ⟶ reflectionSpectrum (sign (T.extendedRep (k + 1)))
      (rotation (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k))
    (p : A' ⟶ Y') (v : Y ⟶ Y') (s : A'.toSequentialSpectrum.homotopyGroup (n + k : ℕ)),
    GSpectrum.borelWeakEquivalences ℤˣ w ∧ GSpectrum.borelWeakEquivalences ℤˣ v ∧
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map p =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map w ≫
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F ≫
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map v ∧
    SequentialSpectrum.Hom.homotopyGroupMap w.hom (n + k : ℕ) s = T.sphereClass k ∧
    p.HasTypePAt (n + k : ℕ) s

end SymmetryType.Stabilization
