/-
Cobordisms as dotted cobordisms, the degree of a dotted cobordism, and dotted cobordisms made of
disks.
-/
import Canon.BarNatan.Cob3Dot
import Canon.BarNatan.CobordismDegree
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Dotted cobordisms: the functors from cobordisms, degrees and disks

The notions of Section 11.2 of Bar-Natan's paper that link the category `Cob³•/l` of dotted
cobordisms modulo its local relations with the categories of cobordisms, with the gradings and
with Khovanov's topological field theory.

## Main definitions

* `BarNatan.Cob3.toCob3l k`: the functor from `Cob3 k` to `Cob3l k` that sends a cobordism to its
  class.
* `BarNatan.Cob3.toDotl R k`: the functor from `Cob3 k` to `Cob3Dotl R k` that sends a cobordism
  to the class of the dotted cobordism without dots on the same surface.
* `BarNatan.DottedCobordism.deg`: the degree of a dotted cobordism, every dot having degree `-2`.
* `BarNatan.DottedCobordism.IsDisks`: every component of the dotted cobordism is a disk that
  carries at most one dot.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The functor from `Cob³` to `Cob³/l` that is the identity on smoothings and sends a cobordism
to its class modulo the local relations `S`, `T` and `4Tu`: the cobordism, regarded as a formal
combination of cobordisms with the single coefficient `1`, followed by the quotient functor.  By
`BarNatan.Cob3.existsUnique_toCob3l_comp_eq_iff` a functor to a preadditive category is this one
followed by an additive functor, and by one only, exactly when it respects the three relations.

See more: bar-natan-tangles-cobordisms p.13 -/
noncomputable def Cob3.toCob3l (k : ℕ) : Cob3 k ⥤ Cob3l k :=
  Free.embedding ℤ (Cob3 k) ⋙ Cob3l.quotient k

/-- The functor from `Cob³` to the category `Cob³•` of dotted cobordisms: it is the identity on
smoothings, and it regards a cobordism as the dotted cobordism with the same surface and no
dot. -/
def Cob3.toDot (k : ℕ) : Cob3 k ⥤ Cob3Dot k where
  obj X := Cob3Dot.of (Cob3.smoothing X)
  map f := Cob3Dot.homMk (DottedCobordism.ofCobordism (Cob3.cob f))
  map_id _ := rfl
  map_comp f g := DottedCobordism.ofCobordism_comp (Cob3.cob f) (Cob3.cob g)

/-- The functor from `Cob³` to the category `Cob³•/l` of dotted cobordisms modulo the local
relations, over a commutative ring `R`, by which `Cob³•/l` extends `Cob³`: it is the identity on
smoothings, and it sends a cobordism to the class of the dotted cobordism with the same surface and
no dot, regarded as a formal `R`-linear combination of dotted cobordisms with the single coefficient
`1`. The relations `S`, `T` and `4Tu` follow from those of dotted cobordisms, so it is the functor
to `Cob³/l` followed by exactly one additive functor:
`BarNatan.Cob3.existsUnique_additive_comp_eq_toDotl`. Dotted cobordisms that are embedded in the
cylinder, up to isotopy and modulo the local relations there, give an equivalent category:
`BarNatan.EmbeddedCob3Dotl.exists_forgetsEmbedding_isEquivalence`. The embedded surfaces without
dots go to the values of this functor: `BarNatan.EmbeddedCob3Dotl.ForgetsEmbedding.exists_toDotl`.

See more: bar-natan-tangles-cobordisms p.51 -/
noncomputable def Cob3.toDotl (R : Type) [CommRing R] (k : ℕ) : Cob3 k ⥤ Cob3Dotl R k :=
  Cob3.toDot k ⋙ Free.embedding R (Cob3Dot k) ⋙ Cob3Dotl.quotient R k

/-- Extension of scalars along a homomorphism of commutative rings is an additive functor: it is
a left adjoint. -/
instance extendScalars_additive {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars.{0, 0, 0} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} f).left_adjoint_additive

namespace DottedCobordism

variable {O O' : Smoothing k}

/-- The number of dots of a dotted cobordism: the dots of its components with boundary, each
component counted once, and the dots of its components without boundary. -/
def totalDots (C : DottedCobordism O O') : ℕ :=
  ∑ r ∈ Finset.univ.image C.toCobordism.cls, r.sup C.dots + (C.closed.map Prod.snd).sum

/-- The degree of a dotted cobordism: every dot has degree `-2`, so the degree is the degree of
the cobordism left when the dots are forgotten minus twice the number of dots. It is additive under
composition (`BarNatan.DottedCobordism.deg_comp`); a closed component of genus `g` with `d` dots
adds `2 - 2 * g - 2 * d` (`BarNatan.DottedCobordism.deg_addClosed`). For a dotted surface in the
cylinder it is the Euler characteristic, corrected at the boundary points, minus twice the number of
dots (`ComparisonTheorems.WehrliEmbedded.Records.deg_eq_eulerMeasure`).

See more: bar-natan-tangles-cobordisms p.51
See more: standard textbooks -/
def deg (C : DottedCobordism O O') : ℤ :=
  C.toCobordism.deg - 2 * (C.totalDots : ℤ)

end DottedCobordism

/-- Two ports of a cobordism from `O` to `O'` lie on the same circle of its boundary curve:
two boundary points on one circle made of arcs of `O`, arcs of `O'` and vertical lines, or a
loop and itself. -/
def Smoothing.OnCircle (O O' : Smoothing k) (x y : Port O O') : Prop :=
  match x, y with
  | Sum.inl i, Sum.inl j => O.SameCircle O' i j
  | Sum.inr l, Sum.inr m => l = m
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr _, Sum.inl _ => False

instance Smoothing.instDecidableRelOnCircle (O O' : Smoothing k) : DecidableRel (O.OnCircle O') :=
  fun x y => match x, y with
  | Sum.inl i, Sum.inl j => inferInstanceAs (Decidable (O.SameCircle O' i j))
  | Sum.inr l, Sum.inr m => inferInstanceAs (Decidable (l = m))
  | Sum.inl _, Sum.inr _ => isFalse fun h => h
  | Sum.inr _, Sum.inl _ => isFalse fun h => h

namespace DottedCobordism

variable {O O' : Smoothing k}

/-- The component of `C` through the port `y` is a disk: it has genus `0` and a single boundary
circle. -/
def IsDiskAt (C : DottedCobordism O O') (y : Port O O') : Prop :=
  C.genus y = 0 ∧ ∀ z, C.rel.r y z → O.OnCircle O' y z

instance instDecidableIsDiskAt (C : DottedCobordism O O') (y : Port O O') :
    Decidable (C.IsDiskAt y) :=
  inferInstanceAs (Decidable (C.genus y = 0 ∧ ∀ z, C.rel.r y z → O.OnCircle O' y z))

/-- Every connected component of the dotted cobordism `C` is a disk that either carries no dot or
carries exactly one dot: `C` has no component without boundary, and the component through every
port has genus `0`, a single boundary circle and at most one dot. They are the cobordisms
`BarNatan.DottedCobordism.disks` with at most one dot on each disk
(`BarNatan.DottedCobordism.isDisks_iff`). If `C` records a dotted surface in the solid cylinder,
this says exactly that every component of the surface is a disk with at most one dot
(`ComparisonTheorems.WehrliEmbedded.Records.isDisks_iff`). Modulo the local relations these cobordisms are
a basis of the morphisms, over every commutative ring (`BarNatan.Cob3Dotl.disksBasis`).

See more: bar-natan-tangles-cobordisms p.51 -/
def IsDisks (C : DottedCobordism O O') : Prop :=
  C.closed = 0 ∧ ∀ y, C.IsDiskAt y ∧ C.dots y ≤ 1

instance instDecidableIsDisks (C : DottedCobordism O O') : Decidable C.IsDisks :=
  inferInstanceAs (Decidable (C.closed = 0 ∧ ∀ y, C.IsDiskAt y ∧ C.dots y ≤ 1))

end DottedCobordism

end BarNatan
