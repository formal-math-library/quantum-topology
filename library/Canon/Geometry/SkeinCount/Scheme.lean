/-
Adequate perturbation schemes and the skein-valued count.
-/
import Canon.Geometry.SkeinCount.Brane.LinkingForm
import Canon.Geometry.SkeinCount.Crossing
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Geometry.SkeinCount.Series
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Covering.Basic

/-!
# Adequate perturbation schemes and skein-valued counts

A perturbation scheme for a pair `(X, L)` and a relative class is the space of all stable maps of
that class, with a path-connected space of parameters, each of which selects some of the maps.
Adequacy gives the axioms of Ekholm and Shende, with their local models for the crossings, and the
count sums `w(u) z^{-χ(u)} a^{u·L} ⟨∂u⟩` over the maps of a regular parameter.  The pair may move in
a family.

The weights `w` are rational numbers.  Here they are integers: the scheme is *integral*, as are all
with which Ekholm and Shende deal.  Rational weights are in
`Canon.Geometry.SkeinCount.Scheme.Rational`.

## Main definitions

* `SkeinsOnBranes.PerturbationScheme`: schemes, and `PerturbationScheme.IsAdequate`.
* `PerturbationScheme.IsGenericPath`: paths with codimension one transversality.
* `PerturbationScheme.IsSkeinCount`: the skein-valued count.
-/

-- The statement above this file opens this namespace, in which nothing is left.
namespace FurtherProofs.OoguriVafa

end FurtherProofs.OoguriVafa

open AlgebraicTopology Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- A **perturbation scheme** for a pair `(X, L)`, of a manifold with a symplectic form and a
Lagrangian, and a relative class `A`.

Convention: (X, L) may move, for the deformations of p.14, and a parameter then has a time; for one pair, over a point, there is nothing to choose. Of a brane only the form, L and A enter, so L is any subset here. Maps are smooth; any Hausdorff topology at least as fine as C¹-convergence off nodes. 

In detail:

* the space `Point` of all stable maps to `(X, L)` of class `A`, in which each is named by exactly
  one point, up to isomorphism;
* a path-connected space `Param` of parameters;
* for each parameter `λ` a set `moduli λ` of stable maps, the `λ`-holomorphic ones.

The pair may move in a family `(X, L_s)` over a space `T`, where `Y s` is the symplectic form with a
map onto `L_s`; one pair is a family over a point.  `Point` is the space of the stable maps to all
members of the family.  Each parameter has a place `s` in `T`, which depends continuously on it, and
its maps go to `(X, L_s)`.

The weights of the maps are no part of the scheme.  They are rational numbers
(`IsRationallyAdequate` and the count `IsRationalCount`), or integers if the scheme is integral
(`IsAdequate` and the count `IsSkeinCount`).  The holomorphic curves for a path-connected space of
almost complex structures form such a scheme:
`SkeinsOnBranes.PerturbationScheme.exists_holomorphic`.  Every choice of stable maps for the
parameters, closed under isomorphism, is a scheme
(`SkeinsOnBranes.PerturbationScheme.exists_moduli`), and the points of two schemes correspond in
exactly one way (`SkeinsOnBranes.PerturbationScheme.existsUnique_equiv_point`).  The choices in a
scheme are harmless: the count depends neither on the space of all stable maps with its topology nor
on the maps that name its points, only on the holomorphic maps up to isomorphism and on their
weights (`SkeinsOnBranes.PerturbationScheme.IsSkeinCount.eq_of_isomorphic`).

See more: ekholm-shende-skeins-branes p.24
See more: ekholm-shende-skeins-branes p.14 -/
structure PerturbationScheme {T N : Type} [TopologicalSpace T]
    (Y : T → SymplecticForm 𝓘(ℝ, E) X × (N → X))
    (A : relativeHomology ℤ (univ : Set (X × T)) (track fun t => (Y t).2) (subset_univ _) 2) where
  /-- The space of the stable maps. -/
  Point : Type*
  [pointTopology : TopologicalSpace Point]
  [pointT2 : T2Space Point]
  /-- The map that a point names. -/
  curve : Point → NodalMap E X
  isCurveAt : ∀ c, ∃ s, (curve c).IsStableMap Y A s
  existsUnique : ∀ u s, u.IsStableMap Y A s → ∃! c, (curve c).Isomorphic u
  hasCurveTopology : HasCurveTopology curve
  /-- The parameters. -/
  Param : Type
  [paramTopology : TopologicalSpace Param]
  pathConnected : PathConnectedSpace Param
  /-- The place of a parameter in the family, its time if the family is over the real line. -/
  time : Param → T
  continuous_time : Continuous time
  /-- The holomorphic maps of a parameter. -/
  moduli : Param → Set Point
  isCurveAt_time : ∀ l, ∀ c ∈ moduli l, (curve c).IsStableMap Y A (time l)

namespace PerturbationScheme

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {A : B.RelativeClass}
  (S : PerturbationScheme B A)

instance : TopologicalSpace S.Param := S.paramTopology

instance : TopologicalSpace S.Point := S.pointTopology

instance : T2Space S.Point := S.pointT2

/-- Integral weights: an integer for each parameter and map.  A scheme with such weights is
*integral*. -/
abbrev IntegralWeights : Type _ :=
  S.Param → S.Point → ℤ

/-- The holomorphic maps over a family `γ` of parameters. -/
def over {T : Type} (γ : T → S.Param) : Set (T × S.Point) :=
  {q | q.2 ∈ S.moduli (γ q.1)}

/-- The maps in `Z` of each topological type, that is, of each genus `g` and number `h` of boundary
circles, form a compact set. -/
def IsCompactByType {Y : Type*} [TopologicalSpace Y] (Z : Set Y) (curve : Y → NodalMap E X) :
    Prop :=
  ∀ p, IsCompact {q ∈ Z | (curve q).topologicalType = p}

/-- Near `q` the maps over the path `γ` form an **oriented arc** with a weight `W` in the ring `R`:
a line `δ`, open in the space of all maps over `γ`, with `q` at zero and proper over the times that
it meets, which on each side of `q` runs forwards or backwards in time; the maps on it other than
`q` have the weight `W` up to the sign of that direction. -/
def HasWeightedArc {R : Type*} [Ring R] (w : S.Param → S.Point → R) (γ : ℝ → S.Param)
    (q : S.over γ) : Prop :=
  ∃ (δ : ℝ → S.over γ) (W : R), IsOpenEmbedding δ ∧ δ 0 = q ∧
    IsProperMap (rangeFactorization fun x => (δ x).1.1) ∧
    ∀ I, I = Iic 0 ∨ I = Ici 0 → ∃ ε : R,
      (ε = 1 ∧ StrictMonoOn (fun x => (δ x).1.1) I ∨ ε = -1 ∧ StrictAntiOn (fun x => (δ x).1.1) I) ∧
      ∀ x ∈ I \ {0}, w (γ (δ x).1.1) (δ x).1.2 = ε * W

/-- Near `q` the maps over the path `γ` form an oriented arc with an integral weight. -/
def IsWeightedArc (w : S.IntegralWeights) (γ : ℝ → S.Param) (q : S.over γ) : Prop :=
  S.HasWeightedArc w γ q

/-- The **critical points** over the path `γ`: the maps from smooth domains near which the
projection to the time is not a local homeomorphism. -/
def criticalPoints (γ : ℝ → S.Param) : Set (S.over γ) :=
  {q | (S.curve q.1.2).nodes = ∅ ∧ ¬ IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {q}}

/-- The **crossings** over the path `γ`: the maps from smooth domains which are not embeddings
transverse to the brane. -/
def crossings (γ : ℝ → S.Param) : Set (S.over γ) :=
  {q | (S.curve q.1.2).nodes = ∅ ∧
    ¬ ((S.curve q.1.2).IsEmbedded ∧ (S.curve q.1.2).IsTransverse B (S.time (γ q.1.1)))}

/-- The path `γ` has **codimension one transversality**, with gluing, for the integral weights `w`.
Between parameters with isolated, embedded and transverse maps this is the condition on the maps
over the closed unit interval: `SkeinsOnBranes.PerturbationScheme.isGenericPath_iff`.
Such a path does not change the count if over it finitely many topological types have an Euler
characteristic above any given number: `SkeinsOnBranes.PerturbationScheme.IsGenericPath.mk_eq_mk`.

At a hyperbolic or an elliptic crossing the smoothed curves lie on either side, and their weights
are by that side those of the crossing curves or the opposite ones.

See more: ekholm-shende-skeins-branes p.25
See more: ekholm-shende-skeins-branes p.26
See more: ekholm-shende-skeins-branes p.41
Convention: integral schemes without branching (p.26); isolated times in the closed unit interval are finitely many (p.41); the path is prolonged by constants; the 1-manifold about a map is so small that time is monotone on each side; gluing is asked in the two kinds of crossings; g, h of the smoothed domain. -/
structure IsGenericPath (w : S.IntegralWeights) {a b : S.Param} (γ : Path a b) : Prop where
  /-- The maps of a topological type over the path form a compact set. -/
  isCompact : IsCompactByType (S.over γ) (fun q => S.curve q.2)
  /-- Near each map from a smooth domain there is a weighted oriented arc. -/
  isWeightedArc : ∀ q : S.over γ.extend, (S.curve q.1.2).nodes = ∅ → S.IsWeightedArc w γ.extend q
  /-- At each time there is at most one critical point or crossing. -/
  injOn : InjOn (fun q => q.1.1) (S.criticalPoints γ.extend ∪ S.crossings γ.extend)
  /-- None is both. -/
  disjoint : Disjoint (S.criticalPoints γ.extend) (S.crossings γ.extend)
  /-- The times of those of a given topological type are isolated. -/
  finite : ∀ p, ((fun q => q.1.1) '' {q ∈ S.criticalPoints γ.extend ∪ S.crossings γ.extend |
    (S.curve q.1.2).topologicalType = p}).Finite
  /-- Each crossing is of one of four kinds, and the first two are standard (*gluing*). -/
  crossing : ∀ q ∈ S.crossings γ.extend,
    IsHyperbolicCrossing B S.time S.curve S.moduli w γ.extend q.1.1 q.1.2 ∨
      IsEllipticCrossing B S.time S.curve S.moduli w γ.extend q.1.1 q.1.2 ∨
      IsFramingChange B S.time S.curve S.moduli γ.extend q.1.1 q.1.2 ∨
      IsReturnCrossing B S.time S.curve γ.extend q.1.1 q.1.2

/-- The scheme is **adequate and integral**, with `P` for the set `P°` of its regular parameters and
the integers `w` for the weights: it has coherence, codimension zero transversality at the
parameters in `P`, and codimension one transversality and gluing along a path between any two of
them.  For rational weights this is `IsRationallyAdequate`.  For a brane that is a solid torus in a
six-dimensional manifold, the counts of an adequate scheme of holomorphic curves at two regular
parameters have one class in the skein module, if along paths only finitely many topological types
have an Euler characteristic above a given number
(`SkeinsOnBranes.PerturbationScheme.IsAdequate.mk_eq_mk`).

See more: ekholm-shende-skeins-branes p.24
See more: ekholm-shende-skeins-branes p.25
See more: ekholm-shende-skeins-branes p.26
See more: ekholm-shende-skeins-branes p.40
Convention: adequate and integral in one (p.25): all weights are integers, and then nothing branches (p.26); P° and the weights are named; for a moving brane; M_{g,h} is given by χ = 2 - 2g - h and h, for a nodal domain those of its smoothing: a boundary circle with two points identified counts as two. -/
structure IsAdequate (P : Set S.Param) (w : S.IntegralWeights) : Prop where
  /-- *Coherence*: a map is holomorphic iff its normalisation is. -/
  coherence : ∀ l c, (S.curve c).IsCurveAt B A (S.time l) →
    (c ∈ S.moduli l ↔ ∃ c' ∈ S.moduli l, (S.curve c').Isomorphic (S.curve c).normalisation)
  /-- At a regular parameter the maps of a topological type form a compact set. -/
  isCompact : ∀ l ∈ P, IsCompactByType (S.moduli l) S.curve
  /-- They are isolated points. -/
  isDiscrete : ∀ l ∈ P, IsDiscrete (S.moduli l)
  /-- They are embeddings of smooth curves and transverse to the brane. -/
  isEmbedded : ∀ l ∈ P, ∀ c ∈ S.moduli l,
    (S.curve c).IsEmbedded ∧ (S.curve c).IsTransverse B (S.time l)
  /-- Over a path of regular parameters they form a covering, with locally constant weights. -/
  isCoveringMap : ∀ (a b : S.Param) (γ : Path a b), (∀ t, γ t ∈ P) →
    IsCoveringMap (fun q : S.over γ => q.1.1) ∧
      IsLocallyConstant (fun q : S.over γ => w (γ q.1.1) q.1.2)
  /-- Two regular parameters are joined by a path with codimension one transversality. -/
  exists_path : ∀ a ∈ P, ∀ b ∈ P, ∃ γ : Path a b, S.IsGenericPath w γ

/-- The combinations `f n` of framed links are the coefficients of the sum over the maps of the
parameter `l`, with the linking numbers `k` for the exponents of the framing variables.

See more: ekholm-shende-skeins-branes p.40 -/
def HasCoefficientsWith {R : Type*} [Ring R] (k : S.Point → ConnectedComponents M →₀ ℤ)
    (w : S.Param → S.Point → R) (l : S.Param)
    (f : ℤ → Skein.OrientedLinkClass IM M →₀ AddMonoidAlgebra R (ConnectedComponents M →₀ ℤ)) :
    Prop :=
  ∃ link : S.Point → Skein.OrientedLinkClass IM M,
    (∀ c ∈ S.moduli l, ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : Skein.IsBandFamily IM b),
      (S.curve c).IsBoundaryBand B (S.time l) b ∧
        link c = Skein.OrientedLinkClass.mk b hb) ∧
    ∀ n : ℤ, f n = ∑ᶠ c ∈ {c ∈ S.moduli l | (S.curve c).smoothedEuler = -n},
      Finsupp.single (link c) (AddMonoidAlgebra.single (k c) (w l c))

/-- **The skein-valued count** at the regular parameter `l` of an adequate scheme, for branes whose
four-chains may come back to the Lagrangians and which have the linking form `κ`: the element `x` of
the completed skein is the sum `∑ w(u) z^{-χ(u)} a^(u·L) ⟨∂u⟩` over the maps `u` of that
parameter.  For radial branes it is the count `IsSkeinCount`
(`SkeinsOnBranes.RadialBraneFamily.isLinkedCount_iff`).

See more: ekholm-shende-skeins-branes p.40
See more: ekholm-shende-skeins-branes p.14
See more: ekholm-shende-skeins-branes p.26
Convention: an integral adequate scheme (p.26), given with its P° and its weights; finitely many maps for each χ, as p.40 says, are asked, and without them there is no count; any bands that frame ∂u. -/
def IsLinkedCount (κ : B.LinkingForm) (P : Set S.Param) (w : S.IntegralWeights) (l : S.Param)
    (x : CompletedSkein B.orientation) : Prop :=
  S.IsAdequate P w ∧ l ∈ P ∧
    (∀ n : ℤ, {c ∈ S.moduli l | (S.curve c).smoothedEuler = n}.Finite) ∧
    ∃ f : SeriesSpace IM M, S.HasCoefficientsWith
      (fun c => κ.linkingNumber (S.time l) (S.curve c)) w l f.coeff ∧
      CompletedSkein.mk B.orientation f = x

section Radial

variable {B : RadialBraneFamily σ IM M} {A : B.RelativeClass} (S : PerturbationScheme B A)

/-- The combinations `f n` of framed links are the **coefficients of the count** at the parameter
`l`, for weights in the ring `R`: `f n` is the sum, over the maps `u` of Euler characteristic `-n`,
of the weight times `a^(u·L)`, the product of the powers `a_j^(u·L_j)`, times the boundary of `u`
framed by `ξ`. -/
def HasCoefficients {R : Type*} [Ring R] (w : S.Param → S.Point → R) (l : S.Param)
    (f : ℤ → Skein.OrientedLinkClass IM M →₀ AddMonoidAlgebra R (ConnectedComponents M →₀ ℤ)) :
    Prop :=
  ∃ link : S.Point → Skein.OrientedLinkClass IM M,
    (∀ c ∈ S.moduli l, ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : Skein.IsBandFamily IM b),
      (S.curve c).IsBoundaryBand B.toBraneFamily (S.time l) b ∧
        link c = Skein.OrientedLinkClass.mk b hb) ∧
    ∀ n : ℤ, f n = ∑ᶠ c ∈ {c ∈ S.moduli l | (S.curve c).smoothedEuler = -n},
      Finsupp.single (link c)
        (AddMonoidAlgebra.single ((S.curve c).linkingNumber B (S.time l)) (w l c))

/-- The series `f` is the sum that defines the count at the parameter `l`, for integral weights. -/
def IsCount (w : S.IntegralWeights) (l : S.Param) (f : SeriesSpace IM M) : Prop :=
  S.HasCoefficients w l f.coeff

/-- The element `x` of the completed skein is the **sum** `∑ w(u) z^{-χ(u)} a^(u·L) ⟨∂u⟩` over the
maps `u` of the parameter `l`, with boundaries framed by `ξ`: there are finitely many maps of each
Euler characteristic, and `x` is the class of the series. -/
def IsSum (w : S.IntegralWeights) (l : S.Param) (x : CompletedSkein B.orientation) : Prop :=
  (∀ n : ℤ, {c ∈ S.moduli l | (S.curve c).smoothedEuler = n}.Finite) ∧
    ∃ f, S.IsCount w l f ∧ CompletedSkein.mk B.orientation f = x

/-- The scheme is adequate, with `P` for the set of its regular parameters and `w` for the weights,
and the element `x` of the completed skein **is the skein-valued count** at the regular parameter
`l`: the sum `∑ w(u) z^{-χ(u)} a^(u·L) ⟨∂u⟩` over the maps `u` of that parameter.  The weights are
integers; for rational weights the count is `IsRationalCount`.  For an adequate scheme there is
exactly one count at each regular parameter at which the numbers of components of the maps are
bounded: `SkeinsOnBranes.PerturbationScheme.IsAdequate.existsUnique_isSkeinCount`.  For holomorphic
maps in a compact set they are, as the symplectic area, which the class fixes, bounds these numbers
(`BareCurves.exists_forall_mul_card_le`).  For branes `S¹ × ℂ` in a six-manifold the count is the
same at all regular parameters, if along paths only finitely many topological types have an Euler
characteristic above any given number:
`SkeinsOnBranes.PerturbationScheme.IsSkeinCount.eq_of_isHolomorphic`.

See more: ekholm-shende-skeins-branes p.40
See more: ekholm-shende-skeins-branes p.14
See more: ekholm-shende-skeins-branes p.26
Convention: an integral adequate scheme (p.26), given with its P° and its weights; finitely many maps for each χ, as p.40 says, are asked, and without them there is no count; any bands that frame ∂u. -/
def IsSkeinCount (P : Set S.Param) (w : S.IntegralWeights) (l : S.Param)
    (x : CompletedSkein B.orientation) : Prop :=
  S.IsAdequate P w ∧ l ∈ P ∧ S.IsSum w l x

end Radial

end PerturbationScheme

end SkeinsOnBranes
