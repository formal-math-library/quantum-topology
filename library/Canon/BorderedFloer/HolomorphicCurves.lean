/-
Holomorphic curves in the product of a bordered diagram with the strip, and their counts.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.BorderedFloer.AnalyticDiagram
import Canon.FloerAnalysis.Domain
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.HeegaardFloer.Hat
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.Moduli

/-!
# Holomorphic curves of a bordered Heegaard diagram

An admissible almost complex structure on `Σ × [0, 1] × ℝ` is the same as a path `J_s` of almost
complex structures on the surface that is the given one near the puncture.  A curve is a pair of
maps from a decorated source, to the filled surface and, off the punctures at `±∞`, to the strip.
Curves that differ by a reparametrisation and a translation in `ℝ` are one point of a moduli space.

## Main definitions

* `BorderedFloer.DecoratedSource`: the sources of curves.
* `BorderedFloer.AnalyticBorderedDiagram.HoldsForGenericStructure`: properties of generic
  admissible almost complex structures.
* `BorderedFloer.AnalyticBorderedDiagram.IsCurve`: holomorphic curves with a given source.
* `BorderedFloer.AnalyticBorderedDiagram.sourceModuliSpace`: the curves with a given source in a
  class.
* `BorderedFloer.AnalyticBorderedDiagram.eulerMeasure`: the Euler measure of a domain.
* `BorderedFloer.AnalyticBorderedDiagram.embeddedIndex`,
  `BorderedFloer.AnalyticBorderedDiagram.embeddedCharacteristic`: the index and the Euler
  characteristic of embedded curves.
* `BorderedFloer.AnalyticBorderedDiagram.moduliSpace`: the embedded curves in a class.
* `BorderedFloer.AnalyticBorderedDiagram.curveCount`: the number mod two of the rigid ones.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

namespace BorderedFloer

/-- Twice the multiplicity of a point in a chord: two inside, one at the ends, zero outside. -/
def twiceMultiplicity {n : ℕ} (c : Fin n × Fin n) (p : Fin n) : ℤ :=
  if c.1 < p ∧ p < c.2 then 2 else if p = c.1 ∨ p = c.2 then 1 else 0

/-- Twice the linking `L` of two sets of chords. It pairs the boundary of the first set with the
multiplicities of the second (`BorderedFloer.ChordIota.twiceLink_eq_sum`). For chords that go up,
half of it is the linking of the homology classes of the two sets
(`BorderedFloer.LargeGrading.linking_ofChords`).

See more: lot-bordered-heegaard-floer p.33 ; lot-bordered-heegaard-floer p.71 -/
def twiceLink {n : ℕ} (ρ σ : Finset (Fin n × Fin n)) : ℤ :=
  ∑ a ∈ ρ, ∑ b ∈ σ, (twiceMultiplicity b a.2 - twiceMultiplicity b a.1)

/-- Twice the Maslov component `ι` of a set of chords: twice the number of its nested pairs,
minus twice the total multiplicity of their initial points. For the moving strands of a strand
diagram it is twice the inversions of the diagram minus the multiplicity at its initial points,
those of the horizontal strands included (`BorderedFloer.ChordIota.twiceIota_moving`). For chords no
two of which begin or end at one point, `ι` is minus the sum over the pairs of the absolute value of
their linking, minus half the number of chords, as on p.71
(`BorderedFloer.ChordIota.twiceIota_eq_neg_sum_abs_twiceLink`).

See more: lot-bordered-heegaard-floer p.34 ; lot-bordered-heegaard-floer p.71
Convention: the value on the diagram without horizontal strands, which adding them does not change. -/
def twiceIota {n : ℕ} (ρ : Finset (Fin n × Fin n)) : ℤ :=
  2 * (((ρ ×ˢ ρ).filter fun q => q.1.1 < q.2.1 ∧ q.2.2 < q.1.2).card : ℤ) -
    ∑ a ∈ ρ, ∑ b ∈ ρ, twiceMultiplicity b a.1

/-- Twice `ι` of a sequence of sets of chords. It is the sum of the values at the sets and of the
linkings of the pairs of sets in their order
(`BorderedFloer.Strips.Adjunction.twiceIotaSequence_ofFn`), and half of it is the Maslov component
of the product of the gradings of the sets (`BorderedFloer.LargeGrading.prod_ofChords`). On a
concatenation it is the sum of the two values and of the linkings of the sets of the first sequence
with those of the second (`BorderedFloer.ChordIota.twiceIotaSequence_append`).

See more: lot-bordered-heegaard-floer p.72 -/
def twiceIotaSequence {n : ℕ} : List (Finset (Fin n × Fin n)) → ℤ
  | [] => 0
  | ρ :: rest => twiceIota ρ + (rest.map (twiceLink ρ)).sum + twiceIotaSequence rest

/-- The pairs occupied after a sequence of sets of chords, starting from `s`: each set frees the
pairs of its initial points and occupies those of its final points. -/
def AnalyticBorderedDiagram.occupiedAfter {k : ℕ} (Z : PointedMatchedCircle k)
    (s : Finset (Fin (2 * k)))
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : Finset (Fin (2 * k)) :=
  ρs.foldl (fun t ρ => (t \ ρ.image fun c => Z.matching c.1) ∪ ρ.image fun c => Z.matching c.2) s

/-- The pairs `o` and the sequence of sets of chords are *strongly boundary monotone*: the chords
go up, `o` has `k` elements, and each set leaves from distinct pairs that are occupied when it is
met and arrives at distinct pairs that are then free or just left by the set. For multisets of
chords these are the two forms of the source together:
`BorderedFloer.exists_isStronglyBoundaryMonotone_iff`. The first form alone is the same notion if no
set of chords leaves a pair that it reaches:
`BorderedFloer.exists_isStronglyBoundaryMonotone_iff_of_disjoint`.

See more: lot-bordered-heegaard-floer p.68
Convention: said for the occupied pairs, on which alone it depends, and for sets of chords, the multisets of the source without repetition. -/
def IsStronglyBoundaryMonotone {k : ℕ} (Z : PointedMatchedCircle k) (o : Finset (Fin (2 * k)))
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : Prop :=
  o.card = k ∧ (∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2) ∧ ∀ i : Fin ρs.length,
    let t := AnalyticBorderedDiagram.occupiedAfter Z o (ρs.take i)
    Set.InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.1) (ρs[(i : ℕ)] : Set _) ∧
      Set.InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.2) (ρs[(i : ℕ)] : Set _) ∧
      (∀ c ∈ ρs[(i : ℕ)], Z.matching c.1 ∈ t) ∧
      ∀ c ∈ ρs[(i : ℕ)], Z.matching c.2 ∈ t →
        ∃ d ∈ ρs[(i : ℕ)], Z.matching d.1 = Z.matching c.2

/-- A *decorated source*: a compact surface of the topological type of a Riemann surface with
boundary, with finitely many punctures on its boundary, here filled in, each of which is labelled
by `-`, by `+` or by `e`, and with a Reeb chord at each of the last. Only its topological type
matters: homeomorphic sources with the same labels and chords have the same moduli spaces of curves
(`BorderedFloer.AnalyticBorderedDiagram.sourceModuliSpace_eq_of_homeomorph`).

See more: lot-bordered-heegaard-floer p.50
Convention: a topological type is given by a surface of this type; a Reeb chord is the pair of its initial and its final point, the points being numbered along the circle from the basepoint. -/
structure DecoratedSource (k : ℕ) : Type 1 where
  /-- The surface with its punctures filled in. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  /-- The punctures labelled `-`. -/
  minus : Set Surface
  /-- The punctures labelled `+`. -/
  plus : Set Surface
  /-- The punctures labelled `e`. -/
  east : Set Surface
  /-- The Reeb chords at the punctures labelled `e`. -/
  chord : east → Fin (4 * k) × Fin (4 * k)
  /-- The surface is compact and carries a complex structure; the punctures are on its boundary. -/
  surface_spec : CompactSpace Surface ∧ ∃ _ : ChartedSpace (EuclideanHalfSpace 2) Surface,
    BorderedRiemannSurface Surface ∧ minus ∪ plus ∪ east ⊆ (𝓡∂ 2).boundary Surface
  /-- There are finitely many punctures, each with one label. -/
  label_spec : (minus ∪ plus ∪ east).Finite ∧ Disjoint minus plus ∧ Disjoint (minus ∪ plus) east
  /-- A chord goes up from its initial to its final point. -/
  chord_lt : ∀ q, (chord q).1 < (chord q).2

instance {k : ℕ} (S : DecoratedSource k) : TopologicalSpace S.Surface := S.topology

namespace AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The families of endomorphisms of the tangent spaces of the surface, indexed by the strip
coordinate. -/
abbrev StructureFamily : Type :=
  ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a

/-- The almost complex structures that are split over `V`: smooth paths of almost complex
structures of the surface inducing its orientation, equal to its own over `V`. -/
def structuresSplitOver (V : Set H.Surface) : Set (EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) :=
  {J | IsAlmostComplexPath 𝓘(ℝ, ℂ) J ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ (a : H.Surface) (v : ℂ), let w : ℂ := J s a v
      v ≠ 0 → 0 < ((starRingEnd ℂ) v * w).im) ∧
      ∀ a ∈ V, ∀ v : ℂ, let w : ℂ := J s a v
        w = Complex.I * v}

/-- The admissible almost complex structures: smooth paths of almost complex structures of the
surface inducing its orientation that are equal to its own over some neighbourhood of the
puncture. On the product of `Σ` and the strip they are exactly the admissible almost complex
structures of the source: `BorderedFloer.exists_mem_admissibleStructures_iff_product`.

See more: lot-bordered-heegaard-floer p.50
Convention: an admissible structure on the product of `Σ` and the strip preserves both factors and is invariant under translation, so it is a path `J_s` on `Σ`; it is extended over the puncture. -/
def admissibleStructures : Set (EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) :=
  {J | ∃ V ∈ 𝓝 H.puncture, J ∈ H.structuresSplitOver V}

/-- The property `P` holds for a generic admissible almost complex structure: for every small
neighbourhood of the puncture, on a dense `G_δ` set of the structures split over it. It then holds
for a dense set of the admissible almost complex structures, by
`BorderedFloer.dense_of_holdsForGenericStructure`. Countably many generic properties hold together
for a generic structure (`BorderedFloer.holdsForGenericStructure_forall`), and each holds for some
structure (`BorderedFloer.exists_of_holdsForGenericStructure`).

See more: lot-bordered-heegaard-floer p.52
Convention: generic means on a dense countable intersection of open sets in the `C^∞` topology, for each region near the puncture on which the structures are split. -/
def HoldsForGenericStructure (P : H.StructureFamily → Prop) : Prop :=
  ∀ V, IsOpen V → H.puncture ∈ V → closure V ⊆ H.endChart.source →
    ∃ G : Set (H.structuresSplitOver V), IsGδ G ∧ Dense G ∧
      ∀ J ∈ G, P (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)

/-- The region of the basepoint. -/
def baseRegion : Set H.Surface :=
  ⋃ a ∈ H.baseRay, connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Near the boundary point `q` the map `u` tends to the chord `c`: the angle in the chart at the
puncture stays between those of the ends of `c`, and takes both values on the boundary. -/
def HasChord (u : X → H.Surface) (q : X) (c : Fin (4 * k) × Fin (4 * k)) : Prop :=
  c.1 < c.2 ∧ ∃ U ∈ 𝓝 q, ∃ θ : X → ℝ, ContinuousOn θ (U \ {q}) ∧
    (∀ r ∈ U \ {q}, u r ∈ H.endChart.source ∧
      H.endChart (u r) =
        (‖H.endChart (u r)‖ : ℂ) * Complex.exp ((θ r : ℂ) * Complex.I) ∧
      θ r ∈ Icc (H.angle c.2) (H.angle c.1)) ∧
    ∀ U' ∈ 𝓝 q, ∀ a, a = c.1 ∨ a = c.2 →
      ∃ r ∈ (U' ∩ U ∩ (𝓡∂ 2).boundary X) \ {q}, θ r = H.angle a

/-- A holomorphic curve in `Σ × [0, 1] × ℝ` with the decorated source `S`, for the complex structure
given on `S`: its projections `u` to the surface and `v` to the strip, extended to the punctures
where they have a limit. Without the values of `u` at the punctures `-` and `+` these are exactly
the maps with the ten conditions of the source, properness and finite energy among them:
`BorderedFloer.AnalyticBorderedDiagram.isFiniteEnergyCurve_iff`, where the symplectic form is the
area form of any Hermitian metric of the surface, which always exists
(`FloerAnalysis.Diag.exists_hermitianMetric`).

See more: lot-bordered-heegaard-floer p.50 ; lot-bordered-heegaard-floer p.51
Convention: the ten conditions of the source, with weak boundary monotonicity; finite energy is said by continuous extension of the projections to the punctures and properness by the limits there, holomorphy at the boundary by continuity there; the values of `v` at the punctures `-` and `+` are ignored. -/
structure IsCurve (J : H.admissibleStructures) (S : DecoratedSource k)
    [ChartedSpace (EuclideanHalfSpace 2) S.Surface] (u : S.Surface → H.Surface)
    (v : S.Surface → ℂ) : Prop where
  /-- The source is a Riemann surface with its punctures on the boundary. -/
  source : BorderedRiemannSurface S.Surface ∧
    S.minus ∪ S.plus ∪ S.east ⊆ (𝓡∂ 2).boundary S.Surface
  /-- The curve is smooth, also at the boundary, and holomorphic. -/
  holomorphic : (∀ q ∉ S.minus ∪ S.plus ∪ S.east,
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u q ∧ ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ v q) ∧
    ∀ e ∈ atlas (EuclideanHalfSpace 2) S.Surface,
      let U := u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
      let W := v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
      ∀ z : ℂ, 0 < z.im → EuclideanHalfSpace.ofComplex z ∈ e.target →
        DifferentiableAt ℂ W z ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J.1 (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))
  /-- It lies over the strip. -/
  strip : ∀ q ∉ S.minus ∪ S.plus, (v q).re ∈ Icc (0 : ℝ) 1
  /-- The boundary goes to `α × {1} × ℝ` and `β × {0} × ℝ`. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary S.Surface \ (S.minus ∪ S.plus ∪ S.east),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)
  /-- It extends to the punctures, at `-` and `+` only in the surface. -/
  continuous : Continuous u ∧ ∀ q ∈ S.east, ContinuousAt v q
  /-- Exactly the punctures `e` go to the puncture of the surface. -/
  eq_puncture_iff : ∀ q, u q = H.puncture ↔ q ∈ S.east
  /-- The projection to the strip is a `g`-fold branched cover: it is constant on no component and
  has `g` points over almost every point. -/
  branchedCover : (∀ q c, ∃ r ∈ connectedComponent q \ (S.minus ∪ S.plus), v r ≠ c) ∧
    ∃ B : Set ℂ, B.Finite ∧ ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
      {q | q ∉ S.minus ∪ S.plus ∧ v q = w}.ncard = H.genus
  /-- The height tends to `-∞` at the punctures `-` and to `+∞` at the punctures `+`. -/
  tendsto : (∀ q ∈ S.minus, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot) ∧
    ∀ q ∈ S.plus, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop
  /-- At the punctures `e` the curve tends to their chords. -/
  hasChord : ∀ q : S.east, H.HasChord u q (S.chord q)
  /-- The region of the basepoint is not covered. -/
  avoids : ∀ q, u q ∉ H.baseRegion
  /-- Weak boundary monotonicity: each β-circle and each α-circle is met once at every height. -/
  monotone : ∀ t : ℝ,
    (∀ j, ∃! q, q ∉ S.minus ∪ S.plus ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
    ∀ i, ∃! q, q ∉ S.minus ∪ S.plus ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)

/-- The multiplicities of the domain of a curve: on each region, the number of preimages of all
but countably many of its points. -/
def IsDomain (u : X → H.Surface) (n : H.Surface → ℤ) : Prop :=
  (∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) ∧
    ∃ B : Set H.Surface, B.Countable ∧
      ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ B, n a = (u ⁻¹' {a}).ncard

/-- A point in each of the `4k + 1` sectors into which the rays of the arcs and the positive real
axis cut the chart at the puncture, in clockwise order after that axis. -/
noncomputable def sectorPoint (j : Fin (4 * k + 1)) : H.Surface :=
  let upper := if h : (j : ℕ) = 0 then 0 else H.angle ⟨j - 1, by omega⟩
  let lower := if h : (j : ℕ) = 4 * k then -(2 * Real.pi) else H.angle ⟨j, by omega⟩
  H.endChart.symm ((1 / 2 : ℂ) * Complex.exp ((((upper + lower) / 2 : ℝ) : ℂ) * Complex.I))

/-- The Euler measure of a domain `n`: the sum over the regions of the coefficient times the
Euler characteristic less a quarter of the number of corners, a corner being a quarter at a
crossing or one of the two sides of the end of an arc at the puncture. It is this sum for every
function constant on the regions: `FloerTheory.BorderedNice.eulerMeasure_eq_sum`. The measure of one
region is given by `BorderedFloer.EmbeddedDomain.eulerMeasure_region`.

See more: lot-bordered-heegaard-floer p.52
Convention: the coefficient of a region is the value of `n` at one of its points, harmless as a domain is constant on regions; the crossings' part is the Euler measure of the two unions of curves, from which a quarter of the two sectors beside each end is taken. -/
noncomputable def eulerMeasure (n : H.Surface → ℤ) : ℚ :=
  FloerAnalysis.eulerMeasure (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n -
    (∑ q : Fin (4 * k), ((n (H.sectorPoint q.castSucc) : ℚ) + n (H.sectorPoint q.succ))) / 4

/-- The embedded index `e(B) + n_x(B) + n_y(B) + |ρs| + ι(ρs)` of the class with multiplicities
`n` and the sequence `ρs` of sets of chords: the expected dimension of the embedded curves in
that class with these chords, before translation is divided out. For an embedded curve with source
`S` it is `g - χ(S) + 2 e(B) + |ρs|`
(`BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.embeddedIndex_eq`). If a curve from `x` to
`w` is followed by one from `w` to `y`, the index of the sum of the classes and of all the chords is
the sum of the two indices (`BorderedFloer.embeddedIndex_add`).

See more: lot-bordered-heegaard-floer p.72
Convention: given by the formula for any function `n` and any sequence; the source states it for a class from `x` to `y` compatible with `ρs`, where alone it is an expected dimension. -/
noncomputable def embeddedIndex (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ℚ :=
  H.eulerMeasure n +
    (∑ᶠ a ∈ x.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n a) +
    (∑ᶠ a ∈ y.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n a) +
    ρs.length + (twiceIotaSequence ρs : ℚ) / 2

/-- The embedded Euler characteristic `g + e(B) - n_x(B) - n_y(B) - ι(ρs)` of the class with
multiplicities `n` and the sequence `ρs` of sets of chords: that of the sources of its embedded
curves with these chords. A strongly boundary monotone curve is embedded exactly when its source has
this Euler characteristic (`BorderedFloer.AnalyticBorderedDiagram.isEmbeddedCurve_iff`).

See more: lot-bordered-heegaard-floer p.72
Convention: given by the formula for any function `n` and any sequence, as `embeddedIndex`. -/
noncomputable def embeddedCharacteristic (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ℚ :=
  H.genus + H.eulerMeasure n -
    (∑ᶠ a ∈ x.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n a) -
    (∑ᶠ a ∈ y.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n a) - (twiceIotaSequence ρs : ℚ) / 2

/-- A *generalized generator*: points in which α- and β-curves meet, just one of them on each
β-circle and on each α-circle, so `g` points in all
(`BorderedFloer.AnalyticBorderedDiagram.exists_generalizedGenerator_iff`); several may lie on one
arc; if not, it is a generator (`BorderedFloer.AnalyticBorderedDiagram.exists_generalized_eq_iff`).
The values of a holomorphic curve at its punctures at `-∞`, and those at `+∞`, form one
(`BorderedFloer.AnalyticBorderedDiagram.IsCurve.exists_ends`).

See more: lot-bordered-heegaard-floer p.51 -/
def GeneralizedGenerator : Type :=
  {x : Set H.Surface // x ⊆ (H.alphaSet \ {H.puncture}) ∩ H.betaSet ∧
    (∀ j, ∃! a, a ∈ x ∧ a ∈ range (H.beta j)) ∧ ∀ i, ∃! a, a ∈ x ∧ a ∈ range (H.alpha i)}

variable {H} in
/-- A generator as a generalized generator. -/
def Generator.generalized (x : H.Generator) : H.GeneralizedGenerator :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩

/-- The pairs of maps from a decorated source, to the surface and to the strip. -/
abbrev SourceMap : Type 1 :=
  Σ S : DecoratedSource k, (S.Surface → H.Surface) × (S.Surface → ℂ)

variable {H} in
/-- The second map comes from the first by a reparametrisation of the source, which respects the
punctures and their labels, and a translation in `ℝ`. -/
def SourceMap.IsTranslate (a b : H.SourceMap) : Prop :=
  ∃ (Φ : a.1.Surface ≃ₜ b.1.Surface) (t : ℝ),
    (Φ '' a.1.minus = b.1.minus ∧ Φ '' a.1.plus = b.1.plus ∧ Φ '' a.1.east = b.1.east) ∧
    (∀ (q : a.1.east) (r : b.1.east), Φ q = r → b.1.chord r = a.1.chord q) ∧
    (∀ q, b.2.1 (Φ q) = a.2.1 q) ∧
    ∀ q ∉ a.1.minus ∪ a.1.plus, b.2.2 (Φ q) = a.2.2 q + t * Complex.I

/-- The maps from decorated sources up to reparametrisation and translation in `ℝ`. -/
abbrev MapClass : Type 1 :=
  Quot (SourceMap.IsTranslate (H := H))

/-- The moduli space `M^B(x, y; S; P)`: the curves with decorated source `S` from `x` to `y` in the
class `B` with multiplicities `n` whose punctures `e` lie at heights in the order of the ordered
partition `P`, up to translation in `ℝ`. It depends only on the topological type of the source
(`BorderedFloer.AnalyticBorderedDiagram.sourceModuliSpace_eq_of_homeomorph`). Its points are the
maps with the ten conditions of the source, properness and finite energy among them, up to
reparametrisation and translation
(`BorderedFloer.AnalyticBorderedDiagram.mk_mem_sourceModuliSpace_iff`).

See more: lot-bordered-heegaard-floer p.53 ; lot-bordered-heegaard-floer p.52 ; lot-bordered-heegaard-floer p.51
Convention: an ordered partition is the map that numbers the parts; curves are taken up to reparametrisation; `n` gives the class `B` by multiplicities of regions, values on the curves being ignored. -/
def sourceModuliSpace (J : H.admissibleStructures) (x y : H.GeneralizedGenerator)
    (n : H.Surface → ℤ) (S : DecoratedSource k) {m : ℕ} (P : S.east → Fin m) : Set H.MapClass :=
  {c | Function.Surjective P ∧ ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) S.Surface)
    (u : S.Surface → H.Surface) (v : S.Surface → ℂ),
      H.IsCurve J S u v ∧ BijOn u S.minus x.1 ∧ BijOn u S.plus y.1 ∧ H.IsDomain u n ∧
        (∀ q r, P q < P r ↔ (v q).im < (v r).im) ∧ c = Quot.mk _ ⟨S, u, v⟩}

/-- The embedded moduli space `M^B(x, y; ρs)` for the admissible almost complex structure `J`: the
curves from `x` to `y` in the class `B` with multiplicities `n` whose punctures `e` carry the sets
of chords `ρs` at increasing heights and whose sources have the embedded Euler characteristic, up
to translation in `ℝ`. Its points are the embedded curves up to translation: taking images is a
bijection with the images of embedded curves (`BorderedFloer.AnalyticBorderedDiagram.bijOn_image`).
A curve is embedded exactly when its source has the embedded Euler characteristic
(`BorderedFloer.AnalyticBorderedDiagram.isEmbeddedCurve_iff`). There are such curves only for
compatible pairs of a class and a sequence
(`BorderedFloer.AnalyticBorderedDiagram.isCompatible_of_nonempty_moduliSpace`).

See more: lot-bordered-heegaard-floer p.72 ; lot-bordered-heegaard-floer p.53
Convention: empty unless `x` and `ρs` are strongly boundary monotone, as the source asks, and if `J` is not admissible; there are no curves either if the class and the chords do not agree on the boundary; `n` gives the class `B` by multiplicities of regions, values on the curves being ignored. -/
def moduliSpace (J : H.StructureFamily) (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : Set H.MapClass :=
  {c | ∃ hJ : J ∈ H.admissibleStructures, IsStronglyBoundaryMonotone Z (H.occupied x) ρs ∧
    ∃ (S : DecoratedSource k) (P : S.east → Fin ρs.length),
      (∀ i, BijOn S.chord (P ⁻¹' {i}) ρs[(i : ℕ)]) ∧
      (AlgebraicTopology.eulerCharacteristic S.Surface : ℚ) = H.embeddedCharacteristic x y n ρs ∧
      c ∈ H.sourceModuliSpace ⟨J, hJ⟩ x.generalized y.generalized n S P}

/-- The number mod two of the embedded curves of index one from `x` to `y` with chords `ρs`, up to
translation in `ℝ`, for the admissible almost complex structure `J`. The curves may be counted by
their images (`BorderedFloer.AnalyticBorderedDiagram.curveCount_eq_imageCount`). For a generic
structure on a provincially admissible diagram these curves are finitely many, and their number is
the sum of the numbers of curves in the classes of index one
(`BorderedFloer.AnalyticBorderedDiagram.finite_and_curveCount_eq_finsum`).

See more: lot-bordered-heegaard-floer p.53 ; lot-bordered-heegaard-floer p.72 ; lot-bordered-heegaard-floer p.99
Convention: summed over all classes of index one; taken for any structure `J`, and zero if `J` is not admissible, as the moduli spaces are then empty; an infinite number is read as zero, which does not occur for generic `J` on provincially admissible diagrams. -/
noncomputable def curveCount (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  ({c | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ c ∈ H.moduliSpace J x y n ρs}.ncard : ZMod 2)

end AnalyticBorderedDiagram

end BorderedFloer
