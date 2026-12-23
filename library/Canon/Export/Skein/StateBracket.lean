import Canon.Export.Skein.ShadowDiagram
import Canon.Skein.DiagramSkein
import Canon.Surface.SmoothMulticurve

/-!
# The Kauffman bracket of a link with a regular projection

A state of a link diagram chooses one of the two smoothings at each crossing.  Its resolution is
a diagram without crossings; deleting the circles that bound discs leaves a multicurve.  The
bracket is the sum over the states, normalised by the framing, in the free module on isotopy
classes of multicurves.  A multicurve stands there for the framed link in which a two-sided circle
has the framing of the surface and a one-sided one a positive half twist on it, as in Przytycki's
basis.

## Main definitions

* `Export.IsStateResolution`: the resolution of a diagram at a state.
* `Export.IsKauffmanBracket`: the value of the bracket of a framed link with regular projection.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The chart `e` of `F` is a coordinate disc at the crossing `x` of the diagram `D`: it is
smooth, centred at `x`, its image holds the closed disc of radius `2`, and in it `D` is the pair
of axes with the first and third quadrants marked at `x`. -/
def IsCrossingDisc {B : Set F} (D : Skein.SurfaceDiagram B) (x : F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Skein.SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ x ∈ e.source ∧ e x = 0 ∧
    Metric.closedBall 0 2 ⊆ e.target ∧
    (∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0)) ∧
    D.mark x = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 x) Prop)

open Skein.SurfaceDiagram in
/-- The diagram `D'` is the **resolution of `D` at the state** `S`, a set of crossings: the
crossings in `S` get the `B`-smoothing, of weight `A⁻¹`, and the others the `A`-smoothing, of
weight `A`.  There are disjoint coordinate discs around the crossings, in each of which `D` is the
cross with the first and third quadrants marked, such that `D'` has no crossing, is the standard
smoothing joining the unmarked corners in the disc of a crossing in `S`, the one joining the
marked corners in the disc of every other crossing, and has the curves of `D` outside the
discs.

See more: przytycki-fundamentals-kbsm p.10
Convention: a state is the set of crossings with the `B`-smoothing; the `A`-smoothing joins the marked corners. The resolution is one of the isotopic diagrams obtained from different choices of the discs. -/
def IsStateResolution {B : Set F} (D : Skein.SurfaceDiagram B) (S : Set F)
    (D' : Skein.SurfaceDiagram B) : Prop :=
  S ⊆ D.crossings ∧ D'.crossings = ∅ ∧
    ∃ e : F → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ D.crossings, IsCrossingDisc D x (e x)) ∧
      D.crossings.PairwiseDisjoint (fun x => (e x).source) ∧
      (∀ x ∈ D.crossings, ∀ q ∈ (e x).source,
        (x ∈ S → (q ∈ D'.carrier ↔ e x q ∈ smoothingB)) ∧
        (x ∉ S → (q ∈ D'.carrier ↔ e x q ∈ smoothingA))) ∧
      ∀ q, (∀ x ∈ D.crossings, q ∉ (e x).source) → (q ∈ D'.carrier ↔ q ∈ D.carrier)

variable [T2Space F]

/-- The connected components of the subset `X` of the surface which bound smooth discs. -/
def trivialCircles (X : Set F) : Set (Set F) :=
  {C | (∃ x ∈ X, connectedComponentIn X x = C) ∧ Surface.BoundsSmoothDisk C}

/-- The subset `X` of the surface without its components that bound smooth discs. -/
def nonTrivialPart (X : Set F) : Set F :=
  {x ∈ X | ¬ Surface.BoundsSmoothDisk (connectedComponentIn X x)}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The circle `C` of the surface is two-sided: it separates some connected open set around it. -/
def IsTwoSidedCircle (C : Set F) : Prop :=
  ∃ U : Set F, IsOpen U ∧ C ⊆ U ∧ IsConnected U ∧ ¬ IsPreconnected (U \ C)

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The connected components of the subset `X` of the surface which are one-sided. -/
def oneSidedCircles (X : Set F) : Set (Set F) :=
  {C | (∃ x ∈ X, connectedComponentIn X x = C) ∧ ¬ IsTwoSidedCircle C}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The factor of a multicurve `X` in the bracket of a link with `h` half twists against the
surface: with `k` the number of one-sided circles of `X`, which have one half twist in the basis,
it is `(-A³)` to the exponent `(h - k) / 2`, written `h / 2 - k / 2` for `h` and `k` of the same
parity. -/
def framingFactor {R : Type*} [CommRing R] (A : Rˣ) (h : ℤ) (X : Set F) : Rˣ :=
  (-(A ^ 3)) ^ (h / 2 - ((oneSidedCircles X).ncard : ℤ) / 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The element `g` is the **Kauffman bracket** of the framed link `L`, presented by the bands
`b` with a regular projection: for the diagram `D` of the cores, the half-twist count `h` of the
framing and resolutions at all states `S` of the crossings,
`g = ∑_S A^(#A - #B) (-A² - A⁻²)^(trivial circles) (-A³)^((h - k)/2) [the other circles]`,
in the free module on the isotopy classes of multicurves of `F` without trivial components, `k`
being the number of one-sided circles among the other circles.  So `(-A³)^(h/2)` is the factor of
the framing and `(-A³)^(-k/2)` passes from the framing of the surface to that of the basis.

See more: przytycki-fundamentals-kbsm p.10
See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-fundamentals-kbsm p.13
Convention: coordinates in the basis of p.9 (a one-sided circle carries a positive half twist), so the framing factor is `(-A³)^((h - k)/2)`, written `⌊h/2⌋ - ⌊k/2⌋` as `h ≡ k (mod 2)` for annuli; `g` is a value for some choice of the resolutions, its independence of choices being a theorem. -/
def IsKauffmanBracket (o : Manifold.Orientation I M) (p : M → F) (R : Type*) [CommRing R]
    (A : Rˣ) (L : Skein.FramedLink I M) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (g : Surface.SmoothMulticurveClass F →₀ R) : Prop :=
  IsRegularProjection o p L b ∧
    ∃ (D : Skein.SurfaceDiagram (∅ : Set F)) (h : ℤ) (s : Finset F)
      (res : Finset F → Skein.SurfaceDiagram (∅ : Set F))
      (cls : Finset F → Surface.SmoothMulticurveClass F),
      IsLinkDiagramOver o p (fun i t => b i (t, 0)) D ∧ IsFramingHalfTwists o p b h ∧
      (s : Set F) = D.crossings ∧
      (∀ S ∈ s.powerset, IsStateResolution D (S : Set F) (res S) ∧
        nonTrivialPart (res S).carrier ∈ cls S) ∧
      g = ∑ S ∈ s.powerset,
        Finsupp.single (cls S)
          ((framingFactor A h (nonTrivialPart (res S).carrier) : R) *
            (((A ^ ((s.card : ℤ) - 2 * (S.card : ℤ)) : Rˣ) : R) *
              (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (trivialCircles (res S).carrier).ncard))

end Export
