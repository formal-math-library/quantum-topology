/-
Embedded curves of a bordered diagram, known from their images.
-/
import Canon.BorderedFloer.HolomorphicCurves

/-!
# Embedded curves of a bordered Heegaard diagram

The curves counted by the bordered invariants are embedded, and an embedded curve is known from its
image in `Σ × [0, 1] × ℝ`.  Here they are described in this way: all conditions are put on the two
projections of the curve, which at the boundary need only be continuous, and a point of the moduli
space is the set of the translates of an image.

## Main definitions

* `BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve`: embedded curves with asymptotics.
* `BorderedFloer.AnalyticBorderedDiagram.imageModuliSpace`: their images in a class, up to
  translation.
* `BorderedFloer.AnalyticBorderedDiagram.imageCount`: the number mod two of those of index one.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- An embedded holomorphic curve in `Σ × [0, 1] × ℝ` from `x` to `y` whose punctures at east
infinity lie at increasing heights and carry there the sets of chords `ρs`: `u` and `v` are its
two projections on the source `X`, extended to the punctures `Pm`, `Pp` at `∓∞` and `E`. -/
structure IsEmbeddedCurve (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) : Prop where
  /-- The source with its punctures filled in is a compact Riemann surface with boundary. -/
  source : CompactSpace X ∧ BorderedRiemannSurface X
  /-- Finitely many punctures of three kinds, on the boundary. -/
  punctures : (Pm ∪ Pp ∪ E).Finite ∧ Pm ∪ Pp ∪ E ⊆ (𝓡∂ 2).boundary X ∧
    Disjoint Pm Pp ∧ Disjoint (Pm ∪ Pp) E
  /-- The projections are continuous. -/
  continuous : Continuous u ∧ ContinuousOn v (Pm ∪ Pp)ᶜ
  /-- Inside, the curve is holomorphic and immersed. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    let s := {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target}
    let U := u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    let W := v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ DifferentiableOn ℂ W s ∧ ∀ z ∈ s,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)) ∧
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ) : ℂ) ≠ 0 ∨ deriv W z ≠ 0)
  /-- The curve lies over the strip. -/
  strip : ∀ q ∉ Pm ∪ Pp, (v q).re ∈ Icc (0 : ℝ) 1
  /-- The boundary goes to `α × {1} × ℝ` and `β × {0} × ℝ`. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)
  /-- Exactly the punctures at east infinity go to the puncture. -/
  eq_puncture_iff : ∀ q, u q = H.puncture ↔ q ∈ E
  /-- Properness at the punctures at `∓∞`. -/
  tendsto : (∀ q ∈ Pm, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot) ∧
    ∀ q ∈ Pp, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop
  /-- The asymptotic generators. -/
  asymptotic : (InjOn u Pm ∧ u '' Pm = x.1) ∧ InjOn u Pp ∧ u '' Pp = y.1
  /-- The projection to the strip is a `g`-fold branched cover, constant on no component. -/
  branchedCover : (∀ q, (connectedComponent q ∩ Pm).Nonempty) ∧
    ∃ B : Set ℂ, B.Finite ∧ ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
      {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus
  /-- Strong boundary monotonicity. -/
  monotone : ∀ t : ℝ,
    (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
    (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)) ∧
    ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
      u q ∈ range (H.arc i)}.Subsingleton
  /-- The region of the basepoint is not covered. -/
  avoids : ∀ q, u q ∉ H.baseRegion
  /-- The curve is embedded. -/
  embedded : InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ
  /-- No set of chords is empty: the parts of a partition of the punctures are not. -/
  nonempty_chords : ∀ ρ ∈ ρs, ρ.Nonempty
  /-- The chords at east infinity, set by set at increasing heights. -/
  chords : ∃ (t : Fin ρs.length → ℝ) (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
    StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
      ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2

/-- The images in `Σ × [0, 1] × ℝ` of the embedded curves in the class with multiplicities `n`. -/
def curves (J : H.StructureFamily) (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : Set (Set (H.Surface × ℂ)) :=
  {C | ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
    (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ),
      H.IsEmbeddedCurve J x y ρs Pm Pp E u v ∧ H.IsDomain u n ∧
        C = (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ}

/-- The translates in `ℝ` of a subset of `Σ × [0, 1] × ℝ`. -/
def translates (C : Set (H.Surface × ℂ)) : Set (Set (H.Surface × ℂ)) :=
  range fun r : ℝ => (fun w => (w.1, w.2 + r * Complex.I)) '' C

/-- The images of the embedded curves from `x` to `y` with chords `ρs` in the class with
multiplicities `n`, up to translation in `ℝ`. -/
def imageModuliSpace (J : H.StructureFamily) (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : Set (Set (Set (H.Surface × ℂ))) :=
  H.translates '' H.curves J x y n ρs

/-- The number mod two of the images of embedded curves of index one from `x` to `y` with chords
`ρs`, up to translation in `ℝ`. -/
noncomputable def imageCount (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  (({O | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ O ∈ H.imageModuliSpace J x y n ρs} :
    Set (Set (Set (H.Surface × ℂ)))).ncard : ZMod 2)

end BorderedFloer.AnalyticBorderedDiagram
