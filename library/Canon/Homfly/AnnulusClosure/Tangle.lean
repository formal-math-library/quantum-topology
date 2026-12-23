/-
The span of the closures of oriented tangles in the skein of the annulus, after Aiston and Morton,
Idempotents of Hecke algebras of type A, section 2.
-/
import Canon.Braid.Closure
import Canon.Homfly.AnnulusStack
import Canon.Homfly.SquareTangle

/-!
# Closures of oriented tangles in the annulus

An oriented `n`-tangle is drawn in the rectangle `[0, n + 1] × [0, 1]`, with `n` inputs on the upper
side and `n` outputs on the lower one. To close it, `n` parallel strands are drawn from the outputs
straight down to the line at the height `-1`, and the strip `[0, n + 1] × [-1, 1]` is wrapped once
around the annulus, so that its upper and its lower side meet.

## Main definitions

* `ComparisonTheorems.AnnulusClosure.tangleClosureSpan x v z n`: the span of the closures of all oriented
  `n`-tangles in the skein of the annulus.
* `ComparisonTheorems.AnnulusClosure.circleRelations x v z δ`: the relations `D ⊔ O = δ D` in this skein.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly
open Braid.ClosedBraid (cyl)
open Homfly.Annulus (region)

/-- The strip `[0, n + 1] × [-1, 1]` wrapped counterclockwise around the annulus `1 ≤ |w| ≤ 2`,
keeping heights: the point `(a, b)` goes to the distance `2 - a / (n + 1)` from the centre and to
the angle `π (1 - b)`. The upper half of the strip, the rectangle, is bent onto the upper half of
the annulus. -/
def wrap (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cyl (2 - p 0 / (n + 1), p 2) (Real.pi * (1 - p 1))

/-- The framed points of the `n` straight strands over the marked points of the strip, which run
downwards at the height `0` with vertical field. -/
def straightStrands (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  ⋃ j : Fin n, framedPointsOn (fun s => !₂[(j : ℝ) + 1, -s, 0]) (fun _ => vertical) univ

/-- The framed link `L` over the annulus is a closure of the oriented `n`-tangle `T`: some tangle
`T'` isotopic to `T` is straight near the upper and the lower side of the rectangle, and `L` is
wrapped from `T'` and the `n` straight strands that lead on from its outputs to the lower side of
the strip, where they meet the inputs with the same numbers. -/
def IsClosure {n : ℕ} (T : NTangle n) (L : ClosedLink region) : Prop :=
  ∃ T' : NTangle n, Quot.mk (FramedCurves.Isotopic _) T' = Quot.mk _ T ∧
    (∃ ε > 0, ∀ q ∈ T'.1.points, q.1 1 ∈ Icc 0 ε ∪ Icc (1 - ε) 1 → q ∈ straightStrands n) ∧
    L.1.points = pushPoints (wrap n) ''
      (T'.1.points ∪ {q ∈ straightStrands n | q.1 1 ∈ Icc (-1) 0})

variable {R : Type*} [CommRing R]

/-- The submodule `C^(n)` of the skein of the annulus spanned by the closures of all oriented
`n`-tangles. Such a tangle consists of `n` oriented arcs, which lead from the `n` inputs on the
upper side of a rectangle to the `n` outputs on its lower side, and of any number of oriented
closed curves. It is closed by `n` parallel strands, which run once around the annulus from the
outputs to the inputs with the same numbers.

See more: aiston-morton-idempotents-hecke p.6
See more: aiston-morton-idempotents-hecke p.5
See more: aiston-morton-idempotents-hecke p.4
Convention: tangles and closures up to isotopy stand for diagrams with blackboard parallel; the annulus is 1 ≤ |w| ≤ 2, and the closures run around it counterclockwise. -/
def tangleClosureSpan (x v : Rˣ) (z : R) (n : ℕ) : Submodule R (ClosedSkein region x v z) :=
  Submodule.span R
    {c | ∃ (T : NTangle n) (L : ClosedLink region), IsClosure T L ∧ c = ClosedSkein.mk x v z L}

/-- The relations `D ⊔ O = δ D` of a null-homotopic circle `O` without crossings beside a diagram
`D`, in the skein of the annulus: the submodule spanned by the differences of the two sides. Here
`δ` is the scalar `(v⁻¹ - v) / z`, that is, `z δ = v⁻¹ - v`. In the quotient every such circle
counts as `δ`.

See more: maulik-stable-pairs-homfly p.13
See more: blanchet-hecke-algebras-modular p.3
See more: aiston-morton-idempotents-hecke p.4
Convention: z need not be invertible, so δ is given, with z δ = v⁻¹ - v, and for any other δ the submodule is zero; for invertible z the skein has these relations already; a diagram D ⊔ O shows in some oriented coordinate cube a flat circle and is D outside it, and D misses the cube. -/
def circleRelations (x v : Rˣ) (z δ : R) : Submodule R (ClosedSkein region x v z) :=
  Submodule.span R {c | z * δ = ↑v⁻¹ - v ∧
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (D D' : ClosedLink region),
      IsChartIn (thickening region) φ ∧ ShowsPicture φ ∅ D ∧ ShowsPicture φ trivialCircle D' ∧
      AgreeOff φ D D' ∧ c = ClosedSkein.mk x v z D' - δ • ClosedSkein.mk x v z D}

end ComparisonTheorems.AnnulusClosure
