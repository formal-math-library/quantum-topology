/-
Regular holomorphic discs in symmetric products, and clocks for the discs near them.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripClock
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Mathlib.Analysis.Complex.Hadamard

/-!
# Regular discs and their clocks

A holomorphic disc in a symmetric product is used together with coordinates along it, in which the
discs near it are sections. The kernel of the linearised equation contains the first order changes
of the disc. They are found by clocks, which are mean positions of points of the disc.

## Main definitions

* `FloerAnalysis.GenericCurves.StripClock`: a clock for the discs near a given one.
* `FloerAnalysis.GenericCurves.RegularDisc`: a regular disc with coordinates along it.
* `FloerAnalysis.GenericCurves.RegularDisc.AreClocks`: the clocks show all first order changes of
  the disc.
-/

open Complex FloerAnalysis.TR HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- A clock for the discs near `q`: the mean of the function `weight` over one point of the tuples,
with the weights `re` and `im` in the strip. Near the points of `q` this function is a coordinate in
a fixed direction. It is zero off a small disc, in particular near `K`. Neither the direction nor
one of the weights `re` and `im` is zero. -/
structure StripClock (q : ℂ → SymmetricProductSpace S g) (K : Set S) where
  /-- Coordinates of the surface. -/
  chart : OpenPartialHomeomorph S ℂ
  /-- The centre of a disc in these coordinates. -/
  center : ℂ
  /-- The radius of the disc. -/
  radius : ℝ
  /-- The weight of the first coordinate of the strip. -/
  re : ℝ → ℝ
  /-- The weight of the second coordinate of the strip. -/
  im : ℝ → ℝ
  /-- The direction in which the clock looks. -/
  direction : ℂ
  /-- The function on the surface. -/
  weight : S → ℝ
  isStripClock : IsStripClock q K chart center radius re im
  contMDiff_weight : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ weight
  tsupport_subset : tsupport weight ⊆ chart.symm '' ball center (radius / 8)
  weight_eq (ζ : ℂ) (hre : ζ.re ∈ tsupport re) (him : ζ.im ∈ tsupport im) :
    ∀ᶠ s in 𝓝 (chart.symm (center + coordinate chart center radius (q ζ))),
      weight s = ⟪direction, chart s⟫
  exists_ne_zero : ∃ ζ : ℂ, (re ζ.re * im ζ.im) • direction ≠ 0

/-- The support of the function of a clock. -/
theorem StripClock.tsupport_subset_diff {q : ℂ → SymmetricProductSpace S g} {K : Set S}
    (C : StripClock q K) : tsupport C.weight ⊆ C.chart.symm '' ball C.center C.radius \ K := by
  rintro s hs
  obtain ⟨z, hz, rfl⟩ := C.tsupport_subset hs
  have h1 : z ∈ ball C.center C.radius := by
    rw [mem_ball] at hz ⊢
    linarith [dist_nonneg (x := z) (y := C.center)]
  exact ⟨⟨z, h1, rfl⟩,
    disjoint_left.1 C.isStripClock.disjoint ⟨z, ball_subset_closedBall h1, rfl⟩⟩

variable [RiemannSurface S] [Nonempty S]

/-- A holomorphic disc `u` from `x` to `y`, with coordinates along it in which it is a section. The
linearised equation is onto, and its kernel has dimension `n`. The curve of the points of the disc
is smooth at the point `z` of the surface. -/
structure RegularDisc (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : Fin g → Circle → S) (z : S)
    (x y : SymmetricProductSpace S g) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    (n : ℕ) where
  /-- The coordinates. -/
  chart : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g
  /-- Their inverse. -/
  inverse : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ
  /-- The domain of the coordinates. -/
  source : Set ((ℝ × ℝ) × (Fin g → ℂ))
  /-- The image of the coordinates. -/
  target : Set ((ℝ × ℝ) × SymmetricProductSpace S g)
  /-- The radius of balls in the domain. -/
  radius : ℝ
  /-- The time after which the coordinates do not change. -/
  time : ℝ
  /-- The disc in the coordinates. -/
  curve : StripSections g p
  two_lt : 2 < p
  ne_top : p ≠ ⊤
  isWhitneyDisk : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u
  isDiscChart : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y chart inverse source target
    radius time
  isStripCoeff : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) radius (time + 1)
    (chartLead chart fun _ => complexStructurePath _)
    (chartZero chart fun _ => complexStructurePath _)
  isHolomorphicDisk : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u
  isSmoothUpToBoundary : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u
  hasExponentialEnds : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y
  isSectionOf : IsSectionOf chart radius curve u
  isCleanAt (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) :
    IsCleanAt z (fun ζ => stripForm u (ζ.re, ζ.im)) ζ
  surjective : Function.Surjective (linearisation chart (complexStructurePath _) curve)
  finiteDimensional : FiniteDimensional ℝ (linearisation chart (complexStructurePath _) curve).ker
  finrank_eq : Module.finrank ℝ (linearisation chart (complexStructurePath _) curve).ker = n

/-- The clocks `C` show all first order changes of the disc. -/
def RegularDisc.AreClocks {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : Fin g → Circle → S} {z : S}
    {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {n : ℕ} (D : RegularDisc p a b z x y u n) {K : Set S}
    (C : Fin n → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K) : Prop :=
  ∀ η : StripSections g p, linearisation D.chart (complexStructurePath _) D.curve η = 0 →
    (∀ i, ∫ ζ : ℂ, ⟪((C i).re ζ.re * (C i).im ζ.im) • (C i).direction,
      pointVelocity D.chart (C i).chart (C i).center (C i).radius
        ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ = 0) → η = 0

end FloerAnalysis.GenericCurves
