/-
A link at rest over which an arc is swept, and its positions.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedGraphsRotated
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.DoublePoints
import Canon.Diagram.PlaneMoves

/-!
# Swept positions of a turned arc

In the coordinates of the rotated link the turned arc lies over the rest as a graph with crest
`4`, between two turns.  Swung by `r z + σ I` its shadow is scaled by `r` at each place `z`, so it
meets itself only where `r` vanishes and the rest only where the shadow of the rest meets the
graph of `4 r`.  For affine `r` the latter are the points of one level of a linear function,
the level, and a position is regular when that level is no special one.

## Main definitions

* `FloerLinks.Sweep.IsSweepRest`: the link at rest.
* `FloerLinks.Sweep.level`: the levels of its points.
* `FloerLinks.Sweep.sweptCurve`: the swung positions.
* `FloerLinks.Sweep.sideLine`: the affine position of one level.
* `FloerLinks.Sweep.restGap`: the height of the rest over the swept graph in the shadow.
* `FloerLinks.Sweep.IsRegularSweep`: regular positions.

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_sweptFamily`: families of positions.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks.SphereLoops
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The level of a point for the side `σ` and the slope `c⁻¹`. -/
def level (M : Link (𝓡 3) Space n) (c σ : ℝ) (j : Fin n) (θ : ℝ) : ℝ :=
  M j θ 0 - σ * c * M j θ 1

/-- The rotated link `M` of a link `L` with a turned arc: over the unit interval of the axis the
arc is at its crest, it turns twice, and the levels of the rest have nondegenerate critical
points, rise at its double points, and tell the critical and the double points apart. -/
structure IsSweepRest (L M : Link (𝓡 3) Space n) (i : Fin n) (a b : ℝ) (ρ : ℝ → ℝ) (c θ₁ θ₂ : ℝ) :
    Prop where
  /-- The arc is turned. -/
  turned : IsTurnedArc L i a b
  /-- It has the radius. -/
  radius : IsArcRadius L i a b ρ
  /-- The axes are exchanged. -/
  cycled : ∀ j θ, M j θ = cycleMap (L j θ)
  /-- The shadow is regular. -/
  projection : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf M
  /-- The slope is positive. -/
  pos : 0 < c
  /-- The slope is steep. -/
  le_half : c ≤ 1 / 2
  /-- The arc begins on the right. -/
  start : M i a 0 = 1
  /-- The arc ends on the left. -/
  finish : M i b 0 = -1
  /-- Over the unit interval the arc is at its crest. -/
  crest : ∀ θ ∈ Ioo a b, |M i θ 0| ≤ 1 → ρ θ = 4
  /-- No point of the arc is beyond the crest. -/
  radius_le : ∀ θ, ρ θ ≤ 4
  /-- The turns are on the arc, in order. -/
  turn_mem : a < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < b
  /-- The first turn is far on the right, the second far on the left. -/
  turn_far : 2 < M i θ₁ 0 ∧ M i θ₂ 0 < -2
  /-- There is no other turn. -/
  turn_only : ∀ θ ∈ Icc a b, deriv (fun u => M i u 0) θ = 0 → θ = θ₁ ∨ θ = θ₂
  /-- At a turn the arc bends and rises or falls. -/
  turn_nondegenerate : ∀ θ, θ = θ₁ ∨ θ = θ₂ → deriv (fun u => M i u 0) θ = 0 ∧
    deriv (deriv fun u => M i u 0) θ ≠ 0 ∧ deriv ρ θ ≠ 0
  /-- The critical points of the levels of the rest are nondegenerate. -/
  morse : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ j θ, OffArc i a b j θ →
    deriv (level M c σ j) θ = 0 → deriv (deriv (level M c σ j)) θ ≠ 0
  /-- The levels rise at the double points. -/
  forward : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ j θ, OffArc i a b j θ → IsDouble M (M j θ) →
    0 < deriv (level M c σ j) θ
  /-- Two critical or double points of one level are over one point. -/
  apart : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ j θ k η, OffArc i a b j θ → OffArc i a b k η →
    (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) →
    (deriv (level M c σ k) η = 0 ∨ IsDouble M (M k η)) →
    level M c σ j θ = level M c σ k η → planeProj (M j θ) = planeProj (M k η)

/-- The rotated link with the arc swung by `r z + σ I` at the place `z` of the axis. -/
def sweptCurve (M : Link (𝓡 3) Space n) (i : Fin n) (ρ : ℝ → ℝ) (σ : ℝ) (r : ℝ → ℝ) (j : Fin n)
    (θ : ℝ) : Space :=
  M j θ + (if j = i then ρ θ else 0) • !₂[0, r (M j θ 0) - 1, σ]

/-- The affine position on the side `σ` whose graph holds the points of level `t`. -/
def sideLine (c σ t z : ℝ) : ℝ := σ * (z - t) / (4 * c)

/-- The height of a point of the rest over the graph of `4 r` in the shadow. -/
def restGap (M : Link (𝓡 3) Space n) (r : ℝ → ℝ) (j : Fin n) (θ : ℝ) : ℝ :=
  M j θ 1 - 4 * r (M j θ 0)

/-- The swung position is regular: at the turns `r` does not vanish, its zeros between them are
simple, and the rest crosses the graph transversally away from its double points. -/
structure IsRegularSweep (M : Link (𝓡 3) Space n) (i : Fin n) (a b θ₁ θ₂ : ℝ) (r : ℝ → ℝ) :
    Prop where
  /-- The position is smooth. -/
  smooth : ContDiff ℝ ∞ r
  /-- It does not vanish at the first turn. -/
  first : r (M i θ₁ 0) ≠ 0
  /-- Nor at the second. -/
  second : r (M i θ₂ 0) ≠ 0
  /-- Its zeros between the turns are simple. -/
  simple : ∀ z ∈ Icc (M i θ₂ 0) (M i θ₁ 0), r z = 0 → deriv r z ≠ 0
  /-- The rest crosses the graph transversally, away from the double points. -/
  crossing : ∀ j θ, OffArc i a b j θ → restGap M r j θ = 0 →
    deriv (restGap M r j) θ ≠ 0 ∧ ¬ IsDouble M (M j θ)

namespace IsSweepRest

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂) {σ : ℝ} {r : ℝ → ℝ}

include h

/-- The swung position is the rotated swung link. -/
theorem sweptCurve_eq (j : Fin n) (θ : ℝ) :
    sweptCurve M i ρ σ r j θ = cycleMap (swungCurve L i ρ (fun z => ⟨r z, σ⟩) j θ) := by
  rw [sweptCurve, swungCurve, map_add, map_smul, h.cycled]
  congr 2
  rw [cycleMap_apply, cycleMap_apply]
  ext k
  fin_cases k <;> simp [swingOffset]

/-- **Smooth families of swung positions.** -/
theorem exists_sweptFamily {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : V → ℝ → ℝ}
    (hr : ContDiff ℝ ∞ fun q : V × ℝ => r q.1 q.2) {s : V → ℝ} (hs : ContDiff ℝ ∞ s)
    (hn : ∀ v z, 1 ≤ ‖(⟨r v z, s v⟩ : ℂ)‖) :
    ∃ Q : V → Link (𝓡 3) Space n, Link.IsLinkFamily Q ∧
      ∀ v j θ, Q v j θ = sweptCurve M i ρ (s v) (r v) j θ := by
  have hg : ContDiff ℝ ∞ fun q : V × ℝ => (⟨r q.1 q.2, s q.1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hr.prodMk (hs.comp contDiff_fst))
  obtain ⟨Q, hQ, hoff, hon⟩ := h.turned.exists_swungFamily h.radius hg hn
  refine ⟨fun v => diagonalMotion.move (Q v) 1,
    (diagonalMotion.reparam (fun _ : V => (1 : ℝ)) contDiff_const).isLinkFamily_move_family hQ,
    fun v j θ => ?_⟩
  show diagonalTurn 1 (Q v j θ) = _
  rw [diagonalTurn_one, h.sweptCurve_eq]
  congr 1
  obtain ⟨k, hk⟩ := exists_reduced i a b j θ
  rw [← ((Q v).periodic j).int_mul k θ,
    ← (IsTurnedArc.periodic_swungCurve h.radius _ j).int_mul k θ]
  rcases hk with ⟨rfl, hu⟩ | hu
  · rw [hon _ _ (Ioo_subset_Icc_self hu),
      h.turned.swungCurve_arc h.radius _ (Ioo_subset_Icc_self hu)]
  · rw [hoff _ _ _ hu, IsTurnedArc.swungCurve_off h.radius _ hu]

end IsSweepRest

/-- On either side every position keeps the distance of the arc from the axis. -/
theorem one_le_norm_of_side {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : ℝ) : 1 ≤ ‖(⟨x, σ⟩ : ℂ)‖ :=
  le_trans (by rcases hσ with rfl | rfl <;> simp) (Complex.abs_im_le_norm _)

end FloerLinks.Sweep
