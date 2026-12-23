/-
Surgery presentations of bottom-top tangles, after Cheptea–Habiro–Massuyeau, A functorial LMO
invariant for Lagrangian cobordisms, §3.4.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Canon.Tangle.Framed
import Canon.Tangle.StringLinkClosure
import Canon.Knot.LinkingNumber
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Surgery presentations of bottom-top tangles

A surgery presentation of a bottom-top tangle `(B, γ)` is a framed tangle in the cube made of a
bottom-top tangle and of a framed link `L`, such that surgery along `L` turns the one into
`(B, γ)`.  The framed tangle is a `FramedTangleB` with `g + f` arcs, the top ones first, and `k`
closed components; its box is carried affinely onto the cube.

## Main definitions

* `FiniteTypeFoundations.IsSurgeryPresentation`: surgery presentations.
* `FiniteTypeFoundations.IsCircleLinkingMatrix`: the linking matrix of the closed components.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- The affine map of the box of a tangle onto the cube. -/
def boxToCube (T : TangleB (g + f) k) (q : ℝ × ℝ × ℝ) : Space :=
  !₂[2 * q.1 / T.width - 1, q.2.1, 2 * q.2.2 / T.height - 1]

/-- The linear part of `boxToCube`. -/
def boxToCubeLinear (T : TangleB (g + f) k) (v : ℝ × ℝ × ℝ) : Space :=
  !₂[2 * v.1 / T.width, v.2.1, 2 * v.2.2 / T.height]

/-- The map `K` is a smooth tube along the curve `γ` over the parameters `s` with the framing `v`:
its core is the curve, and at each point the disc direction `1` is, up to a positive factor and
a tangent vector, the framing vector. -/
def IsTubeAlong (γ v : ℝ → Space) (s : Set ℝ) (K : ℝ × ℂ → Space) : Prop :=
  ContDiff ℝ ∞ K ∧ ∀ t ∈ s, K (t, 0) = γ t ∧
    ∃ c d : ℝ, 0 < c ∧ fderiv ℝ K (t, 0) (0, 1) = c • v t + d • deriv γ t

/-- The interior of the cube. -/
def openCube : Set Space :=
  {q | |q 0| < 1 ∧ |q 1| < 1 ∧ |q 2| < 1}

/-- The maps `K` and `J` are disjoint tubes around the arcs and the closed components of the
framed tangle `T`, seen in the cube, those of the arcs with the standard end discs. -/
def AreTubesOf (T : FramedTangleB (g + f) k) (K : ArcIndex g f → ℝ × ℂ → Space)
    (J : Fin k → ℝ × ℂ → Space) : Prop :=
  (∀ a, IsTubeAlong (fun t => boxToCube T.toTangleB (T.arc (finSumFinEquiv a) t))
      (fun t => boxToCubeLinear T.toTangleB (T.arcFrame (finSumFinEquiv a) t)) (Icc 0 1) (K a)) ∧
  (∀ j, IsTubeAlong (fun t => boxToCube T.toTangleB (T.circle j t))
      (fun t => boxToCubeLinear T.toTangleB (T.circleFrame j t)) univ (J j)) ∧
  (∀ a w, ‖w‖ ≤ 2 → K a (0, w) = (endPoint a false w : Space) ∧
    K a (1, w) = (endPoint a true w : Space)) ∧
  (∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 → K a (t, w) ∈ openCube) ∧
  (∀ j t w, ‖w‖ ≤ 2 → J j (t, w) ∈ openCube ∧ J j (t + 1, w) = J j (t, w)) ∧
  InjOn (fun p : ArcIndex g f × ℝ × ℂ => K p.1 p.2) {p | p.2.1 ∈ Icc 0 1 ∧ ‖p.2.2‖ ≤ 2} ∧
  InjOn (fun p : Fin k × ℝ × ℂ => J p.1 p.2) {p | p.2.1 ∈ Ico 0 1 ∧ ‖p.2.2‖ ≤ 2} ∧
  ∀ a j t w t' w', t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 → ‖w'‖ ≤ 2 → K a (t, w) ≠ J j (t', w')

/-- The cube without the open tubes `J`. -/
def cubeExterior (J : Fin k → ℝ × ℂ → Space) : Set Space :=
  standardCube \ ⋃ j, J j '' {p | ‖p.2‖ < 1}

/-- Surgery along the closed components of `T` in the cube gives the manifold of `B` with its
boundary and carries the tubes of the arcs of `T` to those of `B`: `B` is the union of the cube
without the open tubes of the components and of one solid torus for each, glued along its boundary
so that its meridians go to the parallels of the component, and this identification extends the
parametrisation of the boundary. -/
def IsSurgeryOn (T : FramedTangleB (g + f) k) (B : BottomTopTangle g f) : Prop :=
  ∃ (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space),
    AreTubesOf T K J ∧
    ∃ (h : C(cubeExterior J, B.carrier))
      (ν : Fin k → C(Circle × Metric.closedBall (0 : ℂ) 1, B.carrier)),
      Function.Injective h ∧
      Function.Injective (fun p : Fin k × (Circle × Metric.closedBall (0 : ℂ) 1) => ν p.1 p.2) ∧
      (range h ∪ ⋃ j, range (ν j)) = univ ∧
      (∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1) ∧
      (∀ (q : cubeExterior J) (q' : modelSurface 0 0), (q : Space) = q' →
        h q = B.param q') ∧
      (∀ (q : cubeExterior J) (a : ArcIndex g f) (p : TubeDomain),
        (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → h q = B.tube a p) ∧
      ∀ (q : cubeExterior J) (j : Fin k) (t θ : ℝ),
        (q : Space) = J j (t, Circle.exp θ) →
          h q = ν j (Circle.exp θ,
            ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)

/-- The framed tangle `T`, with `g + f` arcs, the top ones first, and `k` closed components
forming a link `L`, is a **surgery presentation** of the bottom-top tangle `B` in a homology cube:
surgery along `L` in the cube transforms the tangle of the arcs into `B`.

See more: chm-functorial-lmo-invariant p.20
Convention: the tangle sits in the box of width `w`, depth `2` and height `h`, carried affinely onto the cube; the surgery is the topological one, the orientation being that which the boundary fixes; the invertibility of the linking matrix is not asked, following the source. -/
def IsSurgeryPresentation (T : FramedTangleB (g + f) k) (B : BottomTopTangle g f) : Prop :=
  B.toCobordism.IsHomologyCube ∧ IsSurgeryOn T B

/-- The integral matrix `M` is the **linking matrix** of the framed oriented link formed by the
closed components of `T`: for all small `ε > 0`, its entry `(i, j)` is the linking number of the
component `i` with the component `j` pushed by `ε` along the framing, so that the diagonal holds
the framing numbers.

See more: chm-functorial-lmo-invariant p.20
Convention: linking numbers by the Gauss integral in the coordinates `(x, y, z)` of the box, the closed components being run by their parameter with period `1`. -/
def IsCircleLinkingMatrix {a : ℕ} (T : FramedTangleB a k) (M : Matrix (Fin k) (Fin k) ℤ) : Prop :=
  ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ i j,
    M i j = Knot.curveLinkingNumber
      (fun s => TangleB.toSpace (T.circle i (s / (2 * Real.pi))))
      (fun s => TangleB.toSpace (T.circle j (s / (2 * Real.pi)) +
        ε • T.circleFrame j (s / (2 * Real.pi))))

end FiniteTypeFoundations
