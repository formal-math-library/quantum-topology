/-
Framed Heegaard diagrams: the rotation and twist numbers which a framing of an oriented
3-manifold gives to a Heegaard diagram.
-/
import Canon.Manifold.Framing
import Canon.Manifold3.HeegaardCode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Framed Heegaard diagrams

Let `M` be an oriented 3-manifold with a framing `(b₁, b₂, b₃)` and a Heegaard diagram on a
Heegaard surface `R`, the zero set of a function `h` which is negative on the lower handlebody
and positive on the upper one. Every tangent vector has three coordinates in the frame. In these
coordinates the normal of `R` at a point is the column `N = (dh b₁, dh b₂, dh b₃)`.

Kuperberg's combing of the diagram is the projection of `b₁` to the tangent planes of `R`. It
vanishes where `b₁` is normal to `R`, that is, where `N₂ = N₃ = 0`. The second vector field `b₂`
is recorded by the direction of `(N₂, N₃)`: the direction of the normal of `R` seen in the plane
of `b₂` and `b₃`.

Along an oriented circle `c` of the diagram with unit tangent `V` in frame coordinates:

* the direction of `(V₁ |N|, V₂ N₃ - V₃ N₂)` is the angle from the combing to the tangent of
  `c`, for the metric in which the frame is orthonormal, counted counterclockwise on `R`, where
  `R` is oriented so that a positive frame of `R` followed by a normal pointing to the upper
  handlebody is a positive frame of `M`;
* the direction of `(N₂, N₃)` turns against the right-handed twist of `b₂` about `b₁`.

## Main definitions

* `Kuperberg.IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t`: the numbers in
  `lower`, `upper`, `n` and `t` are the rotation and twist numbers which the framing `F` gives to
  the Heegaard diagram `(α, β)`: the total rotation `θ(c)` of every circle, and the two integers
  `n = 2 (θ_l - θ_u) - 1/2` and `t = φ_l - φ_u` of every crossing.

Its conventions are stated once each, in `Kuperberg.IsCircleRotation` (rotation and twist along
a circle, and its total rotation), `Kuperberg.IsLowerCircle` and `Kuperberg.IsUpperCircle` (the
conditions on a circle), `Kuperberg.IsCrossingCount` (the two integers of a crossing),
`Kuperberg.IsZeroChart`, `Kuperberg.IsIndexTwoChart` and `Kuperberg.HasCombingIndex` (the
indices of the zeros of the combing).

The combing of the diagram has, besides the base points, one singularity, of index `2`. The
projection of a nowhere vanishing vector field of `M` has two zeros there, each of index `1`: at
one of them the field points into the upper, at the other into the lower handlebody (Kuperberg,
p.12). So around this singularity the combing of the diagram is the projection of `b₁` outside a
disc which contains exactly this pair, and inside it a field which vanishes at the centre only
(`Kuperberg.IsIndexTwoChart`).
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The real number `a` is an angle of the plane vector `(x, y)`, in units of a full turn: the
vector is a positive multiple of `(cos 2πa, sin 2πa)`. In particular `(x, y) ≠ 0`. -/
def IsAngle (x y a : ℝ) : Prop :=
  x * Real.sin (2 * π * a) = y * Real.cos (2 * π * a) ∧
    0 < x * Real.cos (2 * π * a) + y * Real.sin (2 * π * a)

/-- The coordinates of the differential of the function `h` at the point `p` in the frame `F`:
the `i`-th one is the derivative of `h` along the `i`-th vector of the frame at `p`. -/
noncomputable def frameGradient (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (h : M → ℝ) (p : M) (i : Fin 3) : ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) h p (F p (EuclideanSpace.single i 1))

/-- The velocity of the closed curve `c` at the angle `τ`, in the coordinates of the frame `F`:
the velocity at `τ` of the curve `s ↦ c (exp (i s))`, written in the frame at the point
`c (exp (i τ))`. -/
noncomputable def frameVelocity (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (c : Circle → M) (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (F (c (Circle.exp τ))).symm (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ))

/-- The functions `ϑ` and `ψ` on the open interval from `0` to `2π` are the rotation and the
twist of the framing `F` along the circle `c` of the surface `h = 0`, which is based at `c 1`.

* The curve `s ↦ c (exp (i s))` is smooth.
* For every `τ` strictly between `0` and `2π`, with `V` the velocity of `c` and `N` the
  differential of `h` at `c (exp (i τ))`, both in frame coordinates, `ϑ τ` is an angle of
  `(V₁ |N|, V₂ N₃ - V₃ N₂)`, with `|N|` the Euclidean length of `N`, and `ψ τ` is an angle of
  `(N₂, N₃)`; both functions are continuous.
* `ϑ` tends to `0` at `0` and to `θ` at `2π`; `ψ` tends to `ψ₀` at `0`, where `ψ₀` is not an
  integer, and to `ψ₀ + σ θ` at `2π`.
* At the base point `c 1` the first vector of the frame is normal to the surface: there
  `N₂ = N₃ = 0`, and `σ N₁ > 0`.

The sign `σ` is `1` for a circle whose disc lies on the side `h > 0` and `-1` for a circle
whose disc lies on the side `h < 0`. -/
def IsCircleRotation (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (h : M → ℝ) (c : Circle → M) (σ : ℝ) (ϑ ψ : ℝ → ℝ) (θ ψ₀ : ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => c (Circle.exp s)) ∧
  ContinuousOn ϑ (Ioo 0 (2 * π)) ∧ ContinuousOn ψ (Ioo 0 (2 * π)) ∧
  (∀ τ ∈ Ioo 0 (2 * π),
    IsAngle
        (frameVelocity F c τ 0 * Real.sqrt (∑ i, frameGradient F h (c (Circle.exp τ)) i ^ 2))
        (frameVelocity F c τ 1 * frameGradient F h (c (Circle.exp τ)) 2 -
          frameVelocity F c τ 2 * frameGradient F h (c (Circle.exp τ)) 1) (ϑ τ) ∧
      IsAngle (frameGradient F h (c (Circle.exp τ)) 1) (frameGradient F h (c (Circle.exp τ)) 2)
        (ψ τ)) ∧
  Tendsto ϑ (𝓝[>] 0) (𝓝 0) ∧ Tendsto ϑ (𝓝[<] (2 * π)) (𝓝 θ) ∧
  Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀) ∧ Tendsto ψ (𝓝[<] (2 * π)) (𝓝 (ψ₀ + σ * θ)) ∧
  (∀ z : ℤ, ψ₀ ≠ z) ∧
  frameGradient F h (c 1) 1 = 0 ∧ frameGradient F h (c 1) 2 = 0 ∧
    0 < σ * frameGradient F h (c 1) 0

/-- The map `χ` from `ℝ³` to the oriented manifold `M` is a chart which straightens the
surface `h = 0`: it is smooth, injective and preserves orientation, and `h (χ v)` has the sign of
the third coordinate of `v`. So `χ` sends the plane of the first two coordinates into the
surface and the upper half space to the side `h > 0`: the first two coordinate directions form a
positive frame of the surface, and the third coordinate direction points to the side `h > 0`.
The function `h` may be bounded, as it is on a compact manifold. -/
def IsSurfaceChart (o : Manifold.Orientation I M) (h : M → ℝ)
    (χ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ContMDiff (𝓡 3) I ∞ χ ∧ Function.Injective χ ∧
    (Manifold.Orientation.euclidean 3).Preserves o χ ∧
    ∀ v, SignType.sign (h (χ v)) = SignType.sign (v 2)

/-- The projection of the first vector of the frame `F` to the surface has index `w` around the
unit circle of the chart `χ`: along the loop `s ↦ χ (cos s, sin s, 0)`, the pair formed by the
first frame coordinates of the images of the first two coordinate directions under the
differential of `χ` has a continuous angle `a`, in units of a full turn, with
`a (s + 2π) = a s + w`. For a frame that is orthonormal for some metric, this pair consists of
the scalar products of the first frame vector with the two coordinate directions of the chart,
so its winding number is that of the projection of the first frame vector. -/
def HasCombingIndex (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (χ : EuclideanSpace ℝ (Fin 3) → M) (w : ℤ) : Prop :=
  ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s + w) ∧
    ∀ s : ℝ,
      IsAngle
        ((F (χ !₂[Real.cos s, Real.sin s, 0])).symm
          (mfderiv (𝓡 3) I χ !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 0 (1 : ℝ))) 0)
        ((F (χ !₂[Real.cos s, Real.sin s, 0])).symm
          (mfderiv (𝓡 3) I χ !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 1 (1 : ℝ))) 0)
        (a s)

/-- The closed unit disc of the plane of the first two coordinates of `ℝ³`: the vectors of
length at most `1` whose third coordinate vanishes. A chart which straightens a surface sends it
into the surface. -/
def unitDisc : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 2 = 0 ∧ ‖v‖ ≤ 1}

/-- The derivatives of `h` along the second and the third vector of the frame `F` vanish at the
point `p`: for a metric in which the frame is orthonormal, the first vector of the frame is
normal to the level surface of `h` through `p`. On the surface `h = 0` these points are the
zeros of the projection of the first vector of the frame to the surface. -/
def IsCombingZero (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (h : M → ℝ) (p : M) : Prop :=
  frameGradient F h p 1 = 0 ∧ frameGradient F h p 2 = 0

/-- The chart `χ` shows a zero of index `w` of the projection of the first vector of the frame
`F` to the surface `h = 0`: it straightens the surface, its centre `χ 0` is the only point of
its closed unit disc on the surface that can be a zero of the projection, and the projection has
index `w` around the unit circle of the chart. -/
def IsZeroChart (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (χ : EuclideanSpace ℝ (Fin 3) → M) (w : ℤ) : Prop :=
  IsSurfaceChart o h χ ∧ (∀ v ∈ unitDisc, IsCombingZero F h (χ v) → v = 0) ∧
    HasCombingIndex F χ w

/-- The chart `χ` shows a zero of index `-1` of the projection of the first vector of the frame
`F` to the surface `h = 0`, as at the base point of a circle. -/
def IsBaseChart (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (χ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  IsZeroChart o F h χ (-1)

/-- The conditions on a lower circle `c` of a framed diagram with the total rotation `θ`, for
the frame `F` and the function `h` whose zero set is the Heegaard surface: `ϑ` and `ψ` are the
rotation and the twist of the framing along `c`, with the sign `-1` of a circle whose disc lies
on the side `h < 0`; the total rotation `θ` is a half-integer; and some chart at the base point
`c 1` of the circle shows a zero of index `-1` of the projection of the first vector of the
frame. -/
def IsLowerCircle (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ) (c : Circle → M)
    (θ : ℝ) (ϑ ψ : ℝ → ℝ) (ψ₀ : ℝ) : Prop :=
  IsCircleRotation F h c (-1) ϑ ψ θ ψ₀ ∧ (∃ m : ℤ, θ = m + 1 / 2) ∧
    ∃ χ, IsBaseChart o F h χ ∧ χ 0 = c 1

/-- The conditions on an upper circle `c` of a framed diagram with the total rotation `θ`, for
the frame `F` and the function `h` whose zero set is the Heegaard surface: `ϑ` and `ψ` are the
rotation and the twist of the framing along `c`, with the sign `1` of a circle whose disc lies
on the side `h > 0`; the total rotation `θ` is a half-integer; and some chart at the base point
`c 1` of the circle shows a zero of index `-1` of the projection of the first vector of the
frame. -/
def IsUpperCircle (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ) (c : Circle → M)
    (θ : ℝ) (ϑ ψ : ℝ → ℝ) (ψ₀ : ℝ) : Prop :=
  IsCircleRotation F h c 1 ϑ ψ θ ψ₀ ∧ (∃ m : ℤ, θ = m + 1 / 2) ∧
    ∃ χ, IsBaseChart o F h χ ∧ χ 0 = c 1

/-- In the closed unit disc of the chart `χ` the projection of the first vector of the frame `F`
to the surface `h = 0` vanishes at exactly two points, each a zero of index `1`, and they are of
opposite types: at one of them this vector points to the side `h > 0`, at the other to the side
`h < 0`. -/
def IsOppositePair (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (χ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ∃ χu χl : EuclideanSpace ℝ (Fin 3) → M,
    IsZeroChart o F h χu 1 ∧ IsZeroChart o F h χl 1 ∧
    0 < frameGradient F h (χu 0) 0 ∧ frameGradient F h (χl 0) 0 < 0 ∧
    χ '' unitDisc ∩ {p | IsCombingZero F h p} = {χu 0, χl 0}

/-- The chart `χ` shows the singularity of index `2` of the combing of a framed diagram, for the
frame `F` and the surface `h = 0`. Outside the open unit disc of the chart the combing of the diagram
is the projection of the first vector of the frame to the surface. Inside the closed disc it is
a continuous field `combing` of plane vectors, written in the coordinates of the chart, which on
the unit circle is this projection (the pair of the first frame coordinates of the images of the
first two coordinate directions) and whose only zero is the centre of the disc.

The conditions: `χ` straightens the surface; there is such a field; the projection has index `2`
around the unit circle, which is then the index of the singularity at the centre; and the disc
holds nothing but the pair into which the first vector of a framing splits this singularity
(`Kuperberg.IsOppositePair`): exactly two zeros of the projection, each of index `1`, of
opposite types. -/
def IsIndexTwoChart (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (χ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  IsSurfaceChart o h χ ∧
    (∃ combing : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ, ContinuousOn combing unitDisc ∧
      (∀ v ∈ unitDisc, combing v = 0 ↔ v = 0) ∧
      ∀ s : ℝ, combing !₂[Real.cos s, Real.sin s, 0] =
        ((F (χ !₂[Real.cos s, Real.sin s, 0])).symm
            (mfderiv (𝓡 3) I χ !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 0 (1 : ℝ))) 0,
          (F (χ !₂[Real.cos s, Real.sin s, 0])).symm
            (mfderiv (𝓡 3) I χ !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 1 (1 : ℝ)))
            0)) ∧
    HasCombingIndex F χ 2 ∧ IsOppositePair o F h χ

/-- The point `p` is the point of the closed curve `c` at the angle `s`, strictly between `0`
and `2π`. For an injective curve this is a point other than the base point `c 1`, and `s` is
the parameter at which the rotation and the twist along `c` are read. -/
def IsCircleParameter {X : Type*} (c : Circle → X) (s : ℝ) (p : X) : Prop :=
  s ∈ Ioo 0 (2 * π) ∧ c (Circle.exp s) = p

/-- The two integers `n` and `t` of a crossing of a lower and an upper circle. Here `ϑl`, `ϑu`
are the rotations and `ψl`, `ψu` the twists of the two circles at the crossing, and `ψl₀`, `ψu₀`
are the twists at the two base points. The conditions: `n = 2 (ϑl - ϑu) - 1/2`; the twist `ψl`
is not an integer; and `t = φl - φu`, where `φ = ⌊-ψ⌋ - ⌊-ψ₀⌋` is the number of integers,
counted with signs, that the twist of a circle passes between its base point and the
crossing. -/
def IsCrossingCount (ϑl ϑu ψl ψl₀ ψu ψu₀ : ℝ) (n t : ℤ) : Prop :=
  (n : ℝ) = 2 * (ϑl - ϑu) - 1 / 2 ∧ (∀ z : ℤ, ψl ≠ z) ∧
    t = (⌊-ψl⌋ - ⌊-ψl₀⌋) - (⌊-ψu⌋ - ⌊-ψu₀⌋)

/-- The numbers in `lower`, `upper`, `n` and `t` are the rotation and twist numbers of a
*framed Heegaard diagram*: the minimal diagram `D = (α, β)` on the Heegaard splitting `(H₁, H₂)`
of the 3-manifold `M` with orientation `o`, framed by the values on the Heegaard surface of the
framing `F = (b₁, b₂, b₃)` of `M`. A circle `c` has its total rotation `θ(c)` and the list of
its crossings; a crossing `p` has the integers `n = 2 (θ_l(p) - θ_u(p)) - 1/2` and
`t = φ_l(p) - φ_u(p)`, the exponents of the antipode and of the tilt in Kuperberg's rule.

See more: kuperberg-noninvolutory-hopf p.30
See more: kuperberg-noninvolutory-hopf p.12
See more: kuperberg-noninvolutory-hopf p.10
Convention: D is framed by F=(b₁,b₂,b₃) on R={h=0}; off R, F is any framing (presentation, pp.10–12, separate). Combing: b₁ projected to R, the +2 point its collapsed +1 pair (p.12). ϑ: angle from it to the tangent, counterclockwise from h>0. ψ: angle of N = dh∘F in the b₂b₃-plane; φ = −ψ, φ(c) = ∓θ(c) (p.13).

Conditions: `F` is a framing for `o`; `(α, β)` is a Heegaard diagram on `(H₁, H₂)`;
`H₁ = {h ≤ 0}`, `H₂ = {h ≥ 0}` for a smooth `h`, regular on `R = {h = 0}`.

* Combing (p.10). The combing of the diagram is the projection of `b₁` to `R`. At the base
  point of a circle it has a zero of index `-1` (`Kuperberg.IsLowerCircle`,
  `Kuperberg.IsUpperCircle`): there `b₁` is normal to `R` and points to the side of the disc of
  the circle, and along the circle the projection of `b₁` points away from the base point on
  both sides. The singularity of index `+2` is the centre of a chart disc off the circles
  (`Kuperberg.IsIndexTwoChart`); in this disc the projection of `b₁` has exactly two zeros, each
  of index `1`, with `b₁` pointing up at one and down at the other (p.12), and it has no other
  zeros on `R`.
* Rotation (p.13, p.30). `θ(p)` is the rotation of the tangent of the circle relative to the
  projection of `b₁` from the base point to `p`, counterclockwise on `R`, in full turns; the
  first component of `lower i` or `upper j` is the total rotation `θ(c)`, a half-integer
  (`Kuperberg.IsCircleRotation`).
* Twist (p.12, p.13, p.30). The twist of `b₂` about `b₁` along a circle is read against the
  normal of `R`: `ψ` is the angle of the normal in the plane of `b₂` and `b₃`, so the
  right-handed twist of `b₂` about `b₁` is `φ = -ψ`, and a twist front, where `b₂` is the
  normal pointing to the upper handlebody, is crossed where `ψ` passes an integer. The total
  twist around a lower circle is `θ(c)` and around an upper circle `-θ(c)`: this is the
  source's criterion for `b₂` to extend over the discs of the circles.
* Crossings (p.30). The labels in `X` are the crossings: `x` is the point at the angle `s x` of
  a lower circle and at the angle `u x` of an upper circle, which cross there
  (`Manifold3.IsHeegaardCrossing`), perpendicular in frame coordinates. Different labels are
  different points, every common point of a lower and an upper circle has a label, and the list
  of a circle holds the labels on it in the order of travel (`Manifold3.IsHeegaardCode`). At
  the crossing `n x = 2 (ϑ_l - ϑ_u) - 1/2`, and `t x = φ_l - φ_u`, where `φ` is the number of
  twist fronts, counted with signs, which the circle crosses between its base point and the
  crossing, the front which ends at the base point not counted (`Kuperberg.IsCrossingCount`).

The circles are numbered `0, …, g - 1`, the lower and the upper ones: the numbering stands for
their sign-ordering. No number of this definition depends on it; it orders the integrals of the
circles in the quantity `#(D, H)` (`Kuperberg.IsFramedValue`).

The numbers depend on `F` through its values at the points of the Heegaard surface only. The
extension of the combing and of `b₂` over the two handlebodies, by which a diagram presents a
framing of `M` up to homotopy, is no part of this notion; it is the condition
`Kuperberg.Integrals.IsFramedValue.IsPresented` on `F`. -/
def IsFramedHeegaardCode (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) [T2Space M] {g : ℕ}
    (H₁ H₂ : Set M) (α β : Fin g → Circle → M) {X : Type*} (lower upper : Fin g → ℝ × List X)
    (n t : X → ℤ) : Prop :=
  Manifold.IsFraming o F ∧
  Manifold3.IsHeegaardDiagram g H₁ H₂ α β ∧
  ∃ h : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ h ∧
    H₁ = {p | h p ≤ 0} ∧
    H₂ = {p | 0 ≤ h p} ∧
    (∀ p, h p = 0 → ∃ i, frameGradient F h p i ≠ 0) ∧
  ∃ (ϑl ψl ϑu ψu : Fin g → ℝ → ℝ) (ψl₀ ψu₀ : Fin g → ℝ),
    (∀ i, IsLowerCircle o F h (α i) (lower i).1 (ϑl i) (ψl i) (ψl₀ i)) ∧
    (∀ j, IsUpperCircle o F h (β j) (upper j).1 (ϑu j) (ψu j) (ψu₀ j)) ∧
    (∃ (ε : X → ℤˣ) (i j : X → Fin g) (s u : X → ℝ),
      (∀ x,
        (∃ p, IsCircleParameter (α (i x)) (s x) p ∧ IsCircleParameter (β (j x)) (u x) p) ∧
        Manifold3.IsHeegaardCrossing o H₁ H₂ (α (i x)) (β (j x)) (Circle.exp (s x))
          (Circle.exp (u x)) (ε x) ∧
        inner ℝ (frameVelocity F (α (i x)) (s x)) (frameVelocity F (β (j x)) (u x)) = 0 ∧
        IsCrossingCount (ϑl (i x) (s x)) (ϑu (j x) (u x)) (ψl (i x) (s x)) (ψl₀ (i x))
          (ψu (j x) (u x)) (ψu₀ (j x)) (n x) (t x)) ∧
      (∀ x y, α (i x) (Circle.exp (s x)) = α (i y) (Circle.exp (s y)) → x = y) ∧
      (∀ i₀ j₀ z w, α i₀ z = β j₀ w → ∃ x, α (i x) (Circle.exp (s x)) = α i₀ z) ∧
      (∀ i₀, (lower i₀).2.Pairwise (fun x y => s x < s y) ∧ ∀ x, x ∈ (lower i₀).2 ↔ i x = i₀) ∧
      (∀ j₀, (upper j₀).2.Pairwise (fun x y => u x < u y) ∧ ∀ x, x ∈ (upper j₀).2 ↔ j x = j₀)) ∧
    ∃ χ : EuclideanSpace ℝ (Fin 3) → M, IsIndexTwoChart o F h χ ∧
      (∀ v ∈ unitDisc, ∀ (i : Fin g) (z : Circle), χ v ≠ α i z ∧ χ v ≠ β i z) ∧
      ∀ p, h p = 0 → IsCombingZero F h p →
        (∃ i, p = α i 1) ∨ (∃ j, p = β j 1) ∨ p ∈ χ '' unitDisc

end Kuperberg
