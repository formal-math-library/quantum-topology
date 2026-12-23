/-
The framing of a 3-manifold which a framed Heegaard diagram presents.
-/
import Canon.Kuperberg.FramedDiagram
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Maps.Basic

/-!
# The framing presented by a framed Heegaard diagram

A framed Heegaard diagram records a framing `(b₁, b₂, b₃)` on the Heegaard surface only.
Kuperberg extends the first vector field `b₁` over the two handlebodies: over the disc of each
circle as a fan which leaves the base point of the circle, and over the two balls which remain
as fans which leave a small ball around the singularity of index `2` of the combing; the
vector field on the surface, where it meets these fans, never points against them, so the two
can be joined. Two framings of the manifold which agree on the surface may differ by their Hopf
degree, and the invariant sees the difference, so this extension is part of the data: a diagram
*presents* the framings which extend it in this way.

In the source the small ball is filled by a fictitious combing of half-integral degree, the mean
of the left-invariant and the right-invariant combing of the 3-sphere; so a diagram presents a
fractional framing, the formal mean `(F + G) / 2` of two framings which agree outside the ball and
whose degrees differ by one. Here this mean is the pair `(F, G)`. In a chart around the singularity
the field `b₁` of `F` is the left-invariant vector field `x ↦ x i` of the unit quaternions, seen in
stereographic coordinates (the model field `modelCombing` below), and the field `b₁` of `G` nowhere
points against the right-invariant vector field `x ↦ -i x` (the model field `rightCombing`), which
determines it up to homotopy. The projection of the first model field to the surface has two zeros
of index `1`, one where it points into the upper and one where it points into the lower handlebody;
the fan of each handlebody leaves the zero at which `b₁` points into it.

## Main definitions

* `Kuperberg.IsPresentedFraming o F G H₁ H₂ α β`: the mean of the framings `F` and `G` is presented
  by the Heegaard diagram `(α, β)`, framed by the restriction of `F` to the Heegaard surface.

The parts of this definition:

* `Kuperberg.IsPresentedFraming.modelCombing` and `Kuperberg.IsPresentedFraming.rightCombing`: the
  two model vector fields on `ℝ³`.
* `Kuperberg.IsPresentedFraming.IsNeatAt I B S D p`: near the point `p` the disc `D` in the
  handlebody `B` is a smooth surface transverse to the Heegaard surface.
* `Kuperberg.IsPresentedFraming.IsFanNear F B S ε Θ p`: near the base point `p` of a circle the
  fan which the vertical lines of a half space form runs towards the disc of the circle, and `b₁`
  does not wind around it.
* `Kuperberg.IsPresentedFraming.IsFan F B S γ ε e Θ`: the map `Θ` spreads a half space over the
  handlebody `B` cut along discs bounded by the circles `γ`, and `b₁` nowhere points against the fan
  which the vertical lines of the half space form, which arrives at the surface along the normal.
* `Kuperberg.IsPresentedFraming.IsPresentedIn o F H₁ H₂ α β χ`: off the Heegaard surface the first
  vector field of `F` is the extension which Kuperberg gives to the combing of a diagram, with the
  left-invariant field in the ball of the chart `χ`
  (`Kuperberg.Integrals.IsFramedValue.IsPresented` for some chart).
* `Kuperberg.IsPresentedFraming.IsSingularBall F H₁ H₂ α β χ`: the ball of the chart `χ` holds the
  singularity of index `2` of the combing of the diagram.
* `Kuperberg.IsPresentedFraming.IsPartner o F G χ`: the framing `G` is `F` with the right-invariant
  field in the ball of the chart `χ` in place of the left-invariant one.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Kuperberg

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]

namespace IsPresentedFraming

/-- The model of the first vector field of a framing near the singularity of index `2` of a
framed Heegaard diagram: the vector field
`(x, y, z) ↦ (y² + z² - x² - 1/4, -z - 2xy, y - 2xz)` on `ℝ³`. It is the image of the
left-invariant vector field `q ↦ q i` on the unit quaternions under a stereographic projection
which takes the sphere of quaternions without real part to the plane `z = 0`. It has no zeros.
On the plane `z = 0` its tangential part `(y² - x² - 1/4, -2xy)` vanishes at the two points
`(0, ± 1/2, 0)` only, each of index `1`, and turns twice along a large circle; at `(0, 1/2, 0)`
the field points to the side `z > 0`, at `(0, -1/2, 0)` to the side `z < 0`. -/
noncomputable def modelCombing (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4, -v 2 - 2 * v 0 * v 1, v 1 - 2 * v 0 * v 2]

/-- The model of the first vector field of the second framing of a presented mean: the vector field
`(x, y, z) ↦ (y² + z² - x² - 1/4, z - 2xy, -y - 2xz)` on `ℝ³`. It is the image of the
right-invariant vector field `q ↦ -i q` on the unit quaternions in the coordinates of
`Kuperberg.IsPresentedFraming.modelCombing`. The two model fields are opposite on the circle
`x = 0`, `y² + z² = 1/4` only, so they are nowhere opposite on the unit sphere and outside. -/
noncomputable def rightCombing (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4, v 2 - 2 * v 0 * v 1, -v 1 - 2 * v 0 * v 2]

/-- The inversion `v ↦ (-v₀, v₁, v₂) / ‖v‖²` of `ℝ³` in the unit sphere, composed with a
reflection; it preserves the orientation and each of the two half spaces `v₂ > 0` and `v₂ < 0`,
and exchanges the neighbourhoods of the origin with those of infinity. The origin goes to the
origin. -/
noncomputable def fanInversion (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖v‖ ^ 2)⁻¹ • !₂[-v 0, v 1, v 2]

/-- The velocity at `Θ v` of the vertical line through `v`, read in the frame field `F`: the
coordinates of the image of the third coordinate vector under the differential of `Θ`. -/
noncomputable def fanVelocity (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (Θ : EuclideanSpace ℝ (Fin 3) → M) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (F (Θ v)).symm (mfderiv (𝓡 3) I Θ v (EuclideanSpace.single 2 1))

/-- The image of a vector `w` of the boundary plane at `(x₀, x₁)` under the differential of the
restriction of `Θ` to the plane, read in the frame field `F` at `Θ x`; it is meant for points
`x` of the plane, where `x` and `(x₀, x₁, 0)` agree. -/
noncomputable def planeVelocity (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (Θ : EuclideanSpace ℝ (Fin 3) → M) (x : EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (F (Θ x)).symm
    (mfderiv (𝓡 2) I (fun p : EuclideanSpace ℝ (Fin 2) => Θ !₂[p 0, p 1, 0]) !₂[x 0, x 1] w)

variable (I) in
/-- Near its point `p` the set `D` is a smooth surface in the handlebody `B`, and it meets the
Heegaard surface `B ∩ S` transversally.

This means: near `p` the points of `D` are the zeros in `B` of a smooth function `f` with `df ≠ 0`;
and if `p` lies on the Heegaard surface, then `f` has a non-zero derivative along a smooth curve of
this surface through `p`. -/
def IsNeatAt (B S D : Set M) (p : M) : Prop :=
  ∃ f : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p ∧ mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0 ∧
    (∀ᶠ q in 𝓝 p, q ∈ B → (q ∈ D ↔ f q = 0)) ∧
    (p ∈ S → ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ (∀ t, c t ∈ B ∩ S) ∧ c 0 = p ∧
      deriv (f ∘ c) 0 ≠ 0)

/-- Near the base point `p` of a circle the fan `Θ` of the handlebody `B` runs towards the disc of
the circle, and `b₁` does not point into the angle between the opposite of the fan and the normal of
the disc. At `p` the combing has a singularity of index `-1`, and the condition holds if its two
outward-pointing vectors are tangent to the circle, not if they are normal to the disc.

This means: near `p` the disc, the set of the points of `B \ S` which are no images of the open half
space, lies on a smooth surface `f = 0` with `df ≠ 0`; and where the fan arrives at `p`, at the
points `Θ v` with `v` close to a point of the boundary plane which `Θ` sends to `p`, the function
`f²` does not increase along the fan, which has the direction of `-ε` times
`Kuperberg.IsPresentedFraming.fanVelocity F Θ v`, and `b₁` is no sum of non-negative multiples
of the opposite direction and of the gradient of `f²`, in the metric in which the frame is
orthonormal. -/
def IsFanNear (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (B S : Set M) (ε : ℝ)
    (Θ : EuclideanSpace ℝ (Fin 3) → M) (p : M) : Prop :=
  ∃ f : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p ∧ mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0 ∧
    (∀ᶠ q in 𝓝 p, q ∈ B \ S → q ∉ Θ '' {v | 0 < ε * v 2} → f q = 0) ∧
    ∀ x, x 2 = 0 → Θ x = p → ∀ᶠ v in 𝓝[{v | 0 < ε * v 2}] x,
      0 ≤ ε * inner ℝ (WithLp.toLp 2 (frameGradient F (f ^ 2) (Θ v))) (fanVelocity F Θ v) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a * ε) • fanVelocity F Θ v +
        b • WithLp.toLp 2 (frameGradient F (f ^ 2) (Θ v)) ≠ EuclideanSpace.single 0 1

/-- The map `Θ` is a *fan* of the handlebody `B` for the frame field `F = (b₁, b₂, b₃)`. Here
`S` is the other handlebody, so that `B ∩ S` is the Heegaard surface and `B \ S` the interior of
`B`; the curves `γ` are the circles of the diagram which bound discs in `B`; the sign `ε` is `1`
for the upper handlebody, which is spread out by the half space `v₂ ≥ 0`, and `-1` for the lower
one, spread out by the half space `v₂ ≤ 0`; and `e` is a chart around the point `e 0` of the
surface which the fan leaves.

The conditions:
* `Θ` is continuous on the closed half space; on the open half space it is smooth and
  injective with invertible differential;
* there are disjoint discs embedded in `B`, which meet `S` exactly in their boundary circles
  `γ j`, smooth and transverse to the surface (`Kuperberg.IsPresentedFraming.IsNeatAt`), such
  that `Θ` takes the open half space onto the interior of `B` without the discs and the boundary
  plane into the union of the surface and the discs;
* far from the origin `Θ` is the chart `e` after the inversion
  `Kuperberg.IsPresentedFraming.fanInversion`, so that `Θ v` tends to `e 0` as `v` tends
  to infinity;
* the vertical lines of the half space, run towards the boundary plane, form the fan, and `b₁`
  never points against it. At a point `Θ v` of the open half space the fan has the direction of
  `-ε` times `Kuperberg.IsPresentedFraming.fanVelocity F Θ v`, and this is not the negative
  of the first coordinate vector;
* the fan arrives at the boundary plane with a direction `ν`, the limit of the normalised
  velocity, at every point which `Θ` does not send to a base point `γ j 1`, and there, too, `b₁`
  does not point against it. On the surface, the other points of the circles included, `ν` is
  normal to the surface in the metric in which the frame is orthonormal: it is orthogonal to the
  velocity of every smooth curve in `B ∩ S`. At a point of a disc the restriction of `Θ` to the
  plane is `C¹` with injective differential, and `ν` is transverse to the disc;
* near the base points the fan turns from the normal of the surface towards the disc, and `b₁` does
  not wind around it: `Kuperberg.IsPresentedFraming.IsFanNear`.

The arrival along the normal and the condition near the base points are what fixes the homotopy
class, relative to the surface, of a field which nowhere points against the fan. The orientation of
`Θ` plays no role. -/
def IsFan (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (B S : Set M) {g : ℕ}
    (γ : Fin g → Circle → M) (ε : ℝ) (e Θ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ContinuousOn Θ {v | 0 ≤ ε * v 2} ∧
  ContMDiffOn (𝓡 3) I ∞ Θ {v | 0 < ε * v 2} ∧
  InjOn Θ {v | 0 < ε * v 2} ∧
  (∀ v, 0 < ε * v 2 → Function.Bijective (mfderiv (𝓡 3) I Θ v)) ∧
  (∃ d : Fin g → Metric.closedBall (0 : ℂ) 1 → M,
    (∀ j, Topology.IsEmbedding (d j) ∧ range (d j) ⊆ B ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, d j z ∈ S ↔ ‖(z : ℂ)‖ = 1) ∧
      (∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → d j z = γ j u) ∧
      ∀ z, IsNeatAt I B S (range (d j)) (d j z)) ∧
    (Pairwise fun j j' => Disjoint (range (d j)) (range (d j'))) ∧
    Θ '' {v | 0 < ε * v 2} = (B \ S) \ ⋃ j, range (d j) ∧
    Θ '' {v | v 2 = 0} ⊆ (B ∩ S) ∪ ⋃ j, range (d j)) ∧
  (∀ v, 0 ≤ ε * v 2 → 2 ≤ ‖v‖ → Θ v = e (fanInversion v)) ∧
  (∀ v, 0 < ε * v 2 → ε * fanVelocity F Θ v 0 < ‖fanVelocity F Θ v‖) ∧
  (∀ x, x 2 = 0 → (∀ j, Θ x ≠ γ j 1) →
    ∃ ν : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun v => ‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v)
        (𝓝[{v | 0 < ε * v 2}] x) (𝓝 ν) ∧
      ε * ν 0 < 1 ∧
      (∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → (∀ t, c t ∈ B ∩ S) → c 0 = Θ x →
        inner ℝ ν ((F (Θ x)).symm (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ))) = 0) ∧
      (Θ x ∉ S →
        ContMDiffAt (𝓡 2) I 1 (fun p : EuclideanSpace ℝ (Fin 2) => Θ !₂[p 0, p 1, 0])
          !₂[x 0, x 1] ∧
        ∀ (w : EuclideanSpace ℝ (Fin 2)) (r : ℝ), planeVelocity F Θ x w = r • ν → w = 0)) ∧
  ∀ j, IsFanNear F B S ε Θ (γ j 1)

/-- Off the Heegaard surface, the first vector field of the frame field `F = (b₁, b₂, b₃)` on the
3-manifold `M` with orientation `o` is the extension which Kuperberg gives to the combing of a
framed diagram: of the Heegaard diagram `(α, β)` on the splitting of `M` into the lower handlebody
`H₁` and the upper handlebody `H₂`. The ball around the singularity of index `2` is the unit ball of
the chart `χ`, and `b₁` is the left-invariant field of the 3-sphere there.

This is the condition on the position of the frame field alone, a part of
`Kuperberg.IsPresentedFraming`; that `F` is a framing and that `(α, β)` is a framed Heegaard diagram
for it is said there.

This means: `χ` is a smooth injective map from `ℝ³` to `M` which preserves orientation and
straightens the surface (the points with `v₂ ≤ 0` go to `H₁`, the others not; the points with
`v₂ ≥ 0` go to `H₂`, the others not), such that
* the closed unit ball of the chart meets no circle of the diagram, and on it `b₁` is a positive
  multiple of the image of the model field `Kuperberg.IsPresentedFraming.modelCombing`; so
  the projection of `b₁` to the surface has in this ball the two zeros `χ (0, 1/2, 0)`, where
  `b₁` points into `H₂`, and `χ (0, -1/2, 0)`, where it points into `H₁`;
* the upper handlebody `H₂`, cut along discs bounded by the upper circles, has a fan which
  leaves `χ (0, 1/2, 0)` (`Kuperberg.IsPresentedFraming.IsFan` with the sign `1`), and the
  lower handlebody `H₁`, cut along discs bounded by the lower circles, has a fan which leaves
  `χ (0, -1/2, 0)` (the sign `-1`): `b₁` nowhere points against these fans.

The rotation and twist numbers of the diagram are not part of this condition; they are read from
the same frame field on the surface in `Kuperberg.IsFramedHeegaardCode`. Over the discs a frame
field whose numbers satisfy the conditions of a framed diagram is determined up to homotopy; over
the two balls the fans determine `b₁`, and then the frame field, up to homotopy. In the ball of
the chart only `b₁` is prescribed, and where the fans are read in the chart `b₂` and `b₃` are
such that the vertical vector of the chart is normal to the surface. -/
def IsPresentedIn (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ContMDiff (𝓡 3) I ∞ χ ∧ Function.Injective χ ∧
  (Manifold.Orientation.euclidean 3).Preserves o χ ∧
  (∀ v, (χ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (χ v ∈ H₂ ↔ 0 ≤ v 2)) ∧
  (∀ v, ‖v‖ ≤ 1 → ∀ (i : Fin g) (z : Circle), χ v ≠ α i z ∧ χ v ≠ β i z) ∧
  (∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧
    F (χ v) (EuclideanSpace.single 0 1) = c • mfderiv (𝓡 3) I χ v (modelCombing v)) ∧
  (∃ Θ, IsFan F H₂ H₁ β 1 (fun q => χ (!₂[0, 1 / 2, 0] + q)) Θ) ∧
  ∃ Θ, IsFan F H₁ H₂ α (-1) (fun q => χ (!₂[0, -(1 / 2), 0] + q)) Θ

/-- The unit ball of the chart `χ` is a ball around the singularity of index `2` of the combing
which the frame field `F = (b₁, b₂, b₃)` gives to the diagram `(α, β)`.

This means: for a smooth function `h` with `H₁ = {h ≤ 0}` and `H₂ = {0 ≤ h}`, regular on the
Heegaard surface `h = 0`, every point of the surface at which the projection of `b₁` to the surface
vanishes (`Kuperberg.IsCombingZero`) is the base point of a circle or lies in the ball. -/
def IsSingularBall (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ}
    (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ∃ h : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ h ∧ H₁ = {p | h p ≤ 0} ∧ H₂ = {p | 0 ≤ h p} ∧
    (∀ p, h p = 0 → ∃ i, frameGradient F h p i ≠ 0) ∧
    ∀ p, h p = 0 → IsCombingZero F h p →
      (∃ i, p = α i 1) ∨ (∃ j, p = β j 1) ∨ p ∈ χ '' Metric.closedBall 0 1

/-- The frame field `G` is a framing for `o` which agrees with `F` outside the open unit ball of the
chart `χ`, and in the closed ball its first vector field nowhere points against the image of the
right-invariant field `Kuperberg.IsPresentedFraming.rightCombing`.

So if the first vector field of `F` is the left-invariant field in the ball, then the first vector
field of `G` in the ball is the right-invariant one, joined near the boundary to the left-invariant
one outside, which is possible because the two are nowhere opposite there. This determines `G` up
to homotopy. -/
def IsPartner (o : Manifold.Orientation I M)
    (F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (χ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  Manifold.IsFraming o G ∧ (∀ p, p ∉ χ '' Metric.ball 0 1 → G p = F p) ∧
  ∀ v, ‖v‖ ≤ 1 → ∀ c : ℝ, 0 ≤ c →
    G (χ v) (EuclideanSpace.single 0 1) ≠ -c • mfderiv (𝓡 3) I χ v (rightCombing v)

end IsPresentedFraming

/-- The formal mean `(F + G) / 2` of two framings of the 3-manifold `M` with orientation `o` is
*presented* by a framed Heegaard diagram: by the Heegaard diagram `(α, β)` on the splitting of `M`
into the lower handlebody `H₁` and the upper handlebody `H₂`, framed by the restriction of `F` to
the Heegaard surface.  Up to homotopy, this is the extension that the source constructs from the
diagram in five steps: such an extension is presented
(`Kuperberg.IsFiveStepExtension.isPresentedFraming`), and every presented mean is homotopic to one
(`Kuperberg.IsPresentedFraming.exists_isFiveStepExtension`).  It is unique: presented framings that
agree on the Heegaard surface are homotopic
(`Kuperberg.IsPresentedFraming.framingHomotopic_of_eqOn`).  The degrees of `F` and `G` differ by one
(`Supplements.exists_framingHomotopic_of_isPresentedFraming`), so their mean is a fractional
framing in the sense of the source, and each of the two determines the other up to homotopy
(`Kuperberg.IsPresentedFraming.framingHomotopic_iff`).

See more: kuperberg-noninvolutory-hopf p.11
See more: kuperberg-noninvolutory-hopf p.12
See more: kuperberg-noninvolutory-hopf p.6
See more: kuperberg-noninvolutory-hopf p.10
Convention: The ambidextrous combing in the ball of the index-2 singularity (p.12) is the formal mean of b_L and b_R (p.6), no vector field. So it is the pair F, G: F has b_L, q↦qi, there, G has b_R, q↦−iq, and elsewhere G=F. b₁ is given up to homotopy: it nowhere points against the fans, nor in G against b_R.

This means: `F = (b₁, b₂, b₃)` and `G` are framings for `o`, such that
* the restriction of `F` to the surface frames the diagram (`Kuperberg.IsFramedHeegaardCode`): the
  projection of `b₁` to the surface has one singularity of index `-1` on every circle, its base
  point, with the two outward-pointing vectors tangent to the circle, and one singularity of index
  `2` off the circles, and no others; and `b₂` twists around `b₁` along the circles such that it
  extends over their discs;
* a small ball, the unit ball of a chart `χ`, holds the singularity of index `2`
  (`Kuperberg.IsPresentedFraming.IsSingularBall`);
* `b₁` is the extension of this combing over the two handlebodies
  (`Kuperberg.IsPresentedFraming.IsPresentedIn`): over the disc of every circle it nowhere
  points against the fan which leaves the base point, over the two balls which remain it nowhere
  points against the fans which leave the small ball, and the small ball is filled by the
  left-invariant vector field of the 3-sphere;
* `G` is the framing with the right-invariant vector field of the 3-sphere in the same small ball,
  and agrees with `F` outside it (`Kuperberg.IsPresentedFraming.IsPartner`). -/
def IsPresentedFraming [T2Space M] (o : Manifold.Orientation I M)
    (F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) : Prop :=
  Manifold.IsFraming o F ∧ Manifold.IsFraming o G ∧
  (∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ),
    IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) ∧
  ∃ χ : EuclideanSpace ℝ (Fin 3) → M,
    IsPresentedFraming.IsSingularBall F H₁ H₂ α β χ ∧
      IsPresentedFraming.IsPresentedIn o F H₁ H₂ α β χ ∧
      IsPresentedFraming.IsPartner o F G χ

/-- The frame field `F` is in the position of `Kuperberg.IsPresentedFraming.IsPresentedIn` for
the diagram `(α, β)` and some chart of the ball. -/
def Integrals.IsFramedValue.IsPresented (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) : Prop :=
  ∃ χ : EuclideanSpace ℝ (Fin 3) → M, IsPresentedFraming.IsPresentedIn o F H₁ H₂ α β χ

end Kuperberg
