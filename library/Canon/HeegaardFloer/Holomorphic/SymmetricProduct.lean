/-
The tori of a Heegaard diagram in the symmetric product of a Riemann surface, nearly symmetric
almost complex structures, the Maslov index and the multiplicities of a Whitney disk.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.HeegaardFloer.Holomorphic.Moduli
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tori and disks in the symmetric product of a Riemann surface

The `d`-fold symmetric product `Sym^d(S)` of a Riemann surface `S` is the space
`SymmetricProductSpace S d` of the unordered `d`-tuples of points of `S`, a complex manifold of
dimension `d` for which the quotient map from the `d`-fold product is holomorphic.  The notions
of Heegaard Floer homology in it are stated for this space.  Each of them is an instance, at the
quotient map `SymmetricProductSpace.mk`, of a notion for a map `q : S^d → X` into a complex
manifold `X`, named by the suffix `model`: such a map stands for the quotient map in a model of
the symmetric product, for example the identity of the plane for `d = 1`, or the map that sends
a pair of complex numbers to the coefficients of the quadratic polynomial with these roots.

## Main definitions

* `HeegaardFloer.IsSymmetricProduct q`: the map `q : S^d → X` exhibits the complex manifold `X`
  as the `d`-fold symmetric product of the Riemann surface `S`.
* `HeegaardFloer.torus γ`: the subset `γ_1 × ⋯ × γ_d` of the symmetric product, for a family `γ`
  of subsets of `S`.
* `HeegaardFloer.HasMaslovIndex q a b x y u μ`, `HeegaardFloer.HasMultiplicity q w u n`: the
  Maslov index of a Whitney disk, and its intersection number with the divisor of the unordered
  tuples that contain `w`.
* `HeegaardFloer.IsNearlySymmetricData q B T V g`, `HeegaardFloer.IsNearlySymmetricPathFor q V g
  J`: the data `(j, η, V)` for nearly symmetric almost complex structures, the Kähler form `η`
  being given by its Hermitian metric `g`, and the paths of almost complex structures that are
  nearly symmetric for them.
-/

open scoped Manifold ContDiff Topology

namespace HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The map `q : S^d → X` exhibits `X` as the *`d`-fold symmetric product* of the Riemann
surface `S`, with its complex structure: `S` is a complex manifold of dimension one and `X` a
Hausdorff complex manifold of dimension `d`; `q` is holomorphic and a quotient map; and two
`d`-tuples of points of `S` have the same image exactly when they differ by a permutation of
their entries.

So `X` is the quotient of the `d`-fold product of `S` by the symmetric group, a point of `X`
being an unordered `d`-tuple of points of `S`, and its complex structure is the one for which
the quotient map is holomorphic: the structure `Sym^d(j)` induced by the complex structure `j`
of `S`.

See more: ozsvath-szabo-holomorphic-disks p.8 ; ozsvath-szabo-holomorphic-disks p.9
Convention: the symmetric product is not constructed: any complex manifold with a holomorphic quotient map from the product whose fibres are the orbits of the symmetric group stands for it; as a topological space it is then the quotient of the product by the symmetric group. -/
def IsSymmetricProduct (q : (Fin d → S) → X) : Prop :=
  IsManifold 𝓘(ℂ) ω S ∧ IsManifold 𝓘(ℂ, Fin d → ℂ) ω X ∧ T2Space X ∧
    MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q ∧
    Topology.IsQuotientMap q ∧
    ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ

/-- The subset `γ_1 × ⋯ × γ_d` of a model `X` of the symmetric product with quotient map `q`,
for a family `γ` of subsets of `S`: the set of the images under `q` of the `d`-tuples `p` with
`p k ∈ γ k` for every `k`. -/
def torus.model (q : (Fin d → S) → X) (γ : Fin d → Set S) : Set X :=
  q '' {p | ∀ k, p k ∈ γ k}

/-- The subset `T_γ = γ_1 × ⋯ × γ_d` of the symmetric product `Sym^d(S)`, for a family `γ` of `d`
subsets of `S`: the set of the unordered tuples `{x_1, …, x_d}` with `x_k ∈ γ_k` for every `k`,
the image of the product of the sets `γ_k` under the quotient map from the `d`-fold product.
For the circles `α_1, …, α_d` of a Heegaard diagram this is the torus `T_α`.

See more: ozsvath-szabo-holomorphic-disks p.10
Convention: stated for any `d` subsets of any topological space; for the attaching circles of a Heegaard diagram of genus `g = d` it is the source's torus. -/
def torus {S : Type*} [TopologicalSpace S] {d : ℕ} (γ : Fin d → Set S) :
    Set (SymmetricProductSpace S d) :=
  torus.model SymmetricProductSpace.mk γ

/-- The complex number `τ` is a *tangent vector* at `p` of the subset `A` of the Riemann surface
`S`: it is the velocity at time `0`, in the chart of `S` at `p`, of a path in `A` that is at
`p` at time `0` and is continuous and differentiable there.  For a smooth curve `A` these are
the vectors of its tangent line at `p`. -/
def IsTangentVector (A : Set S) (p : S) (τ : ℂ) : Prop :=
  ∃ γ : ℝ → S, γ 0 = p ∧ (∀ t, γ t ∈ A) ∧ ContinuousAt γ 0 ∧
    HasDerivAt (fun t => chartAt ℂ p (γ t)) τ 0

/-- The angle, in the interval `(0, π)`, by which the real line spanned by `a` has to be turned
counterclockwise to reach the real line spanned by `b`, for complex numbers `a` and `b` that
are linearly independent over the reals: the argument of whichever of `b / a` and `-b / a` has
positive imaginary part. -/
noncomputable def lineAngle (a b : ℂ) : ℝ :=
  if 0 < (b / a).im then Complex.arg (b / a) else Complex.arg (-(b / a))

/-- The number `Θ` is the *corner angle* at the point `x` of the tori of the families `a` and
`b` of curves: `x` is the image of a `d`-tuple `p` of points with `p k` on the curve `a k` and on
a curve of `b`, and `Θ` is the sum over `k` of the angles in `(0, π)` from the tangent line at
`p k` of the curve `a k` to the tangent line there of the curves of `b`. -/
def IsCornerAngle (q : (Fin d → S) → X) (a b : Fin d → Set S) (x : X) (Θ : ℝ) : Prop :=
  ∃ (p : Fin d → S) (ta tb : Fin d → ℂ), q p = x ∧
    (∀ k, p k ∈ a k ∧ IsTangentVector (a k) (p k) (ta k) ∧ ta k ≠ 0 ∧
      IsTangentVector (⋃ j, b j) (p k) (tb k) ∧ tb k ≠ 0) ∧
    Θ = ∑ k, lineAngle (ta k) (tb k)

/-- The family `Ψ` of complex linear maps is a *trivialisation* of the tangent bundle of `X`
along the map `u` of the closed unit disk: for every point `z` of the disk, `Ψ z` is an
invertible complex linear map from the tangent space of `X` at `u z` to `ℂ^d`, and `Ψ` is
continuous on the disk: near every point `z₀`, the maps `Ψ z`, written in the chart of `X` at
`u z₀`, depend continuously on `z`. -/
def IsTrivialization (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) : Prop :=
  ∀ z₀ ∈ Metric.closedBall (0 : ℂ) 1,
    (∃ Φ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), Φ.comp (Ψ z₀) = ContinuousLinearMap.id ℂ _) ∧
    ContinuousWithinAt
      (fun z => (Ψ z).comp
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) (diskExtension u z₀)).symm
          (chartAt (Fin d → ℂ) (diskExtension u z₀) (diskExtension u z))))
      (Metric.closedBall 0 1) z₀

/-- The function `ϑ` measures the *rotation of the tangent spaces of the torus* of the family
`c` of curves along the boundary arc `e^{it}`, `t₀ ≤ t ≤ t₁`, of the disk `u`, in the
trivialisation `Ψ`.  Along the arc the disk lies on the torus: `u (e^{it})` is the image of a
`d`-tuple `P t` of points with `P t k` on the curve `c k`; with `τ t k` a tangent vector of `c k`
at `P t k`, the images under the derivative of `q` and under `Ψ` of the vectors `τ t k` in the
`k`-th factor form a real basis of the tangent space of the torus, written in `ℂ^d`; and `ϑ` is a
continuous function of `t` such that the square of the determinant `D` of this basis is
`|D|² e^{iϑ}`.  So `ϑ` is twice a continuous argument of `D`. -/
def IsBoundaryAngle (q : (Fin d → S) → X) (c : Fin d → Set S)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (t₀ t₁ : ℝ) (ϑ : ℝ → ℝ) : Prop :=
  ContinuousOn ϑ (Set.Icc t₀ t₁) ∧
    ∃ (P : ℝ → Fin d → S) (τ : ℝ → Fin d → ℂ) (D : ℝ → ℂ), ∀ t ∈ Set.Icc t₀ t₁,
      q (P t) = diskExtension u (Complex.exp (t * Complex.I)) ∧
      (∀ k, P t k ∈ c k ∧ IsTangentVector (c k) (P t k) (τ t k)) ∧
      D t = (Matrix.of fun i k : Fin d => Ψ (Complex.exp (t * Complex.I))
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q (P t)
          (Pi.single k (τ t k))) i).det ∧
      D t ≠ 0 ∧ D t ^ 2 = (‖D t‖ ^ 2 : ℝ) * Complex.exp (ϑ t * Complex.I)

/-- The integer `μ` is the *Maslov index* of the Whitney disk `u` from `x` to `y` in the
symmetric product `X`, for the tori `T_α`, `T_β` of the families `a`, `b` of curves.

Trivialise the tangent bundle of `X` along `u`.  The tangent spaces of `T_α` along the boundary
arc from `-i` to `i` through `1`, and those of `T_β` along the arc from `i` to `-i` through `-1`,
become paths of totally real subspaces of `ℂ^d`; at the corners `±i` the path is closed by
turning, in every factor, the tangent line of the curve of `a` into the tangent line of the curve
of `b` clockwise.  The Maslov index is the number of half turns of this loop of subspaces: with
`ϑ_α`, `ϑ_β` twice the argument of the determinant of a real basis along the two arcs, and
`Θ_x`, `Θ_y` the sums of the counterclockwise angles in `(0, π)` from the lines of `a` to the
lines of `b` at `x` and `y`, it is given by `2π μ = Δϑ_α + Δϑ_β + 2 (Θ_y - Θ_x)`. -/
def HasMaslovIndex (q : (Fin d → S) → X) (a b : Fin d → Set S) (x y : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (μ : ℤ) : Prop :=
  ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (ϑα ϑβ : ℝ → ℝ) (Θx Θy : ℝ),
    IsTrivialization u Ψ ∧
    IsBoundaryAngle q a u Ψ (-(Real.pi / 2)) (Real.pi / 2) ϑα ∧
    IsBoundaryAngle q b u Ψ (Real.pi / 2) (3 * Real.pi / 2) ϑβ ∧
    IsCornerAngle q a b x Θx ∧ IsCornerAngle q a b y Θy ∧
    2 * Real.pi * μ = (ϑα (Real.pi / 2) - ϑα (-(Real.pi / 2))) +
      (ϑβ (3 * Real.pi / 2) - ϑβ (Real.pi / 2)) + 2 * (Θy - Θx)

/-- The disk `u` in the symmetric product `X` *crosses the divisor of the point `w` transversally
at `z₀`, with sign `ε`*: exactly one of the `d` points of `u z₀` is `w`; near `z₀` the point of
`u z` close to `w` is `r z`; and in the chart of `S` at `w` the map `r` is differentiable at
`z₀` with an invertible derivative, whose determinant has the sign `ε = ±1`. -/
def IsTransverseCrossing (q : (Fin d → S) → X) (w : S) (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (z₀ : ℂ) (ε : ℤ) : Prop :=
  (∀ p, q p = diskExtension u z₀ → ∃! k, p k = w) ∧
    ∃ (r : ℂ → S) (L : ℂ →L[ℝ] ℂ), r z₀ = w ∧ ContinuousAt r z₀ ∧
      (∀ᶠ z in 𝓝 z₀, ∃ p, q p = diskExtension u z ∧ ∃ k, p k = r z) ∧
      HasFDerivAt (fun z => chartAt ℂ w (r z)) L z₀ ∧ (ε = 1 ∨ ε = -1) ∧ 0 < ε * L.det

/-- The integer `n` is the *multiplicity at `w`* of the disk `u` in the symmetric product `X`,
that is, its algebraic intersection number with the divisor `{w} × Sym^{d-1}(S)` of the points of
`X` that contain `w`, when `u` is transverse to this divisor: the disk meets the divisor at
finitely many points, all in the open disk, at each of them it crosses the divisor transversally,
and `n` is the sum of the signs of the crossings. -/
def HasMultiplicity (q : (Fin d → S) → X) (w : S) (u : C(Metric.closedBall (0 : ℂ) 1, X))
    (n : ℤ) : Prop :=
  ∃ (Z : Finset ℂ) (ε : ℂ → ℤ),
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (∃ p, q p = diskExtension u z ∧ ∃ k, p k = w) ↔ z ∈ Z) ∧
    (∀ z₀ ∈ Z, ‖z₀‖ < 1 ∧ IsTransverseCrossing q w u z₀ (ε z₀)) ∧ n = ∑ z₀ ∈ Z, ε z₀

/-- The open subset `V` of the model `X` of the symmetric product, with quotient map `q`, and
the Hermitian metric `g` on the Riemann surface `S` are *data for nearly symmetric almost complex
structures*, for the set `B` of points of `S` and the subset `T` of `X` (the union of the two
tori): `V` is open, it contains the diagonal, the set of the unordered tuples with a repeated
point, and every unordered tuple that contains a point of `B`, and it does not meet `T`; and `g`
is a smooth Riemannian metric on `S` for which multiplication by `i` on the tangent spaces is an
isometry.  Such a metric is the metric of one Kähler form on `S`, the form
`η(v, w) = g(i v, w)`, a positive area form; with the complex structure `j` of `S` these data
make up a triple `(j, η, V)`.  In the source the closure of `V`, and not only `V`, misses the tori.
Here a dense `V` is allowed, such as the complement of the tori, and then `Sym^d(j)` is the only
nearly symmetric structure.  The data from which Floer homology is computed ask for the closure as
well: `HeegaardFloer.isClosedNearlySymmetricData_of_exists` and the theorems after it. -/
def IsNearlySymmetricData [IsManifold 𝓘(ℝ, ℂ) ∞ S] (q : (Fin d → S) → X) (B : Set S)
    (T : Set X) (V : Set X)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    Prop :=
  IsOpen V ∧ q '' {p | ¬ Function.Injective p} ⊆ V ∧ q '' {p | ∃ k, p k ∈ B} ⊆ V ∧
    Disjoint V T ∧ ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w

/-- The family `J` is a path of *`(j, η, V)`-nearly symmetric* almost complex structures on the
model `X` of the symmetric product of the Riemann surface `S`, with quotient map `q`, for the
subset `V` of `X` and the Kähler form `η(v, w) = g(i v, w)` of the Hermitian metric `g` on `S`:
`J` is a smooth path of almost complex structures on `X`; on `V` every `J_s` is the complex
structure of `X`, induced by that of `S`; and off `V` every `J_s` tames the form induced on `X`
by the product form `η × ⋯ × η`: if `v` is a non-zero tangent vector of the product at a
`d`-tuple `p` whose image is not in `V`, and `w` a tangent vector there that the derivative of
`q` sends to `J_s` of the image of `v`, then the sum over `k` of `η(v_k, w_k)` is positive. -/
def IsNearlySymmetricPathFor [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (q : (Fin d → S) → X) (V : Set X)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (J : ℝ → ∀ x : X,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop :=
  IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : Fin d → S, q p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) q p w =
        J s (q p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) q p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)

end HeegaardFloer
