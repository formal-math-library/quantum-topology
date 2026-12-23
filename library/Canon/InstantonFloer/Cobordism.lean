/-
Cobordisms between links with an arc in the 3-sphere, with the data that define the map on
singular instanton homology: metric, singular bundle data and secondary perturbations.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.InstantonFloer.Natural

/-!
# Auxiliary data on a cobordism of links in the 3-sphere

Let `K₁` and `K₀` be links in the 3-sphere with arcs `ω₁` and `ω₀`, and let `S` be a surface in
`ℝ × S³`, orientable or not, that is the cylinder over `K₁` for `t ≤ 0` and the cylinder over
`K₀` for `t ≥ 1`.  Singular bundle data on the cobordism are given by a sheet `ω`, a surface
with boundary on `S` that is the cylinder over the arcs on the two ends, and by a model
connection: on the complement of `S` and `ω` the bundle is trivial, the model connection has
holonomy of trace zero around small circles linking `S` and holonomy `-1` around small circles
linking `ω`, and near them it is reducible with curvature that extends smoothly.  With auxiliary
data on the two ends, the map that the cobordism induces on singular instanton homology is
defined through these bundle data, an orbifold metric on `ℝ × S³` with cone angle `π` along `S`
that is a product on the two ends, and secondary perturbations on the two ends.

## Main definitions

* `SingularInstanton.surfaceDeriv`, `SingularInstanton.IsSurfaceFunctionOn`,
  `SingularInstanton.IsSurface`: the differential of a function on `ℝ × S³`, local defining
  functions of a surface, and surfaces.
* `SingularInstanton.IsSheet`: surfaces with boundary that record singular bundle data.
* `SingularInstanton.IsOrbifoldMetricAlong`: orbifold metrics on `ℝ × S³` with cone angle `π`
  along a surface.
* `SingularInstanton.IsSingularModelAlong`: model connections over `ℝ × S³` for a surface and a
  sheet.
* `SingularInstanton.IsRegularModuliSpace`: regular moduli spaces over a cobordism.
* `SingularInstanton.CobordismData S a₁ a₀`: the data on the cobordism `S` between two links with
  auxiliary data `a₁` and `a₀`.
* `SingularInstanton.CobordismData.IsRegular`: the data for which every solution of the perturbed
  anti-self-duality equations between critical points is regular.
* `SingularInstanton.AlmostComplexStructure S J₁ J₀`: the almost complex structures on a cobordism
  `S` that restrict to structures of the vector fields `J₁` and `J₀` on the ends.
* `SingularInstanton.AlmostComplexStructure.IsOrthogonal`: those that are isometries of the
  orbifold metric.
* `SingularInstanton.AlmostComplexStructure.orthogonal`: the orthogonal almost complex structure
  that belongs to an almost complex structure and a metric.
-/

open scoped Manifold Quaternion ContDiff ComplexConjugate Topology
open Metric Filter

noncomputable section

namespace SingularInstanton

variable {n₁ n₀ : ℕ}

/-- The differential of the function `f` on `ℝ × S³` at the point `p = (t, x)`, on the tangent
vector with the components `w` in the frame `(∂/∂t, e₁, e₂, e₃)`:
`w₀ ∂f/∂t + ∑ₖ wₖ e_k(f)`. -/
def surfaceDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → ℍ[ℝ] → F)
    (p : ℝ × ℍ[ℝ]) (w : Fin 4 → ℝ) : F :=
  w 0 • deriv (fun s => f s p.2) p.1 + ∑ k : Fin 3, w k.succ • frameDeriv k (f p.1) p.2

/-- The tangent vector with the components `c` in the frame `(∂/∂t, e₁, e₂, e₃)` at a point
`(t, x)` of `ℝ × S³`, followed by the complex number `z`: the vector `(c₀, ∑ₖ cₖ x uₖ, z)` of
`ℝ × ℍ × ℂ`.  It is tangent to the double cover `w² = ζ(t, x)` when `2 w z = dζ(c)`. -/
def liftVector (x : ℍ[ℝ]) (c : Fin 4 → ℝ) (z : ℂ) : ℝ × ℍ[ℝ] × ℂ :=
  (c 0, ∑ k : Fin 3, c k.succ • (x * imUnit k), z)

/-- The complex function `ζ` is a defining function of the surface `S` on the open set `U` of
`ℝ × ℍ`: it is smooth on the part of `ℝ × S³` in `U`, its zero set there is the part of `S`
there, and at these zeros its differential is onto. -/
def IsSurfaceFunctionOn (S U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ) : Prop :=
  IsOpen U ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => ζ p.1 (‖p.2‖⁻¹ • p.2))
      {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∈ U} ∧
    (∀ t x, ‖x‖ = 1 → (t, x) ∈ U → (ζ t x = 0 ↔ (t, x) ∈ S)) ∧
    ∀ p ∈ S ∩ U, Function.Surjective (surfaceDeriv ζ p)

/-- The set `S` is a smooth surface, closed in `ℝ × S³`: it lies in `ℝ × S³`, and every point
of `ℝ × S³` has a neighbourhood on which `S` has a defining function.  The surface need not be
orientable. -/
def IsSurface (S : Set (ℝ × ℍ[ℝ])) : Prop :=
  (∀ p ∈ S, ‖p.2‖ = 1) ∧
    ∀ t x, ‖x‖ = 1 → ∃ (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ),
      (t, x) ∈ U ∧ IsSurfaceFunctionOn S U ζ

/-- The half square of size `ε` around `0` in the plane, with its edge on the axis `v₁ = 0`. -/
def halfSquare (ε : ℝ) : Set (ℝ × ℝ) := ball 0 ε ∩ {v | 0 ≤ v.1}

/-- The set `R` is a sheet for the surface `S`: a smooth surface with boundary in `ℝ × S³`,
closed there, whose boundary lies on `S` and along which it is normal to `S`, that is not
tangent to it, and which otherwise meets `S` only in isolated points of transverse intersection.
Near each of its points `R` is the image of a smooth immersion `φ` of a square, if the point is
an interior point, or of a half square whose edge is the part on `S`, if it is a boundary
point.  The map `φ` is injective on the closed square, so no other part of its image comes back to
the point: the surface is embedded. -/
def IsSheet (S R : Set (ℝ × ℍ[ℝ])) : Prop :=
  IsClosed R ∧ (∀ p ∈ R, ‖p.2‖ = 1) ∧
    ∀ p ∈ R, ∃ (φ : ℝ × ℝ → ℝ × ℍ[ℝ]) (U : Set (ℝ × ℍ[ℝ])) (ε : ℝ),
      0 < ε ∧ IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ φ ∧ φ 0 = p ∧
        Function.Injective (fderiv ℝ φ 0) ∧ Set.InjOn φ (closedBall 0 ε) ∧
        ((R ∩ U = φ '' ball 0 ε ∩ U ∧
            (p ∈ S → S ∩ R ∩ U = {p} ∧ ∀ V ζ, p ∈ V → IsSurfaceFunctionOn S V ζ →
              Function.Bijective
                (fderiv ℝ (fun v => ζ (φ v).1 (‖(φ v).2‖⁻¹ • (φ v).2)) 0))) ∨
          (R ∩ U = φ '' halfSquare ε ∩ U ∧ (∀ v ∈ halfSquare ε, φ v ∈ S ↔ v.1 = 0) ∧
            ∀ V ζ, p ∈ V → IsSurfaceFunctionOn S V ζ →
              fderiv ℝ (fun v => ζ (φ v).1 (‖(φ v).2‖⁻¹ • (φ v).2)) 0 (1, 0) ≠ 0))

/-- The double cover `{(t, x, w) : |x| = 1, w² = ζ(t, x)}` of the part of `ℝ × S³` in `U`,
branched along the zeros of `ζ`, as a subset of `ℝ × ℍ × ℂ`. -/
def doubleCover (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ) : Set (ℝ × ℍ[ℝ] × ℂ) :=
  {q | ‖q.2.1‖ = 1 ∧ (q.1, q.2.1) ∈ U ∧ q.2.2 ^ 2 = ζ q.1 q.2.1}

/-- The field `G` of Gram matrices, in the frame `(∂/∂t, e₁, e₂, e₃)` of `ℝ × S³`, is that of an
orbifold metric with cone angle `π` along the surface `S`.  It is symmetric away from `S`; and
every point has a neighbourhood `U` with a defining function `ζ` of `S` on it such that the
metric pulled back to the branched double cover `SingularInstanton.doubleCover U ζ` extends to a
smooth Riemannian metric of the double cover.  That is, there is a smooth function
`Q` of a point and a vector of `ℝ × ℍ × ℂ`, homogeneous of degree two in the vector, such that

* at a point `(t, x, w)` of the double cover with `w ≠ 0`, the length squared
  `∑ G_{μν} c_μ c_ν` of the tangent vector with the components `c` is the value of `Q` on its
  lift `(c₀, ∑ₖ cₖ x uₖ, dζ(c) / (2 w))`;
* `Q` is positive on the non-zero tangent vectors of the double cover, the triples
  `(c₀, ∑ₖ cₖ x uₖ, z)` with `2 w z = dζ(c)`, also at the points over the surface. -/
def IsOrbifoldMetricAlong (S : Set (ℝ × ℍ[ℝ])) (G : Gram4) : Prop :=
  (∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (G t x).IsSymm) ∧
    ∀ t₀ x₀, ‖x₀‖ = 1 → ∃ (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ)
        (Q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) → ℝ),
      (t₀, x₀) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ ContDiff ℝ ∞ Q ∧
        (∀ (p ξ : ℝ × ℍ[ℝ] × ℂ) (r : ℝ), Q (p, r • ξ) = r ^ 2 * Q (p, ξ)) ∧
        (∀ (t : ℝ) (x : ℍ[ℝ]) (w : ℂ), (t, x, w) ∈ doubleCover U ζ → w ≠ 0 →
          ∀ c : Fin 4 → ℝ, ∑ μ, ∑ ν, G t x μ ν * c μ * c ν =
            Q ((t, x, w), liftVector x c (surfaceDeriv ζ (t, x) c / (2 * w)))) ∧
        ∀ (t : ℝ) (x : ℍ[ℝ]) (w : ℂ), (t, x, w) ∈ doubleCover U ζ →
          ∀ (c : Fin 4 → ℝ) (z : ℂ), 2 * w * z = surfaceDeriv ζ (t, x) c → c ≠ 0 ∨ z ≠ 0 →
            0 < Q ((t, x, w), liftVector x c z)

/-- The value of the connection form `A = c dt + B` over `ℝ × S³` on the velocity of the curve
`γ` at the time `τ`: the velocity of the first coordinate times `c`, plus the value of `B` on
the velocity of the curve in the sphere. -/
def alongCurveCylinder (A : PairPath) (γ : ℝ → ℝ × ℍ[ℝ]) (τ : ℝ) : ℍ[ℝ] :=
  deriv (fun s => (γ s).1) τ • (A (γ τ).1).1 (γ τ).2 +
    alongCurve (A (γ τ).1).2 (fun s => (γ s).2) τ

/-- The function `u` is a parallel transport of the connection `d + A` over `ℝ × S³` along the
curve `γ` over the interval `[0, T]`: it starts at `1` and solves `u' = -A(γ') u` there, with
one-sided derivatives at the two ends. -/
def IsTransportCylinder (A : PairPath) (γ : ℝ → ℝ × ℍ[ℝ]) (T : ℝ) (u : ℝ → ℍ[ℝ]) : Prop :=
  u 0 = 1 ∧ ∀ τ ∈ Set.Icc 0 T,
    HasDerivWithinAt u (-(alongCurveCylinder A γ τ) * u τ) (Set.Icc 0 T) τ

/-- The holonomy of the connection `d + A` over `ℝ × S³` around the closed curve
`γ : [0, 2π] → ℝ × S³`: the value at `2π` of the solution `u` of `u' = -A(γ') u` with
`u(0) = 1`.  It is `1` unless the solutions on `[0, 2π]` exist and have one and the same value
at `2π`. -/
def holonomyCylinder (A : PairPath) (γ : ℝ → ℝ × ℍ[ℝ]) : ℍ[ℝ] :=
  open Classical in
  if h : ∃! w, ∃ u, IsTransportCylinder A γ (2 * Real.pi) u ∧ u (2 * Real.pi) = w
  then h.choose else 1

/-- The complement of `S` and `R` in the slice of `ℝ × S³` at the time `t`. -/
def sliceComplement (S R : Set (ℝ × ℍ[ℝ])) (t : ℝ) : Set ℍ[ℝ] :=
  {x | ‖x‖ = 1 ∧ (t, x) ∉ S ∧ (t, x) ∉ R}

/-- A model singular connection over `ℝ × S³` for the surface `S` and the sheet `R`: a connection
form `A = c dt + B` on their complement, smooth and with values in the imaginary quaternions,
with the following properties.

* Near each point of `S` and `R` the curvature of `A` is `β n` for a real 2-form `β` that is
  smooth across `S` and `R` and a field `n` of imaginary unit quaternions on the complement that
  is parallel wherever the curvature is not zero.  So `A` is reducible there; in particular it
  may be flat.
* For every smooth disc `δ` in `ℝ × S³` that meets `S` and `R` only at its centre, the holonomy
  around the circle of radius `r` has, as `r → 0`, real part tending to zero if the centre is on
  `S` and the disc is transverse to `S`, and tends to `-1` if the centre is on `R`, away from
  `S`, and the disc is transverse to `R`.

Such a connection records the singular bundle data over the cobordism that `R` determines. -/
def IsSingularModelAlong (S R : Set (ℝ × ℍ[ℝ])) (A : PairPath) : Prop :=
  IsSmoothSection (sliceComplement S R)
      (fun t => restrict (sliceComplement S R t) (A t)) ∧
    (∀ p ∈ S ∪ R, ∃ (U : Set (ℝ × ℍ[ℝ])) (n : ℝ → ℍ[ℝ] → ℍ[ℝ])
        (E β : Fin 3 → ℝ → ℍ[ℝ] → ℝ),
      IsOpen U ∧ p ∈ U ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => n q.1 (‖q.2‖⁻¹ • q.2))
          {q | (q.1, ‖q.2‖⁻¹ • q.2) ∈ U ∧ ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S R q.1} ∧
        (∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => E k q.1 (‖q.2‖⁻¹ • q.2))
            {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U} ∧
          ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => β k q.1 (‖q.2‖⁻¹ • q.2))
            {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U}) ∧
        ∀ t, ∀ x ∈ sliceComplement S R t, (t, x) ∈ U →
          (n t x).re = 0 ∧ ‖n t x‖ = 1 ∧
          (∀ k, curvatureElectric A t k x = E k t x • n t x ∧
            curvatureForm (A t).2 k x = β k t x • n t x) ∧
          ((∃ k, E k t x ≠ 0 ∨ β k t x ≠ 0) →
            deriv (fun s => n s x) t + ⁅(A t).1 x, n t x⁆ = 0 ∧
              ∀ k, covDeriv (A t).2 (n t) k x = 0)) ∧
    ∀ δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ], ContDiff ℝ ∞ δ →
      (∀ y, ‖y‖ ≤ 1 → ‖(δ y).2‖ = 1 ∧ (y ≠ 0 → δ y ∉ S ∪ R)) →
      (δ 0 ∈ S →
        (∀ V ζ, δ 0 ∈ V → IsSurfaceFunctionOn S V ζ → Function.Surjective
          (fderiv ℝ (fun y => ζ (δ y).1 (‖(δ y).2‖⁻¹ • (δ y).2)) 0)) →
        Tendsto (fun r : ℝ => (holonomyCylinder A fun τ =>
          δ (r • !₂[Real.cos τ, Real.sin τ])).re) (𝓝[>] 0) (𝓝 0)) ∧
      (δ 0 ∈ R → δ 0 ∉ S →
        (∀ φ : ℝ × ℝ → ℝ × ℍ[ℝ], ContDiff ℝ ∞ φ → φ 0 = δ 0 →
          (∀ᶠ v in 𝓝 0, φ v ∈ R) → Function.Injective (fderiv ℝ φ 0) →
          Function.Injective fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) =>
            fderiv ℝ δ 0 q.1 + fderiv ℝ φ 0 q.2) →
        Tendsto (fun r : ℝ => holonomyCylinder A fun τ =>
          δ (r • !₂[Real.cos τ, Real.sin τ])) (𝓝[>] 0) (𝓝 (-1)))

/-- At every solution `A` of the perturbed anti-self-duality equations between the connections
`β₁` and `β₀` the linearised operator `D_A` with gauge fixing is onto.  Here `W t` is the
complement of the singular set in the slice at the time `t`, `G` the Gram matrix of the metric,
`P` the perturbation term, `A₀` the model connection, and `M₁`, `M₀` the model connections of the
two ends. -/
def IsSurjectiveAtSolutions (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath)
    (M₁ M₀ β₁ β₀ : Form) : Prop :=
  ∀ A : PairPath, IsCobordismInstanton W G P A₀ M₁ M₀ β₁ β₀ A →
    Set.SurjOn (cobordismOperator W G P A) (cobordismSections W G P A₀) (cobordismTargets W G)

/-- The time dependent object `f` has the property `P₁` on the incoming end `t ≤ 0` and the
property `P₀` on the outgoing end `t ≥ 1` of a cobordism. -/
def HoldsAtEnds {α : Type*} (f : ℝ → α) (P₁ P₀ : α → Prop) : Prop :=
  (∀ t ≤ 0, P₁ (f t)) ∧ ∀ t, 1 ≤ t → P₀ (f t)

/-- Data on a cobordism between two links with an arc in the 3-sphere, from which the moduli
spaces of the map on singular instanton homology are formed.  The cobordism is the surface `S`
in `ℝ × S³`, a set of pairs of a time and a unit quaternion; it goes from the link of `Γ₁`, with
auxiliary data `a₁`, to the link of `Γ₀`, with auxiliary data `a₀`, and is the cylinder over the
first link for `t ≤ 0` and over the second one for `t ≥ 1`.  It may be non-orientable.

Convention: `W = ℝ × S³`, ends `t ≤ 0`, `t ≥ 1`; `P` is the sheet `ω` dual to `w₂` with a model connection, those of `aᵢ` on the ends; (17) uses fixed φ(s) = σ(2s-1), ψ(s) = σ(4s-1)σ(3-4s), σ the smooth step, on those of `aᵢ` and the secondary ones. 

The data are:

* `sheet` and `model`, the singular bundle data: a sheet `ω` with boundary on `S` that is the
  cylinder over the arcs of the two links on the ends, and a model connection for `S` and `ω`
  that is the model connection of each end on that end;
* `metric`, the Gram matrix in the frame `(∂/∂t, e₁, e₂, e₃)` of an orbifold metric with cone
  angle `π` along the surface, equal to the product metric `dt² + ǧ₁` of the first end for
  `t ≤ 0` and to `dt² + ǧ₀` for `t ≥ 1`;
* `secondary₁` and `secondary₀`, holonomy perturbations on the two ends, the secondary
  perturbations.

With them the perturbed anti-self-duality equations are `F_A⁺ + V̂(A) = 0`, with the term `V̂`
of `SingularInstanton.endPerturbation` for the perturbations of `a₁`, `a₀` and the secondary
ones.  A choice of representatives of two critical points and a connection between them is made
for each moduli space, in `SingularInstanton.IsCobordismInstanton`, and is not part of the data;
nor is regularity, which is `SingularInstanton.CobordismData.IsRegular`.  The I-orientations of a
cobordism are the orientations of the determinant line
(`SingularInstanton.CobordismData.existsUnique_orientations_equiv_ray`).

See more: kronheimer-mrowka-unknot-detector p.37
See more: kronheimer-mrowka-unknot-detector p.38
See more: kronheimer-mrowka-unknot-detector p.52 -/
structure CobordismData {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} (S : Set (ℝ × ℍ[ℝ]))
    {M₁ M₀ : Form} (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) where
  /-- The sheet that records the second Stiefel-Whitney class of the bundle data. -/
  sheet : Set (ℝ × ℍ[ℝ])
  /-- The Gram matrix of the orbifold metric. -/
  metric : Gram4
  /-- The model connection. -/
  model : PairPath
  /-- The secondary perturbation of the incoming end. -/
  secondary₁ : Form → ℝ
  /-- The secondary perturbation of the outgoing end. -/
  secondary₀ : Form → ℝ
  /-- The set `S` is a surface. -/
  isSurface : IsSurface S
  /-- On the two ends the surface is the cylinder over the link. -/
  surface_ends : HoldsAtEnds (fun t => Prod.mk t ⁻¹' S)
    (· = {x | ∃ i θ, x = toQuaternion (Γ₁.link i θ)})
    (· = {x | ∃ i θ, x = toQuaternion (Γ₀.link i θ)})
  /-- The sheet is a surface with boundary on `S`. -/
  isSheet : IsSheet S sheet
  /-- On the two ends the sheet is the cylinder over the arc. -/
  sheet_ends : HoldsAtEnds (fun t => Prod.mk t ⁻¹' sheet)
    (· = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ₁.arcCoe s)})
    (· = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ₀.arcCoe s)})
  isOrbifoldMetricAlong : IsOrbifoldMetricAlong S metric
  /-- On the two ends the metric is the product with the metric of the end. -/
  metric_ends : HoldsAtEnds metric
    (fun G => ∀ x, ‖x‖ = 1 → (∀ i θ, x ≠ toQuaternion (Γ₁.link i θ)) →
      G x = productGram (a₁.metric x))
    (fun G => ∀ x, ‖x‖ = 1 → (∀ i θ, x ≠ toQuaternion (Γ₀.link i θ)) →
      G x = productGram (a₀.metric x))
  isSingularModelAlong : IsSingularModelAlong S sheet model
  /-- On the two ends the model connection is that of the end. -/
  model_ends : HoldsAtEnds model
    (fun A => ∀ x ∈ Γ₁.complement, A.1 x = 0 ∧ ∀ k, A.2 k x = M₁ k x)
    (fun A => ∀ x ∈ Γ₀.complement, A.1 x = 0 ∧ ∀ k, A.2 k x = M₀ k x)
  isHolonomyPerturbation₁ : IsHolonomyPerturbation Γ₁.complement a₁.metric M₁ secondary₁
  isHolonomyPerturbation₀ : IsHolonomyPerturbation Γ₀.complement a₀.metric M₀ secondary₀

namespace CobordismData

variable {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀}

/-- The complement of the surface and the sheet in the slice at the time `t`. -/
abbrev complement (c : CobordismData S a₁ a₀) (t : ℝ) : Set ℍ[ℝ] := sliceComplement S c.sheet t

/-- The perturbation term `V̂` of the anti-self-duality equations of the data: the perturbations
of the two ends with the secondary perturbations in the collars. -/
abbrev perturbation (c : CobordismData S a₁ a₀) : ℝ → Form → Form :=
  endPerturbation Γ₁.complement Γ₀.complement a₁.metric a₀.metric a₁.perturbation c.secondary₁
    a₀.perturbation c.secondary₀

/-- On the incoming end the surface is the cylinder over the first link. -/
theorem mem_iff_of_nonpos (c : CobordismData S a₁ a₀) (t : ℝ) (ht : t ≤ 0) (x : ℍ[ℝ]) :
    (t, x) ∈ S ↔ ∃ i θ, x = toQuaternion (Γ₁.link i θ) :=
  Set.ext_iff.1 (c.surface_ends.1 t ht) x

/-- On the outgoing end the surface is the cylinder over the second link. -/
theorem mem_iff_of_one_le (c : CobordismData S a₁ a₀) (t : ℝ) (ht : 1 ≤ t) (x : ℍ[ℝ]) :
    (t, x) ∈ S ↔ ∃ i θ, x = toQuaternion (Γ₀.link i θ) :=
  Set.ext_iff.1 (c.surface_ends.2 t ht) x

end CobordismData

variable {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀}

/-- The moduli space `M_z(W, S, P; β₁, β₀)` of the cobordism data `c` is regular: at each of the
solutions of `F_A⁺ + V̂(A) = 0`, for the orbifold metric of `c` and the perturbation term `V̂` of
`SingularInstanton.CobordismData.perturbation`, that tend to `β₁` on the incoming and to `β₀` on
the outgoing end, the linearised operator `D_A` with gauge fixing is onto.

See more: kronheimer-mrowka-unknot-detector p.39
Convention: `z` is given by representatives `β₁`, `β₀` in the bundle of `c`, as every `z` is when `S` has no closed component (p.38, Remark); Sobolev spaces are replaced by smooth decaying sections off the singular set, bounded there, with the same cokernel by elliptic regularity. -/
def IsRegularModuliSpace (c : CobordismData S a₁ a₀) (β₁ β₀ : Form) : Prop :=
  IsSurjectiveAtSolutions c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀

/-- The data are regular: the moduli space between any two critical points of the two ends is
regular. -/
def CobordismData.IsRegular (c : CobordismData S a₁ a₀) : Prop :=
  ∀ β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
    ∀ β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation,
      IsRegularModuliSpace c β₁ β₀

/-- The endomorphism `J` of a tangent space of `ℝ × S³`, given by its matrix in the frame
`(∂/∂t, e₁, e₂, e₃)`, induces the orientation of this frame: no basis
`(∂/∂t, J ∂/∂t, w, J w)` is negative. -/
def IsPositive (J : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ w : Fin 4 → ℝ,
    0 ≤ (Matrix.of ![Pi.single 0 1, J.mulVec (Pi.single 0 1), w, J.mulVec w]).det

/-- The field `J` of endomorphisms of the tangent spaces of `ℝ × S³`, given by its matrices in the
frame `(∂/∂t, e₁, e₂, e₃)`, is an almost complex structure on the pair `(ℝ × S³, S)`: an almost
complex structure on `ℝ × S³`, inducing its orientation, for which the surface `S` is an almost
complex submanifold. The last condition says that `J` carries the velocities of the curves in `S` to
such velocities: `SingularInstanton.isAlmostComplex_iff`. The fields `J` with this property are the
matrices of the almost complex structures of the manifold `ℝ × S³`, endomorphisms of its tangent
bundle, for which `S` is an almost complex submanifold:
`SingularInstanton.isAlmostComplex_iff_exists_field`.

See more: kronheimer-mrowka-unknot-detector p.65
Convention: `W = ℝ × S³`, and `J` induces its orientation. -/
structure IsAlmostComplex (S : Set (ℝ × ℍ[ℝ])) (J : Gram4) : Prop where
  /-- The set `S` is a surface. -/
  isSurface : IsSurface S
  /-- The structure is smooth, also along the surface. -/
  contDiffOn : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν)
    {p | p.2 ≠ 0}
  mul_self : ∀ t x, ‖x‖ = 1 → J t x * J t x = -1
  isPositive : ∀ t x, ‖x‖ = 1 → IsPositive (J t x)
  /-- The structure carries the tangent planes of the surface into themselves. -/
  tangent : ∀ U ζ, IsSurfaceFunctionOn S U ζ → ∀ p ∈ S ∩ U, ∀ c : Fin 4 → ℝ,
    surfaceDeriv ζ p c = 0 → surfaceDeriv ζ p ((J p.1 p.2).mulVec c) = 0

/-- An almost complex structure `J` on a cobordism of pairs `(ℝ × S³, S)` from `(S³, K₁)` to `(S³,
K₀)`: an almost complex structure on `ℝ × S³` such that the surface `S`, which is the cylinder over
`K₁` for `t ≤ 0` and over `K₀` for `t ≥ 1`, is an almost complex submanifold. On these two ends it
restricts to translation invariant structures. As such a structure is determined up to homotopy by
the vector field that is the part of `J(∂/∂t)` tangent to the sphere
(`SingularInstanton.AlmostComplexStructure.exists_homotopy`), the structures of the ends are
prescribed by their vector fields `J₁` and `J₀`, which have no zeros and are tangent to the links.
Every almost complex structure on the pair that is invariant under translations on the two ends
belongs to such fields: `SingularInstanton.exists_almostComplexStructure_iff`.

The structure is given by its matrix `toFun t x` in the frame `(∂/∂t, e₁, e₂, e₃)` at the point
`(t, x)`.  The surface is oriented as a complex curve of `J`; this induces on each link the
direction of its vector field, as the difference of the outgoing and the incoming link.

See more: kronheimer-mrowka-unknot-detector p.65
See more: kronheimer-mrowka-unknot-detector p.63
Convention: `W = ℝ × S³`, with the cylindrical ends `t ≤ 0` and `t ≥ 1`; `J` induces its orientation; the translation invariant structures of the ends are prescribed, as on p.63, by vector fields only: `J(∂/∂t)` is a positive multiple of the field, up to multiples of `∂/∂t`. -/
structure AlmostComplexStructure (S : Set (ℝ × ℍ[ℝ]))
    {K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀}
    (J₁ : TangentField K₁) (J₀ : TangentField K₀) where
  /-- The matrix of the structure in the frame `(∂/∂t, e₁, e₂, e₃)`. -/
  toFun : Gram4
  /-- On the two ends the surface is the cylinder over the link. -/
  surface_ends : HoldsAtEnds (fun t => Prod.mk t ⁻¹' S)
    (· = {x | ∃ i θ, x = toQuaternion (K₁ i θ)})
    (· = {x | ∃ i θ, x = toQuaternion (K₀ i θ)})
  /-- It is an almost complex structure for which the surface is a complex curve. -/
  isAlmostComplex : IsAlmostComplex S toFun
  /-- On the two ends it is invariant under translations. -/
  invariant : HoldsAtEnds toFun (fun J => ∀ x, ‖x‖ = 1 → J x = toFun 0 x)
    (fun J => ∀ x, ‖x‖ = 1 → J x = toFun 1 x)
  /-- On the incoming end the sphere part of `J(∂/∂t)` is a positive multiple of the field. -/
  field₁ : ∀ x, ‖x‖ = 1 → ∃ r > 0, ∀ k : Fin 3, toFun 0 x k.succ 0 = r * J₁.toFun k x
  /-- On the outgoing end the sphere part of `J(∂/∂t)` is a positive multiple of the field. -/
  field₀ : ∀ x, ‖x‖ = 1 → ∃ r > 0, ∀ k : Fin 3, toFun 1 x k.succ 0 = r * J₀.toFun k x

/-- The 2-form `β`, given by its matrix in the frame `(∂/∂t, e₁, e₂, e₃)`, contracted with the
volume element of the frame: the skew matrix with the entries `β_{ρσ}` for the even permutations
`(μ, ν, ρ, σ)`.  With its indices lowered and divided by the volume density this is the Hodge star
`* β`. -/
def dualMatrix (β : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, β 2 3, β 3 1, β 1 2;
     β 3 2, 0, β 0 3, β 2 0;
     β 1 3, β 3 0, 0, β 0 1;
     β 2 1, β 0 2, β 1 0, 0]

/-- The self-dual part of the endomorphism `A` of a tangent space, up to the factor four, for the
metric with Gram matrix `G`: the skew endomorphism of the 2-form `β + * β`, where `β` is twice the
skew part of the bilinear form of `A`, with the matrix `G A - (G A)ᵀ`. -/
def selfDualEnd (G A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  G⁻¹ * (G * A - (G * A).transpose) +
    (Real.sqrt G.det)⁻¹ • (dualMatrix (G * A - (G * A).transpose) * G)

/-- The self-dual part of the endomorphism `A`, divided by its length, so that its square is `-1`.
It is an isometry of the metric with Gram matrix `G`; for an almost complex structure `A` that
induces the orientation it is the isometry in the polar decomposition of `A`. -/
def orthogonalPart (G A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Real.sqrt (-(selfDualEnd G A * selfDualEnd G A) 0 0))⁻¹ • selfDualEnd G A

/-- The endomorphism that carries `∂/∂t` to the tangent vector of the sphere with the components `v`
and the tangent vectors of the sphere to zero. -/
def timeTo (v : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.vecMulVec (Matrix.vecCons 0 v) (Pi.single 0 1)

/-- The orthogonal almost complex structure that belongs to the almost complex structure `J` for the
metric with Gram matrix `G`, on a cobordism with the cylindrical ends `t ≤ s₁` and `s₀ ≤ t`: the
isometry in the polar decomposition of `J`, brought in the collars `s₁ - 1 ≤ t ≤ s₁` and
`s₀ ≤ t ≤ s₀ + 1` to the structures of the vector fields `v₁` and `v₀`, for which `J(∂/∂t)` is the
field divided by its length.  It is `J` itself if `J` is orthogonal and belongs to these fields on
the ends.  For an orthogonal structure the linearised operators are joined to complex linear ones,
which orients the moduli spaces. -/
def orthogonalStructure (J G : Gram4) (s₁ s₀ : ℝ) (v₁ v₀ : Fin 3 → ℍ[ℝ] → ℝ) : Gram4 := fun t x =>
  orthogonalPart (G t x)
    ((1 - Real.smoothTransition (s₁ - t) - Real.smoothTransition (t - s₀)) • J t x +
      Real.smoothTransition (s₁ - t) • timeTo (v₁ · x) +
        Real.smoothTransition (t - s₀) • timeTo (v₀ · x))

namespace AlmostComplexStructure

variable {K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀}
  {J₁ : TangentField K₁} {J₀ : TangentField K₀}

/-- The almost complex structure is orthogonal for the metric with Gram matrix `G` on the
cobordism: away from the surface it is an isometry. `j` is smooth along `S`, where the metric has a
cone angle, so some metrics and end fields have no orthogonal `j`
(`ComplementaryLemmas.not_isOrthogonal_greatHopf`). The cubes of resolutions that the results use do exist
(`FurtherProofs.SingularCube.nonempty_resolutionCubeData`). -/
def IsOrthogonal (j : AlmostComplexStructure S J₁ J₀) (G : Gram4) : Prop :=
  ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (j.toFun t x).transpose * G t x * j.toFun t x = G t x

/-- The orthogonal almost complex structure that belongs to `j` for the metric with Gram matrix `G`
on the cobordism, whose ends are `t ≤ 0` and `1 ≤ t`. -/
def orthogonal (j : AlmostComplexStructure S J₁ J₀) (G : Gram4) : Gram4 :=
  orthogonalStructure j.toFun G 0 1 J₁.toFun J₀.toFun

end AlmostComplexStructure

end SingularInstanton
