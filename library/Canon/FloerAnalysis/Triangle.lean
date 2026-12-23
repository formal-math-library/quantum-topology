/-
Whitney triangles in a symmetric product, their classes, index and multiplicities, families of
almost complex structures over the triangle and their holomorphic triangles.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# Holomorphic triangles

The triangle is the closed unit disk of the complex plane with the three vertices `-i`, `-1` and
`i`.  For three subsets `Tα`, `Tβ`, `Tγ` of a space a Whitney triangle connecting `x`, `y` and `v`
carries `-i` to `x`, `-1` to `y` and `i` to `v`, and the edges, read counterclockwise from `-i`,
into `Tα`, `Tγ` and `Tβ`.  At `-i` and at `-1` the triangle is the incoming end of a strip and at
`i` the outgoing end, with the coordinates of the strip of Whitney disks; at `-1` these are read
through the rotation `z ↦ i z`.  So on each end the first of the two subsets lies over `s = 1`.

## Main definitions

* `FloerAnalysis.IsWhitneyTriangle`, `FloerAnalysis.TriangleClass`: triangles and `π₂(x, y, v)`.
* `FloerAnalysis.IsTriangleMultiplicity`, `FloerAnalysis.IsWFreeTriangle`,
  `FloerAnalysis.IsTriangleIndex`: the multiplicity at a point of a class, the classes that avoid
  the basepoints, and the Maslov index of a class.
* `FloerAnalysis.IsTriangleFamily`, `FloerAnalysis.HoldsForGenericTriangleFamily`: families of
  nearly symmetric structures over the triangle, and the meaning of a generic one.
* `FloerAnalysis.triangleModuli`: the holomorphic triangles in a class.
-/

open scoped Manifold ContDiff Topology

namespace FloerAnalysis

open HeegaardFloer

section Classes

variable {X : Type*} [TopologicalSpace X]

/-- The continuous map `u` of the closed unit disk into `X` is a *Whitney triangle connecting
`x`, `y` and `v`* for the subsets `Tα`, `Tβ`, `Tγ`: it sends the vertices `-i`, `-1`, `i` to `x`,
`y`, `v`, the boundary arc from `-i` to `i` through `1` into `Tα`, the arc from `-1` to `-i` into
`Tβ` and the arc from `i` to `-1` into `Tγ`.  Thus `x`, `y`, `v` lie where `Tα` and `Tβ`, `Tβ` and
`Tγ`, `Tα` and `Tγ` meet, and the edges of `Tα`, `Tβ`, `Tγ` follow one another clockwise.

See more: ozsvath-szabo-holomorphic-disks p.60 ; ozsvath-szabo-holomorphic-disks p.59
Convention: the triangle is the unit disk with vertices `-i`, `-1`, `i`, edges `Tα`, `Tβ`, `Tγ` clockwise as on p.59, so that at `±i` it continues Whitney disks for the same subsets; `X` is any topological space and `Tα`, `Tβ`, `Tγ` any subsets. -/
def IsWhitneyTriangle (Tα Tβ Tγ : Set X) (x y v : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I → u z = x) ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = -1 → u z = y) ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = Complex.I → u z = v) ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → u z ∈ Tα) ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1,
      ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → u z ∈ Tβ) ∧
    ∀ z : Metric.closedBall (0 : ℂ) 1,
      ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → u z ∈ Tγ

/-- The set `π₂(x, y, v)` of *homotopy classes of Whitney triangles* connecting `x`, `y`, `v` for
the subsets `Tα`, `Tβ`, `Tγ`: two triangles have one class when a homotopy through Whitney
triangles connecting these points joins them.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.18 ; ozsvath-szabo-holomorphic-disks p.60
Convention: plain homotopy classes in every genus, as for Whitney disks in this library; the further identification that p.60 makes for a surface of genus two is not made. -/
def TriangleClass (Tα Tβ Tγ : Set X) (x y v : X) : Type _ :=
  Quot fun u u' : {u : C(Metric.closedBall (0 : ℂ) 1, X) // IsWhitneyTriangle Tα Tβ Tγ x y v u} =>
    ContinuousMap.HomotopicWith u.1 u'.1 (IsWhitneyTriangle Tα Tβ Tγ x y v)

end Classes

section Symmetric

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The integer `n` is the *multiplicity* `n_p(ψ)` of the class `ψ` of Whitney triangles in
`Sym^d(S)` at the point `p` of the surface: some representative of the class is transverse to the
divisor `{p} × Sym^{d-1}(S)`, meets it only over the open disk, and has intersection number `n`
with it.

See more: ozsvath-szabo-holomorphic-disks p.61
Convention: a relation between a class and an integer; for a point off the three families of curves of a triple diagram the number does not depend on the representative, which is not part of the definition. -/
def IsTriangleMultiplicity {Tα Tβ Tγ : Set (SymmetricProductSpace S d)}
    {x y v : SymmetricProductSpace S d} (p : S) (ψ : TriangleClass Tα Tβ Tγ x y v) (n : ℤ) :
    Prop :=
  ∃ (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (h : IsWhitneyTriangle Tα Tβ Tγ x y v u),
    Quot.mk _ ⟨u, h⟩ = ψ ∧ HasMultiplicity SymmetricProductSpace.mk p u n

/-- The class `ψ` of Whitney triangles is *`w`-free*: at every basepoint `w i` its multiplicity is
zero, and it has no other multiplicity there.

See more: ozsvath-szabo-holomorphic-disks p.68
Convention: asked at each of the basepoints, where the source has one; that zero is the only multiplicity holds by itself for basepoints off the curves. -/
def IsWFreeTriangle {k : ℕ} {Tα Tβ Tγ : Set (SymmetricProductSpace S d)}
    {x y v : SymmetricProductSpace S d} (w : Fin k → S) (ψ : TriangleClass Tα Tβ Tγ x y v) :
    Prop :=
  ∀ i n, IsTriangleMultiplicity (w i) ψ n ↔ n = 0

/-- The integer `μ` is the index of the Whitney triangle `u` in a model `X` of the symmetric
product, with quotient map `q`, for the families `a`, `b`, `c` of curves.  In a trivialisation
along `u` let `ϑa`, `ϑb`, `ϑc` be twice the argument of the determinant of a real basis of the
tangent spaces of the tori along the three edges, taken counterclockwise, and `Θx`, `Θy`, `Θv`
the sums of the counterclockwise angles in `(0, π)` from the lines of `a` to those of `b` at `x`,
of `b` to `c` at `y` and of `a` to `c` at `v`.  Then
`2π μ = Δϑa + Δϑc + Δϑb + 2 (Θv - Θx - Θy)`. -/
def HasTriangleIndex {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (q : (Fin d → S) → X) (a b c : Fin d → Set S) (x y v : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (μ : ℤ) : Prop :=
  ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (ϑa ϑb ϑc : ℝ → ℝ) (Θx Θy Θv : ℝ),
    IsTrivialization u Ψ ∧
    IsBoundaryAngle q a u Ψ (-(Real.pi / 2)) (Real.pi / 2) ϑa ∧
    IsBoundaryAngle q c u Ψ (Real.pi / 2) Real.pi ϑc ∧
    IsBoundaryAngle q b u Ψ Real.pi (3 * Real.pi / 2) ϑb ∧
    IsCornerAngle q a b x Θx ∧ IsCornerAngle q b c y Θy ∧ IsCornerAngle q a c v Θv ∧
    2 * Real.pi * μ = (ϑa (Real.pi / 2) - ϑa (-(Real.pi / 2))) +
      (ϑc Real.pi - ϑc (Real.pi / 2)) + (ϑb (3 * Real.pi / 2) - ϑb Real.pi) + 2 * (Θv - Θx - Θy)

/-- The integer `μ` is the *Maslov index* `μ(ψ)` of the class `ψ` of Whitney triangles in
`Sym^d(S)` for the families `a`, `b`, `c` of curves: the expected dimension of the space of the
holomorphic triangles in the class.  It is read from a representative: trivialise the tangent
bundle along it, follow the tangent spaces of the three tori around the boundary, and close this
loop at every vertex by turning clockwise, in each of the `d` factors, from the line of the edge
before the vertex to that of the edge after it; `μ` is `d` plus the number of half turns of the
loop.  That this number is the index of the Cauchy-Riemann operator and the dimension of generic
spaces of triangles is proved: `FurtherNotions.TriangleIndex.isTriangleIndex_iff_index` and
`FurtherNotions.holdsForGenericTriangleFamily_dimension`.

See more: ozsvath-szabo-holomorphic-disks p.65 ; ozsvath-szabo-holomorphic-disks p.68
Convention: the index of the Cauchy-Riemann operator of the three totally real boundary conditions is given by this count of half turns; the sign of the angles makes a holomorphic triangle with convex corners in the plane rigid, of index zero; a relation, as for disks. -/
def IsTriangleIndex (a b c : Fin d → Set S) {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) (μ : ℤ) : Prop :=
  ∃ (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (h : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u),
    Quot.mk _ ⟨u, h⟩ = ψ ∧ HasTriangleIndex SymmetricProductSpace.mk a b c x y v u μ

end Symmetric

/-- The closed unit disk without the three vertices of the triangle. -/
def puncturedTriangle : Set ℂ :=
  Metric.closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I}

/-- The points of the disk with strip coordinate `t < -T`: a neighbourhood of the end `-i`. -/
def incomingEnd (T : ℝ) : Set ℂ :=
  {z | Real.exp (Real.pi * T) * ‖1 - Complex.I * z‖ < ‖1 + Complex.I * z‖}

/-- The points of the disk with strip coordinate `t > T`: a neighbourhood of the end `i`. -/
def outgoingEnd (T : ℝ) : Set ℂ :=
  {z | Real.exp (Real.pi * T) * ‖1 + Complex.I * z‖ < ‖1 - Complex.I * z‖}

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The families `J` of endomorphisms of the tangent spaces of the manifold `X` that are indexed
by the points of the complex plane. -/
def EndomorphismFamily (X : Type*) [TopologicalSpace X] [ChartedSpace H X] : Type _ :=
  ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x

/-- The family `J` written in the chart of `X` at `x₀`: the function of `(z, e)` that gives
`J z` at the point with coordinates `e` as an endomorphism of the model vector space. -/
noncomputable def familyInChart (J : ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
    (x₀ : X) : ℂ × E → E →L[ℝ] E := fun p =>
  pathInChart I (fun _ => J p.1) x₀ (0, p.2)

/-- The `C^∞` topology on families over the triangle: convergence, in every chart, of the
coefficients with all their derivatives, uniformly on the compact subsets of the punctured
triangle times the chart. -/
noncomputable instance smoothFamilyTopology : TopologicalSpace (EndomorphismFamily I X) :=
  ⨅ (x₀ : X) (k : ℕ), TopologicalSpace.induced
    (fun J => UniformOnFun.ofFun
      {K | IsCompact K ∧ K ⊆ puncturedTriangle ×ˢ (extChartAt I x₀).target}
      (iteratedFDerivWithin ℝ k (familyInChart I J x₀)
        (puncturedTriangle ×ˢ (extChartAt I x₀).target)))
    inferInstance

/-- The *moduli space* `M_J(ψ)` of holomorphic triangles in the class `ψ`, for a family `J` of
almost complex structures over the triangle: the Whitney triangles `u` of the class that are
smooth inside the disk and satisfy `du (i) = J_z (du (1))` at every point `z` there, which for
`J_z` of square `-1` is the Cauchy-Riemann equation in every direction.  The three vertices leave
no automorphism, so that no quotient is taken.

See more: ozsvath-szabo-holomorphic-disks p.65
Convention: stated for any family of endomorphisms on a manifold and any three subsets; the triangles are continuous on the closed disk, which at the vertices is the asymptotic condition, and smooth in its interior. -/
def triangleModuli (J : ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
    {Tα Tβ Tγ : Set X} {x y v : X} (ψ : TriangleClass Tα Tβ Tγ x y v) :
    Set C(Metric.closedBall (0 : ℂ) 1, X) :=
  {u | ∃ h : IsWhitneyTriangle Tα Tβ Tγ x y v u, Quot.mk _ ⟨u, h⟩ = ψ ∧
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u) (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z (1 : ℂ))}

end Families

section Generic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The family `J` is a *family of `(j, η, V)`-nearly symmetric structures over the triangle*
for the families `a`, `b`, `c` of curves, with the paths `Jab`, `Jbc`, `Jac` at the vertices and
corner size `T`: it is smooth on the punctured triangle times the tangent bundle of `Sym^d(S)`;
at each of its points it is a structure nearly symmetric for the data, for the curves of all
three families; and on the end neighbourhood `t < -T` of `-i`, on that of `-1` and on the end
`t > T` of `i` it is, in the strip coordinate of that end, the path of that vertex.  A family that agrees with
the paths near the corners is one of corner size `T` for every large `T`.

See more: ozsvath-szabo-holomorphic-disks p.65 ; ozsvath-szabo-holomorphic-disks p.75
Convention: compatible near the corners means equal to the paths on fixed neighbourhoods, given by `T`, in the strip coordinates of the three vertices, that at `-1` read through `z ↦ i z`; for `T ≥ 1` they are disjoint; the marked points `B` are not asked here to meet every region of the three families. -/
def IsTriangleFamily (a b c : Fin d → Set S) (B : Set S) (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (T : ℝ) (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    Prop :=
  ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨p.2.1, J p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      (puncturedTriangle ×ˢ Set.univ) ∧
    (∀ z ∈ puncturedTriangle,
      IsNearlySymmetric a b B V g (J z) ∧ IsNearlySymmetric b c B V g (J z)) ∧
    (∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → J z = Jab (stripCoordinate z)) ∧
    (∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
      J z = Jbc (stripCoordinate (Complex.I * z))) ∧
    ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → J z = Jac (stripCoordinate z)

/-- The property `P` *holds for a generic family of nearly symmetric structures over the
triangle* with the paths `Jab`, `Jbc`, `Jac` at the vertices: for every corner size `T ≥ 1` such
families exist and it holds throughout a dense countable intersection of open subsets of their
space, with the `C^∞` topology.  Which properties do so is the content of theorems.

See more: ozsvath-szabo-holomorphic-disks p.75 ; ozsvath-szabo-holomorphic-disks p.22
Convention: generic is asked as a dense `G_δ` set in each space of families with a fixed corner size, so that no Baire property is assumed; as density in an empty space says nothing, there is to be a family of each size. -/
def HoldsForGenericTriangleFamily (a b c : Fin d → Set S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (P : (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop) :
    Prop :=
  ∀ T : ℝ, 1 ≤ T → (∃ J, IsTriangleFamily a b c B V g Jab Jbc Jac T J) ∧
    ∃ G : Set {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsTriangleFamily a b c B V g Jab Jbc Jac T J},
      IsGδ G ∧ Dense G ∧ ∀ J ∈ G, P J.1

end Generic

end FloerAnalysis
