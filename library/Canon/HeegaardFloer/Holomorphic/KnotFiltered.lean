/-
The knot-filtered Heegaard Floer complex of a Heegaard diagram with two basepoints.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Knot.Complement
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.KnotDiagram
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The knot-filtered Heegaard Floer complex

Let `K` be a knot in the three-sphere and let a Riemann surface `S` with two families `a`, `b`
of curves and two points `w`, `z` be a Heegaard diagram with two basepoints of `K`; let
`Sym^d(S)` be the symmetric product of `S`, of as many points as there are curves of each kind,
and `J` a generic path of almost complex structures on it: its moduli spaces of disks of Maslov
index one are cut out transversally, and their quotients by the translations are finite.  The
complex `CF⁻` is the free module over `F₂[U]` on the points of `T_α ∩ T_β`, with the differential
that counts the holomorphic disks of Maslov index one, a disk `φ` contributing the power
`U^{n_w(φ)}`.  Its generators carry
a Maslov grading and an Alexander grading, normalised by the three-sphere and by the Alexander
polynomial of `K`, and the second basepoint filters the complex by the Alexander grading.

## Main definitions

* `HeegaardFloer.IsKnotFilteredComplex a b w z J K M A δ C F`: the gradings `M`, `A` of the
  generators, the differential `δ`, the Maslov pieces `C` and the filtration `F` make up the
  knot-filtered complex of the diagram `(S, a, b, w, z)` of the knot `K` of the three-sphere.

Its parts are `HeegaardFloer.IsKnotFilteredComplex.IsDiagramOf` (the diagram),
`HeegaardFloer.IsKnotFilteredComplex.HasFiniteModuli` and
`HeegaardFloer.IsKnotFilteredComplex.HasTransverseModuli` (the generic path of almost complex
structures, the second by `HeegaardFloer.IsKnotFilteredComplex.IsTransverseClass`),
`HeegaardFloer.IsKnotFilteredComplex.IsRelativeGrading` (the gradings up to constants),
`HeegaardFloer.IsKnotFilteredComplex.hatDifferential` and
`HeegaardFloer.IsKnotFilteredComplex.IsSphereHomology` (the normalisation of the Maslov
grading), `HeegaardFloer.IsKnotFilteredComplex.eulerSum` (that of the Alexander grading) and
`HeegaardFloer.IsKnotFilteredComplex.level` (the knot filtration).  Those that depend on the
symmetric product are stated for a model `q : S^d → X` of it and used at its quotient map.
-/

open scoped Manifold ContDiff LaurentPolynomial

open Metric (sphere)

namespace HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The curves `a`, `b` and the points `w`, `z` of the Riemann surface `S` are a *Heegaard
diagram with two basepoints of the knot `K`* of the three-sphere.  There are a Heegaard diagram
of the sphere, with handlebodies `H₁`, `H₂` and as many circles `α`, `β` of each kind as there
are curves, and an embedding `ι` of `S` onto its Heegaard surface, such that:

* with the basepoint `ι w` of the first kind and the basepoint `ι z` of the second kind the
  diagram is compatible with `K`: the knot passes from `H₁` to `H₂` at `ι w` and from `H₂` to
  `H₁` at `ι z`, and in each handlebody it is an arc pushed off the surface away from the
  circles of that handlebody;
* `ι` is a complex structure of the diagram, for the standard orientation of the sphere and
  the surface oriented as the boundary of `H₁`;
* the curves `a k` and `b k` are the circles `α k` and `β k`, seen on `S`. -/
def IsKnotFilteredComplex.IsDiagramOf [IsManifold 𝓘(ℂ) ω S]
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (α β : Fin d → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    Manifold3.IsKnotDiagram d 1 H₁ H₂ α β ![ι w] ![ι z] K ∧
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) d 1 H₁ H₂ α β ![ι w] ι ∧
      (∀ k, a k = ι ⁻¹' Set.range (α k)) ∧ ∀ k, b k = ι ⁻¹' Set.range (β k)

/-- The family `J` is a path of almost complex structures on `X` *with finite moduli spaces*,
for the curves `a` and `b`: it is a smooth path of almost complex structures, and for every
class `φ` of Whitney disks of Maslov index one between two generators the space `M_J(φ) / ℝ` of
the unparametrised `J`-holomorphic disks of `φ` is finite, so that its points can be counted. -/
def IsKnotFilteredComplex.HasFiniteModuli : Prop :=
  IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
    ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
      HasClassMaslovIndex q a b φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) (x : X) (y : X)
        φ).Finite

/-- The moduli space `M_J(φ)` of the class `φ` of Whitney disks is *cut out transversally*: at
each of its disks `u`, read on the strip, the linearised equation `∂ξ/∂s + J ∂ξ/∂t + (D_ξ J) ∂u/∂t`
is onto.  The equation is written in a frame along `u` that carries `ℝ^d` to the tangent spaces of
the two tori on the edges and converges at the ends.  Its unknowns and its right-hand sides decay
exponentially with all derivatives. -/
def IsKnotFilteredComplex.IsTransverseClass {x y : X}
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) : Prop :=
  ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ,
    ∃ r : StripRep d X, r.IsOver φ ∧ (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧
      r.IsLinearization J ∧ Set.SurjOn (r.operator J) (stripSections d) (stripTargets d)

/-- The family `J` has *transversally cut out moduli spaces* for the curves `a` and `b`: the
moduli space of every class of Whitney disks of Maslov index one between two generators is cut out
transversally.  With the finiteness of their quotients by the translations this is what is asked
of a generic path. -/
def IsKnotFilteredComplex.HasTransverseModuli : Prop :=
  ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
    (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
    HasClassMaslovIndex q a b φ 1 → IsKnotFilteredComplex.IsTransverseClass q a b J φ

/-- The differential of the hat complex of the curves `a`, `b` with the basepoint `w`, the
complex `CF⁻` with `U = 0`: the linear map on the vector space over the field with two elements
spanned by the points of `T_α ∩ T_β` that sends a generator `x` to the sum, over the generators
`y` and the classes `φ ∈ π₂(x, y)` of Maslov index one with multiplicity zero at `w`, of
`#(M_J(φ) / ℝ) · y`. -/
noncomputable def IsKnotFilteredComplex.hatDifferential :
    (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b), Finsupp.single y
      (diskCount q a b J (x : X) (y : X) fun φ => HasClassMultiplicity q a b w φ 0)

/-- The functions `M` and `A` on the generators are a Maslov grading and an Alexander grading
*up to constants*, for the basepoints `w` and `z`: for every class `φ` of Whitney disks from a
generator `x` to a generator `y`, with Maslov index `μ(φ)` and multiplicities `n_w(φ)`,
`n_z(φ)` at the basepoints, `M(x) - M(y) = μ(φ) - 2 n_w(φ)` and
`A(x) - A(y) = n_z(φ) - n_w(φ)`. -/
def IsKnotFilteredComplex.IsRelativeGrading (M A : ↥(torus.model q a ∩ torus.model q b) → ℤ) :
    Prop :=
  (∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (μ n : ℤ),
      HasClassMaslovIndex q a b φ μ → HasClassMultiplicity q a b w φ n →
      M x - M y = μ - 2 * n) ∧
    ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (nw nz : ℤ),
      HasClassMultiplicity q a b w φ nw → HasClassMultiplicity q a b z φ nz →
      A x - A y = nz - nw

/-- The homology of the endomorphism `∂` of the vector space spanned over the field with two
elements by a set `G` of generators with the grading `M` is that of the hat complex of the
three-sphere: one copy of `F₂`, in grading zero.  That is, some cycle made of generators of
grading zero is not a boundary, and every cycle is a boundary or differs from this one by a
boundary. -/
def IsKnotFilteredComplex.IsSphereHomology {G : Type*}
    (hatD : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (M : G → ℤ) : Prop :=
  ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = 0},
    hatD c = 0 ∧ c ∉ LinearMap.range hatD ∧
      ∀ c', hatD c' = 0 → c' ∈ LinearMap.range hatD ∨ c' - c ∈ LinearMap.range hatD

/-- The Laurent polynomial `∑ₓ (-1)^{M(x)} t^{A(x)}` of a set `G` of generators with the
gradings `M` and `A`, the sum over all generators; it is zero when infinitely many generators
contribute. -/
noncomputable def IsKnotFilteredComplex.eulerSum {G : Type*} (M A : G → ℤ) : ℤ[T;T⁻¹] :=
  ∑ᶠ x : G, ((M x).negOnePow : ℤ) • (LaurentPolynomial.T (A x) : ℤ[T;T⁻¹])

/-- The level `s` of the knot filtration of the free module over `F₂[U]` on a set `G` of
generators with the grading `A`: the subspace over the field with two elements spanned by the
elements `U^i · x` with `A(x) - i ≤ s`.  So a generator `x` has filtration level `A(x)` and the
variable `U` lowers the level by one. -/
noncomputable def IsKnotFilteredComplex.level {G : Type*} (A : G → ℤ) (s : ℤ) :
    Submodule (ZMod 2) (G →₀ MvPolynomial (Fin 1) (ZMod 2)) :=
  Submodule.span (ZMod 2)
    {c | ∃ (x : G) (i : ℕ), A x - i ≤ s ∧ c = Finsupp.single x (MvPolynomial.X 0 ^ i)}

/-- The gradings `M`, `A`, the differential `δ`, the Maslov pieces `C` and the filtration `F`
make up the *knot-filtered Heegaard Floer complex* `CF⁻` of the knot `K` of the three-sphere,
for the Heegaard diagram with two basepoints of `K` formed by the curves `a`, `b` and the points
`w`, `z` on the Riemann surface `S`, and the path `J` of almost complex structures on the
symmetric product `Sym^d(S)`.

The curves and the basepoints are a Heegaard diagram of `K`, of genus the number `d` of curves
of each kind.  The family `J` is a smooth path of almost complex structures on `Sym^d(S)` which
is generic in this sense: for every class `φ` of Maslov index one the moduli space `M_J(φ)` is cut
out transversally, the linearised equation at each of its disks being onto, and `M_J(φ) / ℝ` is
finite.  The complex is the free module over the polynomial ring `F₂[U]` on the points of
`T_α ∩ T_β`.

* The differential `δ` is `∂⁻`: it is linear over `F₂[U]` and sends a generator `x` to the sum,
  over the generators `y` and the classes `φ ∈ π₂(x, y)` of Whitney disks of Maslov index one,
  of `#(M_J(φ) / ℝ) · U^{n_w(φ)} · y`, with `#` the number of points modulo two.
* The Maslov grading `M` and the Alexander grading `A` of the generators satisfy
  `M(x) - M(y) = μ(φ) - 2 n_w(φ)` and `A(x) - A(y) = n_z(φ) - n_w(φ)` for every class `φ`
  from `x` to `y`, which fixes them up to constants.
* The constants are fixed as follows.  The homology of the hat complex, the complex with
  `U = 0` whose differential counts the disks of multiplicity zero at `w`, is `F₂`, in Maslov
  grading zero.  And the sum `∑ₓ (-1)^{M(x)} t^{A(x)}` over the generators is the symmetrised
  Alexander polynomial of `K`: the Alexander polynomial of the complement of `K` that is
  unchanged by `t ↦ t⁻¹` and has the value `1` at `t = 1`.
* The gradings extend to the module by `M(U^i x) = M(x) - 2i` and `A(U^i x) = A(x) - i`: the
  piece `C e` is the part of Maslov grading `e`, and the level `F s` of the knot filtration is
  spanned over `F₂` by the elements `U^i x` with `A(x) - i ≤ s`.

See more: standard textbooks
Convention: a generic `J` is a smooth path of almost complex structures with Maslov index one moduli cut out transversally (exponentially decaying sections), finite `M_J(φ)/ℝ`; infinite sums are 0; `S` embeds onto the Heegaard surface; corner angles lie in complex lines, so no trivialisation changes them. -/
structure IsKnotFilteredComplex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (w z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (M A : ↥(torus a ∩ torus b) → ℤ)
    (δ : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
      (ZMod 2)] (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)))
    (C : ℤ → AddSubgroup (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)))
    (F : ℤ → Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    Prop where
  diagram : IsKnotFilteredComplex.IsDiagramOf a b w z K
  differential_eq : δ = minusDifferential a b (fun _ : Fin 1 => w) J
  finite_moduli : IsKnotFilteredComplex.HasFiniteModuli SymmetricProductSpace.mk a b J
  transverse : IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk a b J
  relative : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A
  hat_homology : IsKnotFilteredComplex.IsSphereHomology
    (IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk a b w J) M
  euler : Alexander.IsNormalizedAlexanderPolynomial K.complement
    (IsKnotFilteredComplex.eulerSum M A)
  piece_eq : ∀ e, C e = maslovPiece M e
  level_eq : ∀ s, F s = IsKnotFilteredComplex.level A s

end HeegaardFloer
