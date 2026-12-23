/-
Relative gradings of the generators of the link Floer complex, and the homology of its hat complex.
-/
import Canon.FloerAnalysis.Domain

/-!
# Relative gradings and hat homology of a Heegaard diagram of a link

Let `a` and `b` be the curves of a Heegaard diagram of an oriented link on a Riemann surface, and
let `(w_i, z_i)` be its pairs of basepoints, several of which may lie on one component of the link.
The points of `T_α ∩ T_β` have a Maslov grading and an Alexander multi-grading, which the classes of
Whitney disks fix up to constants.  The hat complex counts the disks that avoid all basepoints, and
its homology is graded by both.

`HeegaardFloer.IsGrading` fixes the constants by the symmetry of this homology.

## Main definitions

* `ComparisonTheorems.LinkGrading.IsRelativeGrading a b w z comp M A`: `M` is a relative Maslov grading
  and `A` a relative Alexander multi-grading, the pair `(w_i, z_i)` lying on the component `comp i`.
* `ComparisonTheorems.LinkGrading.hatHomology J h e s`: the part of Maslov grading `e` and Alexander
  multi-grading `s` of the homology of the hat complex, for the relative gradings of `h`.
-/

open FloerAnalysis HeegaardFloer

open scoped Manifold

namespace ComparisonTheorems.LinkGrading

/-- The functions `M` and `A` on the points of `T_α ∩ T_β` are a *relative Maslov grading* and a
*relative Alexander multi-grading*, when the pair of basepoints `(w_i, z_i)` lies on the component
`comp i` of a link with `r` components.

For every class `φ` of Whitney disks from `x` to `y`, with Maslov index `μ(φ)` and multiplicities
`n_{w_i}(φ)` and `n_{z_i}(φ)` at the basepoints, `M(x) - M(y) = μ(φ) - 2 ∑ᵢ n_{w_i}(φ)`; and for
every component `j` the difference `A_j(x) - A_j(y)` is the sum of the `n_{z_i}(φ) - n_{w_i}(φ)`
over the pairs `i` on `j`.  On a diagram of a link in the three-sphere this fixes both functions up
to constants.

See more: manolescu-ozsvath-sarkar-combinatorial p.13 ; manolescu-ozsvath-sarkar-combinatorial p.8
Convention: `A` is rational, as the normalised multi-grading of a link may be half-integral; the curves may be any subsets of any Riemann surface. -/
def IsRelativeGrading {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k r : ℕ} (a b : Fin d → Set S) (w z : Fin k → S) (comp : Fin k → Fin r)
    (M : ↥(torus a ∩ torus b) → ℤ) (A : ↥(torus a ∩ torus b) → Fin r → ℚ) : Prop :=
  ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
    (nw nz : Fin k → ℤ), IsMaslovIndex a b φ μ →
    (∀ i, IsClassMultiplicity a b (w i) φ (nw i)) →
    (∀ i, IsClassMultiplicity a b (z i) φ (nz i)) →
      M x - M y = μ - 2 * ∑ i, nw i ∧
        ∀ j, A x j - A y j = ∑ i with comp i = j, ((nz i : ℚ) - nw i)

/-- The differential of the hat complex: the linear map on the vector space over the field with two
elements spanned by the points of `T_α ∩ T_β` that sends a point `x` to the sum, over the points `y`
and the classes `φ` of Whitney disks from `x` to `y` of Maslov index one with multiplicity zero at
every `w_i` and `z_i`, of the number modulo two of the points of `M_J(φ) / ℝ` times `y`. -/
noncomputable def hatDifferential {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} (a b : Fin d → Set S) (w z : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y
    (∑ᶠ φ ∈ {φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y |
        (∀ μ, IsMaslovIndex a b φ μ ↔ μ = 1) ∧ IsWFree a b w φ ∧ IsWFree a b z φ},
      ((unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).ncard : ZMod 2))

/-- The part `H_e(s)` of Maslov grading `e` and Alexander multi-grading `s` of the *homology of the
hat complex* of the curves `a`, `b` and the basepoints `w`, `z`, for the path `J` of almost complex
structures on `Sym^d(S)` and a relative Maslov grading `M` and a relative Alexander multi-grading
`A` of the points of `T_α ∩ T_β`.

The complex is spanned over the field with two elements by the points of `T_α ∩ T_β`, and its
differential counts the holomorphic disks of Maslov index one that avoid all basepoints.  As this
differential lowers `M` by one and keeps `A`, the homology is bigraded: `H_e(s)` is the space of the
cycles spanned by the points of gradings `e` and `s`, modulo the boundaries of the chains spanned by
the points of gradings `e + 1` and `s`.

With one pair of basepoints on every component this is the hat link Floer homology; every further
pair on a component doubles its dimension.  For the gradings that are normalised by symmetry it is
`HeegaardFloer.hatLinkHomology`.

See more: manolescu-ozsvath-sarkar-combinatorial p.13 ; manolescu-ozsvath-sarkar-combinatorial p.9
Convention: for any path `J` and any curves with relative gradings; the source has an admissible diagram and a generic path; a class counts if one is its only index and zero its only multiplicity at each basepoint; infinite counts are zero. -/
noncomputable def hatHomology {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k r : ℕ} {a b : Fin d → Set S} {w z : Fin k → S}
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {comp : Fin k → Fin r} {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin r → ℚ} (_h : IsRelativeGrading a b w z comp M A) (e : ℤ)
    (s : Fin r → ℚ) : ModuleCat (ZMod 2) :=
  let C (e : ℤ) : Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ ZMod 2) :=
    Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e ∧ A x = s}
  let Z := C e ⊓ LinearMap.ker (hatDifferential a b w z J)
  let B : Submodule (ZMod 2) ↥Z := ((C (e + 1)).map (hatDifferential a b w z J)).submoduleOf Z
  ModuleCat.of (ZMod 2) (↥Z ⧸ B)

end ComparisonTheorems.LinkGrading
