/-
The hat Heegaard Floer homology of a Heegaard diagram with several basepoints, over the field
with two elements.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# The hat Heegaard Floer homology of a pointed Heegaard diagram

Let `S` be a Riemann surface with its `d`-fold symmetric product `Sym^d(S)`, and let `a`, `b` be
two families of `d` curves on `S` and `w` a family of `k` basepoints, as in a pointed Heegaard
diagram of a three-manifold, where `d = g + k - 1` for a surface of genus `g`; `J` is a path of
almost complex structures on `Sym^d(S)`.  The complex `CF̂` is the vector space over the field
with two elements spanned by the points of `T_α ∩ T_β`, and its differential counts the
holomorphic disks of Maslov index one that avoid all the basepoints.

## Main definition

* `HeegaardFloer.hatFloerHomology a b w J`: the homology of `CF̂`; it is the instance at the
  quotient map of the symmetric product of `HeegaardFloer.hatFloerHomology.model q a b w J`, the
  same homology in a model `q : S^d → X` of the symmetric product.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

/-- The homology of an endomorphism `δ` of a vector space over the field with two elements: the
kernel of `δ` modulo the elements of the kernel that lie in the range of `δ`.  When `δ ∘ δ = 0`
the range lies in the kernel, and this is the kernel modulo the range. -/
def differentialHomology {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (δ : V →ₗ[ZMod 2] V) : ModuleCat (ZMod 2) :=
  ModuleCat.of (ZMod 2)
    (↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).comap (LinearMap.ker δ).subtype)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The homology of the hat complex in a model `X` of the symmetric product of the Riemann
surface `S`, with quotient map `q`, for the curves `a`, `b`, the basepoints `w` and the path `J`
of almost complex structures on `X`: the homology of the endomorphism of the vector space
spanned by the points of `T_α ∩ T_β` that sends a generator `x` to the sum, over the generators
`y` and the classes `φ ∈ π₂(x, y)` of Whitney disks whose one Maslov index is one and whose one
multiplicity at every basepoint is zero, of `#(M_J(φ) / ℝ) · y`. -/
noncomputable def hatFloerHomology.model [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (q : (Fin d → S) → X) (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ModuleCat (ZMod 2) :=
  differentialHomology (Finsupp.linearCombination (ZMod 2)
    fun x : ↥(torus.model q a ∩ torus.model q b) =>
      ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b), Finsupp.single y
        (diskCount q a b J (x : X) (y : X) fun φ =>
          (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
            ∀ p ∈ Set.range w, ∀ n, HasClassMultiplicity q a b p φ n ↔ n = 0))

/-- The *hat Heegaard Floer homology* `H_*(CF̂(Σ, α, β, w))` of the curves `a`, `b` and the
basepoints `w` on the Riemann surface `S`, over the field with two elements, for a path `J` of
almost complex structures on the symmetric product `Sym^d(S)`.

The complex `CF̂` is the vector space spanned by the points of `T_α ∩ T_β`.  Its differential
sends a generator `x` to the sum, over the generators `y` and the classes `φ ∈ π₂(x, y)` of
Whitney disks of Maslov index one with `n_p(φ) = 0` for every basepoint `p`, of
`#(M_J(φ) / ℝ) · y`, where `#` is the number of points modulo two of the unparametrised moduli
space of `J`-holomorphic disks in the class `φ` and `n_p(φ)` is the multiplicity of `φ` at `p`.
The Maslov index and the multiplicity of a class are those of its representatives, and a
class enters the sum only when they do not depend on the representative: one is its only Maslov
index, and at every basepoint zero is its only multiplicity, that is, its only intersection
number with the divisor of the basepoint.  The homology is the space of the cycles modulo the
boundaries that are cycles; it is taken without a grading.

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: any `a b w J`: for a pointed diagram, admissible if `b₁ > 0`, and generic nearly symmetric `J` it is the source's group; else defaults (index or multiplicity not unique: class not counted; `J` no almost complex path, or infinite count: zero; `∂² ≠ 0`: cycles modulo boundaries that are cycles). -/
noncomputable def hatFloerHomology {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ModuleCat (ZMod 2) :=
  hatFloerHomology.model SymmetricProductSpace.mk a b w J

end HeegaardFloer
