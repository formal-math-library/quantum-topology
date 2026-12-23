/-
Homomorphisms to `PSL(2, ℂ)` that realize an ideal triangulation.
-/
import Canon.Hyperbolic.PleatedSurface
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Homomorphisms that realize an ideal triangulation

Let `S` be a punctured surface with an ideal triangulation `T`.  The group `PSL(2, ℂ)`, the
quotient of `SL(2, ℂ)` by its centre `{1, -1}`, acts on hyperbolic space `ℍ³` by Möbius
transformations.  A homomorphism from the fundamental group of `S` to `PSL(2, ℂ)` realizes `T`
when it is the homomorphism of a pleated surface with pleating locus `T`.

## Main definitions

* `Hyperbolic.HomRealizesIdealTriangulation T r`: the homomorphism `r : π₁(S, x₀) →* PSL(2, ℂ)`
  realizes the ideal triangulation `T`.
-/

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] {F E : Type*}

/-- The homomorphism `r` from the fundamental group `π₁(S, x₀)` to `PSL(2, ℂ)` *realizes the
ideal triangulation* `T` of `S`: there is a pleated surface with pleating locus `T` whose
homomorphism is `r`.  That is, there are a universal covering `p : X → S`, a base point of `X`
over `x₀` and a map `f : X → ℍ³` that sends every edge of the lifted triangulation
homeomorphically onto a complete geodesic and every face homeomorphically onto an ideal triangle
and is equivariant for `r`, an element of `PSL(2, ℂ)` acting on `ℍ³` as the Möbius
transformation of either of the two matrices of `SL(2, ℂ)` above it: the conditions
`Hyperbolic.IsPleatedSurface` for a homomorphism `ρ` to `SL(2, ℂ)` with `r γ` the class of `ρ γ`
for every `γ`.

See more: bonahon-wong-representations-II p.10; bonahon-wong-representations-II p.10
Convention: the isometries `r γ` act through a homomorphism `ρ` to `SL(2, ℂ)` above `r`; all homomorphisms above `r` carry the same pleated surfaces, and there is one whenever the fundamental group is free, the case of a punctured surface. -/
def HomRealizesIdealTriangulation (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∃ ρ : FundamentalGroup S x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
    (∀ γ, (ρ γ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ) ∧
      ∃ (X : Type u) (_ : TopologicalSpace X) (p : C(X, S)) (x₀' : X) (f : X → UpperHalfSpace),
        IsPleatedSurface T p x₀' ρ f

end Hyperbolic
