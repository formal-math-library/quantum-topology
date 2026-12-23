import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Mathlib.AlgebraicGeometry.Over

/-!
# Betti numbers of a space and of a complex variety

The Betti number `β^r(T)` of a topological space `T` is the dimension of its rational singular
cohomology in degree `r`. The Betti numbers of a variety `X` over `ℂ` are those of its space
`X(ℂ)` of complex points in the complex topology.

## Main definitions

* `TopCat.bettiNumber T r`: the natural number `β^r(T) = dim_ℚ H^r(T; ℚ)`.
* `AlgebraicGeometry.Scheme.ComplexPoint X`: the space `X(ℂ)` of complex points of a scheme `X`
  over `ℂ`, in the complex topology.
* `AlgebraicGeometry.Scheme.bettiNumber X r`: the natural number `β^r(X) = β^r(X(ℂ))`.
-/

open CategoryTheory

noncomputable section

/-- The `r`-th Betti number `β^r(T)` of a topological space `T`: the dimension over `ℚ` of
`H^r(T; ℚ)`, the cohomology in degree `r` of the complex of singular cochains of `T` with
rational coefficients. That complex, `TopCat.singularCochainComplex ℚ ℚ T`, is the complex of
`ℚ`-linear forms on the singular chains of `T` with rational coefficients. For a variety `X`
over `ℂ`, the Betti number `β^r(X)` is the value at the space `X(ℂ)` of complex points of `X`,
in the complex topology: `AlgebraicGeometry.Scheme.bettiNumber X r`.

Convention: the dimension is `Module.finrank`, so `β^r(T) = 0` where `H^r(T; ℚ)` is not finite-dimensional; the space `X(ℂ)` of a complex variety `X` has finite-dimensional rational cohomology, so this default lies outside the source's domain.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.7.
See more: Achinger, Fundamental groups in algebraic geometry (lecture notes, 19 March 2025), Definition
1.5.3; Anschütz, Lecture notes on étale cohomology, Definition 2.14; Ranicki, Algebraic and
Geometric Surgery -/
def TopCat.bettiNumber (T : TopCat.{0}) (r : ℕ) : ℕ :=
  Module.finrank ℚ ((TopCat.singularCochainComplex ℚ (ModuleCat.of ℚ ℚ) T).homology r)

namespace AlgebraicGeometry.Scheme

/-- The set `X(ℂ)` of complex points of a scheme `X` over `ℂ`: the morphisms `Spec ℂ ⟶ X` over
`Spec ℂ`, that is, the sections of the structure morphism `X ⟶ Spec ℂ`. It carries the complex
topology. -/
def ComplexPoint (X : Scheme.{0}) [X.Over (Spec (CommRingCat.of ℂ))] : Type :=
  {x : Spec (CommRingCat.of ℂ) ⟶ X // x ≫ (X ↘ Spec (CommRingCat.of ℂ)) = 𝟙 _}

variable (X : Scheme.{0}) [X.Over (Spec (CommRingCat.of ℂ))]

variable {X} in
/-- The complex point `Spec ℂ ⟶ Spec A ⟶ X` of `X` that a homomorphism `φ : A → ℂ` of
`ℂ`-algebras cuts out of a morphism `j : Spec A ⟶ X` over `Spec ℂ`. -/
def ComplexPoint.ofAlgHom {A : Type} [CommRing A] [Algebra ℂ A]
    (j : Spec (CommRingCat.of A) ⟶ X)
    (hj : j ≫ (X ↘ Spec (CommRingCat.of ℂ)) = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (φ : A →ₐ[ℂ] ℂ) : X.ComplexPoint :=
  ⟨Spec.map (CommRingCat.ofHom (φ : A →+* ℂ)) ≫ j, by
    rw [Category.assoc, hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
    exact Spec.map_id _⟩

/-- The complex topology on `X(ℂ)`. For a `ℂ`-algebra `A`, the set `Hom_ℂ(A, ℂ)` of complex
points of `Spec A` has the topology induced from the product `ℂ^A`, the coarsest one in which
the value `φ(a) ∈ ℂ` is continuous in `φ` for every `a ∈ A`. The topology of `X(ℂ)` is the
finest one in which the map `Hom_ℂ(A, ℂ) → X(ℂ)` of every morphism `Spec A ⟶ X` over `Spec ℂ`
is continuous. -/
instance ComplexPoint.instTopologicalSpace : TopologicalSpace X.ComplexPoint :=
  ⨆ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (j : Spec (CommRingCat.of A) ⟶ X)
    (hj : j ≫ (X ↘ Spec (CommRingCat.of ℂ)) = Spec.map (CommRingCat.ofHom (algebraMap ℂ A))),
    .coinduced (ComplexPoint.ofAlgHom j hj)
      (.induced (fun φ : A →ₐ[ℂ] ℂ ↦ (φ : A → ℂ)) inferInstance)

/-- The `r`-th Betti number `β^r(X)` of a variety `X` over `ℂ`: the dimension over `ℚ` of the
singular cohomology `H^r(X(ℂ); ℚ)` of the space `X(ℂ)` of complex points of `X`, the value of
`TopCat.bettiNumber` at that space. The points of `X(ℂ)` are the morphisms `Spec ℂ ⟶ X` over
`Spec ℂ`. For `X = Spec A` they are the homomorphisms `A → ℂ` of `ℂ`-algebras, and for
`A = ℂ[x₁, …, xₙ]/I` the space `X(ℂ)` is the zero set of `I` in `ℂⁿ` with the topology induced
from `ℂⁿ`.

Convention: `X` is any scheme over `ℂ`, not only a variety; `X(ℂ)` has the complex topology, the finest making `Hom_ℂ(A, ℂ) → X(ℂ)` continuous for every `Spec A ⟶ X` over `ℂ`, with `Hom_ℂ(A, ℂ) ⊆ ℂ^A` induced from `ℂ`; `β^r(X) = 0` if `H^r` is infinite-dimensional, outside the source's domain.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.7.
See more: Achinger, Fundamental groups in algebraic geometry (lecture notes, 19 March 2025), Definition
1.5.3; Anschütz, Lecture notes on étale cohomology, Definition 2.14; Ranicki, Algebraic and
Geometric Surgery -/
def bettiNumber (r : ℕ) : ℕ :=
  TopCat.bettiNumber (TopCat.of X.ComplexPoint) r

end AlgebraicGeometry.Scheme
