/-
Nearly symmetric almost complex structures on the symmetric product of a Heegaard surface, with
the data `(j, η, V)` and the marked points for which they are taken.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct

/-!
# Nearly symmetric almost complex structures

On the symmetric product of a Riemann surface with two families of curves, an almost complex
structure is nearly symmetric for a triple `(j, η, V)` when it is the structure induced by `j`
on the open set `V` and tames the form induced by `η` off it.  Here `j` is the complex structure
of the surface, `η` a Kähler form on it, and `V` an open set that contains the diagonal and the
divisors of finitely many marked points off the curves, and does not meet the two tori.  Unless
said otherwise, the marked points are chosen so that every region that the curves cut out
contains one of them.

## Main definitions

* `HeegaardFloer.IsNearlySymmetric a b B V g J`: the almost complex structure `J` of the
  symmetric product is `(j, η, V)`-nearly symmetric, for the curves `a`, `b`, the marked points
  `B` and the Kähler form `η` of the Hermitian metric `g`.  It is the instance at the quotient
  map of `HeegaardFloer.IsNearlySymmetric.model q a b B V g J`, for a model `q : S^d → X` of the
  symmetric product, whose conditions on `(j, η, V)` are
  `HeegaardFloer.IsNearlySymmetric.Data q a b B V g`.
* `HeegaardFloer.MeetsEveryRegion a b B`: every component of the complement of the curves `a`,
  `b` contains a point of `B`.
-/

open scoped Manifold ContDiff Topology

namespace HeegaardFloer

/-- The set `B` of marked points, the open subset `V` of the model `X` of the symmetric product,
with quotient map `q`, and the Hermitian metric `g` on the Riemann surface `S` are what a nearly
symmetric almost complex structure is taken for, given the two families of curves `a`, `b` on
`S`: `B` is finite and lies off the curves; `V` is open, contains the diagonal and every
unordered tuple with a marked point, and does not meet the two tori; and `g` is the Hermitian
metric of a Kähler form, multiplication by `i` being an isometry of it. -/
def IsNearlySymmetric.Data {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (B : Set S)
    (V : Set X)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    Prop :=
  B.Finite ∧ Disjoint B (⋃ k, a k ∪ b k) ∧
    IsNearlySymmetricData q B (torus.model q a ∪ torus.model q b) V g

/-- The field `J` of endomorphisms of the tangent spaces of the model `X` of the symmetric
product, with quotient map `q`, is nearly symmetric for the curves `a`, `b`, the marked points
`B`, the open set `V` and the Hermitian metric `g`: these are data for nearly symmetric
structures, and the constant path at `J` is a path of nearly symmetric structures for them, so
that `J` is a smooth almost complex structure, equal to multiplication by `i` on `V`, that tames
off `V` the form induced by `η × ⋯ × η`. -/
def IsNearlySymmetric.model {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X)
    (a b : Fin d → Set S) (B : Set S) (V : Set X)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop :=
  IsNearlySymmetric.Data q a b B V g ∧ IsNearlySymmetricPathFor q V g fun _ => J

/-- The almost complex structure `J` of the symmetric product `Sym^d(S)` of the Riemann surface
`S` is *`(j, η, V)`-nearly symmetric*, for the two families of curves `a` and `b` on `S` and the
finite set `B` of marked points off the curves: here `j` is the complex structure of `S`, `η` the
Kähler form `η(v, w) = g(i v, w)` of the Hermitian metric `g` on `S`, and `V` an open subset of
`Sym^d(S)` that contains the diagonal and every unordered tuple with a marked point, and does
not meet the two tori `T_α = a_1 × ⋯ × a_d` and `T_β = b_1 × ⋯ × b_d`.

This means: `J` is a smooth field of endomorphisms of the tangent spaces with square `-1`; at
the points of `V` it is the complex structure `Sym^d(j)`, multiplication by `i`; and at the
points off `V` it tames the form `ω` that `η × ⋯ × η` induces there through the quotient map from
the product: `ω(ξ, J ξ) > 0` for every tangent vector `ξ ≠ 0`.  So the set of these `J` is the
space `𝒥(j, η, V)`, and it is not empty exactly when the conditions on `B`, `V` and `η` hold.

See more: ozsvath-szabo-holomorphic-disks p.19
Convention: the curves are any subsets; `η` is given by its Hermitian metric `g`, with `η(v, w) = g(i v, w)`; almost complex structures are smooth; `V` itself, not its closure, misses the tori; for `B`, `V`, `g` outside these conditions no structure is nearly symmetric. -/
def IsNearlySymmetric {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (J : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop :=
  IsNearlySymmetric.model SymmetricProductSpace.mk a b B V g J

/-- The set `B` of marked points of the surface `S` *meets every region* of the two families of
curves `a` and `b` on `S`: every connected component of the complement of the curves contains a
point of `B`.

This is how the marked points `z_i` of a triple for nearly symmetric almost complex structures
are chosen in the source, unless otherwise specified.

See more: ozsvath-szabo-holomorphic-disks p.19
Convention: stated for any two families of subsets `a`, `b` of a topological space and any set `B`, finite or not; for the attaching circles of a Heegaard diagram the components are the regions of the diagram. -/
def MeetsEveryRegion {S : Type*} [TopologicalSpace S] {d : ℕ} (a b : Fin d → Set S)
    (B : Set S) : Prop :=
  ∀ x ∉ ⋃ k, a k ∪ b k, ∃ z ∈ B, z ∈ connectedComponentIn (⋃ k, a k ∪ b k)ᶜ x

end HeegaardFloer
