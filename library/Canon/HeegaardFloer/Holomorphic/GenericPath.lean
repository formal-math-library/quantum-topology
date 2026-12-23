/-
Generic paths of nearly symmetric almost complex structures on a symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Generic paths of almost complex structures

Heegaard Floer homology counts the holomorphic disks of a generic path `J_s`, `0 ≤ s ≤ 1`, of
`(j, η, V)`-nearly symmetric almost complex structures on the symmetric product.  A property of
paths holds for a generic one when it holds on a dense countable intersection of open subsets of
the space of all these paths, in the `C^∞` topology.  It then also holds for a generic one of the
paths contained in any given open set of structures, such as a small neighbourhood of the
complex structure.

## Main definitions

* `HeegaardFloer.EndomorphismPath I X`: the families `J_s` of endomorphisms of the tangent
  spaces of a manifold, with `HeegaardFloer.smoothPathTopology`, the `C^∞` topology on the paths
  `J_s`, `0 ≤ s ≤ 1`.
* `HeegaardFloer.EndomorphismField I X`: a single field of endomorphisms of the tangent spaces,
  with the topology of the constant paths; `HeegaardFloer.complexStructure X` is multiplication
  by `i`.
* `HeegaardFloer.nearlySymmetricPaths q V g U`: the space of the nearly symmetric paths all of
  whose structures lie in the set `U` of fields.
* `HeegaardFloer.HoldsForGenericPath h P`: for `(j, η, V)` with nearly symmetric structures,
  given by `h`, the property `P` holds for a generic path in the space of nearly symmetric
  structures.  `HeegaardFloer.HoldsForGenericPath.model q V g U P` is the same for the paths
  contained in a set `U` of fields, on a model `q : S^d → X`.
-/

open scoped Manifold ContDiff Topology

namespace HeegaardFloer

section Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The family `J` of endomorphisms of the tangent spaces of the manifold `X`, written in the
chart of `X` at `x₀`: the function that sends `(s, y)` to the endomorphism of the model vector
space that corresponds, under the derivative of the chart, to `J_s` at the point of `X` with
coordinates `y`; at a point of the boundary the derivative of the inverse chart is taken
within the range of the model. -/
noncomputable def pathInChart (J : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
    (x₀ : X) : ℝ × E → E →L[ℝ] E := fun p =>
  (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm p.2)).comp
    ((J p.1 ((extChartAt I x₀).symm p.2)).comp
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (Set.range I) p.2))

/-- The families `J` of endomorphisms of the tangent spaces of the manifold `X`: for every real
`s` and every point `x` of `X`, an endomorphism `J_s(x)` of the tangent space of `X` at `x`.
The paths `J_s`, `0 ≤ s ≤ 1`, of almost complex structures on `X` are among them. -/
def EndomorphismPath (X : Type*) [TopologicalSpace X] [ChartedSpace H X] : Type _ :=
  ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x

/-- The *`C^∞` topology* on the paths `J_s`, `0 ≤ s ≤ 1`, of endomorphisms of the tangent spaces
of the manifold `X`: the coarsest topology for which, in the chart of `X` at every point and for
every `k`, the partial derivatives of order `k` of the coefficients of `J`, as functions of
`s ∈ [0, 1]` and of the coordinates of the chart, depend continuously on `J` for the uniform
convergence on the compact subsets of `[0, 1]` times the chart.  A sequence of paths converges
when its coefficients and all their derivatives converge uniformly on compact sets.

See more: ozsvath-szabo-holomorphic-disks p.22
Convention: the topology is put on all families of endomorphisms of the tangent spaces, smooth or not, and the paths of almost complex structures carry the subspace topology; only the `J_s` with `0 ≤ s ≤ 1` matter; convergence is uniform on compact sets, as is usual for a manifold that need not be compact. -/
noncomputable instance smoothPathTopology : TopologicalSpace (EndomorphismPath I X) :=
  ⨅ (x₀ : X) (k : ℕ), TopologicalSpace.induced
    (fun J => UniformOnFun.ofFun
      {K | IsCompact K ∧ K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target}
      (iteratedFDerivWithin ℝ k (pathInChart I J x₀)
        (Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target)))
    inferInstance

/-- The fields `J` of endomorphisms of the tangent spaces of the manifold `X`: an endomorphism
`J(x)` of the tangent space at every point `x`.  The almost complex structures on `X` are among
them. -/
def EndomorphismField (X : Type*) [TopologicalSpace X] [ChartedSpace H X] : Type _ :=
  ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x

/-- The `C^∞` topology on the fields of endomorphisms of the tangent spaces: a field is identified
with the constant path at it, so that fields converge when, in every chart, their coefficients
converge with all derivatives uniformly on compact sets. -/
noncomputable instance smoothFieldTopology : TopologicalSpace (EndomorphismField I X) :=
  TopologicalSpace.induced (fun J => ((fun _ => J) : EndomorphismPath I X))
    (smoothPathTopology I)

end Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The complex structure of the complex manifold `X` of dimension `d`, as a field of
endomorphisms: multiplication by `i` on every tangent space.  On the symmetric product of a
Riemann surface with complex structure `j` it is `Sym^d(j)`. -/
noncomputable def complexStructure (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] : EndomorphismField 𝓘(ℝ, Fin d → ℂ) X :=
  fun _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ

/-- The constant path at the complex structure of the complex manifold `X` of dimension `d`. -/
noncomputable def complexStructurePath (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  fun _ => complexStructure X

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The space of the paths `J_s`, `0 ≤ s ≤ 1`, of `(j, η, V)`-nearly symmetric almost complex
structures on the model `X` of the symmetric product, with quotient map `q`, that are contained
in the set `U` of fields: each of the structures `J_s`, `0 ≤ s ≤ 1`, is an element of `U`. -/
def nearlySymmetricPaths [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (q : (Fin d → S) → X) (V : Set X)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) X)) :
    Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :=
  {J | IsNearlySymmetricPathFor q V g J ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, J s ∈ U}

/-- The property `P` holds for a generic path of nearly symmetric almost complex structures on
the model `X` of the symmetric product, with quotient map `q`, contained in `U`: in the space of
these paths, with the `C^∞` topology, it holds on a dense `G_δ` set. -/
def HoldsForGenericPath.model [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (q : (Fin d → S) → X) (V : Set X)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) X))
    (P : (ℝ → ∀ x : X,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop) : Prop :=
  ∃ G : Set (nearlySymmetricPaths q V g U), IsGδ G ∧ Dense G ∧
    ∀ J ∈ G, P (J : EndomorphismPath _ X)

/-- The property `P` *holds for a generic path `J_s`, `0 ≤ s ≤ 1`, of `(j, η, V)`-nearly symmetric
almost complex structures*, for curves `a`, `b`, marked points `B` and data `(j, η, V)` that have
such structures (the hypothesis `h`): in the space of the smooth paths all of whose `J_s` belong
to the space `𝒥(j, η, V)` of these structures, with the `C^∞` topology, the property holds
throughout a dense countable intersection of open sets.

This is only the meaning of the words "for a generic path".  Which properties hold for a generic
path, for instance that the moduli spaces of disks are smoothly cut out, is the content of
theorems, and such a property is the argument `P`.

See more: bohn-intro-sw-3-manifolds p.62 ; ozsvath-szabo-holomorphic-disks p.20 ; ozsvath-szabo-holomorphic-disks p.22
Convention: generic is asked as a dense `G_δ` set, which is a countable intersection of dense open sets, so that no Baire property is assumed; surface, curves, marked points and number of factors are as general as for nearly symmetric structures, a Heegaard diagram being the source's case. -/
def HoldsForGenericPath {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (_h : ∃ J, IsNearlySymmetric a b B V g J)
    (P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop) : Prop :=
  HoldsForGenericPath.model SymmetricProductSpace.mk V g
    {F | IsNearlySymmetric a b B V g F} P

end HeegaardFloer
