/-
The admissible embedded diagrams with generic analytic data of a based manifold.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.HeegaardFloer.Invariance
import Mathlib.Topology.Homotopy.Contractible

/-!
# Generic paths and vertices

The transitive system of Floer groups of a based manifold `(Y, w)`, a flavour and a `Spin^c`
structure is indexed by the admissible embedded diagrams with generic analytic data.  A path of
almost complex structures is generic when it lies in a neighbourhood of the complex structure in
which spheres cannot bubble off at the generators and all its moduli spaces of discs are cut out
transversally.

## Main definitions

* `FloerAnalysis.GenericPaths D`: the generic paths of a diagram with analytic data.
* `FloerAnalysis.FloerVertex X f s`: an index of the system.
* `FloerAnalysis.FloerVertex.floerGroup n`: the Floer group at a vertex.
* `FloerAnalysis.FloerVertex.Chains n`: the chains at a vertex.

The parts of the first are stated for a model `q : S^d → X` of the symmetric product:
`GenericPaths.IsPositiveClass`, `GenericPaths.IsUnitSphere`, `GenericPaths.IsSphereFree`,
`GenericPaths.IsNeighbourhood` and `GenericPaths.IsTransverse`; `GenericPaths.IsNeighbourhoodFor` is
the fourth for the data of a diagram.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer Metric Set

namespace FloerAnalysis

section Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] (q : (Fin d → S) → X) (a b : Fin d → Set S)
  (z : S)

/-- The two maps `u`, `v` of the plane, glued by `ζ ↦ 1/ζ`, are a sphere in `X` of the class of
the positive generator, the one of intersection number one with the divisor of `z`: the sphere is
homotopic to one that meets this divisor only in the unit disc of its second map, transversally,
with multiplicity one.  The sphere itself may meet the divisor in any way, also at a tuple that
contains `z` twice (`FloerTheory.GenericPaths.exists_isPositiveClass_double`). -/
def GenericPaths.IsPositiveClass (u v : C(ℂ, X)) : Prop :=
  ∃ U V : C(unitInterval × ℂ, X), (∀ t, ∀ ζ : ℂ, ζ ≠ 0 → U (t, ζ) = V (t, ζ⁻¹)) ∧
    U.curry 0 = u ∧ V.curry 0 = v ∧
    (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ p, q p = U (1, ζ) → ∀ k, p k ≠ z) ∧
    HasMultiplicity q z ((V.curry 1).restrict (closedBall (0 : ℂ) 1)) 1

/-- The two maps `u`, `v` of the plane are a sphere in `X`, glued by `ζ ↦ 1/ζ`, that is
holomorphic for the field `F`, so smooth with `du (i ξ) = F (du ξ)`, and of the class of the
positive generator. -/
def GenericPaths.IsUnitSphere (F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) X) (u v : C(ℂ, X)) : Prop :=
  (∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹) ∧
    (∀ w ∈ ({u, v} : Set C(ℂ, X)), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ w ∧
      ∀ ζ : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w ζ Complex.I =
        F (w ζ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) w ζ (1 : ℂ))) ∧
    GenericPaths.IsPositiveClass q z u v

/-- No member of the set `U` of fields has a holomorphic sphere of the class of the positive
generator through a point of both tori. -/
def GenericPaths.IsSphereFree (U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) X)) : Prop :=
  ∀ F ∈ U, ∀ u v : C(ℂ, X), GenericPaths.IsUnitSphere q z F u v →
    u 0 ∉ torus.model q a ∩ torus.model q b

/-- The set `U` is a contractible open neighbourhood of the complex structure in the space `𝒥` of
fields that is free of such spheres. -/
def GenericPaths.IsNeighbourhood (𝒥 U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) X)) : Prop :=
  (∃ W, IsOpen W ∧ U = 𝒥 ∩ W) ∧ complexStructure X ∈ U ∧ ContractibleSpace U ∧
    GenericPaths.IsSphereFree q a b z U

/-- The moduli space of every class of discs between two points of both tori is cut out
transversally for the path `J`: at each of its discs the linearised equation is onto. -/
def GenericPaths.IsTransverse [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    Prop :=
  ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
    (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) y),
    IsKnotFilteredComplex.IsTransverseClass q a b J φ

end Model

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The set `U` is a contractible open neighbourhood of `Sym(j)` among the `(j, η, V)`-nearly
symmetric structures of the diagram `D` in which no sphere of the positive class passes through a
generator. -/
def GenericPaths.IsNeighbourhoodFor (D : AnalyticDiagram o)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)) : Prop :=
  GenericPaths.IsNeighbourhood SymmetricProductSpace.mk (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) D.basepoint
    {F | IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric F} U

/-- The *generic paths* of a diagram with analytic data `(j, η, V)`: the smooth paths `J_s`,
`0 ≤ s ≤ 1`, of `(j, η, V)`-nearly symmetric almost complex structures that are contained in a
neighbourhood `U` of `Sym^g(j)` as in the theorem on boundary degenerations and whose moduli
spaces `M_J(x, y)` are all smoothly cut out by their equations, the linearised Cauchy-Riemann
operator being onto at every disc of every class between every two generators.  Onto is asked
between smooth sections that decay exponentially; this says the same as onto from the sections of
class `W^{1,p}` to `L^p`, for every `2 < p < ∞` (`FloerAnalysis.mem_genericPaths_iff_sobolev`).  The
spheres that can bubble off in the moduli spaces of that theorem, of the classes `x + [S]`, are
those of the class `[S]`.  In every such `U` the generic paths are dense among the nearly symmetric
ones, in the `C^∞` topology (`FloerTheory.GenericPaths.dense_genericPaths`, Theorem 3.4 of the
source), so they exist (`FloerTheory.GenericPaths.nonempty_genericPaths`).

See more: ozsvath-szabo-holomorphic-disks p.22 ; jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.31
Convention: U is any contractible open neighbourhood of Sym(j) in J(j, η, V) with no holomorphic sphere of class S, of intersection number one with {z} × Sym^{g-1}, through a generator; classes of every index are asked; onto is between exponentially decaying smooth sections, replacing Sobolev spaces. -/
def GenericPaths (D : AnalyticDiagram o) : Set D.StructurePath :=
  {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
    (∃ U, GenericPaths.IsNeighbourhoodFor D U ∧
      ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U) ∧
    GenericPaths.IsTransverse SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) J}

/-- An *admissible embedded diagram of* `(Y, w)` *with generic analytic data*: a diagram of `Y`
with analytic data whose basepoint is `w`, admissible for the `Spin^c` structure `s` as the
flavour `f` asks, with a generic path of almost complex structures. Vertices on two records of one
diagram with one complex structure are joined by edges:
`FurtherTheory.FloerNaturality.isReachable_of_isImageDiagram`. The `Spin^c` structures are classes
of vector fields without zeros; these are the isomorphism classes of Hermitian rank two bundles with
Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`.

See more: jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.33
Convention: homology is over F₂, so no coherent orientation system is needed or kept; circles are numbered and parametrised, analytic data are recorded; paths are free outside [0,1]; records of one diagram, also with paths differing only there, are joined by tautological, continuation and deformation maps. -/
structure FloerVertex (X : BasedThreeManifold) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) where
  /-- The embedded diagram with its analytic data. -/
  diagram : AnalyticDiagram X.orientation
  /-- The path of almost complex structures. -/
  path : ℝ → ∀ x : SymmetricProductSpace diagram.Surface (diagram.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (diagram.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (diagram.genus + 1 - 1) → ℂ) x
  /-- The basepoint of the diagram is that of the manifold. -/
  inclusion_basepoint : diagram.inclusion diagram.basepoint = X.basepoint
  /-- The diagram is admissible. -/
  isAdmissible : diagram.IsAdmissibleFor f s
  /-- The path is generic for the data of the diagram. -/
  mem_generic : path ∈ GenericPaths diagram

variable {X : BasedThreeManifold}

/-- The *Floer group* `HF^∘(H, s)` *at a vertex*: the homology of flavour `f` of its diagram for
its path, on the generators of the `Spin^c` structure `s`, a module over `F₂[U]`. It is the homology
of a complex of modules over `F₂[U]` (`FloerAnalysis.FloerVertex.exists_floerGroup_iso`). The groups
at any two vertices are isomorphic, by isomorphisms that compose and contain the maps of all moves,
among them the changes of the complex structure and of the path
(`StatementNotions.FloerLimit.exists_isTransitiveSystem`).

See more: ozsvath-szabo-holomorphic-disks p.36 ; jtz-naturality-mapping-class p.98
Convention: for the hat flavour `U` acts as zero. -/
noncomputable abbrev FloerVertex.floerGroup {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (n : FloerVertex X f s) : ModuleCat (ZMod 2)[X] :=
  n.diagram.homology n.path f (n.diagram.spinGenerators s)

namespace FloerVertex

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The *chains* `CF^∘(H, s)` *at a vertex*: the span over `F₂` of the pairs `[x, i]` of a
generator of the `Spin^c` structure and a level of the flavour. By
`FloerTheory.VertexSequences.exists_chains_exact` the chains for `-` are the subspace of those for `∞`
spanned by the negative levels, and those for `+` the quotient.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.36
Convention: the levels are `i < 0`, `i ≥ 0`, `i = 0` and all integers for the minus, plus, hat and infinity flavours; these are the vector spaces, on which the differential and the variable `U [x, i] = [x, i - 1]` are separate endomorphisms. -/
noncomputable def Chains (n : FloerVertex X f s) : ModuleCat (ZMod 2) :=
  ModuleCat.of (ZMod 2) (n.diagram.spinGenerators s × f.levels →₀ ZMod 2)

end FloerVertex

end FloerAnalysis
