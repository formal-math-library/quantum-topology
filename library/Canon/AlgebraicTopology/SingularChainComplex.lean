import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The singular chain complex with coefficients in a ring

Mathlib's singular chain complex functor takes a coefficient object of any preadditive category
with coproducts. This file fixes the form used for homology with coefficients in a commutative
ring `R`: the complex of `R`-modules with coefficient module `R` itself, together with the chain
carried by one singular simplex and the homology class of a cycle.

## Main definitions

* `AlgebraicTopology.singularChainComplexB R X`: the complex `S_*(X; R)` of `R`-modules.
* `AlgebraicTopology.singularChainMap R f`: the chain map induced by a continuous map.
* `AlgebraicTopology.singularChainComplexB.ofSimplex R n s`: the chain `1 · s` of a singular
  simplex `s`.
* `AlgebraicTopology.cycleClass R K n x`: the homology class of a cycle `x` of a complex `K`.
* `AlgebraicTopology.relativeChainComplex R A B h`: the quotient `S_*(A; R) / S_*(B; R)` for
  subsets `B ⊆ A` of a space.
* `AlgebraicTopology.relativeHomology R A B h n`: the relative singular homology `H_n(A, B; R)`,
  the homology of that quotient.
-/

open CategoryTheory Limits Opposite Simplicial

universe u v w

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

/-- The singular chain complex `S_*(X; R)` of a topological space `X` with coefficients in a
commutative ring `R`: Mathlib's singular chain complex functor of the category of `R`-modules,
evaluated at the module `R` (lifted to the universe of `X`) and at the space `X`. -/
noncomputable abbrev singularChainComplexB (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj (ModuleCat.of R (ULift.{u} R))).obj
    (TopCat.of X)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chain map `S_*(X; R) → S_*(Y; R)` induced by a continuous map `f : X → Y`. -/
noncomputable abbrev singularChainMap (f : C(X, Y)) :
    singularChainComplexB R X ⟶ singularChainComplexB R Y :=
  ((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj (ModuleCat.of R (ULift.{u} R))).map
    (TopCat.ofHom f)

/-- The homology class of an element `x` of the `n`-th term of a chain complex `K` of `R`-modules
which is a cycle, that is, which is killed by the differential leaving `K_n`. For an `x` that
is not a cycle the value is `0`. -/
noncomputable def cycleClass (K : ChainComplex (ModuleCat.{w} R) ℕ) (n : ℕ) (x : K.X n) :
    K.homology n :=
  open Classical in
  if hx : (K.sc n).g.hom x = 0 then
    (K.homologyπ n).hom ((K.sc n).moduleCatCyclesIso.inv.hom ⟨x, hx⟩)
  else 0

/-- The singular `n`-chain `1 · s` of `X` given by a continuous map `s` from the standard
`n`-simplex to `X`: the generator, with coefficient `1`, of the summand of `S_n(X; R)` indexed by
the singular simplex `s`. -/
noncomputable def singularChainComplexB.ofSimplex (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (singularChainComplexB R X).X n :=
  (ModuleCat.Hom.hom (SSet.ιChainComplex (C := ModuleCat.{max u v} R)
    (R := ModuleCat.of R (ULift.{u} R)) (TopCat.toSSet.obj (TopCat.of X))
    ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm s))) (ULift.up 1)

/-- The restriction `A → A'` of a continuous map `f : X → Y` that maps `A` into `A'`, as a
continuous map between the subspaces. -/
def restrictPair (f : C(X, Y)) {A : Set X} {A' : Set Y} (hA : Set.MapsTo f A A') : C(A, A') :=
  ⟨hA.restrict f A A', f.continuous.restrict hA⟩

/-- The chain map `S_*(B; R) → S_*(A; R)` induced by the inclusion of a subset `B ⊆ A`. -/
noncomputable def inclusionChainMap (A B : Set X) (h : B ⊆ A) :
    singularChainComplexB R B ⟶ singularChainComplexB R A :=
  singularChainMap R (restrictPair (ContinuousMap.id X) (fun _ hx => h hx))

/-- The relative singular chain complex `S_*(A, B; R) = S_*(A; R) / S_*(B; R)` of a pair of
subsets `B ⊆ A` of a topological space: the cokernel of the chain map induced by the
inclusion. -/
noncomputable def relativeChainComplex (A B : Set X) (h : B ⊆ A) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  cokernel (inclusionChainMap R A B h)

/-- The `n`-th **relative singular homology** `H_n(A, B; R)` of a pair of subsets `B ⊆ A` of a
topological space `X`, with coefficients in a commutative ring `R`: the `n`-th homology of the
quotient complex `S_*(A; R) / S_*(B; R)` of singular chains of the subspace `A` modulo singular
chains of the subspace `B`. For `B` empty it is the singular homology of `A`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.14.
See more: Miller, Lectures on Algebraic Topology, Definitions 8.5–8.6; Lecture 20, before Proposition
20.11; Sossinsky, Topology-2; Anschütz, Lecture notes on étale cohomology
Convention: the pair is given by two subsets of one ambient space, with the subspace topologies; singular chains are those of Mathlib with coefficients in the ring itself. -/
noncomputable def relativeHomology (A B : Set X) (h : B ⊆ A) (n : ℕ) : ModuleCat.{max u v} R :=
  (relativeChainComplex R A B h).homology n

end AlgebraicTopology
