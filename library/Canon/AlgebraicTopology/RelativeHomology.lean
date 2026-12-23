import Canon.AlgebraicTopology.SingularChainComplex
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Topology.Category.TopCat.EpiMono

/-!
# The long exact sequence of relative singular homology

For a commutative ring `R` and subsets `B ⊆ A` of a topological space `X`, the relative singular
homology `H_n(A, B; R)` is the homology of the quotient of the singular chain complex of `A` by
that of `B`.  Singular chains are those of Mathlib, in the form
`AlgebraicTopology.singularChainComplexB R X` with coefficients in the `R`-module `R`, so
`H_n(A, ∅; R)` is Mathlib's singular homology of the subspace `A`.

The module `H_n(A, B; R)` itself, `AlgebraicTopology.relativeHomology R A B h n`, is defined in
`Canon.AlgebraicTopology.SingularChainComplex`; this file gives the maps between these modules.

## Main definitions

* `AlgebraicTopology.relativeHomology.map`: the map induced by a continuous map of pairs.
* `AlgebraicTopology.relativeHomology.fromAbsolute`: the map `H_n(A; R) → H_n(A, B; R)`.
* `AlgebraicTopology.relativeHomology.boundary`: the connecting map
  `H_{n+1}(A, B; R) → H_n(B; R)` of the long exact sequence of the pair.
* `AlgebraicTopology.relativeHomology.ofSimplex`: the class in `H_n(A, B; R)` of a singular
  `n`-simplex of `A` whose boundary is a chain of `B`.
-/

open CategoryTheory Limits Opposite Simplicial

universe u v w

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The quotient chain map `S_*(A; R) → S_*(A, B; R)` onto the relative singular chains. -/
noncomputable def toRelativeChainComplex (A B : Set X) (h : B ⊆ A) :
    singularChainComplexB R A ⟶ relativeChainComplex R A B h :=
  cokernel.π (inclusionChainMap R A B h)

/-- The chain map `S_*(A, B; R) → S_*(A', B'; R)` induced by a continuous map `f : X → Y` with
`f(A) ⊆ A'` and `f(B) ⊆ B'`. -/
noncomputable def relativeChainMap (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : B ⊆ A)
    (h' : B' ⊆ A') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') :
    relativeChainComplex R A B h ⟶ relativeChainComplex R A' B' h' :=
  cokernel.map (inclusionChainMap R A B h) (inclusionChainMap R A' B' h')
    (singularChainMap R (restrictPair f hB)) (singularChainMap R (restrictPair f hA))
    (by
      unfold inclusionChainMap
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

/-- The map `f_* : H_n(A, B; R) → H_n(A', B'; R)` induced on relative singular homology by a
continuous map of pairs: a continuous map `f : X → Y` with `f(A) ⊆ A'` and `f(B) ⊆ B'`. -/
noncomputable def relativeHomology.map (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : B ⊆ A)
    (h' : B' ⊆ A') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (n : ℕ) :
    relativeHomology R A B h n ⟶ relativeHomology R A' B' h' n :=
  HomologicalComplex.homologyMap (relativeChainMap R f h h' hA hB) n

/-- The map `H_n(A; R) → H_n(A, B; R)` from the singular homology of the subspace `A` to the
relative homology of the pair, induced by the quotient map of chain complexes. -/
noncomputable def relativeHomology.fromAbsolute (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    (singularChainComplexB R A).homology n ⟶ relativeHomology R A B h n :=
  HomologicalComplex.homologyMap (toRelativeChainComplex R A B h) n

/-- The short complex `S_*(B; R) → S_*(A; R) → S_*(A, B; R)` of chain complexes of a pair. -/
noncomputable def pairShortComplex (A B : Set X) (h : B ⊆ A) :
    ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (inclusionChainMap R A B h) (toRelativeChainComplex R A B h)
    (cokernel.condition _)

/-- The sequence `0 → S_*(B; R) → S_*(A; R) → S_*(A, B; R) → 0` is short exact. -/
theorem pairShortComplex_shortExact (A B : Set X) (h : B ⊆ A) :
    (pairShortComplex R A B h).ShortExact := by
  have h1 : Mono (TopCat.ofHom (restrictPair (ContinuousMap.id X)
      (fun _ hx => h hx : Set.MapsTo (ContinuousMap.id X) B A))) := by
    rw [TopCat.mono_iff_injective]
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : A => (z : X)) hxy)
  have h2 : Mono (pairShortComplex R A B h).f := by
    change Mono (inclusionChainMap R A B h)
    unfold inclusionChainMap
    exact Functor.map_mono _ _
  have h3 : Epi (pairShortComplex R A B h).g := by
    change Epi (cokernel.π (inclusionChainMap R A B h))
    infer_instance
  exact ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel _)

/-- The connecting map `∂ : H_{n+1}(A, B; R) → H_n(B; R)` of the long exact homology sequence
of a pair of subsets `B ⊆ A`: the class of a relative cycle is sent to the class of its
boundary, a cycle of `B`. -/
noncomputable def relativeHomology.boundary (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    relativeHomology R A B h (n + 1) ⟶ (singularChainComplexB R B).homology n :=
  (pairShortComplex_shortExact R A B h).δ (n + 1) n rfl

/-- The class in `H_n(A, B; R)` of a singular `n`-simplex: for a continuous map `s` from the
standard `n`-simplex to `X` with image in `A` and such that the boundary of the chain `1 · s`
vanishes modulo chains of `B` (for instance when every face of `s` lies in `B`), the relative
homology class of `1 · s`. For every other `s` the value is `0`. -/
noncomputable def relativeHomology.ofSimplex (A B : Set X) (h : B ⊆ A) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) : relativeHomology R A B h n :=
  open Classical in
  if hs : ∀ x, s x ∈ A then
    cycleClass R (relativeChainComplex R A B h) n
      (((toRelativeChainComplex R A B h).f n).hom
        (singularChainComplexB.ofSimplex R n ⟨fun x => ⟨s x, hs x⟩, s.continuous.subtype_mk hs⟩))
  else 0

end AlgebraicTopology
