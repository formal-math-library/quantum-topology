/-
The chain map of twisted cellular chain complexes for two filtrations of a covering space.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.FilteredMap
import Canon.Lemmas.Algebra.ExtendScalars

/-!
# Twisted cellular chain complexes of two filtrations

A space `E` that covers two CW complexes `X` and `Y` by the same group action, in such a way
that the preimages of the skeleta of `X` lie in the preimages of the skeleta of `Y` (as for a
CW complex and a subdivision of it), has two twisted cellular chain complexes; the identity of
`E` induces a chain map between them.

## Main definitions

* `Topology.CWComplex.twistedFilteredMap`: the chain map, with its value on the vectors `1 ⊗ y`.
* `Topology.CWComplex.twistedCellularChainComplex_d_mk`: the differential on the vectors
  `1 ⊗ y`.
-/

open CategoryTheory AlgebraicTopology Set Metric

universe u v w

namespace Topology.CWComplex

variable {E X Y : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]
  {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E] {p : E → X} {p' : E → Y}
  {F : Type v} [Field F]

/-- The chain map `F ⊗_φ C_*(E) → F ⊗_φ C_*(E)` between the twisted cellular chain complexes of
a space `E` with two regular coverings `p : E → X` and `p' : E → Y` of CW complexes by the same
action of `G`, when the preimages of the skeleta of `X` lie in the preimages of the skeleta of
`Y`: it is induced by the identity of `E`. -/
noncomputable def twistedFilteredMap (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G) (φ : MonoidAlgebra ℤ G →+* F)
    (hθ : ∀ n, MapsTo (ContinuousMap.id E) (RelCWComplex.liftedSkeletonLT p (univ : Set X) n)
      (RelCWComplex.liftedSkeletonLT p' (univ : Set Y) n)) :
    twistedCellularChainComplex hp φ ⟶ twistedCellularChainComplex hp' φ :=
  ((ExtendScalars.functor φ).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (RelCWComplex.equivariantFilteredChainComplexMap ℤ (univ : Set X) (univ : Set Y) G
      (fun g _ => hp.map_smul g) (fun g _ => hp'.map_smul g) (ContinuousMap.id E) hθ
      (fun _ _ => rfl))

/-- The chain map of two filtrations sends `1 ⊗ y` to `1 ⊗ y`, read in the second filtration. -/
theorem twistedFilteredMap_mk (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G) (φ : MonoidAlgebra ℤ G →+* F)
    (hθ : ∀ n, MapsTo (ContinuousMap.id E) (RelCWComplex.liftedSkeletonLT p (univ : Set X) n)
      (RelCWComplex.liftedSkeletonLT p' (univ : Set Y) n)) (n : ℕ)
    (y : (RelCWComplex.equivariantCellularComplex ℤ (univ : Set X) G
        fun g _ => hp.map_smul g).X n) :
    ((twistedFilteredMap hp hp' φ hθ).f n).hom (ExtendScalars.mk φ y) =
      ExtendScalars.mk φ ((RelCWComplex.equivariantFilteredChainMap ℤ (univ : Set X)
        (univ : Set Y) G (fun g _ => hp.map_smul g) (fun g _ => hp'.map_smul g)
        (ContinuousMap.id E) hθ (fun _ _ => rfl) n).hom y) :=
  ExtendScalars.map_mk φ _ y

/-- The differential of the twisted cellular chain complex sends `1 ⊗ y` to `1 ⊗ ∂y`. -/
theorem twistedCellularChainComplex_d_mk (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (n : ℕ)
    (y : (RelCWComplex.equivariantCellularComplex ℤ (univ : Set X) G
        fun g _ => hp.map_smul g).X (n + 1)) :
    ((twistedCellularChainComplex hp φ).d (n + 1) n).hom (ExtendScalars.mk φ y) =
      ExtendScalars.mk φ (((RelCWComplex.equivariantCellularComplex ℤ (univ : Set X) G
        fun g _ => hp.map_smul g).d (n + 1) n).hom y) :=
  ExtendScalars.map_mk φ _ y

end Topology.CWComplex
