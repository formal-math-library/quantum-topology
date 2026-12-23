import Canon.AlgebraicTopology.CellularChain
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Relative cellular homology of a CW pair

Let `C` be a CW complex in a space `X`, in the sense of Mathlib's `Topology.CWComplex`, and let
`A` be a subcomplex of `C` (`Topology.RelCWComplex.Subcomplex`): a closed union of open cells.
The subcomplex is a CW complex with the cells of `C` that lie in it, and its skeleta lie in the
skeleta of `C`, so the inclusion induces a map `C_n(A) → C_n(X)` of cellular chains in every
degree. Its image is the submodule of the chains of `A`; the differential of `C_*(X)` preserves
these submodules, and the quotients form the relative cellular chain complex
`C_*(X, A) = C_*(X) / C_*(A)`.

## Main definitions

* `Topology.CWComplex.Subcomplex.cellularChains R A n`: the chains of `A` among the cellular
  `n`-chains of `C`.
* `Topology.CWComplex.Subcomplex.relativeCellularChainComplex R A`: the quotient complex
  `C_*(X, A)`.
* `Topology.CWComplex.Subcomplex.relativeCellularHomology R A n`: its homology `H_n(X, A)`.
-/

open CategoryTheory AlgebraicTopology Topology.RelCWComplex

universe u v

namespace Topology.CWComplex.Subcomplex

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X]
  {C : Set X} [CWComplex C] (A : Subcomplex C)

/-- The skeleta of a subcomplex lie in the skeleta of the complex. -/
theorem skeletonLT_subset (n : ℕ∞) : (skeletonLT (A : Set X) n : Set X) ⊆ skeletonLT C n := by
  rw [RelCWComplex.coe_skeletonLT, RelCWComplex.coe_skeletonLT]
  refine Set.union_subset_union_right _ fun x hx => ?_
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨m, hm, j, hj⟩ := hx
  exact ⟨m, hm, j.1, hj⟩

/-- The identity of the ambient space carries the skeleta of a subcomplex, as the stages of the
filtration of its cellular chain complex, into those of the complex. -/
theorem mapsTo_id_liftedSkeletonLT (n : ℕ) :
    Set.MapsTo (ContinuousMap.id X) (liftedSkeletonLT (id : X → X) (A : Set X) n)
      (liftedSkeletonLT (id : X → X) C n) :=
  fun _ hx => skeletonLT_subset A (n : ℕ∞) hx

/-- The map `C_n(A) → C_n(X)` of cellular `n`-chains induced by the inclusion of a subcomplex `A`
of a CW complex: the map that the identity of the ambient space induces from
`H_n(A^n, A^(n-1))` to `H_n(X^n, X^(n-1))`. -/
noncomputable def cellularChainsInclusion (n : ℕ) :
    (cellularChainComplexB R (id : X → X) (A : Set X)).X n ⟶
      (cellularChainComplexB R (id : X → X) C).X n :=
  relativeHomology.map R (ContinuousMap.id X) _ _ (mapsTo_id_liftedSkeletonLT A (n + 1))
    (mapsTo_id_liftedSkeletonLT A n) n

/-- The maps `C_n(A) → C_n(X)` commute with the differentials of the cellular chain complexes of
the subcomplex and of the complex. -/
theorem d_comp_cellularChainsInclusion (n : ℕ) :
    (cellularChainComplexB R (id : X → X) (A : Set X)).d (n + 1) n ≫
        cellularChainsInclusion R A n =
      cellularChainsInclusion R A (n + 1) ≫
        (cellularChainComplexB R (id : X → X) C).d (n + 1) n := by
  have hA : (cellularChainComplexB R (id : X → X) (A : Set X)).d (n + 1) n =
      cellularDifferential R (id : X → X) (A : Set X) n := ChainComplex.of_d _ _ n
  have hC : (cellularChainComplexB R (id : X → X) C).d (n + 1) n =
      cellularDifferential R (id : X → X) C n := ChainComplex.of_d _ _ n
  have h1 := relativeHomology.boundary_naturality R (ContinuousMap.id X)
    (liftedSkeletonLT_subset_succ (id : X → X) (A : Set X) (n + 1))
    (liftedSkeletonLT_subset_succ (id : X → X) C (n + 1))
    (mapsTo_id_liftedSkeletonLT A (n + 2)) (mapsTo_id_liftedSkeletonLT A (n + 1)) n
  have h2 := relativeHomology.fromAbsolute_naturality R (ContinuousMap.id X)
    (liftedSkeletonLT_subset_succ (id : X → X) (A : Set X) n)
    (liftedSkeletonLT_subset_succ (id : X → X) C n)
    (mapsTo_id_liftedSkeletonLT A (n + 1)) (mapsTo_id_liftedSkeletonLT A n) n
  rw [hA, hC]
  exact ((Category.assoc _ _ _).trans ((congrArg (fun f => _ ≫ f) h2).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ _) h1).trans
      (Category.assoc _ _ _)))))

/-- The cellular `n`-chains of a subcomplex `A` of a CW complex, as a submodule `C_n(A)` of the
module `C_n(X)` of cellular `n`-chains of the complex: the image of the map induced by the
inclusion. -/
noncomputable def cellularChains (n : ℕ) :
    Submodule R ((cellularChainComplexB R (id : X → X) C).X n) :=
  LinearMap.range (cellularChainsInclusion R A n).hom

/-- The differential of the cellular chain complex sends the chains of a subcomplex to chains of
the subcomplex. -/
theorem cellularChains_le_comap (n : ℕ) :
    cellularChains R A (n + 1) ≤ (cellularChains R A n).comap
      ((cellularChainComplexB R (id : X → X) C).d (n + 1) n).hom := by
  rintro _ ⟨y, rfl⟩
  exact ⟨((cellularChainComplexB R (id : X → X) (A : Set X)).d (n + 1) n).hom y,
    congrArg (fun f => f.hom y) (d_comp_cellularChainsInclusion R A n)⟩

/-- The differential `C_(n+1)(X) / C_(n+1)(A) → C_n(X) / C_n(A)` induced by the differential of
the cellular chain complex of `X`. -/
noncomputable def relativeCellularDifferential (n : ℕ) :
    ModuleCat.of R ((cellularChainComplexB R (id : X → X) C).X (n + 1) ⧸
        cellularChains R A (n + 1)) ⟶
      ModuleCat.of R ((cellularChainComplexB R (id : X → X) C).X n ⧸ cellularChains R A n) :=
  ModuleCat.ofHom ((cellularChains R A (n + 1)).mapQ (cellularChains R A n)
    ((cellularChainComplexB R (id : X → X) C).d (n + 1) n).hom (cellularChains_le_comap R A n))

/-- Two consecutive relative cellular differentials compose to zero. -/
theorem relativeCellularDifferential_comp (n : ℕ) :
    relativeCellularDifferential R A (n + 1) ≫ relativeCellularDifferential R A n = 0 := by
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
  have h := congrArg (fun f => f.hom x)
    ((cellularChainComplexB R (id : X → X) C).d_comp_d (n + 1 + 1) (n + 1) n)
  exact (congrArg (Submodule.Quotient.mk (p := cellularChains R A n)) h).trans
    (Submodule.Quotient.mk_zero _)

/-- The **relative cellular chain complex** `C_*(X, A) = C_*(X) / C_*(A)` of a CW complex `X`
and a subcomplex `A`, over a commutative ring `R`. Its module of `n`-chains is the quotient of
the cellular `n`-chains `C_n(X) = H_n(X^n, X^(n-1); R)` of the complex by the chains of the
subcomplex, the image of `C_n(A) → C_n(X)`, and its differential is induced by the cellular
differential of `X`. -/
noncomputable def relativeCellularChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of
    (fun n => ModuleCat.of R
      ((cellularChainComplexB R (id : X → X) C).X n ⧸ cellularChains R A n))
    (relativeCellularDifferential R A) (relativeCellularDifferential_comp R A)

/-- The **relative homology** `H_n(X, A)` of a CW complex `X` and a subcomplex `A`, with
coefficients in a commutative ring `R`: the `n`-th homology of the relative cellular chain
complex `C_*(X, A) = C_*(X) / C_*(A)`, the quotient of the cellular chain complex of `X` by the
cellular chain complex of `A`. Here a CW complex is one in the sense of Mathlib, a subset `C` of
a Hausdorff space with characteristic maps, and a subcomplex is a closed union of open cells
(`Topology.RelCWComplex.Subcomplex`), with the cells of `C` that lie in it.

See more: standard textbooks

Convention: coefficients in any commutative ring `R`; the source's integral homology is `R = ℤ`. -/
noncomputable def relativeCellularHomology (n : ℕ) : ModuleCat.{max u v} R :=
  (relativeCellularChainComplex R A).homology n

end Topology.CWComplex.Subcomplex
