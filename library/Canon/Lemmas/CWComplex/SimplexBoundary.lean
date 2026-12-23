/-
The cellular differential of the class of a singular simplex.
-/
import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.SingularHomology.PairAdditivity

/-!
# The cellular differential of a singular simplex

Let `E` be a space over a CW complex, filtered by the preimages of the skeleta.  A singular
simplex `σ` of dimension `n + 1` that lies over the `(n + 1)`-skeleton, with faces over the
`n`-skeleton that are cycles modulo the preimage of the `(n - 1)`-skeleton, has a class in the
cellular chains of degree `n + 1`.  The cellular differential sends it to the alternating sum of
the classes of its faces (`Topology.RelCWComplex.cellularChainComplex_d_ofSimplex`).
-/

open CategoryTheory AlgebraicTopology

universe u u' v

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R] {E : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace X] [T2Space X] (p : E → X) (C : Set X) {D : Set X} [RelCWComplex C D]

/-- **The cellular differential of a singular simplex.**  Let `σ` be a singular simplex of
dimension `n + 1` over the `(n + 1)`-skeleton whose faces lie over the `n`-skeleton and are
cycles modulo the preimage of the `(n - 1)`-skeleton.  The cellular differential sends the class
of `σ` to the alternating sum of the classes of the faces of `σ`. -/
theorem cellularChainComplex_d_ofSimplex (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 2)), E))
    (hσ : ∀ x, σ x ∈ liftedSkeletonLT p C (n + 2))
    (hface : ∀ (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))),
      σ (stdFace i x) ∈ liftedSkeletonLT p C (n + 1))
    (hcycle : ∀ i : Fin (n + 2), IsCycle R
      (relativeChainComplex R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n)) n
      (((toRelativeChainComplex R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n)).f n).hom
          (singularChainComplexB.ofSimplex R n
            (corestrict (σ.comp (stdFace i)) (liftedSkeletonLT p C (n + 1)) (hface i))))) :
    ((cellularChainComplexB R p C).d (n + 1) n).hom
        (relativeHomology.ofSimplex R (liftedSkeletonLT p C (n + 2))
          (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT_subset_succ p C (n + 1)) (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        relativeHomology.ofSimplex R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
          (liftedSkeletonLT_subset_succ p C n) n (σ.comp (stdFace i)) := by
  have hd : (cellularChainComplexB R p C).d (n + 1) n = cellularDifferential R p C n :=
    cellularChainComplex_dB R p C n
  have hsum := inclusionChainMap_sum_faces R (liftedSkeletonLT p C (n + 2))
    (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT_subset_succ p C (n + 1)) n σ hσ hface
  have hcyc : IsCycle R (singularChainComplexB R (liftedSkeletonLT p C (n + 1))) n
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • singularChainComplexB.ofSimplex R n
        (corestrict (σ.comp (stdFace i)) (liftedSkeletonLT p C (n + 1)) (hface i))) :=
    isCycle_of_map_eq_d R (pairShortComplex_shortExact R _ _
      (liftedSkeletonLT_subset_succ p C (n + 1))) n _ _ hsum
  have hb := relativeHomology.boundary_ofSimplex R (liftedSkeletonLT p C (n + 2))
    (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT_subset_succ p C (n + 1)) n σ hσ hface
  refine (congrArg (fun φ => φ.hom (relativeHomology.ofSimplex R (liftedSkeletonLT p C (n + 2))
    (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT_subset_succ p C (n + 1)) (n + 1) σ))
    hd).trans ?_
  refine (congrArg (relativeHomology.fromAbsolute R (liftedSkeletonLT p C (n + 1))
    (liftedSkeletonLT p C n) (liftedSkeletonLT_subset_succ p C n) n).hom hb).trans ?_
  have hterm : ∀ i : Fin (n + 2), IsCycle R
      (relativeChainComplex R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n)) n
      (((toRelativeChainComplex R (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
        (liftedSkeletonLT_subset_succ p C n)).f n).hom
          ((-1 : ℤ) ^ (i : ℕ) • singularChainComplexB.ofSimplex R n
            (corestrict (σ.comp (stdFace i)) (liftedSkeletonLT p C (n + 1)) (hface i)))) := by
    intro i
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul R]
    exact (hcycle i).smul R n _
  rw [relativeHomology.fromAbsolute_cycleClass R _ _ _ n _ hcyc, map_sum,
    cycleClass_sum R n Finset.univ _ fun i _ => hterm i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [relativeHomology.ofSimplex_of_mem R _ _ _ n _ (hface i), map_zsmul,
    ← Int.cast_smul_eq_zsmul R, cycleClass_smul R n _ _ (hcycle i), Int.cast_smul_eq_zsmul]
  rfl

end Topology.RelCWComplex
