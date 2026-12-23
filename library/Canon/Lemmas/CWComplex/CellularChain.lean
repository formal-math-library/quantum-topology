import Canon.AlgebraicTopology.CellularChain
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.Topology.SimplexToClosedBall

/-!
# Computations in cellular chain complexes

Rules for computing with the cellular chain complex
`Topology.RelCWComplex.cellularChainComplexB R p C` of a space `E` over a CW complex and with the
classes `Topology.RelCWComplex.cellClass` of lifted cells:

* the class of a `0`-cell is the image of the class of its point;
* the differential of the class of a `1`-cell is the class of its end point minus the class of
  its starting point;
* a group acting on `E` over the CW complex sends the class of a lifted cell to the class of
  the translated cell.
-/

open CategoryTheory Limits AlgebraicTopology

universe u u' v w

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R] {E : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace X] [T2Space X] (p : E → X) (C : Set X) {D : Set X} [RelCWComplex C D]

/-- The differential of the cellular chain complex from degree `n + 1` to degree `n` is the
cellular differential. -/
theorem cellularChainComplex_dB (n : ℕ) :
    (cellularChainComplexB R p C).d (n + 1) n = cellularDifferential R p C n :=
  ChainComplex.of_d _ _ n

/-- The class of a `0`-cell, a point `e` of `E` over the `0`-skeleton, is the image in
`C_0 = H_0(p⁻¹ X^0, p⁻¹ X^(-1))` of the class of the point in `H_0(p⁻¹ X^0)`. -/
theorem cellClass_zero_const (e : E) (he : e ∈ liftedSkeletonLT p C 1) :
    cellClass R p C 0 (ContinuousMap.const _ e) =
      (relativeHomology.fromAbsolute R (liftedSkeletonLT p C 1) (liftedSkeletonLT p C 0)
        (liftedSkeletonLT_subset_succ p C 0) 0).hom
        (cycleClass R (singularChainComplexB R (liftedSkeletonLT p C 1)) 0
          (singularChainComplexB.ofSimplex R 0
            (ContinuousMap.const _ (⟨e, he⟩ : liftedSkeletonLT p C 1)))) := by
  rw [relativeHomology.fromAbsolute_cycleClass R _ _ _ 0 _ (isCycle_zero R _)]
  exact relativeHomology.ofSimplex_of_mem R _ _ _ 0 (ContinuousMap.const _ e) (fun _ => he)

/-- The differential of the class of a `1`-cell: for a map `f` from the interval `[-1, 1]` to
`E` over the `1`-skeleton whose end points lie over the `0`-skeleton, the cellular differential
sends the class of `f` to the class of the end point `f(1)` minus the class of the starting
point `f(-1)`; the two end points are the images of the vertices `1` and `0` of the standard
`1`-simplex under the radial parametrisation. -/
theorem cellularChainComplex_d_cellClass_one (f : C(Metric.closedBall (0 : Fin 1 → ℝ) 1, E))
    (hf : ∀ v, f v ∈ liftedSkeletonLT p C 2)
    (h₀ : f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)) ∈ liftedSkeletonLT p C 1)
    (h₁ : f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)) ∈ liftedSkeletonLT p C 1) :
    ((cellularChainComplexB R p C).d 1 0).hom (cellClass R p C 1 f) =
      cellClass R p C 0
          (ContinuousMap.const _ (f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 1)))) -
        cellClass R p C 0
          (ContinuousMap.const _ (f (stdSimplex.toClosedBall 1 (stdSimplex.vertex 0)))) := by
  have hb := relativeHomology.boundary_ofSimplex_one R (liftedSkeletonLT p C 2)
    (liftedSkeletonLT p C 1) (liftedSkeletonLT_subset_succ p C 1)
    (f.comp (stdSimplex.toClosedBall 1)) (fun x => hf _) h₀ h₁
  have hd : (cellularChainComplexB R p C).d 1 0 = cellularDifferential R p C 0 :=
    cellularChainComplex_dB R p C 0
  refine (congrArg (fun φ => φ.hom (cellClass R p C 1 f)) hd).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· - ·) (cellClass_zero_const R p C _ h₁).symm
    (cellClass_zero_const R p C _ h₀).symm)
  exact (congrArg (relativeHomology.fromAbsolute R (liftedSkeletonLT p C 1)
    (liftedSkeletonLT p C 0) (liftedSkeletonLT_subset_succ p C 0) 0).hom hb).trans
    ((relativeHomology.fromAbsolute R (liftedSkeletonLT p C 1)
      (liftedSkeletonLT p C 0) (liftedSkeletonLT_subset_succ p C 0) 0).hom.map_sub _ _)

section Equivariant

variable (G : Type w) [Group G] [MulAction G E] [ContinuousConstSMul G E] {p}

omit [TopologicalSpace E] [ContinuousConstSMul G E] in
/-- A point lies over a skeleton exactly when its translate by a group element does. -/
theorem smul_mem_liftedSkeletonLT_iff (hp : ∀ (g : G) (e : E), p (g • e) = p e) (g : G) (n : ℕ)
    (e : E) : g • e ∈ liftedSkeletonLT p C n ↔ e ∈ liftedSkeletonLT p C n := by
  unfold liftedSkeletonLT
  rw [Set.mem_preimage, Set.mem_preimage, hp]

/-- The action of a group element on cellular chains sends the class of a lifted cell `f` to
the class of the translated cell `g • f`. -/
theorem deckRepresentation_cellClass (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) (g : G)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    deckRepresentation R C G hp n g (cellClass R p C n f) =
      cellClass R p C n ((smulMap G g).comp f) := by
  have hsub := liftedSkeletonLT_subset_succ p C n
  have hA := mapsTo_smul_liftedSkeletonLT C G hp g (n + 1)
  have hB := mapsTo_smul_liftedSkeletonLT C G hp g n
  have hA' := mapsTo_smul_liftedSkeletonLT C G hp g⁻¹ (n + 1)
  have hB' := mapsTo_smul_liftedSkeletonLT C G hp g⁻¹ n
  change (relativeHomology.map R (smulMap G g) hsub hsub hA hB n).hom
      (relativeHomology.ofSimplex R _ _ hsub n (f.comp (stdSimplex.toClosedBall n))) =
    relativeHomology.ofSimplex R _ _ hsub n
      (((smulMap G g).comp f).comp (stdSimplex.toClosedBall n))
  by_cases hs : ∀ x, (f.comp (stdSimplex.toClosedBall n)) x ∈ liftedSkeletonLT p C (n + 1)
  · have hs' : ∀ x, (((smulMap G g).comp f).comp (stdSimplex.toClosedBall n)) x ∈
        liftedSkeletonLT p C (n + 1) := fun x => hA (hs x)
    by_cases hc : IsCycle R (relativeChainComplex R _ _ hsub) n
        (((toRelativeChainComplex R _ _ hsub).f n).hom
          (singularChainComplexB.ofSimplex R n (corestrict _ _ hs)))
    · exact relativeHomology.map_ofSimplex R hsub n (smulMap G g) hsub hA hB _ hs hc
    · have hL : relativeHomology.ofSimplex R _ _ hsub n (f.comp (stdSimplex.toClosedBall n)) = 0 :=
        (relativeHomology.ofSimplex_of_mem R _ _ hsub n _ hs).trans
          (cycleClass_of_not_isCycle R n _ hc)
      refine ((congrArg (relativeHomology.map R (smulMap G g) hsub hsub hA hB n).hom hL).trans
        (relativeHomology.map R (smulMap G g) hsub hsub hA hB n).hom.map_zero).trans ?_
      refine Eq.symm ((relativeHomology.ofSimplex_of_mem R _ _ hsub n _ hs').trans
        (cycleClass_of_not_isCycle R n _ fun hc' => hc ?_))
      have h1 := isCycle_map R (relativeChainMap R (smulMap G g⁻¹) hsub hsub hA' hB') n _ hc'
      have h2 := congrArg (fun φ => (φ.f n).hom
        (singularChainComplexB.ofSimplex R n (corestrict _ _ hs')))
        (toRelativeChainComplex_relativeChainMap R (smulMap G g⁻¹) hsub hsub hA' hB')
      have h3 : ((singularChainMap R (restrictPair (smulMap G g⁻¹) hA')).f n).hom
          (singularChainComplexB.ofSimplex R n (corestrict _ _ hs')) =
          singularChainComplexB.ofSimplex R n (corestrict _ _ hs) := by
        rw [singularChainComplexB.map_ofSimplex]
        congr 1
        ext x
        exact inv_smul_smul g _
      have h4 : ((relativeChainMap R (smulMap G g⁻¹) hsub hsub hA' hB').f n).hom
          (((toRelativeChainComplex R _ _ hsub).f n).hom
            (singularChainComplexB.ofSimplex R n (corestrict _ _ hs'))) =
          ((toRelativeChainComplex R _ _ hsub).f n).hom
            (singularChainComplexB.ofSimplex R n (corestrict _ _ hs)) :=
        h2.trans (congrArg ((toRelativeChainComplex R _ _ hsub).f n).hom h3)
      rw [← h4]
      exact h1
  · have hs' : ¬ ∀ x, (((smulMap G g).comp f).comp (stdSimplex.toClosedBall n)) x ∈
        liftedSkeletonLT p C (n + 1) := fun h' =>
      hs fun x => (smul_mem_liftedSkeletonLT_iff C G hp g (n + 1) _).1 (h' x)
    have hL : relativeHomology.ofSimplex R _ _ hsub n (f.comp (stdSimplex.toClosedBall n)) = 0 :=
      relativeHomology.ofSimplex_of_not_mem R _ _ hsub n _ hs
    exact ((congrArg (relativeHomology.map R (smulMap G g) hsub hsub hA hB n).hom hL).trans
      (relativeHomology.map R (smulMap G g) hsub hsub hA hB n).hom.map_zero).trans
      (relativeHomology.ofSimplex_of_not_mem R _ _ hsub n _ hs').symm

/-- In the equivariant cellular chain complex, the group element `g` of the group algebra
multiplies the class of a lifted cell `f` into the class of the translated cell `g • f`. -/
theorem of_smul_equivariantCellClass (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) (g : G)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    (MonoidAlgebra.of R G g • equivariantCellClass R C G hp n f :
        (deckRepresentation R C G hp n).asModule) =
      equivariantCellClass R C G hp n ((smulMap G g).comp f) := by
  unfold equivariantCellClass
  rw [← deckRepresentation_cellClass R C G hp n g f]
  exact ((deckRepresentation R C G hp n).asModuleEquiv_symm_map_rho g _).symm

end Equivariant

end Topology.RelCWComplex
