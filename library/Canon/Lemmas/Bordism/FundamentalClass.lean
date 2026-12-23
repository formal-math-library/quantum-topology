/-
The fundamental class of a closed oriented manifold is the class of every fundamental cycle.
-/
import Canon.Bordism.DisjointUnion
import Canon.Bordism.FundamentalClass
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Bordism.FundamentalCycleExists
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.Triangulation.FundamentalCycleClass
import Canon.Lemmas.Triangulation.OrientationCycle

/-!
# The fundamental class of a closed oriented manifold: lemmas

The fundamental class of a closed oriented manifold as the class of any of its fundamental
cycles, and what follows from this.

## Main results

* `BordismB.ClosedOrientedManifold.fundamentalClass_eq_cycleClass`: the fundamental class is the
  class of every fundamental cycle.
* `BordismB.ClosedOrientedManifold.cycleClass_eq_fundamentalClass_iff`: the cycles whose class
  is the fundamental class are the fundamental cycles.
* `BordismB.ClosedOrientedManifold.fundamentalClass_eq_iff`: an oriented triangulation has the
  fundamental class of the manifold exactly when its chain is a fundamental cycle.
* `BordismB.ClosedOrientedManifold.fundamentalClass_reverse`,
  `BordismB.ClosedOrientedManifold.fundamentalClass_sum`,
  `BordismB.ClosedOrientedManifold.homologyMap_fundamentalClass`: the fundamental class under
  reversal of the orientation, disjoint union and orientation-preserving diffeomorphisms.
* `BordismB.ClosedOrientedManifold.kronecker_mk_fundamentalClass`: the Kronecker pairing with the
  fundamental class is the value of a cocycle on any fundamental cycle.
* `BordismB.homologyMap_inEnd_fundamentalClass`: the fundamental classes of the two ends of a
  bordism have the same image in the homology of the bordism.
-/

universe u w

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ}

/-- **The fundamental class is the class of every fundamental cycle.** -/
theorem ClosedOrientedManifold.fundamentalClass_eq_cycleClass (Y : ClosedOrientedManifold m)
    {z : singularChain Y.carrier m} (hz : Manifold.IsFundamentalCycle Y.orientation z) :
    @Eq ((singularChainComplexB ℤ Y.carrier).homology m) Y.fundamentalClass
      (cycleClass ℤ (singularChainComplexB ℤ Y.carrier) m
        ((singularChainLinearEquivFinsupp ℤ Y.carrier m).symm z)) := by
  have h0 : @Eq ((singularChainComplexB ℤ Y.carrier).homology m) Y.fundamentalClass
      (cycleClass ℤ (singularChainComplexB ℤ Y.carrier) m
        ((singularChainLinearEquivFinsupp ℤ Y.carrier m).symm
          (FundamentalCycle.nonempty Y).some.chain)) :=
    liftCycles_singularChainHom_homologyπ _ _
  rw [h0, cycleClass_symm_eq_iff _ _ (FundamentalCycle.nonempty Y).some.boundary_chain_eq_zero
    (Manifold.IsFundamentalCycle.boundary_eq_zero hz)]
  exact Manifold.IsFundamentalCycle.exists_boundary_eq_sub hz
    (FundamentalCycle.nonempty Y).some.isFundamentalCycle

/-- **The cycles that represent the fundamental class are the fundamental cycles.** -/
theorem ClosedOrientedManifold.cycleClass_eq_fundamentalClass_iff (Y : ClosedOrientedManifold m)
    {z : singularChain Y.carrier m} (hz : singularChainBoundary Y.carrier m z = 0) :
    @Eq ((singularChainComplexB ℤ Y.carrier).homology m)
        (cycleClass ℤ (singularChainComplexB ℤ Y.carrier) m
          ((singularChainLinearEquivFinsupp ℤ Y.carrier m).symm z)) Y.fundamentalClass ↔
      Manifold.IsFundamentalCycle Y.orientation z := by
  constructor
  · intro h
    obtain ⟨y⟩ := FundamentalCycle.nonempty Y
    rw [Y.fundamentalClass_eq_cycleClass y.isFundamentalCycle,
      cycleClass_symm_eq_iff _ _ hz y.boundary_chain_eq_zero] at h
    obtain ⟨a, ha⟩ := h
    have h1 := y.isFundamentalCycle.add_singularChainBoundary a (b := z - y.chain) ha.symm
    rwa [add_sub_cancel] at h1
  · intro h
    exact (Y.fundamentalClass_eq_cycleClass h).symm

/-- **The fundamental class of an oriented triangulation of a closed oriented manifold is the
fundamental class of the manifold** exactly when the chain of the oriented triangulation is a
fundamental cycle of the manifold. -/
theorem ClosedOrientedManifold.fundamentalClass_eq_iff (Y : ClosedOrientedManifold m)
    {T : TriangulationB Y.carrier} (o : T.Orientation m) :
    T.fundamentalClass o = Y.fundamentalClass ↔
      Manifold.IsFundamentalCycle Y.orientation o.singularChain := by
  rw [← Y.cycleClass_eq_fundamentalClass_iff o.singularChainBoundary_singularChain,
    ← o.singularChainLinearEquivFinsupp_finsum, LinearEquiv.symm_apply_apply,
    ← TriangulationB.fundamentalClass_eq_cycleClass]
  exact Iff.rfl

/-- **Reversing the orientation changes the sign of the fundamental class.** -/
theorem ClosedOrientedManifold.fundamentalClass_reverse (Y : ClosedOrientedManifold m) :
    @Eq ((singularChainComplexB ℤ Y.carrier).homology m) Y.reverse.fundamentalClass
      (-Y.fundamentalClass) := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  have hneg : Manifold.IsFundamentalCycle Y.reverse.orientation (-y.chain) :=
    Manifold.IsFundamentalCycle.neg y.isFundamentalCycle
  have h1 : @Eq ((singularChainComplexB ℤ Y.carrier).homology m) Y.reverse.fundamentalClass
      (cycleClass ℤ (singularChainComplexB ℤ Y.carrier) m
        ((singularChainLinearEquivFinsupp ℤ Y.carrier m).symm (-y.chain))) :=
    Y.reverse.fundamentalClass_eq_cycleClass hneg
  have h2 := Y.fundamentalClass_eq_cycleClass y.isFundamentalCycle
  rw [h1, h2, map_neg]
  exact cycleClass_neg ℤ m _
    (isCycle_singularChainLinearEquivFinsupp_symm y.chain y.boundary_chain_eq_zero)

/-- **The fundamental class of a disjoint union** is the sum of the images of the fundamental
classes of the two manifolds. -/
theorem ClosedOrientedManifold.fundamentalClass_sum (Y Y' : ClosedOrientedManifold m) :
    @Eq ((singularChainComplexB ℤ (Y.carrier ⊕ Y'.carrier)).homology m)
      (Y.sum Y').fundamentalClass
      ((HomologicalComplex.homologyMap (singularChainMap ℤ
          (ContinuousMap.sumInl : C(Y.carrier, Y.carrier ⊕ Y'.carrier))) m).hom
          Y.fundamentalClass +
        (HomologicalComplex.homologyMap (singularChainMap ℤ
          (ContinuousMap.sumInr : C(Y'.carrier, Y.carrier ⊕ Y'.carrier))) m).hom
          Y'.fundamentalClass) := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  obtain ⟨y'⟩ := FundamentalCycle.nonempty Y'
  have hsum : Manifold.IsFundamentalCycle (Y.sum Y').orientation
      (singularChainPush m (ContinuousMap.sumInl : C(Y.carrier, Y.carrier ⊕ Y'.carrier)) y.chain +
        singularChainPush m (ContinuousMap.sumInr : C(Y'.carrier, Y.carrier ⊕ Y'.carrier))
          y'.chain) :=
    Manifold.IsFundamentalCycle.sum y.isFundamentalCycle y'.isFundamentalCycle
  have h1 : singularChainBoundary (Y.carrier ⊕ Y'.carrier) m
      (singularChainPush m (ContinuousMap.sumInl : C(Y.carrier, Y.carrier ⊕ Y'.carrier))
        y.chain) = 0 := by
    rw [singularChainBoundary_singularChainPush, y.boundary_chain_eq_zero, map_zero]
  have h2 : singularChainBoundary (Y.carrier ⊕ Y'.carrier) m
      (singularChainPush m (ContinuousMap.sumInr : C(Y'.carrier, Y.carrier ⊕ Y'.carrier))
        y'.chain) = 0 := by
    rw [singularChainBoundary_singularChainPush, y'.boundary_chain_eq_zero, map_zero]
  have h3 : @Eq ((singularChainComplexB ℤ (Y.carrier ⊕ Y'.carrier)).homology m)
      (Y.sum Y').fundamentalClass
      (cycleClass ℤ (singularChainComplexB ℤ (Y.carrier ⊕ Y'.carrier)) m
        ((singularChainLinearEquivFinsupp ℤ (Y.carrier ⊕ Y'.carrier) m).symm
          (singularChainPush m (ContinuousMap.sumInl : C(Y.carrier, Y.carrier ⊕ Y'.carrier))
              y.chain +
            singularChainPush m (ContinuousMap.sumInr : C(Y'.carrier, Y.carrier ⊕ Y'.carrier))
              y'.chain))) :=
    (Y.sum Y').fundamentalClass_eq_cycleClass hsum
  rw [h3, Y.fundamentalClass_eq_cycleClass y.isFundamentalCycle,
    Y'.fundamentalClass_eq_cycleClass y'.isFundamentalCycle,
    homologyMap_cycleClass_symm _ _ y.boundary_chain_eq_zero,
    homologyMap_cycleClass_symm _ _ y'.boundary_chain_eq_zero, map_add]
  exact cycleClass_add ℤ m _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ h1)
    (isCycle_singularChainLinearEquivFinsupp_symm _ h2)

/-- **An orientation-preserving diffeomorphism carries the fundamental class to the fundamental
class.** -/
theorem ClosedOrientedManifold.homologyMap_fundamentalClass {Y Y' : ClosedOrientedManifold m}
    (ψ : Y.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y'.carrier) (hψ : Y.orientation.Preserves Y'.orientation ψ) :
    @Eq ((singularChainComplexB ℤ Y'.carrier).homology m)
      ((HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨ψ, ψ.continuous⟩ : C(Y.carrier, Y'.carrier))) m).hom Y.fundamentalClass)
      Y'.fundamentalClass := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  rw [Y.fundamentalClass_eq_cycleClass y.isFundamentalCycle,
    homologyMap_cycleClass_symm _ _ y.boundary_chain_eq_zero]
  exact (Y'.fundamentalClass_eq_cycleClass
    (y.isFundamentalCycle.push_diffeomorph ψ hψ)).symm

/-- **The Kronecker pairing with the fundamental class** is the value of a representing cocycle
on any fundamental cycle. -/
theorem ClosedOrientedManifold.kronecker_mk_fundamentalClass (Y : ClosedOrientedManifold m)
    {A : Type w} [AddCommGroup A] (φ : singularCocyclesB ℤ Y.carrier A m)
    {z : singularChain Y.carrier m} (hz : Manifold.IsFundamentalCycle Y.orientation z) :
    singularCohomologyB.kronecker ℤ Y.carrier A m (Submodule.Quotient.mk φ) Y.fundamentalClass =
      Finsupp.linearCombination ℤ (φ : singularCochain Y.carrier A m) z := by
  have h := Y.fundamentalClass_eq_cycleClass hz
  exact (congrArg (singularCohomologyB.kronecker ℤ Y.carrier A m (Submodule.Quotient.mk φ)) h).trans
    (kronecker_mk_cycleClass_symm φ z (Manifold.IsFundamentalCycle.boundary_eq_zero hz))

/-- **The two ends of a bordism have the same fundamental class in the bordism**: the images of
the fundamental classes of the incoming and of the outgoing end in the homology of the bordism
agree, since the boundary of a fundamental cycle of the bordism is a fundamental cycle of the
outgoing end minus one of the incoming end. -/
theorem homologyMap_inEnd_fundamentalClass {S S' : ClosedOrientedManifold m} (W : BordismB S S') :
    (HomologicalComplex.homologyMap (singularChainMap ℤ W.inEnd) m).hom S.fundamentalClass =
      (HomologicalComplex.homologyMap (singularChainMap ℤ W.outEnd) m).hom S'.fundamentalClass := by
  obtain ⟨w, hw⟩ := W.exists_isFundamentalCycle
  obtain ⟨y, y', hy, hy', hb⟩ := W.exists_isFundamentalCycle_ends hw
  have h1 : singularChainBoundary W.carrier m (singularChainPush m W.inEnd y) = 0 := by
    rw [singularChainBoundary_singularChainPush,
      Manifold.IsFundamentalCycle.boundary_eq_zero hy, map_zero]
  have h2 : singularChainBoundary W.carrier m (singularChainPush m W.outEnd y') = 0 := by
    rw [singularChainBoundary_singularChainPush,
      Manifold.IsFundamentalCycle.boundary_eq_zero hy', map_zero]
  rw [S.fundamentalClass_eq_cycleClass hy, S'.fundamentalClass_eq_cycleClass hy',
    homologyMap_cycleClass_symm _ _ (Manifold.IsFundamentalCycle.boundary_eq_zero hy),
    homologyMap_cycleClass_symm _ _ (Manifold.IsFundamentalCycle.boundary_eq_zero hy')]
  refine (cycleClass_symm_eq_iff _ _ h1 h2).2 ⟨-w, ?_⟩
  rw [map_neg, hb, neg_sub]

end BordismB
