import Canon.Lemmas.Bordism.FundamentalClassMap
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.MixedLemmas.Duality.Closed
import Canon.FurtherTheorems.CohomologyFundamentalClass

/-!
# The generator of the top cohomology of a closed oriented manifold

## Main results

* `BordismB.ClosedOrientedManifold.existsUnique_isCohomologyFundamentalClass`: a connected closed
  oriented manifold of positive dimension has exactly one cohomology fundamental class.
* `BordismB.ClosedOrientedManifold.IsCohomologyFundamentalClass.existsUnique_eq_zsmul`: it
  generates the cohomology of top degree, which is infinite cyclic.
-/

namespace BordismB.ClosedOrientedManifold

open AlgebraicTopology CategoryTheory

variable {d : ℕ}

/-- The top homology of a connected closed oriented manifold of positive dimension consists of the
integral multiples of the fundamental class. -/
theorem exists_eq_zsmul_fundamentalClass (Y : ClosedOrientedManifold (d + 1))
    [ConnectedSpace Y.carrier] (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y.carrier)) :
    ∃ n : ℤ, h = n • Y.fundamentalClass := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ Y.carrier) (d + 1) h
  have hb := singularChainBoundary_eq_zero_of_isCycle x hx
  obtain ⟨n, w, hw⟩ := y.isFundamentalCycle.exists_boundary_eq_sub_zsmul hb
  refine ⟨n, ?_⟩
  have hn : singularChainBoundary Y.carrier (d + 1) (n • y.chain) = 0 := by
    rw [map_smul, y.boundary_chain_eq_zero, smul_zero]
  have h1 := (cycleClass_symm_eq_iff (singularChainLinearEquivFinsupp ℤ Y.carrier (d + 1) x)
    (n • y.chain) hb hn).2 ⟨w, hw⟩
  rw [LinearEquiv.symm_apply_apply] at h1
  refine h1.trans ?_
  refine (congrArg (cycleClass ℤ (singularChainComplexB ℤ Y.carrier) (d + 1))
    ((singularChainLinearEquivFinsupp ℤ Y.carrier (d + 1)).symm.map_smul n y.chain)).trans ?_
  refine (cycleClass_smul ℤ (d + 1) n _
    (isCycle_singularChainLinearEquivFinsupp_symm y.chain y.boundary_chain_eq_zero)).trans ?_
  exact (int_smul_eq_zsmul _ n _).trans
    (congrArg (n • ·) (Y.fundamentalClass_eq_cycleClass y.isFundamentalCycle).symm)

/-- Every connected closed oriented manifold of positive dimension has a cohomology
fundamental class. -/
theorem exists_isCohomologyFundamentalClass (Y : ClosedOrientedManifold (d + 1))
    [ConnectedSpace Y.carrier] : ∃ a, Y.IsCohomologyFundamentalClass a := by
  let f := zmultiplesHom (((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y.carrier)) Y.fundamentalClass
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun n hn => ?_, fun h => ?_⟩
    · rw [zmultiplesHom_apply] at hn
      by_contra hne
      refine Y.nsmul_fundamentalClass_ne_zero (Int.natAbs_ne_zero.2 hne) ?_
      rcases Int.natAbs_eq n with e | e <;> rw [e] at hn
      · rwa [natCast_zsmul] at hn
      · rwa [neg_zsmul, natCast_zsmul, neg_eq_zero] at hn
    · obtain ⟨n, hn⟩ := exists_eq_zsmul_fundamentalClass Y h
      exact ⟨n, hn.symm⟩
  let e := AddEquiv.ofBijective f hf
  obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq (X := Y.carrier) (k := d + 1)
    { toFun := e.symm
      map_add' := map_add e.symm
      map_smul' := fun n x =>
        (congrArg e.symm (int_smul_eq_zsmul _ n x)).trans (map_zsmul e.symm n x) }
  refine ⟨Submodule.Quotient.mk φ, (LinearMap.congr_fun hφ Y.fundamentalClass).trans ?_⟩
  exact e.symm_apply_eq.2 (one_zsmul _).symm

/-- **The cohomology fundamental class.**  A connected closed oriented manifold of positive
dimension has exactly one. -/
theorem existsUnique_isCohomologyFundamentalClass (Y : ClosedOrientedManifold (d + 1))
    [ConnectedSpace Y.carrier] : ∃! a, Y.IsCohomologyFundamentalClass a := by
  obtain ⟨a, ha⟩ := exists_isCohomologyFundamentalClass Y
  refine ⟨a, ha, fun b hb => sub_eq_zero.1 ?_⟩
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (b - a)
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  have h0 : Finsupp.linearCombination ℤ (φ : singularCochain Y.carrier ℤ (d + 1)) y.chain = 0 := by
    refine (Y.kronecker_mk_fundamentalClass φ y.isFundamentalCycle).symm.trans ?_
    refine (congrArg (fun c => singularCohomologyB.kronecker ℤ Y.carrier ℤ (d + 1) c
      Y.fundamentalClass) hφ).trans ?_
    rw [map_sub, LinearMap.sub_apply]
    exact sub_eq_zero.2 (hb.trans ha.symm)
  have : PathConnectedSpace Y.carrier := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y.carrier
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨f, -, hf⟩ := StableMappingClass.Moduli.exists_succBoundary_eq_of_isPathConnected
    (z := capChain 0 (d + 1) (d + 1) (φ : singularCochain Y.carrier ℤ (d + 1)) y.chain)
    isPathConnected_univ ((mem_singularChainsIn_iff _).2 fun _ _ _ => Set.mem_univ _)
    ((MixedLemmas.Duality.coefficientSum_capChain _ _).trans h0)
  obtain ⟨α, hα⟩ := MixedLemmas.Duality.exists_singularCoboundary_eq y.isFundamentalCycle
    (Nat.zero_add (d + 1)) (mem_singularCocycles.1 φ.2) hf
  rw [← hφ]
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨α, hα⟩

/-- **The generator.**  Every integral class of top degree is exactly one integral multiple of the
cohomology fundamental class. -/
theorem IsCohomologyFundamentalClass.existsUnique_eq_zsmul {Y : ClosedOrientedManifold (d + 1)}
    [ConnectedSpace Y.carrier] {a : singularCohomologyB ℤ Y.carrier ℤ (d + 1)}
    (ha : Y.IsCohomologyFundamentalClass a)
    (b : singularCohomologyB ℤ Y.carrier ℤ (d + 1)) : ∃! n : ℤ, b = n • a := by
  have h1 : singularCohomologyB.kronecker ℤ Y.carrier ℤ (d + 1) a Y.fundamentalClass = 1 := ha
  have hn (n : ℤ) :
      singularCohomologyB.kronecker ℤ Y.carrier ℤ (d + 1) (n • a) Y.fundamentalClass = n := by
    rw [map_zsmul, LinearMap.smul_apply, h1, smul_eq_mul, mul_one]
  refine ⟨singularCohomologyB.kronecker ℤ Y.carrier ℤ (d + 1) b Y.fundamentalClass, ?_,
    fun n h => (hn n).symm.trans (by rw [← h])⟩
  set n := singularCohomologyB.kronecker ℤ Y.carrier ℤ (d + 1) b Y.fundamentalClass with hdef
  have hb : Y.IsCohomologyFundamentalClass (b - n • a + a) := by
    refine (show singularCohomologyB.kronecker ℤ Y.carrier ℤ (d + 1) (b - n • a + a)
      Y.fundamentalClass = 1 from ?_)
    rw [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hn, h1, ← hdef, sub_self,
      zero_add]
  exact sub_eq_zero.1 (add_eq_right.1
    ((existsUnique_isCohomologyFundamentalClass Y).unique hb ha))

end BordismB.ClosedOrientedManifold
