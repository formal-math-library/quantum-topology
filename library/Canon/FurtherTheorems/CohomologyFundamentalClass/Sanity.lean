import Canon.FurtherTheorems.CohomologyFundamentalClass
import Canon.Bordism.FundamentalClass.Sanity
import Canon.Lemmas.Bordism.FundamentalClassMap
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.MixedLemmas.Duality.Closed

/-!
# Tests for the cohomology fundamental class

* Every connected closed oriented manifold of positive dimension has exactly one, and it generates
  the integral cohomology of top degree, which is infinite cyclic.
* On the torus `ℝ² / ℤ²` it is the cup product of the two winding classes, in the order of the
  orientation.
* Among the multiples `n [Y]^*` only `[Y]^*` itself is one; so `0`, `-[Y]^*` and `2 [Y]^*` are not.
* Reversing the orientation changes its sign, and an orientation-preserving diffeomorphism pulls it
  back to that of the other manifold.
-/

namespace BordismB.CohomologyFundamentalClassSanity

open AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

variable {d m : ℕ}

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

/-- **Existence.** Every connected closed oriented manifold of positive dimension has a cohomology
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

/-- **The values.** A cohomology fundamental class takes the value `n` on the class `n [Y]`. -/
theorem kronecker_zsmul_fundamentalClass {Y : ClosedOrientedManifold m} [ConnectedSpace Y.carrier]
    {a : singularCohomologyB ℤ Y.carrier ℤ m} (ha : Y.IsCohomologyFundamentalClass a) (n : ℤ) :
    singularCohomologyB.kronecker ℤ Y.carrier ℤ m a (n • Y.fundamentalClass) = n := by
  have h1 : singularCohomologyB.kronecker ℤ Y.carrier ℤ m a Y.fundamentalClass = 1 := ha
  rw [map_zsmul, h1, smul_eq_mul, mul_one]

/-- Two cohomology fundamental classes take the same value on every integral homology class. -/
theorem kronecker_eq_kronecker (Y : ClosedOrientedManifold (d + 1)) [ConnectedSpace Y.carrier]
    {a b : singularCohomologyB ℤ Y.carrier ℤ (d + 1)} (ha : Y.IsCohomologyFundamentalClass a)
    (hb : Y.IsCohomologyFundamentalClass b) :
    singularCohomologyB.kronecker ℤ Y.carrier ℤ (d + 1) a =
      singularCohomologyB.kronecker ℤ Y.carrier ℤ (d + 1) b := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨n, rfl⟩ := exists_eq_zsmul_fundamentalClass Y h
  rw [kronecker_zsmul_fundamentalClass ha, kronecker_zsmul_fundamentalClass hb]

/-- **Uniqueness in dimension one.** A connected closed oriented manifold of dimension one has
exactly one cohomology fundamental class. -/
theorem existsUnique_isCohomologyFundamentalClass_one (Y : ClosedOrientedManifold 1)
    [ConnectedSpace Y.carrier] : ∃! a, Y.IsCohomologyFundamentalClass a := by
  obtain ⟨a, ha⟩ := exists_isCohomologyFundamentalClass Y
  exact ⟨a, ha, fun b hb => singularCohomologyB.kronecker_one_injective ℤ Y.carrier ℤ
    (kronecker_eq_kronecker Y hb ha)⟩

/-- **Uniqueness.** A connected closed oriented manifold of positive dimension has exactly one
cohomology fundamental class. -/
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
    have h1 := LinearMap.congr_fun (kronecker_eq_kronecker Y hb ha) Y.fundamentalClass
    simp only [map_sub, LinearMap.sub_apply, h1, sub_self]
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

/-- **The generator.** Every integral class of top degree is exactly one integral multiple of the
cohomology fundamental class. -/
theorem existsUnique_eq_zsmul (Y : ClosedOrientedManifold (d + 1)) [ConnectedSpace Y.carrier]
    {a : singularCohomologyB ℤ Y.carrier ℤ (d + 1)} (ha : Y.IsCohomologyFundamentalClass a)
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

/-- **Multiples.** The multiple `n [Y]^*` is a cohomology fundamental class only for `n = 1`. -/
theorem isCohomologyFundamentalClass_zsmul_iff {Y : ClosedOrientedManifold m}
    [ConnectedSpace Y.carrier] {a : singularCohomologyB ℤ Y.carrier ℤ m}
    (ha : Y.IsCohomologyFundamentalClass a) (n : ℤ) :
    Y.IsCohomologyFundamentalClass (n • a) ↔ n = 1 := by
  have h1 : singularCohomologyB.kronecker ℤ Y.carrier ℤ m a Y.fundamentalClass = 1 := ha
  have h2 : singularCohomologyB.kronecker ℤ Y.carrier ℤ m (n • a) Y.fundamentalClass = n := by
    rw [map_zsmul, LinearMap.smul_apply, h1, smul_eq_mul, mul_one]
  exact ⟨fun h => h2.symm.trans h, fun h => h2.trans h⟩

/-- **Reversal.** Reversing the orientation changes the sign of the class. -/
theorem isCohomologyFundamentalClass_reverse_iff (Y : ClosedOrientedManifold m)
    [ConnectedSpace Y.carrier] [ConnectedSpace Y.reverse.carrier]
    (a : singularCohomologyB ℤ Y.carrier ℤ m) :
    Y.reverse.IsCohomologyFundamentalClass a ↔ Y.IsCohomologyFundamentalClass (-a) := by
  have h : singularCohomologyB.kronecker ℤ Y.carrier ℤ m a Y.reverse.fundamentalClass =
      singularCohomologyB.kronecker ℤ Y.carrier ℤ m (-a) Y.fundamentalClass := by
    rw [map_neg, LinearMap.neg_apply]
    exact (congrArg (singularCohomologyB.kronecker ℤ Y.carrier ℤ m a)
      Y.fundamentalClass_reverse).trans (map_neg _ _)
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- **Diffeomorphisms.** An orientation-preserving diffeomorphism pulls the cohomology fundamental
class back to that of its source. -/
theorem isCohomologyFundamentalClass_map {Y Y' : ClosedOrientedManifold m}
    [ConnectedSpace Y.carrier] [ConnectedSpace Y'.carrier]
    (ψ : Y.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y'.carrier) (hψ : Y.orientation.Preserves Y'.orientation ψ)
    {a : singularCohomologyB ℤ Y'.carrier ℤ m} (ha : Y'.IsCohomologyFundamentalClass a) :
    Y.IsCohomologyFundamentalClass (singularCohomologyB.map ℤ ℤ m ⟨ψ, ψ.continuous⟩ a) :=
  (singularCohomologyB.kronecker_map ℤ _ a Y.fundamentalClass).trans
    ((congrArg (singularCohomologyB.kronecker ℤ Y'.carrier ℤ m a)
      (ClosedOrientedManifold.homologyMap_fundamentalClass ψ hψ)).trans ha)

/-- The torus `ℝ² / ℤ²` is connected. -/
theorem connectedSpace_flatTorus : ConnectedSpace flatTorus.carrier :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))

/-- **The torus.** On the torus `ℝ² / ℤ²`, which is connected (`connectedSpace_flatTorus`), with its
standard orientation the cup product of the first winding class with the second is the cohomology
fundamental class. -/
theorem isCohomologyFundamentalClass_flatTorus [ConnectedSpace flatTorus.carrier] :
    flatTorus.IsCohomologyFundamentalClass
      (Submodule.Quotient.mk ⟨cochainCup (LinearMap.mul ℤ ℤ) 1 1
        (Manifold.FlatTorus.windingCocycleOne ℤ).1 (Manifold.FlatTorus.windingCocycleTwo ℤ).1,
        cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
          (Manifold.FlatTorus.windingCocycleOne ℤ).2 (Manifold.FlatTorus.windingCocycleTwo ℤ).2⟩) :=
  kronecker_cup_winding_fundamentalClass_flatTorus

/-- The zero class and the negative of a cohomology fundamental class are not cohomology fundamental
classes: the class is a generator, and it sees the orientation. -/
theorem not_isCohomologyFundamentalClass {Y : ClosedOrientedManifold m} [ConnectedSpace Y.carrier]
    {a : singularCohomologyB ℤ Y.carrier ℤ m} (ha : Y.IsCohomologyFundamentalClass a) :
    ¬ Y.IsCohomologyFundamentalClass 0 ∧ ¬ Y.IsCohomologyFundamentalClass (-a) := by
  have h0 := isCohomologyFundamentalClass_zsmul_iff ha 0
  have h1 := isCohomologyFundamentalClass_zsmul_iff ha (-1)
  rw [zero_zsmul] at h0
  rw [neg_one_zsmul] at h1
  exact ⟨fun h => absurd (h0.1 h) (by decide), fun h => absurd (h1.1 h) (by decide)⟩

end BordismB.CohomologyFundamentalClassSanity
