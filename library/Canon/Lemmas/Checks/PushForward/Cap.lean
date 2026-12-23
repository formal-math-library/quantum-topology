/-
Cap products of integral chains with complex cochains.
-/
import Canon.Lemmas.Manifold.UnitCap.Core
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports

/-!
# Cap products with complex cohomology classes

The cap product of a complex cocycle with an integral cycle is a complex cycle, on which a cochain
takes the value of the cup product on the integral cycle.

## Main definitions

* `Checks.PushForward.cap`: the cap product of an integral chain with a complex cochain.

## Main results

* `Checks.PushForward.exists_kronecker_eq_evalCycle_mul`: the cap product of a class with a cycle.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology StableMappingClass.Moduli

universe u

noncomputable section

namespace Checks.PushForward

variable {X : Type u} [TopologicalSpace X]

/-- The cap product of an integral singular `n`-chain with a complex cochain of degree `k`: each
simplex is replaced by its last face of dimension `d`, with the value of the cochain on its first
face of dimension `k` as a factor. -/
def cap (k d : ℕ) {n : ℕ} (φ : singularCochain X ℂ k) (z : singularChain X n) :
    (singularChainComplexB ℂ X).X d :=
  (singularChainLinearEquivFinsupp ℂ X d).symm
    (z.sum fun s a => Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).map (backFace d n).op s)
      (a * φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k n).op s)))

/-- A cochain takes on a cap product the value of the cup product on the chain. -/
theorem singularChainEval_cap {k d n : ℕ} (φ : singularCochain X ℂ k) (z : singularChain X n)
    (γ : singularCochain X ℂ d) :
    singularChainEval ℂ d γ (cap k d φ z) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) k d n φ γ) z := by
  have h : singularChainEval ℂ d γ (cap k d φ z) =
      Finsupp.llift ℂ ℂ ℂ ((TopCat.toSSet.obj (TopCat.of X)) _⦋d⦌) γ
        (singularChainLinearEquivFinsupp ℂ X d (cap k d φ z)) := by
    simp [singularChainEval]
  rw [h, cap, LinearEquiv.apply_symm_apply, Finsupp.sum, map_sum, Finsupp.linearCombination_apply,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine (Finsupp.sum_single_index (h := fun x r => r • γ x) (zero_smul ℂ _)).trans ?_
  rw [cochainCupAux_apply, smul_eq_mul, zsmul_eq_mul, mul_assoc, LinearMap.mul_apply']

/-- The cap product of a cocycle with a cycle is a cycle. -/
theorem isCycle_cap {k d n : ℕ} (hkd : k + d = n) {φ : singularCochain X ℂ k}
    (hφ : φ ∈ singularCocyclesB ℂ X ℂ k) {z : singularChain X n}
    (hz : singularChainBoundary X n z = 0) :
    IsCycle ℂ (singularChainComplexB ℂ X) d (cap k d φ z) := by
  obtain _ | e := d
  · exact isCycle_zero ℂ _
  subst hkd
  refine (isCycle_succ_iff ℂ e _).2 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => ?_)
  obtain ⟨γ, rfl⟩ := (singularChainEval_bijective (X := X) (A := ℂ) ℂ e).2 L
  refine (singularChainEval_d ℂ γ _).trans ((singularChainEval_cap φ z _).trans ?_)
  have h := singularCoboundary_cochainCupAux (X := X) (LinearMap.mul ℂ ℂ) k e φ γ
  rw [mem_singularCocycles.1 hφ, map_zero, LinearMap.zero_apply, zero_add] at h
  have h1 := (linearCombination_singularCoboundary_eq (R := ℂ) (k + e)
    (cochainCupAux (LinearMap.mul ℂ ℂ) k e (k + e) φ γ) z).trans
      ((congrArg _ hz).trans (map_zero _))
  rw [h] at h1
  rcases neg_one_pow_eq_or ℤ k with h2 | h2
  · rwa [h2, one_smul] at h1
  · rw [h2, neg_smul, one_smul, Finsupp.linearCombination_apply, Finsupp.sum] at h1
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← neg_eq_zero, ← h1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => (smul_neg _ _).symm

/-- **The cap product with a cycle**: for a class `a` there is a homology class on which each class
`c` takes the value of the product `a c` on the cycle. -/
theorem exists_kronecker_eq_evalCycle_mul {k d n : ℕ} (hkd : k + d = n) {z : singularChain X n}
    (hz : singularChainBoundary X n z = 0) (a : singularCohomologyB ℂ X ℂ k) :
    ∃ y : ((singularHomologyFunctor (ModuleCat.{u} ℂ) d).obj (ModuleCat.of ℂ (ULift.{u} ℂ))).obj
        (TopCat.of X), ∀ c : singularCohomologyB ℂ X ℂ d,
      singularCohomologyB.kronecker ℂ X ℂ d c y =
        evalCycle z hz (ComplexCohomology.of k a * ComplexCohomology.of d c) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  refine ⟨cycleClass ℂ (singularChainComplexB ℂ X) d (cap k d φ.1 z), fun c => ?_⟩
  obtain ⟨γ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  exact (singularCohomologyB.kronecker_mk_cycleClass ℂ γ _ (isCycle_cap hkd φ.2 hz)).trans
    ((singularChainEval_cap _ _ _).trans (evalCycle_mul_of z hz hkd φ γ).symm)

end Checks.PushForward
