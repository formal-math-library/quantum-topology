/-
Homomorphisms on first homology read by cocycles.
-/
import Canon.Knot.ZeroSurgeryOfLift
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Cocycles of homomorphisms on first homology

A homomorphism from the first integral homology to any abelian group is read on cycles by a
cocycle with values in the group, and the class of the image of a cycle is the image of its class.

## Main results

* `Knot.CassonGordon.exists_cocycle_chainClass`: the cocycle.
* `Knot.CassonGordon.map_chainClass_eq`: the class of an image.
-/

open CategoryTheory Simplicial AlgebraicTopology
open Knot.IsZeroSurgeryOfLift SingularHomology

noncomputable section

namespace Knot.CassonGordon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of the image of a cycle is the image of its class. -/
theorem map_chainClass_eq (f : C(X, Y)) {c : singularChain X 1}
    (hc : singularChainBoundary X 1 c = 0) :
    integralH1.map f (chainClass c) = chainClass (chainImage f c) :=
  homologyMap_cycleClass_symm f c hc

/-- **A homomorphism on first homology is read on cycles by a cocycle.** -/
theorem exists_cocycle_chainClass {A : Type} [AddCommGroup A] (ψ : integralH1 X →+ A) :
    ∃ φ ∈ singularCocyclesB ℤ X A 1, ∀ c : singularChain X 1,
      singularChainBoundary X 1 c = 0 →
        Finsupp.linearCombination ℤ φ c = ψ (chainClass c) := by
  have hd : ∀ z : relativeCycles X (∅ : Set X) 1, singularChainBoundary X 1 z.1 = 0 := fun z =>
    eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set X))) z.2 z.2
  let cls : relativeCycles X (∅ : Set X) 1 → A := fun z => ψ (chainClass z.1)
  have hadd : ∀ z z', cls (z + z') = cls z + cls z' := fun z z' => by
    show ψ (chainClass (z.1 + z'.1)) = ψ (chainClass z.1) + ψ (chainClass z'.1)
    rw [← map_add ψ]
    refine congrArg ψ ?_
    unfold chainClass
    rw [map_add]
    exact cycleClass_add ℤ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm z.1 (hd z))
      (isCycle_singularChainLinearEquivFinsupp_symm z'.1 (hd z'))
  have hzero : ∀ z : relativeCycles X (∅ : Set X) 1,
      (∃ w, singularChainBoundary X 2 w = z.1 - (0 : singularChain X 1)) → cls z = 0 :=
    fun z hw => by
      have h := congrArg ψ ((cycleClass_symm_eq_iff z.1 0 (hd z) (map_zero _)).2 hw)
      refine h.trans ?_
      rw [map_zero (singularChainLinearEquivFinsupp ℤ X 1).symm, cycleClass_zero]
      exact map_zero ψ
  obtain ⟨φ, hφ, hev⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' cls hadd).toIntLinearMap
    (fun z hz => hzero z ⟨0, by
      rw [map_zero, sub_zero, eq_zero_of_mem_singularChainsIn_of_disjoint
        (disjoint_bot_left (a := (∅ : Set X))) hz hz]⟩)
    (fun w z hz => hzero z ⟨w, by rw [sub_zero, hz]⟩)
  refine ⟨φ, hφ.2, fun c hc => ?_⟩
  exact hev ⟨c, by
    rw [mem_relativeCycles, hc]
    exact Submodule.zero_mem _⟩

end Knot.CassonGordon
