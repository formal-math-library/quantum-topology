import Canon.Knot.ZeroSurgeryOfLift
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.AlgebraicTopology.CapCycle
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses

/-!
# Evaluating integral cocycles on loops

The class of the simplex of a loop is the Hurewicz class of the loop, and an integral cocycle
takes on a cycle the value of its evaluation on the class of the cycle.  So every homomorphism on
first homology is read on loops by some cocycle.

## Main results

* `Knot.CassonGordon.chainClass_ofPath`: the class of the simplex of a loop.
* `Knot.CassonGordon.exists_cocycle_apply_ofPath`: a cocycle with prescribed values on loops.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open Knot.IsZeroSurgeryOfLift (chainClass)
open SingularHomology (integralH1)

noncomputable section

namespace Knot.CassonGordon

variable {X : Type} [TopologicalSpace X]

/-- Loops with the same values have the same class, however their base points are written. -/
theorem loopClass_eq_of_apply_eq {x y : X} (h : x = y) (q : Path x x) (q' : Path y y)
    (hq : ∀ t, q t = q' t) :
    Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) y
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q'))) := by
  subst h
  rw [show q = q' from Path.ext (funext hq)]

/-- The class of the simplex of a loop is the class of the loop. -/
theorem chainClass_ofPath {x : X} (γ : Path x x) :
    chainClass (Finsupp.single (ofPath γ) 1) =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  set s := toMap (ofPath γ)
  have h0 : s (stdSimplex.vertex 0) = x := by
    rw [show s = toMap (ofPath γ) from rfl, toMap_ofPath]
    exact (congrArg γ (Subtype.ext (by simp [stdSimplex.vertex]))).trans γ.source
  have h1 : s (stdSimplex.vertex 1) = x := by
    rw [show s = toMap (ofPath γ) from rfl, toMap_ofPath]
    exact (congrArg γ (Subtype.ext (by simp [stdSimplex.vertex]))).trans γ.target
  have hsymm : (singularChainLinearEquivFinsupp ℤ X 1).symm (Finsupp.single (ofPath γ) 1) =
      singularChainComplexB.ofSimplex ℤ 1 s := by
    rw [LinearEquiv.symm_apply_eq]
    refine (congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (ofMap_toMap (ofPath γ)).symm).trans ?_
    exact (singularChainLinearEquivFinsupp_singularSimplexChain ℤ _).symm
  rw [chainClass, hsymm, cycleClass_ofSimplex_one ℤ s (h1.trans h0.symm)]
  refine loopClass_eq_of_apply_eq h0 _ _ fun t => ?_
  change s (stdSimplexHomeomorphUnitInterval.symm t) = γ t
  rw [show s = toMap (ofPath γ) from rfl, toMap_ofPath]
  congr 1

/-- The class of the image of a loop is the image of its class. -/
theorem loopClass_path_map {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) {x : X} (γ : Path x x) :
    Hurewicz.loopClass (coeffEquiv.{0} ℤ) (f x) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map f.continuous)))) =
      integralH1.map f (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) := by
  refine Eq.trans ?_ (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) f x _).symm
  rfl

/-- The simplex of a loop is a cycle. -/
theorem singularChainBoundary_ofPath {x : X} (γ : Path x x) :
    singularChainBoundary X 1 (Finsupp.single (ofPath γ) 1) = 0 := by
  rw [singularChainBoundary_single_succ, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
  simp

/-- A cocycle takes on a cycle the value of its evaluation on the class. -/
theorem singularCocycleEval_chainClass {A : Type} [AddCommGroup A]
    (φ : singularCocyclesB ℤ X A 1) {c : singularChain X 1}
    (hc : singularChainBoundary X 1 c = 0) :
    singularCocycleEval ℤ 1 φ (chainClass c) =
      Finsupp.linearCombination ℤ (φ : singularCochain X A 1) c := by
  have h := isCycle_singularChainLinearEquivFinsupp_symm c hc
  rw [chainClass, cycleClass_of_isCycle ℤ 1 _ h]
  refine (singularCocycleEval_homologyπ ℤ φ _).trans ?_
  refine (congrArg (singularChainEval ℤ 1 φ.1) (iCycles_moduleCatCyclesIso_inv ℤ 1 _ h)).trans ?_
  exact singularChainEval_symm_apply φ.1 c

/-- A cocycle takes on a loop the value of its evaluation on the class of the loop. -/
theorem singularCocycleEval_loopClass {A : Type} [AddCommGroup A]
    (φ : singularCocyclesB ℤ X A 1) {x : X} (γ : Path x x) :
    singularCocycleEval ℤ 1 φ (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      (φ : singularCochain X A 1) (ofPath γ) := by
  rw [← chainClass_ofPath, singularCocycleEval_chainClass φ (singularChainBoundary_ofPath γ),
    Finsupp.linearCombination_single, one_smul]

/-- **Every homomorphism on first homology is read on loops by a cocycle.** -/
theorem exists_cocycle_apply_ofPath (D : integralH1 X →ₗ[ℤ] ℤ) :
    ∃ a ∈ singularCocyclesB ℤ X ℤ 1, ∀ (x : X) (γ : Path x x),
      a (ofPath γ) = D (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) := by
  obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq D
  exact ⟨φ.1, φ.2, fun x γ => by rw [← singularCocycleEval_loopClass φ γ, hφ]⟩

end Knot.CassonGordon
