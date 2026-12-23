/-
The operators of Sugawara do not depend on the basis of the Lie algebra.
-/
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.QuantumRep.SUn.Vacua

/-!
# The operators of Sugawara do not depend on the basis

The operators `L n` are sums over a basis of the Lie algebra and its dual basis.  Every basis gives
the same operators.  This holds for those on the integrable modules of `sl(N)`, which move the
vacua of the labelled surfaces and of the surface groups.
-/

open Module LieAlgebra CFT

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Checks

/-- Any two bases of the Lie algebra give the same operators of Sugawara. -/
theorem sugawara_eq_of_bases {k g M : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] {κ : LinearMap.BilinForm k g} {ℓ : k} (J : Currents κ ℓ M)
    (hκ : κ.Nondegenerate) (hs : κ.IsSymm) {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (b : Basis ι k g) (c : Basis ι' k g) (h : k) (n : ℤ) :
    J.sugawara hκ b hs h n = J.sugawara hκ c hs h n := by
  have e : Fintype.card ι = Fintype.card ι' :=
    (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c)
  have key (p : ℤ) : J.orderedPair hκ b n p = J.orderedPair hκ c n p := by
    rw [Currents.orderedPair, Currents.orderedPair, Currents.orderConstant,
      Currents.orderConstant, e]
    exact congrArg (· - _)
      (LinearMap.BilinForm.sum_apply_dualBasis_eq hκ b c (J.mulModes p (n - p)))
  refine congrArg _ (LinearMap.ext fun v => ?_)
  exact finsum_congr fun p => congrArg (fun A : End k M => A v) (key p)

variable {N : ℕ} [NeZero N] (hN : 2 ≤ N) {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Basis ι ℂ (SpecialLinear.sl (Fin N) ℂ)) (n : ℤ)

/-- Every basis of `sl(N)` gives the operators that move the vacua of labelled surfaces. -/
theorem sugawaraOperator_eq_of_basis (w : FarTopology.ConformalBlocks.Weight N K) :
    FarTopology.ConformalBlocks.sugawaraOperator hN w n =
      (AffineLaurent.currents (slRep hN w) (isSmoothModule_slRep hN w)).sugawara
        SpecialLinear.traceForm_nondegenerate b (slTraceForm_isSymm N) (N : ℂ) n :=
  sugawara_eq_of_bases _ _ _ _ _ _ _

/-- Every basis of `sl(N)` gives the operators that move the vacua of surface groups. -/
theorem vacuumSugawara_eq_of_basis :
    QuantumRep.SUn.vacuumSugawara hN K n =
      (AffineLaurent.currents (QuantumRep.SUn.vacuumRep hN K)
        (isSmoothModule_slRep hN _)).sugawara
          SpecialLinear.traceForm_nondegenerate b (slTraceForm_isSymm N) (N : ℂ) n :=
  sugawara_eq_of_bases _ _ _ _ _ _ _

end Checks
