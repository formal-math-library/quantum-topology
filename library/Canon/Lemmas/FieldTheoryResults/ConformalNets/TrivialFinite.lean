/-
The trivial net as a finite net.
-/
import Canon.ConformalNet.MuIndex
import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.MuIndexStandardForm
import Canon.Lemmas.VonNeumann.MinimalIndex
import Canon.Lemmas.VonNeumann.TypeI
import Canon.Lemmas.VonNeumann.ScalarBimodule
import Canon.Lemmas.VonNeumann.FactorTypes
import Canon.Lemmas.ConformalNet.TrivialNet

/-!
# The trivial net is finite

The trivial net is a factor on every interval, both algebras in the definition of its μ-index are
the scalars, and so it is a finite net with one summand.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- A von Neumann algebra on the line consists of all operators. -/
theorem algebra_line_eq (M : VonNeumannAlgebra ℂ) : M = allOperators ℂ := by
  refine SetLike.ext fun x => ⟨fun _ => mem_allOperators x, fun _ => ?_⟩
  rw [show x = x 1 • (1 : ℂ →L[ℂ] ℂ) from ContinuousLinearMap.ext_ring (by simp)]
  exact Subfactor.smul_mem_vonNeumann _ _ (one_mem _)

/-- The trivial net is a finite net. -/
theorem isFinite_netTrivial : Net.trivial.IsFinite := by
  refine ⟨1, fun _ => Net.trivial, fun _ => ⟨Net.isConformal_trivial, fun I => ?_, ?_⟩,
    fun _ I => StarAlgHom.id ℂ _, fun _ _ _ _ _ => rfl,
    fun I => ⟨fun _ _ h => congrFun h 0, fun c => ⟨c 0, funext fun i => by
      rw [Subsingleton.elim i 0]; rfl⟩⟩⟩
  · refine isFactor_iff_isFactorB.mpr ?_
    have h : (Net.trivial.alg I).alg = allOperators ℂ := algebra_line_eq _
    rw [h]
    exact isFactor_allOperators
  · rw [show Net.trivial.muIndex = 1 from ?_]
    · exact ENNReal.one_ne_top
    · refine (Net.trivial.muIndex_eq ScalarBimodule.standard).trans ?_
      exact (congrArg₂ minimalIndex (algebra_line_eq _) (algebra_line_eq _)).trans
        (minimalIndex_self (H := ℂ) isFactor_allOperators)

end FieldTheoryResults.ConformalNets
