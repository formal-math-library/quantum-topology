/-
The state of a BF-like theory as the exponential of the connected Feynman graphs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.Supplements.BVBFV.ConnectedGraphs
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Quadratic
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.Lemmas.FieldTheoryResults.BVBFV.State
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# States as exponentials of connected graphs

The state of a BF-like theory is defined by the sum over all Feynman graphs.  On a manifold of
dimension at least two it is the torsion half-density times the exponential of the free action and
of the connected graphs.

## Main results

* `FieldTheoryResults.BVBFV.isState_iff_exp_connectedGraphSum`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace PowerSeries

/-- The exponential of a series `c` without constant term is the solution of `f' = f c'`. -/
theorem eq_exp_subst {A : Type*} [CommRing A] [Algebra ℚ A] {f c : A⟦X⟧}
    (hc : constantCoeff c = 0) (hf : d⁄dX A f = f * d⁄dX A c) (h1 : constantCoeff f = 1) :
    f = (exp A).subst c := by
  have hs : HasSubst c := .of_constantCoeff_zero' hc
  have he : d⁄dX A ((exp A).subst c) = (exp A).subst c * d⁄dX A c := by
    rw [derivative_subst hs, derivative_exp]
  have h2 : constantCoeff ((exp A).subst c) = 1 := by
    have h := constantCoeff_subst_eq_zero hc (exp A - 1) (by simp)
    rw [← coe_substAlgHom hs, map_sub, map_one, map_sub, map_one, sub_eq_zero] at h
    rwa [coe_substAlgHom hs] at h
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using h1.trans h2.symm
    · have hn : IsUnit ((n + 1 : ℕ) : A) := by
        rw [← map_natCast (algebraMap ℚ A)]
        exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 n.succ_ne_zero)).map _
      refine hn.mul_right_cancel ?_
      rw [Nat.cast_succ, ← coeff_derivative, ← coeff_derivative, hf, he, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [ih p.1 (by omega)]

end PowerSeries

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements PowerSeries QuantisationTheory.BVBFV ResidualSpace

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {W : ResidualSpace P} {ι : Type}
  {V : BFLikeTheory (n + 1) P.M (1 : ι → ℤ)}

/-- A connected graph has a vertex. -/
theorem constantCoeff_connectedGraphSum_nil : constantCoeff (connectedGraphSum W V []) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, connectedGraphSum, coeff_mk]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun Γ _ => if_neg fun h => ?_)
  rcases h.nonempty.some with v | v
  exacts [v.elim0, v.elim0]

/-- **The sum over the graphs without fields** is the exponential of the connected ones. -/
theorem graphSum_nil_eq_exp :
    W.graphSum V [] = (PowerSeries.exp (LaurentPolynomial ℂ)).subst (connectedGraphSum W V []) := by
  refine eq_exp_subst constantCoeff_connectedGraphSum_nil (derivative_graphSum_nil W V) ?_
  rw [← coeff_zero_eq_constantCoeff_apply, W.graphSum_eq_feynmanState V]
  exact coeff_zero_feynmanState_empty ..

variable [Fintype ι] [DecidableEq ι] {Ψ : List (W.fields ι).Point → StateRing}

/-- **The state is the exponential of the connected Feynman graphs** and of the free action of the
residual fields, times the torsion half-density to the number of field components. -/
theorem isState_iff_exp_connectedGraphSum : W.IsState V Ψ ↔ ∃ T, W.HasTorsion T ∧ ∀ l,
    Ψ l = PowerSeries.C (T ^ Fintype.card ι) *
      (PowerSeries.exp (LaurentPolynomial ℂ)).subst (connectedGraphSum W V []) *
      exponential (fun l => if l.length = 0 then 0 else W.freeAction ι l + connectedGraphSum W V l)
        rfl l := by
  have hF (b : ℤ) : twist b (W.freeAction ι) = W.freeAction ι := by
    rw [freeAction_eq, twist_of_hasDegree (hasDegree_residualAction W), koszulSign_zero_right,
      one_smul]
  have hC (b : ℤ) : twist b (connectedGraphSum W V) = connectedGraphSum W V := by
    rw [connectedGraphSum_eq W V, twist_of_hasDegree (hasDegree_graphClassState W.deg_le _),
      koszulSign_zero_right, one_smul]
  have h1 : W.graphSum V = W.graphSum V [] • exp (connectedGraphSum W V) :=
    funext (graphSum_eq_mul_exponential W V)
  refine exists_congr fun T => and_congr_right fun _ => funext_iff.trans (forall_congr' fun l => ?_)
  have h2 : exponential (fun l => if l.length = 0 then 0 else
      W.freeAction ι l + connectedGraphSum W V l) rfl =
        BVBFV.exp (W.freeAction ι + connectedGraphSum W V) := rfl
  rw [h1, exponential_eq_exp, mul_smul', ← exp_add hF hC, ← graphSum_nil_eq_exp, h2, mul_assoc]
  rfl

end FieldTheoryResults.BVBFV
