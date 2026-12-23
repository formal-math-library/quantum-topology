/-
The phases of a character of the group on the positive point.
-/
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.Bordism.PointFundamentalCycle
import Canon.Lemmas.Covering.TransportPrismMul
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport

/-!
# Phases on the positive point

In dimension zero the twisting of a finite gauge theory is a function `χ` of one group element,
a character of the group when it is a cocycle.  On the positive point the prism cochain of `χ`
for a gauge transformation has on every fundamental cycle the value of `χ` at the value of the
gauge transformation, and the cochain of `χ` has the value `1` on every chain when `χ 1 = 1`.

## Main results

* `FiniteGauge.chainPhase_prism_point`: the value of the prism cochain on a fundamental cycle of
  the positive point.
* `FiniteGauge.chainPhase_cochain_point`: the cochain of a path transport on the point has the
  value `1` on all chains.
-/

open AlgebraicTopology CategoryTheory Simplicial

noncomputable section

namespace FiniteGauge

open BordismB

variable {Γ : Type*} [Group Γ]

/-- On the positive point the prism cochain of a function `χ` of one group element, for a path
transport and a gauge transformation `h`, has on every fundamental cycle the value of `χ` at the
value of `h`: the coefficients of a fundamental cycle of the positive point add up to `1`. -/
theorem chainPhase_prism_point (τ : PathTransport point.carrier Γ) (χ : (Fin 1 → Γ) → Circle)
    (h : point.carrier → Γ) {y : singularChain point.carrier 0}
    (hy : Manifold.IsFundamentalCycle point.orientation y) :
    chainPhase (τ.prism χ h) y = χ fun _ => h (0 : EuclideanSpace ℝ (Fin 0)) := by
  have : Subsingleton point.carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have hconst : τ.prism χ h =
      fun _ => Additive.ofMul (χ fun _ => h (0 : EuclideanSpace ℝ (Fin 0))) := by
    funext s
    rw [PathTransport.prism_zero_apply]
    exact congrArg (fun x => Additive.ofMul (χ fun _ => h x)) (Subsingleton.elim _ _)
  rw [hconst]
  unfold chainPhase
  have h1 := linearCombination_one_of_isFundamentalCycle_point hy
  have h2 : Finsupp.linearCombination ℤ
      (fun _ : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ =>
        Additive.ofMul (χ fun _ => h (0 : EuclideanSpace ℝ (Fin 0)))) y =
      Finsupp.linearCombination ℤ
        (fun _ : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ => (1 : ℤ)) y •
          Additive.ofMul (χ fun _ => h (0 : EuclideanSpace ℝ (Fin 0))) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, smul_eq_mul,
      mul_one]
  rw [h2, h1, one_smul]
  rfl

/-- On the positive point the cochain of a path transport and a function `χ` of one group
element with `χ 1 = 1` has the value `1` on every chain: every path of the point has the
transport `1`. -/
theorem chainPhase_cochain_point (τ : PathTransport point.carrier Γ) {χ : (Fin 1 → Γ) → Circle}
    (hχ : χ (fun _ => 1) = 1) (a : singularChain point.carrier 1) :
    chainPhase (τ.cochain χ) a = 1 := by
  have : Subsingleton point.carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have : SimplyConnectedSpace point.carrier :=
    inferInstanceAs (SimplyConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨h, rfl⟩ := τ.exists_eq_trivial_gauge
  have h0 : ((PathTransport.trivial point.carrier Γ).gauge h).cochain χ = 0 := by
    funext s
    rw [PathTransport.cochain_apply]
    have h1 : (fun i : Fin 1 => ((PathTransport.trivial point.carrier Γ).gauge h).edgeValue s
        i.castSucc i.succ) = fun _ => 1 := by
      funext i
      rw [PathTransport.edgeValue_gauge,
        Subsingleton.elim (SingularSimplex.toMap s (stdSimplex.vertex i.castSucc))
          (SingularSimplex.toMap s (stdSimplex.vertex i.succ))]
      change (h _)⁻¹ * 1 * h _ = 1
      rw [mul_one, inv_mul_cancel]
    rw [h1, hχ]
    rfl
  rw [h0]
  exact chainPhase_zero_left a

end FiniteGauge
