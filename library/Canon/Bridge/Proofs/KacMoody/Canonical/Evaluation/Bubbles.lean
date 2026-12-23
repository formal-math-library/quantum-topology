/-
The relations of the 2-category of Khovanov and Lauda act by zero for compatible bubble
parameters.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.WeightLift
import Canon.Lemmas.KLR.ParameterPolynomials

/-!
# Compatible bubble parameters

For parameter polynomials and bubble parameters compatible with them the relations of the
2-category of Khovanov and Lauda act by zero on the modules with a weight over the tensor product
algebras, with and without degrees.

* `Canon.Stendhal.Components.kills_gradedLift_of_isBubbleCompatible`: with degrees.
* `Canon.Stendhal.Components.kills_weightLift_of_isBubbleCompatible`: without.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open KacMoody.ActionBridge (Kills weightLift)

universe u v w

variable {I : Type u} {C : _root_.QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ} {Λ : X}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : _root_.KLR.IsParameterPolynomials C Q)
  {c : X → I → kˣ} (hc : _root_.KacMoody.IsBubbleCompatible α h Q c)
  (hw : IsHighestWeight C lam α h Λ)

include hQ hc hw in
/-- The leading coefficients are units with which the bubble parameters change. -/
theorem exists_units_of_isBubbleCompatible :
    ∃ t : I → I → kˣ,
      (∀ i j, i ≠ j → MvPolynomial.coeff (Finsupp.single (0 : Fin 2)
          (-C.cartan i j).toNat) (Q i j) = (t i j : k)) ∧
        (∀ i, t i i = 1) ∧ ∀ μ i j, c (μ + α j) i = t i j * c μ i := by
  classical
  refine ⟨fun i j => if hij : i = j then 1 else (hQ.isUnit_coeff i j hij).unit,
    fun i j hij => by simp only [dif_neg hij, IsUnit.unit_spec], fun i => dif_pos rfl,
    fun μ i j => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · simp only [dif_pos, one_mul]
    exact hc.1 μ i
  · refine Units.ext ?_
    simp only [dif_neg hij, Units.val_mul, IsUnit.unit_spec]
    rw [← hw.coroot_root i j]
    exact hc.2 μ i j hij

include hc in
/-- The relations act by zero on the graded modules with a weight. -/
theorem kills_gradedLift_of_isBubbleCompatible :
    Kills (gradedLift (P := hQ.toOther) hw) Q c := by
  obtain ⟨t, ht, ht₁, htc⟩ := exists_units_of_isBubbleCompatible hQ hc hw
  exact kills_gradedLift hw hQ.diag (fun i j => (hQ.symm i j).symm)
    (fun i j _ => hQ.isWeightedHomogeneous_pairing i j) t ht ht₁ c htc

include hc in
/-- The relations act by zero on all the modules with a weight. -/
theorem kills_weightLift_of_isBubbleCompatible :
    Kills (weightLift (D := C)
      (isRepresentationOn_action (P := hQ.toOther) (lam := lam) hw).isWeighted) Q c := by
  obtain ⟨t, ht, ht₁, htc⟩ := exists_units_of_isBubbleCompatible hQ hc hw
  exact kills_weightLift hw hQ.diag (fun i j => (hQ.symm i j).symm)
    (fun i j _ => hQ.isWeightedHomogeneous_pairing i j) t ht ht₁ c htc

end Canon.Stendhal.Components

end
