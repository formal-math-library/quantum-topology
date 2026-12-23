/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.TuraevQuantization.Statements
import Canon.Lemmas.Goldman.Turaev.Commutator
import Canon.Lemmas.Goldman.Turaev.Knots

/-!
# Proof of Turaev's quantisation of the Poisson algebra of loops

The bracket is Goldman's bracket of classes extended as a biderivation.  The projection of links
to products of loop values is a surjective ring map whose kernel is the multiples of `h`, as
crossing changes and twists do not matter modulo `h`.  The commutator of two knots is computed
over a diagram of two curves, by changing the crossings between them one after the other.

## Main results

* `Homfly.framedSkeinAlgebra_quantization_proved`: Turaev's theorem.
-/

open scoped Manifold ContDiff
open Goldman PowerSeries

noncomputable section

namespace Homfly

/-- The circle value has constant term `N`. -/
theorem constantCoeff_turaevCircleValue_eq (N : ℕ) :
    constantCoeff (turaevCircleValue N) = (N : ℚ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, turaevCircleValue, coeff_mk, map_sub, turaevTwist,
    coeff_rescale, coeff_rescale, coeff_exp]
  norm_num

attribute [local instance 2000] ContMDiffAdd.toIsManifold in
/-- **Turaev's skein quantisation.**

Route: Goldman's theorem that the sum over the crossings depends only on the classes and gives a
Lie bracket enters through `Goldman.loopBracket_eq_classPairing` and
`Goldman.classPairing_jacobi`, and `Goldman.exists_poissonAlgebra` extends it to polynomials.
The projection of links to products of loops is `Goldman.exists_loopHom`; it is the quotient
modulo `h` by `Goldman.loopHom_eq_zero_iff` and `Goldman.loopHom_surjective`, as links with
homotopic projections agree modulo `h` by crossing changes and twists
(`Goldman.mk_sub_mk_mem_xMultiples`).  The commutator of two links is reduced to two knots by
`Goldman.exists_commutator_of_knots`, and for two knots over a diagram it is the telescoping sum
of `Goldman.IsDiagram.exists_oriented_exchange` over the crossing changes of
`Goldman.IsCrossingChart.exists_oriented_switch`.  Departure from Turaev: the statement is for the
framed skein at `v = exp (N h / 2)` and asserts no freeness of the algebra. -/
theorem framedSkeinAlgebra_quantization_proved
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ChartedSpace H S]
    [IsManifold J ∞ S] (o : Manifold.Orientation J S) (N : ℕ) (_hN : 1 ≤ N) :
    let cls := fun α : C^∞⟮𝓡 1, Circle; J, S⟯ =>
      FreeLoopClass.mk (⟨α, α.contMDiff.continuous⟩ : C(Circle, S))
    let IsGoldman := fun P : PoissonAlgebra ℚ (LoopAlgebra S) =>
      ∀ α β, MeetsInGeneralPosition α β → ¬ (cls α).IsTrivial → ¬ (cls β).IsTrivial →
        P.bracket (loopValue N (cls α)) (loopValue N (cls β)) =
          (loopBracket o α β).sum fun c m => m • loopValue N c
    (∀ a b : FreeLoopClass S, ¬ a.IsTrivial → ¬ b.IsTrivial →
      ∃ α β, MeetsInGeneralPosition α β ∧ cls α = a ∧ cls β = b) ∧
    ∃ P : PoissonAlgebra ℚ (LoopAlgebra S), IsGoldman P ∧ (∀ P', IsGoldman P' → P' = P) ∧
      ∃ Φ : FramedSkein (Skein.thickenedOrientation o) (turaevTwist N) X
          (turaevCircleValue N) →+* LoopAlgebra S,
        Function.Surjective Φ ∧
        (∀ f : PowerSeries ℚ, Φ (algebraMap (PowerSeries ℚ) _ f) =
          MvPolynomial.C (constantCoeff f)) ∧
        (∀ a, Φ a = 0 ↔ ∃ c, a = (X : PowerSeries ℚ) • c) ∧
        (∀ (n : ℕ) (l : FramedSkein (Skein.thickenedOrientation o) (turaevTwist N) X
          (turaevCircleValue N))
          (c : Fin n → C(Circle, S)),
          IsLinkWithProjection o (turaevTwist N) X (turaevCircleValue N) l c →
            Φ l = ∏ i, loopValue N (FreeLoopClass.mk (c i))) ∧
        ∀ a b, ∃ c, a * b - b * a = (X : PowerSeries ℚ) • c ∧
          Φ c = P.bracket (Φ a) (Φ b) := by
  intro cls IsGoldman
  have hv : constantCoeff (turaevTwist N) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, turaevTwist, coeff_rescale, coeff_exp]
    norm_num
  have hδ := constantCoeff_turaevCircleValue_eq N
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨P, hP⟩ := exists_poissonAlgebra o N
  have hgold : IsGoldman P := fun α β hab _ _ =>
    (hP _ _).trans <| congrArg (combinationValue S N)
      (loopBracket_eq_classPairing o hab.2.1 fun s t e => (hab.2.2.2 s t e).1).symm
  refine ⟨fun a b _ _ => exists_meetsInGeneralPosition o a b, P, hgold, fun P' hP' =>
    poissonAlgebra_unique o N fun α β hab ha hb =>
      (hP' α β hab ha hb).trans (hgold α β hab ha hb).symm, ?_⟩
  obtain ⟨Φ, hC, hΦ⟩ := exists_loopHom o N (turaevTwist N) X (turaevCircleValue N) hv
    constantCoeff_X hδ
  refine ⟨Φ, loopHom_surjective hE hC hΦ, hC, fun a => ?_,
    fun n l c h => projectedClasses_of_isLinkWithProjection o N hΦ h, ?_⟩
  · rw [loopHom_eq_zero_iff hE hv hδ hC hΦ a]
  · refine exists_commutator_of_knots hE hv hC fun u w => ?_
    obtain ⟨b, b', hb, hb', c, hu, hw, hc, hcv⟩ :=
      exists_knots_commutator Φ.toAddMonoidHom hΦ u w
    refine ⟨b, b', hb, hb', c, hu, hw, hc, hcv.trans ?_⟩
    rw [hΦ, hΦ, projectedClasses, projectedClasses, Fin.prod_univ_one, Fin.prod_univ_one, hu, hw,
      hP]

end Homfly
