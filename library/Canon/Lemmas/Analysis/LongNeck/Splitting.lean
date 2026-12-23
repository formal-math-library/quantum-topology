import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Inverting an operator that almost splits

An operator on a manifold with a long neck almost splits into model operators on the pieces: the
cut-off maps commute with the operators up to an error of the order of the inverse length of the
neck.  So if the models are invertible, the operator is invertible for a long neck, with a bound
which does not depend on the length.

Data: `cut i` cuts a section off into the `i`-th model, `glue i` brings a section of the model
back, and `∑ glue i ∘ cut i = 1`; the same in the targets.
-/

namespace LongNeck

variable {ι : Type*} [Fintype ι] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E' F' : ι → Type*}
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)]

/-- **The estimate of a split operator**: models bounded below make the operator bounded below
when the errors are small. -/
theorem norm_le_of_models (D : E →L[ℝ] F) (D' : ∀ i, E' i →L[ℝ] F' i) (cut : ∀ i, E →L[ℝ] E' i)
    (cutF : ∀ i, F →L[ℝ] F' i) (glue : ∀ i, E' i →L[ℝ] E)
    (hsum : ∀ u, ∑ i, glue i (cut i u) = u) {c p ε : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hglue : ∀ i, ‖glue i‖ ≤ p) (hcutF : ∀ i, ‖cutF i‖ ≤ p)
    (hD' : ∀ i v, ‖v‖ ≤ c * ‖D' i v‖)
    (hcomm : ∀ i u, ‖D' i (cut i u) - cutF i (D u)‖ ≤ ε * ‖u‖)
    (hε : 2 * (Fintype.card ι * (p * c * ε)) ≤ 1) (u : E) :
    ‖u‖ ≤ 2 * (Fintype.card ι * (p * c * p)) * ‖D u‖ := by
  have hterm : ∀ i, ‖glue i (cut i u)‖ ≤ p * c * (p * ‖D u‖ + ε * ‖u‖) := fun i => by
    have h1 : ‖D' i (cut i u)‖ ≤ p * ‖D u‖ + ε * ‖u‖ :=
      calc ‖D' i (cut i u)‖ ≤ ‖cutF i (D u)‖ + ‖D' i (cut i u) - cutF i (D u)‖ :=
            norm_le_insert' _ _
        _ ≤ p * ‖D u‖ + ε * ‖u‖ :=
            add_le_add (((cutF i).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hcutF i) (norm_nonneg _))) (hcomm i u)
    calc ‖glue i (cut i u)‖ ≤ p * ‖cut i u‖ :=
          ((glue i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hglue i) (norm_nonneg _))
      _ ≤ p * (c * (p * ‖D u‖ + ε * ‖u‖)) :=
          mul_le_mul_of_nonneg_left ((hD' i _).trans (mul_le_mul_of_nonneg_left h1 hc)) hp
      _ = p * c * (p * ‖D u‖ + ε * ‖u‖) := by ring
  have h : ‖u‖ ≤ Fintype.card ι * (p * c * (p * ‖D u‖ + ε * ‖u‖)) := by
    calc ‖u‖ = ‖∑ i, glue i (cut i u)‖ := by rw [hsum]
      _ ≤ ∑ i, ‖glue i (cut i u)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, p * c * (p * ‖D u‖ + ε * ‖u‖) := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_right hε (norm_nonneg u)
  nlinarith

/-- **The parametrix of a split operator**: glueing right inverses of the models gives a right
inverse when the errors are small, so the operator is onto. -/
theorem surjective_of_models [CompleteSpace F] (D : E →L[ℝ] F) (D' : ∀ i, E' i →L[ℝ] F' i)
    (Q : ∀ i, F' i →L[ℝ] E' i) (cutF : ∀ i, F →L[ℝ] F' i) (glue : ∀ i, E' i →L[ℝ] E)
    (glueF : ∀ i, F' i →L[ℝ] F) (hsum : ∀ w, ∑ i, glueF i (cutF i w) = w)
    (hQ : ∀ i w, D' i (Q i w) = w) {ε : ℝ}
    (hcomm : ∀ i w, ‖D (glue i (Q i (cutF i w))) - glueF i (D' i (Q i (cutF i w)))‖ ≤ ε * ‖w‖)
    (hε0 : 0 ≤ ε) (hε : Fintype.card ι * ε < 1) : Function.Surjective D := by
  let P : F →L[ℝ] E := ∑ i, (glue i).comp ((Q i).comp (cutF i))
  have hP : ‖(1 : F →L[ℝ] F) - D.comp P‖ ≤ Fintype.card ι * ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hw : ((1 : F →L[ℝ] F) - D.comp P) w =
        -∑ i, (D (glue i (Q i (cutF i w))) - glueF i (D' i (Q i (cutF i w)))) := by
      simp only [FunLike.coe_sub, Pi.sub_apply, one_apply_eq_self,
        ContinuousLinearMap.coe_comp, Function.comp_apply, P, FunLike.coe_sum,
        Finset.sum_apply, map_sum, Finset.sum_sub_distrib, hQ, hsum, neg_sub]
    rw [hw, norm_neg]
    calc _ ≤ ∑ i, ‖D (glue i (Q i (cutF i w))) - glueF i (D' i (Q i (cutF i w)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : ι, ε * ‖w‖ := Finset.sum_le_sum fun i _ => hcomm i w
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  obtain ⟨U, hU⟩ : IsUnit (D.comp P) := by
    simpa using isUnit_one_sub_of_norm_lt_one (hP.trans_lt hε)
  intro w
  refine ⟨P ((↑U⁻¹ : F →L[ℝ] F) w), ?_⟩
  have h := congrArg (fun T : F →L[ℝ] F => T w) U.mul_inv
  rw [hU] at h
  exact h

end LongNeck
