/-
Regular functionals in which every point carries a field.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Sorting
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.PlacedTerms

/-!
# Regular functionals in which every point carries a field

The points of an integral expression that carry no field may be integrated out, and an expression
whose form is left by such integrals is a combination of expressions with smooth forms.  So the
regular functionals are also the combinations of expressions in which every point carries a field,
with the forms that are left by integrating points out.

## Main results

* `FieldTheoryResults.BVBFV.eq_of_variableList`: a formal functional is given by its values on residual
  variables followed by composite fields.
* `FieldTheoryResults.BVBFV.regularFunctionals_eq_span`: **every point may be asked to carry a field.**
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k m d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- **A formal functional is determined** by its values on residual variables followed by composite
fields. -/
theorem eq_of_variableList {F G : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hF : F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ)
    (hG : G ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ)
    (h : ∀ r {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        F (variableList r (fun a => (c a).inDegree (q a)) β) =
          G (variableList r (fun a => (c a).inDegree (q a)) β)) : F = G := by
  refine funext fun l => sub_eq_zero.1 (eq_zero_of_variableList (F := F - G)
    (Submodule.sub_mem _ hF hG).2.2 (fun r k c q β _ => sub_eq_zero.2 (h r c q β)) l rfl)

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **The dependence on the residual fields** of an expression that is not zero is a formal function
of them. -/
theorem IsExpression.exists_residualFunction {E : List ((Bool × ι × ρ) × ℝ) → ℂ}
    {I : Fin k → WordKind ι} {place : Fin k → Fin m}
    {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ} (h : IsExpression oN E I place L F)
    (hF : F ≠ 0) : ∃ E' ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ,
      (∀ l, (∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) → E' l = 0) ∧
        ∀ r, E' (r.map residualVariable) = E r := by
  classical
  obtain ⟨r₀, k', c, q, β, h0⟩ : ∃ (r : List ((Bool × ι × ρ) × ℝ)) (k' : ℕ)
      (c : Fin k' → WordKind ι) (q : Fin k' → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      F (variableList r (fun a => (c a).inDegree (q a)) β) ≠ 0 := by
    by_contra! hne
    exact hF (eq_of_variableList h.1 (Submodule.zero_mem _) fun r k' c q β => hne r k' c q β)
  rw [h.2] at h0
  set v := expressionValue oN I place L c q β
  have hv : v ≠ 0 := right_ne_zero_of_mul h0
  set b : List (compositeSpace n N ι ρ aPart deg).Point :=
    List.ofFn fun a => ⟨Sum.inr ((c a).inDegree (q a)), β a⟩
  have hf := h.1
  -- the fields `b` are held fixed
  refine ⟨fun l => if ∀ i ∈ l.map Sigma.fst, CompositeIndex.block? i = none then v⁻¹ * F (l ++ b)
    else 0, ⟨fun pre post i x y => ?_, fun pre post i z x => ?_, fun pre post x y => ?_⟩,
    fun l hl => ?_, fun r => ?_⟩
  · have := hf.1 pre (post ++ b) i x y
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, this]
    split_ifs
    · exact mul_add _ _ _
    · exact (add_zero _).symm
  · have := hf.2.1 pre (post ++ b) i z x
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, this]
    split_ifs
    · exact mul_smul_comm _ _ _
    · exact (smul_zero _).symm
  · have := hf.2.2 pre (post ++ b) x y
    have hxy : (∀ i ∈ (pre ++ x :: y :: post).map Sigma.fst, CompositeIndex.block? i = none) ↔
        ∀ i ∈ (pre ++ y :: x :: post).map Sigma.fst, CompositeIndex.block? i = none :=
      forall_congr' fun i => imp_congr_left
        (((List.Perm.swap y x post).append_left pre).map Sigma.fst).mem_iff
    simp only [hxy, List.append_assoc, List.cons_append, this]
    split_ifs
    · exact mul_left_comm _ _ _
    · exact (mul_zero _).symm
  · obtain ⟨x, hx, hx'⟩ := hl
    exact if_neg fun h => hx' (h _ (List.mem_map_of_mem hx))
  · refine (if_pos fun i hi => ?_).trans ((congrArg (v⁻¹ * ·) (h.2 r c q β)).trans
      ((mul_comm _ _).trans (mul_inv_cancel_right₀ hv _)))
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    rfl

/-- An expression whose form is a sum of terms. -/
theorem expressionValue_eq_sum (I : Fin k → WordKind ι) {place : Fin k → Fin m}
    {L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} {ts : List (ConfigurationTerm n N k)}
    (h : ∀ c q β, placedValue (aPart := aPart) (ι := ι) oN place L c q β =
      (ts.map fun t => t.value oN c q β).sum) {k' : ℕ} (c : Fin k' → WordKind ι) (q : Fin k' → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    expressionValue oN I place L c q β =
      (ts.map fun t => t.weight * expressionValue oN I t.place t.kernel c q β).sum := by
  have key : ∀ (A : (Fin k' ≃ Fin k) → ℂ) (V : ConfigurationTerm n N k → (Fin k' ≃ Fin k) → ℂ)
      (us : List (ConfigurationTerm n N k)),
      ∑ π, A π * (us.map fun t => t.weight * V t π).sum =
        (us.map fun t => t.weight * ∑ π, A π * V t π).sum := by
    intro A V us
    induction us with
    | nil => simp
    | cons t us ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih, Finset.mul_sum,
        mul_left_comm]
  have hv : ∀ (t : ConfigurationTerm n N k) (c : Fin k → WordKind ι) (q : Fin k → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      t.value oN c q β = t.weight * placedValue oN t.place t.kernel c q β := fun t c q β =>
    mul_assoc _ _ _
  simp only [expressionValue, h, hv]
  exact key _ _ ts

/-- **Every point may be asked to carry a field**: the regular functionals are the combinations of
expressions with a field at every point, whose forms are smooth on the compactified configurations
or left by integrating points out of such forms. -/
theorem regularFunctionals_eq_span :
    regularFunctionals ι ρ aPart deg oN =
      Submodule.span ℂ {F | ∃ (E : List ((Bool × ι × ρ) × ℝ) → ℂ) (k m d : ℕ)
        (I : Fin k → WordKind ι) (place : Fin k → Fin m)
        (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ), Surjective place ∧ IsFreeForm oN L ∧
        IsExpression oN E I place L F} := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro F ⟨E, k, m, d, I, place, L, hL, hF⟩
    obtain ⟨l, e, p, δ, hp, hδ, -, h⟩ := exists_isFreeForm_placedValue (ι := ι) (aPart := aPart)
      (oN := oN) place hL
    refine ⟨E, k, l, e, I, p, δ, hp, hδ, hF.1, fun r k' c q β => ?_⟩
    simp only [hF.2, expressionValue, h]
  · rintro F ⟨E, k, m, d, I, place, L, -, hL, hF⟩
    by_cases h0 : F = 0
    · exact h0 ▸ Submodule.zero_mem _
    obtain ⟨E', hE, hE', hEr⟩ := hF.exists_residualFunction h0
    obtain ⟨ts, hts⟩ := exists_terms_placed (ι := ι) (aPart := aPart) (place := place) hL
    choose G hG using fun t : ConfigurationTerm n N k => exists_isExpression oN hE hE' I t.place
      (isLogForm_of_isSmoothOnCompactification t.isSmooth)
    have hsum : F = (ts.map fun t => t.weight • G t).sum := by
      refine eq_of_variableList hF.1 (list_sum_mem fun x hx => ?_) fun r k' c q β => ?_
      · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
        exact Submodule.smul_mem _ _ (hG t).1
      · rw [hF.2, expressionValue_eq_sum I hts, ← List.sum_map_mul_left, Pi.list_sum_apply,
          List.map_map]
        refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
        rw [comp_apply, Pi.smul_apply, (hG t).2]
        dsimp only
        rw [hEr, smul_eq_mul, mul_left_comm]
    rw [hsum]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, k, _, _, I, t.place, t.kernel, t.isSmooth, hG t⟩)

end FieldTheoryResults.BVBFV

end
