/-
Restrictions and contractions of functionals as finite combinations of their values.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.LinePairing

/-!
# Restrictions and contractions as combinations

What is left of a functional on a frame without its Gaussian weight, and each contraction of this
along the lines, is a finite combination of values of the functional.  The coefficients are Laurent
polynomials in `ħ`, and neither they nor the lists depend on the functional.

## Main definitions

* `FieldTheoryResults.BVBFV.IsConstantCombination`: a finite combination of values.
* `FieldTheoryResults.BVBFV.unweighted`: a contraction of what is left of a restricted functional.

## Main results

* `FieldTheoryResults.BVBFV.isConstantCombination_unweighted`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {A B : GradedSpace.{0}} {p : B.Point → Prop} {d : ℤ}

/-- The value `φ f` is a finite combination of values of `f` with Laurent polynomials in `ħ` as
coefficients, the same for all functionals `f`, on lists of the total degree `d` with entries as
in `p`. -/
def IsConstantCombination (p : B.Point → Prop) (d : ℤ)
    (φ : (List B.Point → StateRing) → StateRing) : Prop :=
  ∃ xs : List (LaurentPolynomial ℂ × List B.Point),
    (∀ x ∈ xs, (∀ y ∈ x.2, p y) ∧ B.listDegree x.2 = d) ∧
      ∀ f, φ f = (xs.map fun x => PowerSeries.C x.1 * f x.2).sum

theorem IsConstantCombination.list_sum {α : Type*} (xs : List α)
    {φ : α → (List B.Point → StateRing) → StateRing}
    (h : ∀ x ∈ xs, IsConstantCombination p d (φ x)) :
    IsConstantCombination p d fun f => (xs.map fun x => φ x f).sum := by
  induction xs with
  | nil => exact ⟨[], by simp, fun f => by simp⟩
  | cons x xs ih =>
    obtain ⟨as, ha, hΦ⟩ := h x List.mem_cons_self
    obtain ⟨bs, hb, hΨ⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨as ++ bs, fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c), fun f => ?_⟩
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hΦ, hΨ]

theorem IsConstantCombination.const_mul {φ : (List B.Point → StateRing) → StateRing}
    (h : IsConstantCombination p d φ) {c : StateRing}
    (hc : c ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range) :
    IsConstantCombination p d fun f => c * φ f := by
  obtain ⟨z, rfl⟩ := hc
  obtain ⟨as, ha, hΦ⟩ := h
  refine ⟨as.map fun a => (z * a.1, a.2), fun a h' => ?_, fun f => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h'
    exact ha b hb
  · simp only [hΦ, List.map_map, ← List.sum_map_mul_left, Function.comp_def, map_mul, mul_assoc]

/-- No combination at all gives zero. -/
theorem isConstantCombination_zero : IsConstantCombination p d fun _ => 0 :=
  ⟨[], by simp, fun _ => by simp⟩

variable {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- A contraction of what is left of a restricted functional without its Gaussian weight. -/
def unweighted (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ)
    (L : GradedMap (A.prod (lineSpace de)) B 0) (j : ℕ) (f : List B.Point → StateRing) :
    List (A.prod (lineSpace de)).Point → StateRing :=
  (seriesContraction de q A)^[j] (mul (exp (-seriesQuadratic de q A)) (comap L f))

/-- It is formal. -/
theorem unweighted_mem (hsymm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r)
    (L : GradedMap (A.prod (lineSpace de)) B 0) {f : List B.Point → StateRing}
    (hf : f ∈ formalFunctionals B StateRing) (j : ℕ) :
    unweighted de q L j f ∈ formalFunctionals (A.prod (lineSpace de)) StateRing := by
  induction j with
  | zero => exact mul_mem (exp_mem (neg_mem (seriesQuadratic_mem hsymm))) (comap_mem L hf)
  | succ j ih =>
    rw [unweighted, Function.iterate_succ_apply']
    exact seriesContraction_mem ih

/-- **Contractions of restricted functionals are combinations of their values.** -/
theorem isConstantCombination_unweighted (hdet : q.det ≠ 0)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) {L : GradedMap (A.prod (lineSpace de)) B 0}
    {p' : (A.prod (lineSpace de)).Point → Prop}
    (hL : ∀ x, p' x → ∀ y ∈ L.apply x, p y) (hp' : ∀ r, p' (unitLine de A r)) (j : ℕ)
    (l : List (A.prod (lineSpace de)).Point) (hl : ∀ x ∈ l, p' x) :
    IsConstantCombination p ((A.prod (lineSpace de)).listDegree l) fun f =>
      unweighted de q L j f l := by
  induction j generalizing l with
  | zero =>
    refine IsConstantCombination.list_sum _ fun s hs => ?_
    by_cases h : exp (-seriesQuadratic de q A) s.1 = 0
    · simpa [h] using isConstantCombination_zero
    have hs' := (length_and_degree_of_mem_splits hs).2
    rw [show _ = (0 : ℤ) from not_not.1 fun h' => h (hasDegree_exp_neg_seriesQuadratic hq s.1 h'),
      zero_add] at hs'
    simp only [← mul_assoc]
    refine IsConstantCombination.const_mul ?_
      (Subring.mul_mem _ (sign_mem_range hs) (exp_neg_seriesQuadratic_mem_range _))
    refine ⟨(L.choices s.2.1).map fun r => (1, r), fun c hc => ?_, fun f => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
      exact ⟨(marked_of_mem_choices L hL (fun x hx => hl x (mem_of_mem_splits_snd hs x hx)) hr).2,
        (listDegree_of_mem_choices _ hr).trans hs'⟩
    · simp only [List.map_map, Function.comp_def, map_one, one_mul]
      rfl
  | succ j ih =>
    have hsum : ∀ f, unweighted de q L (j + 1) f l =
        ((Finset.univ : Finset (Fin m × Fin m)).toList.map fun rs =>
          algebraMap ℝ StateRing (q⁻¹ rs.1 rs.2) *
            unweighted de q L j f (unitLine de A rs.1 :: unitLine de A rs.2 :: l)).sum := by
      intro f
      rw [unweighted, Function.iterate_succ_apply', Finset.sum_map_toList, Fintype.sum_prod_type]
      simp only [seriesContraction, Algebra.smul_def]
      rfl
    simp only [hsum]
    refine IsConstantCombination.list_sum _ fun rs _ => ?_
    by_cases h : q⁻¹ rs.1 rs.2 = 0
    · simpa [h] using isConstantCombination_zero
    have h' := ih (unitLine de A rs.1 :: unitLine de A rs.2 :: l) (by simpa [hp'] using hl)
    rw [listDegree_cons, listDegree_cons, ← add_assoc, show (A.prod (lineSpace de)).degree
      (unitLine de A rs.1).1 + (A.prod (lineSpace de)).degree (unitLine de A rs.2).1 = 0 from
      degree_add_eq_zero_of_inv_ne_zero hdet
        (fun a b hab => by_contra fun h' => hab (hq a b h')) h, zero_add] at h'
    exact h'.const_mul (algebraMap_mem_range _)

/-- **Truncated averages of restricted functionals are combinations of their values.** -/
theorem isConstantCombination_truncatedExpectation (hdet : q.det ≠ 0)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) {L : GradedMap (A.prod (lineSpace de)) B 0}
    {p' : (A.prod (lineSpace de)).Point → Prop} (hL : ∀ x, p' x → ∀ y ∈ L.apply x, p y)
    (hp' : ∀ r, p' (unitLine de A r)) (N : ℕ) (l : List A.Point)
    (hl : ∀ x ∈ l, p' (parameter de A x)) :
    IsConstantCombination p (A.listDegree l) fun f =>
      truncatedExpectation de q A N (unweighted de q L 0 f) l := by
  have h := IsConstantCombination.list_sum (p := p) (d := A.listDegree l) (List.range N) fun j _ =>
    IsConstantCombination.const_mul (c := wickCoefficient j)
      (listDegree_map (parameter de A) (fun _ => rfl) l ▸
        isConstantCombination_unweighted hdet hq hL hp' j (l.map (parameter de A)) fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact hl y hy) ⟨_, rfl⟩
  convert h using 1
  funext f
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

/-- A contraction that does not change the truncated average vanishes. -/
theorem coeff_iterate_seriesContraction_eq_zero_of_eq
    {g : List (A.prod (lineSpace de)).Point → StateRing} {l : List A.Point} {K N : ℕ}
    (h : PowerSeries.coeff K (truncatedExpectation de q A N g l) =
      PowerSeries.coeff K (truncatedExpectation de q A (N + 1) g l)) :
    PowerSeries.coeff K ((seriesContraction de q A)^[N] g (l.map (parameter de A))) = 0 := by
  rw [truncatedExpectation, truncatedExpectation, Finset.sum_range_succ, map_add, left_eq_add,
    wickCoefficient, constantCoefficient, PowerSeries.coeff_C_mul] at h
  have h2 := congrArg (hbarMonomial ((Complex.I / 2) ^ N / (N.factorial : ℂ))⁻¹ (-N) * ·) h
  rwa [mul_zero, ← mul_assoc, hbarMonomial_mul, inv_mul_cancel₀ (div_ne_zero (pow_ne_zero _
    (by simp)) (by exact_mod_cast N.factorial_ne_zero)), neg_add_cancel,
    show hbarMonomial 1 0 = 1 by simp [hbarMonomial], one_mul] at h2

section Map

variable {A' B' : GradedSpace.{0}} {φ : A.Point → A'.Point}

variable (de) in
/-- A map of variables, with the lines unchanged. -/
def mapLines (φ : A.Point → A'.Point) : (A.prod (lineSpace de)).Point →
    (A'.prod (lineSpace de)).Point
  | ⟨Sum.inl i, v⟩ => parameter de A' (φ ⟨i, v⟩)
  | ⟨Sum.inr r, t⟩ => ⟨Sum.inr r, t⟩

/-- The lines and the images of variables have the same degrees. -/
theorem degree_mapLines (hφ : ∀ x, A'.degree (φ x).1 = A.degree x.1)
    (x : (A.prod (lineSpace de)).Point) :
    (A'.prod (lineSpace de)).degree (mapLines de φ x).1 = (A.prod (lineSpace de)).degree x.1 := by
  obtain ⟨i | r, v⟩ := x
  exacts [hφ _, rfl]

/-- The weight does not see the other variables. -/
theorem exp_neg_seriesQuadratic_map (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (hφ : ∀ x, A'.degree (φ x).1 = A.degree x.1) (l : List (A.prod (lineSpace de)).Point) :
    exp (-seriesQuadratic de q A') (l.map (mapLines de φ)) = exp (-seriesQuadratic de q A) l := by
  rw [exp_comp_map _ (degree_mapLines hφ) (twist_neg_seriesQuadratic hq)]
  refine congrArg (exp · l) (funext fun k => neg_inj.2 ?_)
  rcases k with _ | ⟨⟨i | r, v⟩, _ | ⟨⟨j | s, w⟩, _ | ⟨z, k⟩⟩⟩ <;> rfl

/-- **Variables that the frame does not touch are parameters of the contractions.** -/
theorem unweighted_append (hdet : q.det ≠ 0) (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (hsymm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r)
    (hφ : ∀ x, A'.degree (φ x).1 = A.degree x.1) {L : GradedMap (A.prod (lineSpace de)) B 0}
    {L' : GradedMap (A'.prod (lineSpace de)) B' 0} {F : List B'.Point → StateRing}
    (hF : F ∈ formalFunctionals B' StateRing) {f : List B.Point → StateRing} (a : List A'.Point)
    (h : ∀ l, comap L' F (a.map (parameter de A') ++ l.map (mapLines de φ)) = comap L f l) (j : ℕ)
    (l : List (A.prod (lineSpace de)).Point) :
    unweighted de q L' j F (a.map (parameter de A') ++ l.map (mapLines de φ)) =
      unweighted de q L j f l := by
  induction j generalizing l with
  | zero =>
    refine (mul_exp_parameters_append hq a _ _).trans
      ((mul_comp_map _ (degree_mapLines hφ) _ _ l).trans ?_)
    simp only [exp_neg_seriesQuadratic_map hq hφ, h]
    rfl
  | succ j ih =>
    have hmem := unweighted_mem hsymm L' hF j
    rw [unweighted, unweighted, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (seriesContraction_append hdet hq _ hmem _).trans ?_
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      congrArg (_ • ·) (ih (unitLine de A r :: unitLine de A s :: l))

/-- **Variables that the frame does not touch are parameters of the truncated averages.** -/
theorem truncatedExpectation_append (hdet : q.det ≠ 0) (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (hsymm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r)
    (hφ : ∀ x, A'.degree (φ x).1 = A.degree x.1) {L : GradedMap (A.prod (lineSpace de)) B 0}
    {L' : GradedMap (A'.prod (lineSpace de)) B' 0} {F : List B'.Point → StateRing}
    (hF : F ∈ formalFunctionals B' StateRing) {f : List B.Point → StateRing} (a : List A'.Point)
    (h : ∀ l, comap L' F (a.map (parameter de A') ++ l.map (mapLines de φ)) = comap L f l) (N : ℕ)
    (l : List A.Point) :
    truncatedExpectation de q A' N (unweighted de q L' 0 F) (a ++ l.map φ) =
      truncatedExpectation de q A N (unweighted de q L 0 f) l := by
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [List.map_append, show (l.map φ).map (parameter de A') =
    (l.map (parameter de A)).map (mapLines de φ) by rw [List.map_map, List.map_map]; rfl]
  exact unweighted_append hdet hq hsymm hφ hF a h j _

end Map

end FieldTheoryResults.BVBFV
