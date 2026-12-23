/-
The coefficients of forms as Clifford elements.
-/
import Canon.Lemmas.Clifford.DimensionFour.Forms
import Canon.Lemmas.Manifold.HodgeDecomposition.GradingFour

/-!
# Coefficients of forms as Clifford elements

A set of indices gives the product of the generators in increasing order, and the coefficients
of a form the combination of these products.  Clifford multiplication of coefficients goes to the
product with a generator, an orthogonal change of frame is respected, and in dimension four the
signature grading goes to the grading of `S⁺ ⊕ S⁻`.

## Main definitions

* `CliffordFour.setWord`, `CliffordFour.formValue`.
* `CliffordFour.spinorValue`: the complex combinations, all endomorphisms of spinors.

## Main results

* `CliffordFour.IsCliffordFamily.mul_formValue`, `CliffordFour.IsCliffordFamily.formValue_pull`.
* `CliffordFour.IsSpinFrame.grading_mul_formValue`, `spinorValue_bijective`.
-/

open Finset

noncomputable section

namespace FormCoeff

variable {n : ℕ}

/-- The sign of Clifford multiplication of a monomial by a generator. -/
def cliffordSign (a : Fin n) (S : Finset (Fin n)) : ℤ :=
  if a ∈ S then -HodgeRiemann.Coord.placeSign a S else HodgeRiemann.Coord.placeSign a S

/-- A set with one index taken out or put in. -/
def toggle (a : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if a ∈ S then S.erase a else insert a S

/-- **Clifford multiplication of a monomial.** -/
theorem clifford_single (a : Fin n) (S : Finset (Fin n)) :
    clifford a (EuclideanSpace.single S (1 : ℝ)) =
      (cliffordSign a S : ℝ) • EuclideanSpace.single (toggle a S) (1 : ℝ) := by
  ext T
  simp only [clifford, sub_apply, PiLp.sub_apply, wedge_apply, contraction_apply,
    PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, cliffordSign, toggle]
  by_cases ha : a ∈ S
  · rw [if_pos ha, if_pos ha]
    by_cases hT : T = S.erase a
    · subst hT
      simp [insert_erase ha, posSign, HodgeRiemann.Coord.placeSign_erase ha]
    · by_cases haT : a ∈ T
      · rw [if_pos haT, if_pos haT, if_neg hT, if_neg fun h : T.erase a = S =>
          notMem_erase a T (h.symm ▸ ha)]
        simp
      · rw [if_neg haT, if_neg haT, if_neg hT, if_neg fun h : insert a T = S =>
          hT (by rw [← h, erase_insert haT])]
        simp
  · rw [if_neg ha, if_neg ha]
    by_cases hT : T = insert a S
    · subst hT
      simp [erase_insert ha, posSign, HodgeRiemann.Coord.placeSign_insert ha]
    · by_cases haT : a ∈ T
      · rw [if_pos haT, if_pos haT, if_neg hT, if_neg fun h : T.erase a = S =>
          hT (by rw [← h, insert_erase haT])]
        simp
      · rw [if_neg haT, if_neg haT, if_neg hT, if_neg fun h : insert a T = S =>
          ha (h ▸ mem_insert_self a T)]
        simp

/-- A monomial with a smaller index put in is a product with that covector. -/
theorem single_insert {a : Fin n} {S : Finset (Fin n)} (h : ∀ x ∈ S, a < x) :
    EuclideanSpace.single (insert a S) (1 : ℝ) = wedge a (EuclideanSpace.single S (1 : ℝ)) := by
  rw [← algCoeff_monomial, monomial_insert h, algCoeff_covector_mul, algCoeff_monomial]

/-- A pullback keeps functions. -/
theorem pull_single_empty (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pull L (EuclideanSpace.single (∅ : Finset (Fin n)) (1 : ℝ)) =
      EuclideanSpace.single (∅ : Finset (Fin n)) (1 : ℝ) := by
  rw [← algCoeff_monomial]
  show algCoeff (ExteriorAlgebra.map L.toLinearMap.dualMap (ofCoeff (algCoeff _))) = _
  rw [ofCoeff_algCoeff, monomial_empty, map_one]

/-- The contraction of a function vanishes. -/
theorem contraction_single_empty (a : Fin n) :
    contraction a (EuclideanSpace.single (∅ : Finset (Fin n)) (1 : ℝ)) = 0 := by
  ext T
  rw [contraction_apply]
  split_ifs <;> simp [insert_ne_empty]

/-- Linear maps of coefficients agree when they do on monomials. -/
theorem linearMap_ext {V : Type*} [AddCommGroup V] [Module ℝ V] {f f' : Coeff n →ₗ[ℝ] V}
    (h : ∀ S, f (EuclideanSpace.single S 1) = f' (EuclideanSpace.single S 1)) : f = f' :=
  (EuclideanSpace.basisFun (Finset (Fin n)) ℝ).toBasis.ext fun S => by simpa using h S

variable {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  (hL : ∀ i j, ∑ k, L (stdBasis n k) i * L (stdBasis n k) j = if i = j then 1 else 0)
include hL

/-- The contraction with the pullback along an orthogonal map. -/
theorem pull_contraction (u : Coeff n) (i : Fin n) :
    pull L (contraction i u) = ∑ k, L (stdBasis n k) i • contraction k (pull L u) := by
  have key : ∀ S i, pull L (contraction i (EuclideanSpace.single S (1 : ℝ))) =
      ∑ k, L (stdBasis n k) i • contraction k (pull L (EuclideanSpace.single S 1)) := by
    intro S
    induction S using Finset.induction_on_min with
    | empty =>
      intro i
      simp only [pull_single_empty, contraction_single_empty, map_zero, smul_zero, sum_const_zero]
    | insert a S h ih =>
      intro i
      rw [single_insert h]
      set v := EuclideanSpace.single S (1 : ℝ)
      have h1 : contraction i (wedge a v) = (if a = i then v else 0) - wedge a (contraction i v) :=
        eq_sub_of_add_eq' (wedge_contraction_add a i v)
      have h2 : ∀ k l, contraction k (wedge l (pull L v)) =
          (if l = k then pull L v else 0) - wedge l (contraction k (pull L v)) := fun k l =>
        eq_sub_of_add_eq' (wedge_contraction_add l k _)
      rw [h1, map_sub, pull_wedge, pull_wedge, ih]
      simp only [map_sum, map_smul, h2, smul_sub, sum_sub_distrib, smul_sum]
      congr 1
      · rw [apply_ite (pull L) (a = i), map_zero]
        simp only [smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true, smul_smul, ← sum_smul,
          hL i a]
        by_cases hai : a = i
        · subst hai
          simp
        · simp [hai, Ne.symm hai]
      · rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => smul_comm _ _ _
  have h := linearMap_ext (f := (pull L).toLinearMap.comp (contraction i).toLinearMap)
    (f' := ∑ k, L (stdBasis n k) i • (contraction k).toLinearMap.comp (pull L).toLinearMap)
    fun S => by simpa using key S i
  simpa using LinearMap.congr_fun h u

/-- Clifford multiplication with the pullback along an orthogonal map. -/
theorem pull_clifford (u : Coeff n) (i : Fin n) :
    pull L (clifford i u) = ∑ k, L (stdBasis n k) i • clifford k (pull L u) := by
  simp only [clifford, sub_apply, map_sub, pull_wedge, pull_contraction hL, smul_sub,
    sum_sub_distrib]

end FormCoeff

namespace CliffordFour

open FormCoeff

variable {A : Type*} [Ring A] [Algebra ℝ A] {n : ℕ} {γ : Fin n → A}

/-- The product of the generators of a set in increasing order. -/
def setWord (γ : Fin n → A) (S : Finset (Fin n)) : A := word γ (S.sort (· ≤ ·))

omit [Algebra ℝ A] in
/-- The word of a set is the word of its increasing enumeration. -/
theorem setWord_eq_word (γ : Fin n → A) (S : Finset (Fin n)) :
    setWord γ S = word γ (List.ofFn (S.orderEmbOfFin rfl)) := by
  rw [List.ofFn_eq_map, listMap_orderEmbOfFin_finRange]
  rfl

omit [Algebra ℝ A] in
/-- The word of no index is one. -/
theorem setWord_empty (γ : Fin n → A) : setWord γ ∅ = 1 := by
  simp [setWord, word]

omit [Algebra ℝ A] in
/-- The word of a set with a smaller index put in. -/
theorem setWord_insert (γ : Fin n → A) {a : Fin n} {S : Finset (Fin n)} (h : ∀ x ∈ S, a < x) :
    setWord γ (insert a S) = γ a * setWord γ S := by
  rw [setWord, sort_insert _ (fun b hb => (h b hb).le) fun ha => lt_irrefl a (h a ha)]
  simp [setWord, word]

omit [Algebra ℝ A] in
/-- A generator times the word of a set. -/
theorem IsCliffordFamily.mul_setWord (hγ : IsCliffordFamily γ) (S : Finset (Fin n)) (a : Fin n) :
    γ a * setWord γ S = cliffordSign a S • setWord γ (toggle a S) := by
  induction S using Finset.induction_on_min generalizing a with
  | empty =>
    simp [cliffordSign, toggle, HodgeRiemann.Coord.placeSign, setWord, word]
  | insert m S h ih =>
    have hm : m ∉ S := fun hm => lt_irrefl m (h m hm)
    rcases lt_trichotomy a m with ha | rfl | ha
    · have hS : ∀ x ∈ insert m S, a < x := fun x hx => by
        rcases mem_insert.1 hx with rfl | hx
        exacts [ha, ha.trans (h x hx)]
      have hn : a ∉ insert m S := fun hn => lt_irrefl a (hS a hn)
      rw [cliffordSign, toggle, if_neg hn, if_neg hn, setWord_insert γ hS,
        HodgeRiemann.Coord.placeSign, filter_false_of_mem fun x hx => (hS x hx).le.not_gt]
      simp
    · rw [cliffordSign, toggle, if_pos (mem_insert_self a S), if_pos (mem_insert_self a S),
        erase_insert hm, setWord_insert γ h, ← mul_assoc, hγ.sq, neg_one_mul,
        HodgeRiemann.Coord.placeSign_insert hm, HodgeRiemann.Coord.placeSign,
        filter_false_of_mem fun x hx => (h x hx).le.not_gt]
      simp
    · have ht : toggle a (insert m S) = insert m (toggle a S) := by
        simp only [toggle, mem_insert, ha.ne', false_or]
        split_ifs
        · rw [erase_insert_of_ne ha.ne]
        · rw [insert_comm]
      have hlt : ∀ x ∈ toggle a S, m < x := fun x hx => by
        unfold toggle at hx
        split_ifs at hx
        · exact h x (mem_of_mem_erase hx)
        · rcases mem_insert.1 hx with rfl | hx
          exacts [ha, h x hx]
      rw [ht, setWord_insert γ h, setWord_insert γ hlt, ← mul_assoc, hγ.anticomm ha.ne', neg_mul,
        mul_assoc, ih, mul_smul_comm, ← neg_zsmul]
      refine congrArg (· • _) ?_
      simp only [cliffordSign, mem_insert, ha.ne', false_or,
        HodgeRiemann.Coord.placeSign_insert hm, ha, if_true]
      split_ifs <;> simp

/-- The Clifford element of the coefficients of a form. -/
def formValue (γ : Fin n → A) : Coeff n →ₗ[ℝ] A where
  toFun u := ∑ S, u S • setWord γ S
  map_add' u v := by simp [add_smul, sum_add_distrib]
  map_smul' r u := by simp [smul_sum, smul_smul]

/-- The value of `formValue`. -/
theorem formValue_apply (γ : Fin n → A) (u : Coeff n) :
    formValue γ u = ∑ S, u S • setWord γ S := rfl

/-- The element of a monomial is its word. -/
theorem formValue_single (γ : Fin n → A) (S : Finset (Fin n)) :
    formValue γ (EuclideanSpace.single S (1 : ℝ)) = setWord γ S := by
  simp [formValue_apply]

/-- **A generator times the element of a form is the element of its Clifford product.** -/
theorem IsCliffordFamily.mul_formValue (hγ : IsCliffordFamily γ) (a : Fin n) (u : Coeff n) :
    γ a * formValue γ u = formValue γ (FormCoeff.clifford a u) := by
  have h := FormCoeff.linearMap_ext (f := (LinearMap.mulLeft ℝ (γ a)).comp (formValue γ))
    (f' := (formValue γ).comp (FormCoeff.clifford a).toLinearMap) fun S => by
      simp [formValue_single, hγ.mul_setWord, clifford_single, Int.cast_smul_eq_zsmul]
  simpa using LinearMap.congr_fun h u

/-- **An orthogonal change of frame keeps the element of a form.** -/
theorem IsCliffordFamily.formValue_pull {γ' : Fin n → A}
    (hγ' : IsCliffordFamily γ') {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : ∀ i j, ∑ k, L (stdBasis n k) i * L (stdBasis n k) j = if i = j then 1 else 0)
    (hγL : ∀ k, γ' k = ∑ j, L (stdBasis n k) j • γ j) (u : Coeff n) :
    formValue γ' (pull L u) = formValue γ u := by
  have key : ∀ S, formValue γ' (pull L (EuclideanSpace.single S (1 : ℝ))) = setWord γ S := by
    intro S
    induction S using Finset.induction_on_min with
    | empty => rw [pull_single_empty, formValue_single, setWord_empty, setWord_empty]
    | insert a S h ih =>
      have ha : a ∉ S := fun ha => lt_irrefl a (h a ha)
      have e : EuclideanSpace.single (insert a S) (1 : ℝ) =
          FormCoeff.clifford a (EuclideanSpace.single S (1 : ℝ)) := by
        rw [clifford_single, cliffordSign, toggle, if_neg ha, if_neg ha,
          HodgeRiemann.Coord.placeSign, filter_false_of_mem fun x hx => (h x hx).le.not_gt]
        simp
      rw [e, pull_clifford hL, map_sum, setWord_insert γ h]
      simp only [map_smul, ← hγ'.mul_formValue, ih, hγL, sum_mul, smul_sum, smul_smul,
        smul_mul_assoc]
      rw [sum_comm]
      simp only [← sum_smul, hL a, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true]
  have h := FormCoeff.linearMap_ext (f := (formValue γ').comp (pull L).toLinearMap)
    (f' := formValue γ) fun S => by simpa [formValue_single] using key S
  simpa using LinearMap.congr_fun h u

section Spinor

open Matrix

/-- The sign of the four generators on a monomial is minus the grading sign of its complement. -/
theorem gradingSign_eq_cliffordSign (S : Finset (Fin 4)) :
    gradingSign Sᶜ = -((cliffordSign 0 (toggle 1 (toggle 2 (toggle 3 S))) *
      cliffordSign 1 (toggle 2 (toggle 3 S)) * cliffordSign 2 (toggle 3 S) *
        cliffordSign 3 S : ℤ) : ℝ) := by
  have h : starSign Sᶜ = ((∏ a ∈ Sᶜ, HodgeRiemann.Coord.placeSign a S : ℤ) : ℝ) := by
    simp [starSign, shuffleSign, posSign, compl_compl]
  have key : ∀ S : Finset (Fin 4),
      -(-1 : ℤ) ^ (S.card * (S.card + 1) / 2) * (∏ a ∈ Sᶜ, HodgeRiemann.Coord.placeSign a S) =
        -(cliffordSign 0 (toggle 1 (toggle 2 (toggle 3 S))) *
          cliffordSign 1 (toggle 2 (toggle 3 S)) * cliffordSign 2 (toggle 3 S) *
            cliffordSign 3 S) := by decide +kernel
  rw [gradingSign, compl_compl, h]
  exact_mod_cast key S

/-- **The signature grading is minus the product with the volume element.** -/
theorem signatureGrading_eq_clifford (u : Coeff 4) :
    signatureGrading u = -FormCoeff.clifford 0
      (FormCoeff.clifford 1 (FormCoeff.clifford 2 (FormCoeff.clifford 3 u))) := by
  have h := FormCoeff.linearMap_ext (f := signatureGrading.toLinearMap)
    (f' := (-(FormCoeff.clifford 0).comp ((FormCoeff.clifford 1).comp
      ((FormCoeff.clifford 2).comp (FormCoeff.clifford 3)))).toLinearMap) fun S => by
    have ht : toggle 0 (toggle 1 (toggle 2 (toggle 3 S))) = Sᶜ := by
      revert S; decide +kernel
    simp only [ContinuousLinearMap.coe_coe, _root_.neg_apply, ContinuousLinearMap.comp_apply,
      clifford_single, map_smul, smul_smul, ht, ← neg_smul]
    ext T
    rw [signatureGrading_apply, PiLp.smul_apply, PiLp.single_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hT : T = Sᶜ
    · subst hT
      rw [gradingSign_eq_cliffordSign]
      push_cast
      simp [mul_comm, mul_assoc]
    · rw [if_neg hT, if_neg fun hc : Tᶜ = S => hT (by rw [← hc, compl_compl])]
      simp
  simpa using LinearMap.congr_fun h u

variable {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (hc : IsSpinFrame c)
include hc

/-- **The grading of spinors is the signature grading of forms.** -/
theorem IsSpinFrame.grading_mul_formValue (u : Coeff 4) :
    grading * formValue (spinGamma c) u = formValue (spinGamma c) (signatureGrading u) := by
  have hγ := hc.isCliffordFamily
  rw [signatureGrading_eq_clifford, map_neg, ← hγ.mul_formValue, ← hγ.mul_formValue,
    ← hγ.mul_formValue, ← hγ.mul_formValue, ← neg_neg grading, ← hc.volume_eq, neg_mul, volume]
  simp only [Matrix.mul_assoc]

omit hc in
/-- The complex combinations of the words of the sets. -/
def spinorValue (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (Finset (Fin 4) → ℂ) →ₗ[ℂ] Matrix Spinor Spinor ℂ :=
  Fintype.linearCombination ℂ (setWord (spinGamma c))

omit hc in
/-- Real coefficients give their element. -/
theorem spinorValue_ofReal (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (u : Coeff 4) :
    spinorValue c (fun S => (u S : ℂ)) = formValue (spinGamma c) u := by
  simp [spinorValue, Fintype.linearCombination_apply, formValue_apply, Complex.coe_smul]

omit hc in
/-- The coefficient of a set in an endomorphism of spinors. -/
def wordCoeff (c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix Spinor Spinor ℂ →ₗ[ℂ] (Finset (Fin 4) → ℂ) :=
  (4 : ℂ)⁻¹ • LinearMap.pi fun S =>
    (traceLinearMap Spinor ℂ ℂ).comp (LinearMap.mulLeft ℂ (setWord (spinGamma c) S)ᴴ)

/-- The coefficients of a combination of words. -/
theorem IsSpinFrame.wordCoeff_spinorValue (z : Finset (Fin 4) → ℂ) :
    wordCoeff c (spinorValue c z) = z := by
  have hW : ∀ S T : Finset (Fin 4),
      Matrix.trace ((setWord (spinGamma c) S)ᴴ * setWord (spinGamma c) T) = if S = T then 4 else 0 := by
    intro S T
    rw [setWord_eq_word, setWord_eq_word]
    split
    · subst T
      rw [hc.conjTranspose_word_mul]
      simp [Spinor]
    · rename_i hST
      refine hc.trace_word_word (RelEmbedding.injective _) (RelEmbedding.injective _) ?_
      simpa using hST
  funext S
  simp [wordCoeff, spinorValue, Fintype.linearCombination_apply, hW]

/-- **Every endomorphism of spinors is a complex form, in one way.** -/
theorem IsSpinFrame.spinorValue_bijective : Function.Bijective (spinorValue c) := by
  have hinj : Function.Injective (spinorValue c) :=
    Function.LeftInverse.injective hc.wordCoeff_spinorValue
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_matrix, Module.finrank_fintype_fun_eq_card]
    simp [Spinor])).1 hinj⟩

/-- An endomorphism from its coefficients. -/
theorem IsSpinFrame.spinorValue_wordCoeff (X : Matrix Spinor Spinor ℂ) :
    spinorValue c (wordCoeff c X) = X := by
  obtain ⟨z, rfl⟩ := hc.spinorValue_bijective.2 X
  rw [hc.wordCoeff_spinorValue]

end Spinor

end CliffordFour
