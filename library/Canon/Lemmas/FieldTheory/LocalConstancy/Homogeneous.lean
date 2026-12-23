/-
Functionals of one polynomial degree on nested balls.
-/
import Canon.Lemmas.FieldTheory.BV.SlotPermutation
import Canon.Lemmas.FieldTheory.LocalConstancy.SlotLifting
import Canon.Lemmas.FieldTheory.LocalConstancy.SlotSquare

/-!
# One polynomial degree on nested balls

The places of a functional are shrunk from a ball to a smaller one, one after the other and in
each by induction on the degree of its letter; averaging over permutations keeps symmetry.

## Main results

* `BVTheory.IsConstantOnBalls.exists_sub_mem_update`: one place of a closed functional.
* `BVTheory.IsConstantOnBalls.exists_sub_mem_observableTerms`: symmetric functionals on
  nested balls.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {A : FieldOp E}
  {W : Fin k → Set (EuclideanSpace ℝ (Fin n))} {p q : ℤ}

/-- Two restrictions to degree words are one to their intersection. -/
theorem restrictDegree_restrictDegree (P Q : (Fin k → ℤ) → Prop) (F : Functional E k) :
    restrictDegree P (restrictDegree Q F) = restrictDegree (fun d => P d ∧ Q d) F := by
  classical
  funext w
  by_cases hw : IsSmoothKernel w
  · rw [restrictDegree_apply P _ hw, restrictDegree_apply Q F (hw.degreeMask P),
      restrictDegree_apply _ F hw]
    congr 1
    funext x α
    simp only [degreeMask]
    split_ifs <;> first | rfl | simp_all
  · rw [restrictDegree, if_neg hw, restrictDegree, if_neg hw]

/-- The restriction to no degree word is zero. -/
theorem restrictDegree_eq_zero {F : Functional E k} (hF : F ∈ slotTerms E W q)
    {P : (Fin k → ℤ) → Prop} (hP : ∀ α : Fin k → Fin E.size, ¬P fun i => E.degree (α i)) :
    restrictDegree P F = 0 := by
  classical
  funext w
  by_cases hw : IsSmoothKernel w
  · rw [restrictDegree_apply P F hw, show degreeMask P w = 0 from funext fun x => funext fun α => by
      simp [degreeMask, hP α], hF.1.map_zero]
    rfl
  · exact if_neg hw

/-- The derivation keeps the functionals supported in a product and raises the degree by one. -/
theorem IsFieldOperator.opDerivationSmooth_mem_slotTerms (hA : IsFieldOperator 1 A)
    {F : Functional E k} (hF : F ∈ slotTerms E W p) (hpq : p + 1 = q) :
    opDerivationSmooth A F ∈ slotTerms E W q := by
  rw [opDerivationSmooth_eq_sum]
  exact sum_mem fun i _ => hA.slotDerivation_mem i hF hpq

/-- A functional is the sum of its restrictions to the degrees of the letter in one place. -/
theorem sum_restrictDegree {F : Functional E k} (hF : F ∈ slotTerms E W q) (i : Fin k)
    {S : Finset ℤ} (hS : ∀ a, E.degree a ∈ S) :
    ∑ b ∈ S, restrictDegree (fun d => d i = b) F = F := by
  classical
  funext w
  rw [Finset.sum_apply]
  by_cases hw : IsSmoothKernel w
  · simp only [restrictDegree_apply _ F hw]
    rw [← hF.1.map_sum hF.2.1 S fun b _ => hw.degreeMask _]
    congr 1
    funext x α
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (E.degree (α i))]
    · simp [degreeMask]
    · exact fun b _ hb => by simp [degreeMask, Ne.symm hb]
    · exact fun h => absurd (hS (α i)) h
  · exact (Finset.sum_eq_zero fun b _ => if_neg hw).trans
      (hF.1.apply_of_not_isAdmissible w fun ha => hw ha.1).symm

variable {c c' : EuclideanSpace ℝ (Fin n)} {r r' : ℝ}

/-- **One place of a functional whose differential is already shrunk there.** -/
theorem IsConstantOnBalls.exists_sub_mem_update (h : IsConstantOnBalls A)
    (hA : IsFieldOperator 1 A)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) (hr : 0 < r) (hr' : 0 < r')
    (hsub : Metric.ball c r ⊆ Metric.ball c' r') (i : Fin k) (hW : ∀ j, IsOpen (W j))
    (hWi : W i = Metric.ball c' r') (hpq : p + 1 = q) {F : Functional E k}
    (hF : F ∈ slotTerms E W q)
    (hdF : opDerivationSmooth A F ∈ slotTerms E (update W i (Metric.ball c r)) (q + 1)) :
    ∃ H ∈ slotTerms E W p,
      F - opDerivationSmooth A H ∈ slotTerms E (update W i (Metric.ball c r)) q := by
  classical
  let W' := update W i (Metric.ball c r)
  let S : Finset ℤ := Finset.univ.image E.degree
  obtain ⟨lo, hlo⟩ : ∃ lo : ℤ, ∀ b ∈ S, lo ≤ b := S.bddBelow
  obtain ⟨hi, hhi⟩ : ∃ hi : ℤ, ∀ b ∈ S, b ≤ hi := S.bddAbove
  suffices ∀ m : ℕ, ∃ H ∈ slotTerms E W p, ∀ b < lo + (m : ℤ),
      restrictDegree (fun d => d i = b) (F - opDerivationSmooth A H) ∈ slotTerms E W' q by
    obtain ⟨H, hH, hb⟩ := this (hi + 1 - lo).toNat
    refine ⟨H, hH, ?_⟩
    rw [← sum_restrictDegree (sub_mem hF (hA.opDerivationSmooth_mem_slotTerms hH hpq)) i
      (S := S) fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)]
    exact sum_mem fun b hbS => hb b (by
      have h1 := hlo b hbS
      have h2 := hhi b hbS
      omega)
  intro m
  induction m with
  | zero =>
    refine ⟨0, zero_mem _, fun b hb => ?_⟩
    rw [_root_.map_zero, sub_zero, restrictDegree_eq_zero hF fun α hα => by
      have := hlo _ (Finset.mem_image_of_mem E.degree (Finset.mem_univ (α i)))
      simp only at hα
      omega]
    exact zero_mem _
  | succ m ih =>
    obtain ⟨H, hH, hbelow⟩ := ih
    set a : ℤ := lo + (m : ℤ)
    set G := F - opDerivationSmooth A H
    have hG : G ∈ slotTerms E W q := sub_mem hF (hA.opDerivationSmooth_mem_slotTerms hH hpq)
    have hdG : opDerivationSmooth A G ∈ slotTerms E W' (q + 1) := by
      rw [map_sub, opDerivationSmooth_square hA hA2 hH, sub_zero]
      exact hdF
    have hshift : ∀ (j : Fin k) (b : ℤ), j ≠ i →
        (fun d : Fin k → ℤ => update d j (d j + 1) i = b) = fun d => d i = b :=
      fun j b hj => funext fun d => by rw [update_of_ne (Ne.symm hj)]
    -- the derivation in the place of the component of degree `a` is shrunk
    have hdi : slotDerivation A i (restrictDegree (fun d => d i = a) G) ∈
        slotTerms E W' (q + 1) := by
      have e : slotDerivation A i (restrictDegree (fun d => d i = a) G) =
          restrictDegree (fun d => d i = a - 1) (opDerivationSmooth A G) -
            ∑ j ∈ Finset.univ.erase i,
              slotDerivation A j (restrictDegree (fun d => d i = a - 1) G) := by
        rw [eq_sub_iff_add_eq, hA.slotDerivation_restrictDegree]
        simp only [update_self]
        rw [show (fun d : Fin k → ℤ => d i + 1 = a) = fun d => d i = a - 1 from
          funext fun d => propext ⟨fun h => by omega, fun h => by omega⟩,
          Finset.sum_congr rfl fun j hj => by
            rw [hA.slotDerivation_restrictDegree, hshift j _ (Finset.ne_of_mem_erase hj)],
          Finset.add_sum_erase _ (fun j => restrictDegree (fun d => d i = a - 1)
            (slotDerivation A j G)) (Finset.mem_univ i), opDerivationSmooth_eq_sum]
        funext w
        by_cases hw : IsSmoothKernel w <;> simp [restrictDegree, hw, Finset.sum_apply]
      rw [e]
      exact sub_mem (restrictDegree_mem hdG _)
        (sum_mem fun j _ => hA.slotDerivation_mem j (hbelow (a - 1) (by omega)) rfl)
    obtain ⟨H₀, hH₀, hH₀e⟩ := h.exists_sub_slotDerivation_mem hA hr hr' hsub i hW hWi hpq
      (restrictDegree_mem hG fun d => d i = a) fun x hx => by
        have := hdi.2.2.1 hx i trivial
        simpa [W'] using this
    set H₁ := restrictDegree (fun d => d i = a + 1) H₀
    have hH₁ : H₁ ∈ slotTerms E W p := restrictDegree_mem hH₀ _
    have hdiH₁ : slotDerivation A i H₁ =
        restrictDegree (fun d => d i = a) (slotDerivation A i H₀) := by
      rw [hA.slotDerivation_restrictDegree]
      simp only [update_self, add_left_inj]
    refine ⟨H + H₁, add_mem hH hH₁, fun b hb => ?_⟩
    have hdH₁ : restrictDegree (fun d => d i = b) (opDerivationSmooth A H₁) =
        if b = a then slotDerivation A i H₁ else 0 := by
      rw [opDerivationSmooth_eq_sum,
        show restrictDegree (fun d => d i = b) (∑ j, slotDerivation A j H₁) =
          ∑ j, restrictDegree (fun d => d i = b) (slotDerivation A j H₁) from by
          funext w
          by_cases hw : IsSmoothKernel w <;> simp [restrictDegree, hw, Finset.sum_apply],
        Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h]
      · rw [hdiH₁, restrictDegree_restrictDegree]
        split_ifs with hba
        · subst hba
          simp only [and_self]
        · exact restrictDegree_eq_zero (hA.slotDerivation_mem i hH₀ rfl) fun α hα =>
            hba (hα.1.symm.trans hα.2)
      · rw [hA.slotDerivation_restrictDegree, hshift j _ hj, restrictDegree_restrictDegree]
        exact restrictDegree_eq_zero (hA.slotDerivation_mem j hH₀ rfl) fun α hα => by
          have := hα.1.symm.trans hα.2
          omega
    rw [map_add, ← sub_sub, restrictDegree_sub, hdH₁]
    split_ifs with hba
    · subst hba
      have e : restrictDegree (fun d => d i = a) G - slotDerivation A i H₁ =
          restrictDegree (fun d => d i = a)
            (restrictDegree (fun d => d i = a) G - slotDerivation A i H₀) := by
        rw [restrictDegree_sub _ (restrictDegree _ G), restrictDegree_restrictDegree, ← hdiH₁]
        simp only [and_self]
      rw [e]
      exact restrictDegree_mem hH₀e _
    · rw [sub_zero]
      exact hbelow b (by omega)

/-- The places of a functional may be shrunk one after another. -/
theorem IsConstantOnBalls.exists_sub_mem_powers (h : IsConstantOnBalls A)
    (hA : IsFieldOperator 1 A)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) (hr : 0 < r) (hr' : 0 < r')
    (hsub : Metric.ball c r ⊆ Metric.ball c' r') (hpq : p + 1 = q) {F : Functional E k}
    (hF : F ∈ slotTerms E (fun _ : Fin k => Metric.ball c' r') q)
    (hdF : opDerivationSmooth A F ∈ slotTerms E (fun _ : Fin k => Metric.ball c r) (q + 1)) :
    ∃ H ∈ slotTerms E (fun _ : Fin k => Metric.ball c' r') p,
      F - opDerivationSmooth A H ∈ slotTerms E (fun _ : Fin k => Metric.ball c r) q := by
  classical
  suffices ∀ S : Finset (Fin k), ∃ H ∈ slotTerms E (fun _ : Fin k => Metric.ball c' r') p,
      F - opDerivationSmooth A H ∈
        slotTerms E (fun j => if j ∈ S then Metric.ball c r else Metric.ball c' r') q by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, zero_mem _, ?_⟩
    simpa using hF
  | @insert i S hi ih =>
    obtain ⟨H, hH, hG⟩ := ih
    set WS := fun j : Fin k => if j ∈ S then Metric.ball c r else Metric.ball c' r'
    have hup : update WS i (Metric.ball c r) =
        fun j => if j ∈ insert i S then Metric.ball c r else Metric.ball c' r' :=
      funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [WS, hj]
    obtain ⟨H₁, hH₁, hH₁e⟩ := h.exists_sub_mem_update hA hA2 hr hr' hsub i (W := WS)
      (fun j => by simp only [WS]; split_ifs <;> exact Metric.isOpen_ball)
      (if_neg hi) hpq hG (by
        rw [map_sub, opDerivationSmooth_square hA hA2 hH, sub_zero]
        refine slotTerms_mono (fun j => ?_) _ hdF
        rw [hup]
        simp only
        split_ifs
        · exact subset_rfl
        · exact hsub)
    refine ⟨H + H₁, add_mem hH (slotTerms_mono (fun j => ?_) _ hH₁), ?_⟩
    · simp only [WS]
      split_ifs
      · exact hsub
      · exact subset_rfl
    · rw [map_add, ← sub_sub, ← hup]
      exact hH₁e

open scoped Classical in
/-- A functional composed with a permutation of the factors. -/
def permuteFunctional (π : Equiv.Perm (Fin k)) (F : Functional E k) : Functional E k :=
  fun s => if IsSmoothKernel s then F (reindex π s) else 0

/-- The average of a functional over the permutations of the factors. -/
def symmetrise (F : Functional E k) : Functional E k :=
  ((k.factorial : ℝ))⁻¹ • ∑ π : Equiv.Perm (Fin k), permuteFunctional π F

/-- A permuted functional has the same degree and its support in the permuted product. -/
theorem permuteFunctional_mem {U : Set (EuclideanSpace ℝ (Fin n))} {F : Functional E k}
    (hF : F ∈ slotTerms E (fun _ : Fin k => U) q) (π : Equiv.Perm (Fin k)) :
    permuteFunctional π F ∈ slotTerms E (fun _ : Fin k => U) q := by
  obtain ⟨h1, h2⟩ := hF.1.reindex_spec hF.2.1 π (H := permuteFunctional π F)
    (fun s hs => if_pos hs) fun s hs => if_neg hs
  refine ⟨h1, (hF.2.1.image (continuous_pi fun i => continuous_apply (π i))).of_isClosed_subset
    (isClosed_distSupport _) h2, fun x hx j _ => ?_, fun t ht h0 => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := h2 hx
    exact hF.2.2.1 hy (π j) trivial
  · rw [show permuteFunctional π F t = F (reindex π t) from if_pos ht.1]
    refine hF.2.2.2.apply_eq_zero hF.1 hF.2.1 (ht.1.reindex π) fun x α hα => ?_
    show koszulSign π α * t (x ∘ π) (α ∘ π) = 0
    rw [h0 _ _ (by rw [wordDegree_comp_perm]; exact hα), mul_zero]

/-- The average keeps degree and support. -/
theorem symmetrise_mem {U : Set (EuclideanSpace ℝ (Fin n))} {F : Functional E k}
    (hF : F ∈ slotTerms E (fun _ : Fin k => U) q) :
    symmetrise F ∈ slotTerms E (fun _ : Fin k => U) q :=
  Submodule.smul_mem _ _ (sum_mem fun π _ => permuteFunctional_mem hF π)

/-- The average is symmetric. -/
theorem isSymmetric_symmetrise (F : Functional E k) : IsSymmetric (symmetrise F) := fun ρ s hs => by
  simp only [symmetrise, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, permuteFunctional,
    if_pos hs.1, if_pos (hs.1.reindex ρ), reindex_reindex]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulRight ρ) fun π => F (reindex π s))

/-- The average of a symmetric functional is the functional. -/
theorem symmetrise_eq_self {U : Set (EuclideanSpace ℝ (Fin n))} {F : Functional E k}
    (hF : F ∈ slotTerms E (fun _ : Fin k => U) q) (hs : IsSymmetric F) : symmetrise F = F := by
  funext w
  simp only [symmetrise, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, permuteFunctional]
  by_cases hw : IsSmoothKernel w
  · simp only [if_pos hw, hs.apply_reindex hF.1 hF.2.1 _ hw, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_mul]
  · simp [hw, hF.1.apply_of_not_isAdmissible w fun ha => hw ha.1]

/-- The derivation commutes with averaging. -/
theorem opDerivationSmooth_symmetrise (hA : IsFieldOperator 1 A) (F : Functional E k) :
    opDerivationSmooth A (symmetrise F) = symmetrise (opDerivationSmooth A F) := by
  rw [symmetrise, symmetrise, map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun π _ => funext fun w => ?_)
  by_cases hw : IsSmoothKernel w
  · rw [opDerivationSmooth_apply A _ hw, permuteFunctional, if_pos hw,
      opDerivationSmooth_apply A F (hw.reindex π),
      ← (hA.isOddFieldMap odd_one).opDerivation_reindex F π hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_pos (hA.isSmoothKernel_applyAt 1 i hw.parity)
  · rw [permuteFunctional, if_neg hw]
    exact if_neg hw

/-- The average is additive. -/
theorem symmetrise_sub (F G : Functional E k) :
    symmetrise (F - G) = symmetrise F - symmetrise G := by
  funext w
  by_cases hw : IsSmoothKernel w <;>
    simp [symmetrise, permuteFunctional, hw, Finset.sum_sub_distrib, mul_sub]

/-- The coefficients of observables are functionals supported in powers. -/
theorem observableTerms_le_slotTerms {U : Set (EuclideanSpace ℝ (Fin n))} :
    observableTerms E k U q ≤ slotTerms E (fun _ : Fin k => U) q := by
  rintro F ⟨hd, hU, -, hdeg⟩
  refine ⟨hd, hU.isCompact_distSupport, ?_, hdeg⟩
  obtain ⟨C, hCU, -, hs⟩ := hU
  exact hs.trans (pi_mono fun _ _ => hCU)

/-- Symmetric functionals supported in a power are coefficients of observables. -/
theorem mem_observableTerms_of_slotTerms {U : Set (EuclideanSpace ℝ (Fin n))} {F : Functional E k}
    (hF : F ∈ slotTerms E (fun _ : Fin k => U) q) (hs : IsSymmetric F) :
    F ∈ observableTerms E k U q :=
  ⟨hF.1, ⟨⋃ j, (fun x : Fin k → EuclideanSpace ℝ (Fin n) => x j) '' distSupport F,
    iUnion_subset fun j => image_subset_iff.2 fun _ hx => hF.2.2.1 hx j trivial,
    isCompact_iUnion fun j => hF.2.1.image (continuous_apply j),
    fun x hx j _ => mem_iUnion.2 ⟨j, x, hx, rfl⟩⟩, hs, hF.2.2.2⟩

/-- **Functionals of one polynomial degree on nested balls**: if the differential of one on the
larger ball lives on the smaller, then so does it up to a differential. -/
theorem IsConstantOnBalls.exists_sub_mem_observableTerms (h : IsConstantOnBalls A)
    (hA : IsFieldOperator 1 A)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) (hr : 0 < r) (hr' : 0 < r')
    (hsub : Metric.ball c r ⊆ Metric.ball c' r') (hpq : p + 1 = q) {F : Functional E k}
    (hF : F ∈ observableTerms E k (Metric.ball c' r') q)
    (hdF : opDerivationSmooth A F ∈ observableTerms E k (Metric.ball c r) (q + 1)) :
    ∃ H ∈ observableTerms E k (Metric.ball c' r') p,
      F - opDerivationSmooth A H ∈ observableTerms E k (Metric.ball c r) q := by
  obtain ⟨H, hH, hG⟩ := h.exists_sub_mem_powers hA hA2 hr hr' hsub hpq
    (observableTerms_le_slotTerms hF) (observableTerms_le_slotTerms hdF)
  refine ⟨symmetrise H, mem_observableTerms_of_slotTerms (symmetrise_mem hH)
    (isSymmetric_symmetrise H), ?_⟩
  have e : F - opDerivationSmooth A (symmetrise H) = symmetrise (F - opDerivationSmooth A H) := by
    rw [symmetrise_sub, symmetrise_eq_self (observableTerms_le_slotTerms hF) hF.2.2.1,
      opDerivationSmooth_symmetrise hA]
  rw [e]
  exact mem_observableTerms_of_slotTerms (symmetrise_mem hG) (isSymmetric_symmetrise _)

end BVTheory
