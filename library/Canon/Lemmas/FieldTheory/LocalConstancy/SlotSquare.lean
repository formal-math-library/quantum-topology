/-
The derivation of functionals of a square-zero operator squares to zero.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.SlotSplit
import Canon.Lemmas.FieldTheory.LocalConstancy.SlotTerms

/-!
# The square of the derivation

The parts in the places of the derivation induced by an operator of degree one anticommute, and
each squares to zero when the operator does.  On functionals of finite order it is enough to
check this on products.

## Main results

* `BVTheory.eq_zero_of_insertSlot`: products determine a functional.
* `BVTheory.slotDerivation_add_swap`: the anticommutation.
* `BVTheory.opDerivationSmooth_square`: the derivation squares to zero.
-/

open scoped Manifold ContDiff Topology
open Set Function JetBoundedForm JetTensor

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {A : FieldOp E}

/-- The derivation is the sum of its parts in the places. -/
theorem opDerivationSmooth_eq_sum (A : FieldOp E) (F : Functional E k) :
    opDerivationSmooth A F = ∑ i, slotDerivation A i F := funext fun w => by
  rw [Finset.sum_apply]
  by_cases hw : IsSmoothKernel w
  · rw [opDerivationSmooth_apply A F hw]
    exact Finset.sum_congr rfl fun i _ => (slotDerivation_apply A i F hw).symm
  · exact (if_neg hw).trans (Finset.sum_eq_zero fun i _ => if_neg hw).symm

/-- A functional with compact support that kills the products split at one place is zero. -/
theorem eq_zero_of_insertSlot {F : Functional E k} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (i : Fin k)
    (h0 : ∀ γ u g, F (insertSlot i γ (tmul u g)).1 = 0) : F = 0 := by
  obtain ⟨LG, hLG, -, NG, KG, hKG, hGb⟩ := hF.exists_bound hFc isOpen_univ (subset_univ _)
  funext s
  by_cases hs : IsSmoothKernel s
  · let Gl := functionalForm hF hFc
    let w : smoothArrays E k := ⟨s, isSmoothKernel_iff_contDiff.1 hs⟩
    show Gl w = 0
    rw [← sum_insertSlot_extractSlot i w, map_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    obtain ⟨Kt, hKt, htr⟩ := exists_norm_transfer_le (insertWord i γ) (splitMap n i) NG
    have e := eq_zero_of_tmul (A := Fin 1 → Fin E.size)
      (L₁ := (fun x : Fin k → EuclideanSpace ℝ (Fin n) => fun _ : Fin 1 => x i) '' LG)
      (L₂ := (fun x : Fin k → EuclideanSpace ℝ (Fin n) => fun j : Rest i => x j.1) '' LG)
      (hLG.image (continuous_pi fun _ => continuous_apply i))
      (hLG.image (continuous_pi fun j => continuous_apply _)) (N := NG) (K := KG * Kt)
      (Gl.comp (insertSlot i γ))
      (fun f a ha hb => (hGb _ (isSmoothKernel_smoothArrays (insertSlot i γ f)) (Kt * a)
        (mul_nonneg hKt ha) fun m hm x hx => htr f x a ha
          (fun l hl => hb l hl _ ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩) m hm).trans_eq (by ring))
      fun u g => h0 γ u g
    exact LinearMap.congr_fun e (extractSlot i γ w)
  · exact hF.apply_of_not_isAdmissible s fun ha => hs ha.1

/-- An operator in one place twice is zero when the operator squares to zero. -/
theorem slotOperator_slotOperator_self (hA : IsFieldOperator 1 A)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) (i : Fin k)
    (w : smoothArrays E k) : slotOperator hA i (slotOperator hA i w) = 0 := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  refine Subtype.ext <| funext fun x => funext fun α => ?_
  let v := slotField i x α (parity w.1)
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v :=
    (isSmoothKernel_smoothArrays w).parity.contMDiff_slotField i x α
  let σ : ℝ := (-1) ^ ((1 : ℤ) * ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j)) *
    (-1) ^ (∑ j : Rest i, E.degree (α j.1))
  have hs : slotField i x α (parity (applyAt 1 A i (parity w.1))) = σ • signField E (A v) := by
    funext y c
    have hsum : ∑ j ∈ Finset.univ.filter (· < i), E.degree (update α i c j) =
        ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j) := Finset.sum_congr rfl fun j hj => by
      rw [update_of_ne (ne_of_lt (Finset.mem_filter.1 hj).2)]
    have hfield : slotField i (update x i y) (update α i c) (parity w.1) = v := by
      funext z d; simp [slotField, v]
    have hdeg : E.wordDegree (update α i c) = E.degree c + ∑ j : Rest i, E.degree (α j.1) := by
      rw [FieldBundle.wordDegree, Fintype.sum_eq_add_sum_subtype_ne _ i, update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [update_of_ne j.2])
    show (-1 : ℝ) ^ E.wordDegree (update α i c) *
      applyAt 1 A i (parity w.1) (update x i y) (update α i c) = _
    rw [applyAt_eq, hsum, hfield, update_self, update_self, hdeg,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    show _ = σ * ((-1) ^ E.degree c * A v y c)
    simp only [σ]
    ring
  have hAv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (A v) := hr.contMDiff_apply v hv
  have hsA : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (signField E (A v)) :=
    contMDiff_pi_space.2 fun c => contMDiff_const.mul (contMDiff_pi_space.1 hAv c)
  show applyAt 1 A i (parity (applyAt 1 A i (parity w.1))) x α = 0
  rw [applyAt_eq, hs, hr.map_smul _ _ hsA, hA.apply_signField hAv, hA2 v hv]
  simp [signField]

/-- The operator in another place on a product split at the `i`-th place: the sign of the first
factor and a scalar that does not depend on it. -/
theorem exists_slotOperator_insertSlot_tmul_of_ne (hA : IsFieldOperator 1 A) {i j : Fin k}
    (hij : i ≠ j) (γ : Rest i → Fin E.size)
    (g : smoothMaps (Rest i → EuclideanSpace ℝ (Fin n)) ℝ) :
    ∃ Φ : (Rest i → EuclideanSpace ℝ (Fin n)) → (Rest i → Fin E.size) → ℝ,
      (∀ y ρ, (∀ l : Rest i, l.1 ≠ j → E.degree (ρ l) = E.degree (γ l)) ∧
        E.degree (ρ ⟨j, Ne.symm hij⟩) = E.degree (γ ⟨j, Ne.symm hij⟩) + 1 ∨ Φ y ρ = 0) ∧
      ∀ (u : smoothArrays E 1) x α,
        (slotOperator hA j (insertSlot i γ (tmul u g))).1 x α =
          Φ (fun l => x l.1) (fun l => α l.1) *
            ((if i < j then 1 else (-1 : ℝ) ^ E.degree (α i)) *
              u.1 (fun _ => x i) fun _ => α i) := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  classical
  let j' : Rest i := ⟨j, Ne.symm hij⟩
  let ψ : (Rest i → EuclideanSpace ℝ (Fin n)) → (Rest i → Fin E.size) →
      EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ := fun y ρ z c =>
    if update ρ j' c = γ then (-1 : ℝ) ^ (∑ l, E.degree (γ l)) * g.1 (update y j' z) else 0
  have hψ : ∀ y ρ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (ψ y ρ) := fun y ρ =>
    contMDiff_pi_space.2 fun c => by
      by_cases h : update ρ j' c = γ
      · simp only [ψ, if_pos h]
        refine contMDiff_const.mul (ContDiff.contMDiff ?_)
        exact (show ContDiff ℝ ∞ g.1 from g.2).comp (contDiff_pi.2 fun l => by
          rcases eq_or_ne l j' with rfl | hl
          · simp only [update_self]; exact contDiff_id
          · simpa [hl] using contDiff_const)
      · simpa [ψ, h] using contMDiff_const
  refine ⟨fun y ρ => (-1 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Rest i => l.1 < j),
    E.degree (ρ l)) * A (ψ y ρ) (y j') (ρ j'), fun y ρ => ?_, fun u x α => ?_⟩
  · by_cases h : (∀ l : Rest i, l.1 ≠ j → E.degree (ρ l) = E.degree (γ l)) ∧
        E.degree (ρ j') = E.degree (γ j') + 1
    · exact .inl h
    · refine .inr ?_
      show _ * _ = (0 : ℝ)
      rw [hA.apply_eq_zero _ (hψ y ρ) (ρ j') (y j') fun z c hc => if_neg fun he =>
        h ⟨fun l hl => ?_, ?_⟩, mul_zero]
      · rw [← he, update_of_ne fun e => hl (congrArg Subtype.val e)]
      · rw [← he, update_self]; exact hc.symm
  · let y : Rest i → EuclideanSpace ℝ (Fin n) := fun l => x l.1
    let ρ : Rest i → Fin E.size := fun l => α l.1
    let b : ℝ := u.1 (fun _ => x i) fun _ => α i
    have hfield : slotField j x α (parity (insertSlot i γ (tmul u g)).1) =
        ((-1 : ℝ) ^ E.degree (α i) * b) • ψ y ρ := by
      funext z c
      have e₂ : (splitMap n i (update x j z)).2 = update y j' z := funext fun l => by
        show update x j z l.1 = _
        rcases eq_or_ne l j' with rfl | hl
        · simp [j']
        · rw [update_of_ne hl, update_of_ne fun e => hl (Subtype.ext e)]
      have e₁ : (splitMap n i (update x j z)).1 = fun _ => x i :=
        funext fun _ => show update x j z i = x i from update_of_ne hij z x
      have e₃ : (fun l : Rest i => update α j c l.1) = update ρ j' c := funext fun l => by
        rcases eq_or_ne l j' with rfl | hl
        · simp [j']
        · rw [update_of_ne hl, update_of_ne fun e => hl (Subtype.ext e)]
      show (-1 : ℝ) ^ E.wordDegree (update α j c) *
        (insertSlot i γ (tmul u g)).1 (update x j z) (update α j c) =
          (-1 : ℝ) ^ E.degree (α i) * b * ψ y ρ z c
      rw [insertSlot_apply, e₃]
      simp only [ψ]
      split_ifs with hγ
      · have hdeg : E.wordDegree (update α j c) = E.degree (α i) + ∑ l, E.degree (γ l) := by
          rw [FieldBundle.wordDegree, Fintype.sum_eq_add_sum_subtype_ne _ i, update_of_ne hij,
            ← hγ, ← e₃]
        rw [hdeg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), tmul_apply, e₁, e₂,
          update_of_ne hij]
        show _ * (g.1 _ * u.1 _ _) = _
        simp only [b]
        ring
      · ring
    have hsum : ∑ l ∈ Finset.univ.filter (· < j), E.degree (α l) =
        (if i < j then E.degree (α i) else 0) +
          ∑ l ∈ Finset.univ.filter (fun l : Rest i => l.1 < j), E.degree (ρ l) := by
      rw [Finset.sum_filter, Fintype.sum_eq_add_sum_subtype_ne _ i, ← Finset.sum_filter]
    show applyAt 1 A j (parity (insertSlot i γ (tmul u g)).1) x α = _
    rw [applyAt_eq, hfield, hr.map_smul _ _ (hψ y ρ), one_mul, hsum,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hsq : ∀ z : ℤ, (-1 : ℝ) ^ z * (-1 : ℝ) ^ z = 1 := fun z => by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
      norm_num
    show _ * ((-1 : ℝ) ^ E.degree (α i) * b * A (ψ y ρ) (x j) (α j)) = _
    simp only [show x j = y j' from rfl, show α j = ρ j' from rfl]
    split_ifs with hlt
    · calc _ = ((-1 : ℝ) ^ E.degree (α i) * (-1) ^ E.degree (α i)) *
            ((-1) ^ (∑ l ∈ Finset.univ.filter (fun l : Rest i => l.1 < j), E.degree (ρ l)) *
              (b * A (ψ y ρ) (y j') (ρ j'))) := by ring
        _ = _ := by rw [hsq]; simp only [b, y, ρ]; ring
    · simp only [zpow_zero, b, y, ρ]; ring

/-- Operators in two places anticommute on products. -/
theorem slotOperator_add_swap_insertSlot_tmul (hA : IsFieldOperator 1 A) {i j : Fin k}
    (hij : i ≠ j) (γ : Rest i → Fin E.size) (u : smoothArrays E 1)
    (g : smoothMaps (Rest i → EuclideanSpace ℝ (Fin n)) ℝ) :
    slotOperator hA i (slotOperator hA j (insertSlot i γ (tmul u g))) +
      slotOperator hA j (slotOperator hA i (insertSlot i γ (tmul u g))) = 0 := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  obtain ⟨Φ, hΦ0, hΦ⟩ := exists_slotOperator_insertSlot_tmul_of_ne hA hij γ g
  refine Subtype.ext <| funext fun x => funext fun α => ?_
  let v : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ :=
    fun z c => u.1 (fun _ => z) fun _ => c
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v :=
    contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 (isSmoothKernel_smoothArrays u) _).comp
      (contMDiff_pow_iff.2 fun _ => contMDiff_id)
  have hsv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (signField E v) :=
    contMDiff_pi_space.2 fun c => contMDiff_const.mul (contMDiff_pi_space.1 hv c)
  let y : Rest i → EuclideanSpace ℝ (Fin n) := fun l => x l.1
  let ρ : Rest i → Fin E.size := fun l => α l.1
  have hlin : (linearOperator hA u).1 (fun _ => x i) (fun _ => α i) =
      A (signField E v) (x i) (α i) := by
    show applyAt 1 A (0 : Fin 1) (parity u.1) (fun _ => x i) (fun _ => α i) = _
    rw [applyAt_eq]
    have e : slotField (0 : Fin 1) (fun _ : Fin 1 => x i) (fun _ => α i) (parity u.1) =
        signField E v := by
      funext z c
      have e1 : update (fun _ : Fin 1 => x i) 0 z = fun _ => z :=
        funext fun l => by rw [Fin.fin_one_eq_zero l, update_self]
      have e2 : update (fun _ : Fin 1 => α i) 0 c = fun _ => c :=
        funext fun l => by rw [Fin.fin_one_eq_zero l, update_self]
      simp [slotField, e1, e2, parity, signField, v, FieldBundle.wordDegree]
    simp [e]
  -- the field seen by the operator in the `i`-th place after the other
  have hfield : slotField i x α (parity (slotOperator hA j (insertSlot i γ (tmul u g))).1) =
      ((-1 : ℝ) ^ (∑ l, E.degree (ρ l)) * Φ y ρ) • (if i < j then signField E v else v) := by
    funext z c
    show (-1 : ℝ) ^ E.wordDegree (update α i c) *
      (slotOperator hA j (insertSlot i γ (tmul u g))).1 (update x i z) (update α i c) = _
    have e₂ : (fun l : Rest i => update x i z l.1) = y := funext fun l => update_of_ne l.2 z x
    have e₃ : (fun l : Rest i => update α i c l.1) = ρ := funext fun l => update_of_ne l.2 c α
    have hdeg : E.wordDegree (update α i c) = E.degree c + ∑ l, E.degree (ρ l) := by
      rw [FieldBundle.wordDegree, Fintype.sum_eq_add_sum_subtype_ne _ i, update_self, ← e₃]
    rw [hΦ, e₂, e₃, hdeg, update_self, update_self, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    show _ = ((-1 : ℝ) ^ (∑ l, E.degree (ρ l)) * Φ y ρ) * _
    have hsq : (-1 : ℝ) ^ E.degree c * (-1 : ℝ) ^ E.degree c = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
      norm_num
    split_ifs with hlt
    · simp [signField, v]; ring
    · calc _ = ((-1 : ℝ) ^ E.degree c * (-1) ^ E.degree c) *
            ((-1) ^ (∑ l, E.degree (ρ l)) * Φ y ρ * v z c) := by ring
        _ = _ := by rw [hsq, one_mul]
  have h₁ : (slotOperator hA i (slotOperator hA j (insertSlot i γ (tmul u g)))).1 x α =
      slotSign i ρ * Φ y ρ * A (if i < j then signField E v else v) (x i) (α i) := by
    show applyAt 1 A i (parity (slotOperator hA j (insertSlot i γ (tmul u g))).1) x α = _
    rw [applyAt_eq, hfield, hr.map_smul _ _ (by split_ifs <;> assumption), one_mul]
    have hs : ∑ l ∈ Finset.univ.filter (· < i), E.degree (α l) =
        ∑ l ∈ Finset.univ.filter (fun l : Rest i => l.1 < i), E.degree (ρ l) := by
      rw [Finset.sum_filter, Fintype.sum_eq_add_sum_subtype_ne _ i, if_neg (lt_irrefl i), zero_add,
        ← Finset.sum_filter]
    rw [hs, slotSign]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h₂ : (slotOperator hA j (slotOperator hA i (insertSlot i γ (tmul u g)))).1 x α =
      slotSign i γ * Φ y ρ *
        ((if i < j then 1 else (-1 : ℝ) ^ E.degree (α i)) * A (signField E v) (x i) (α i)) := by
    rw [slotOperator_insertSlot_tmul, map_smul]
    show slotSign i γ *
      (slotOperator hA j (insertSlot i γ (tmul (linearOperator hA u) g))).1 x α = _
    rw [hΦ, hlin, mul_assoc]
  show (slotOperator hA i (slotOperator hA j (insertSlot i γ (tmul u g)))).1 x α +
    (slotOperator hA j (slotOperator hA i (insertSlot i γ (tmul u g)))).1 x α = 0
  rw [h₁, h₂]
  rcases hΦ0 y ρ with ⟨hrest, hj⟩ | h0
  · -- the degree of the other place has risen by one
    have hflip : ∀ S : Finset (Rest i), (-1 : ℝ) ^ (∑ l ∈ S, E.degree (ρ l)) =
        (if (⟨j, Ne.symm hij⟩ : Rest i) ∈ S then -1 else 1) *
          (-1 : ℝ) ^ (∑ l ∈ S, E.degree (γ l)) := fun S => by
      have e : ∑ l ∈ S, E.degree (ρ l) =
          (if (⟨j, Ne.symm hij⟩ : Rest i) ∈ S then 1 else 0) + ∑ l ∈ S, E.degree (γ l) := by
        rw [← Finset.sum_ite_eq' S ⟨j, Ne.symm hij⟩ (fun _ => (1 : ℤ)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rcases eq_or_ne l ⟨j, Ne.symm hij⟩ with rfl | hl
        · rw [if_pos rfl, hj, add_comm]
        · rw [if_neg hl, hrest l fun e => hl (Subtype.ext e), zero_add]
      rw [e, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      split_ifs <;> simp
    have hsign : slotSign i ρ = (if j < i then (1 : ℝ) else -1) * slotSign i γ := by
      rw [slotSign, slotSign, hflip, hflip]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_true]
      split_ifs <;> ring
    rw [hsign]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [if_pos hlt, if_pos hlt, if_neg hlt.not_gt]; ring
    · rw [if_neg hgt.not_gt, if_neg hgt.not_gt, if_pos hgt, hA.apply_signField hv]
      simp only [Pi.neg_apply, signField]
      have hsq : (-1 : ℝ) ^ E.degree (α i) * (-1 : ℝ) ^ E.degree (α i) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
        norm_num
      linear_combination (-(slotSign i γ) * Φ y ρ * A v (x i) (α i)) * hsq
  · rw [h0]; ring

variable {W : Fin k → Set (EuclideanSpace ℝ (Fin n))} {q : ℤ}

/-- The derivations in two places anticommute, and in one place square to zero. -/
theorem slotDerivation_add_swap (hA : IsFieldOperator 1 A)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) (i j : Fin k)
    {F : Functional E k} (hF : F ∈ slotTerms E W q) :
    slotDerivation A i (slotDerivation A j F) + slotDerivation A j (slotDerivation A i F) = 0 := by
  have hG := add_mem (hA.slotDerivation_mem i (hA.slotDerivation_mem j hF rfl) rfl)
    (hA.slotDerivation_mem j (hA.slotDerivation_mem i hF rfl) rfl)
  refine eq_zero_of_insertSlot hG.1 hG.2.1 i fun γ u g => ?_
  set w := insertSlot i γ (tmul u g)
  let Fl := functionalForm hF.1 hF.2.1
  have hval : ∀ a b, slotDerivation A a (slotDerivation A b F) w.1 =
      Fl (slotOperator hA b (slotOperator hA a w)) := fun a b => by
    rw [slotDerivation_apply A a _ (isSmoothKernel_smoothArrays w)]
    exact slotDerivation_apply A b F (isSmoothKernel_smoothArrays (slotOperator hA a w))
  rw [Pi.add_apply, hval, hval, ← map_add]
  rcases eq_or_ne i j with rfl | hij
  · rw [slotOperator_slotOperator_self hA hA2, add_zero, _root_.map_zero]
  · rw [add_comm, slotOperator_add_swap_insertSlot_tmul hA hij γ u g, _root_.map_zero]

/-- The part in one place of a sum. -/
theorem slotDerivation_sum {ι : Type*} (s : Finset ι) (i : Fin k) (G : ι → Functional E k) :
    slotDerivation A i (∑ l ∈ s, G l) = ∑ l ∈ s, slotDerivation A i (G l) := funext fun w => by
  by_cases hw : IsSmoothKernel w <;> simp [slotDerivation, hw, Finset.sum_apply]

/-- **The derivation squares to zero.** -/
theorem opDerivationSmooth_square (hA : IsFieldOperator 1 A)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0)
    {F : Functional E k} (hF : F ∈ slotTerms E W q) :
    opDerivationSmooth A (opDerivationSmooth A F) = 0 := by
  rw [opDerivationSmooth_eq_sum A F, opDerivationSmooth_eq_sum]
  simp only [slotDerivation_sum]
  have h2 : (2 : ℝ) • ∑ i, ∑ j, slotDerivation A i (slotDerivation A j F) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => slotDerivation_add_swap hA hA2 i j hF
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end BVTheory
