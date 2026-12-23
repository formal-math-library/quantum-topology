/-
The derivation of functionals commutes with permutations of the places.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ProperFieldMap

/-!
# Permutations and operators in one place

A proper map of fields of odd degree in the `i`-th place, after a permutation of the factors with
its Koszul sign, is the map in the place that goes to the `i`-th.

## Main definitions

* `BVTheory.IsOddFieldMap`: the proper maps of odd degree.

## Main results

* `BVTheory.IsOddFieldMap.applyAt_parity_reindex`: the commutation.
* `BVTheory.IsOddFieldMap.opDerivation_reindex`: for the derivation.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {d : ℤ} {A : FieldOp E}

/-- A proper map of fields of the odd degree `d`. -/
structure IsOddFieldMap (d : ℤ) (A : FieldOp E) : Prop where
  isProperFieldMap : IsProperFieldMap A
  isHomogeneousFieldMap : IsHomogeneousFieldMap d A
  odd : Odd d

/-- A differential operator of odd degree is a proper map of that degree. -/
theorem IsFieldOperator.isOddFieldMap [T2Space M] [IsManifold (𝓡 n) ∞ M]
    (hA : IsFieldOperator d A) (hd : Odd d) : IsOddFieldMap d A :=
  ⟨hA.isProperFieldMap, hA.isHomogeneousFieldMap, hd⟩

/-- A product of powers of `-1` is the power of the sum. -/
theorem prod_neg_one_zpow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ a ∈ s, (-1 : ℝ) ^ f a = (-1 : ℝ) ^ ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

/-- The Koszul sign as a power of `-1`. -/
theorem koszulSign_eq_zpow (π : Equiv.Perm (Fin k)) (α : Fin k → Fin E.size) :
    koszulSign π α = (-1 : ℝ) ^ ∑ a, ∑ b,
      if a < b ∧ π b < π a then E.degree (α (π a)) * E.degree (α (π b)) else 0 := by
  rw [koszulSign, ← prod_neg_one_zpow]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← prod_neg_one_zpow]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- The sign of a map of odd degree in the `i`-th place and the Koszul sign, before and after
lowering the degree of that letter. -/
theorem koszulSign_update (hd : Odd d) (π : Equiv.Perm (Fin k)) (i : Fin k)
    (α : Fin k → Fin E.size) (c : Fin E.size) (hc : E.degree c + d = E.degree (α i)) :
    (-1 : ℝ) ^ (∑ l ∈ Finset.univ.filter (· < i), E.degree (α l)) *
        koszulSign π (update α i c) =
      koszulSign π α *
        (-1 : ℝ) ^ (∑ l ∈ Finset.univ.filter (· < π.symm i), E.degree (α (π l))) := by
  set i' := π.symm i with hi'
  have hπi : π i' = i := π.apply_symm_apply i
  set D : Fin k → ℤ := fun m => E.degree (update α i c m)
  have hD : ∀ m, E.degree (α m) = D m + (if m = i then d else 0) := fun m => by
    rcases eq_or_ne m i with rfl | hm
    · simp [D, hc]
    · simp [D, hm]
  set S := ∑ a, ∑ b, if a < b ∧ π b < π a then D (π a) * D (π b) else 0
  set R := ∑ l, if (i' < l ∧ π l < π i') ∨ (l < i' ∧ π i' < π l) then d * D (π l) else 0
  have hα : ∑ a, ∑ b, (if a < b ∧ π b < π a then E.degree (α (π a)) * E.degree (α (π b)) else 0) =
      S + R := by
    have key : ∀ a b : Fin k,
        (if a < b ∧ π b < π a then E.degree (α (π a)) * E.degree (α (π b)) else 0) =
          (if a < b ∧ π b < π a then D (π a) * D (π b) else 0) +
            ((if a = i' then (if i' < b ∧ π b < π i' then d * D (π b) else 0) else 0) +
              if b = i' then (if a < i' ∧ π i' < π a then d * D (π a) else 0) else 0) :=
        fun a b => by
      rw [hD, hD]
      have hiff : ∀ z, π z = i ↔ z = i' := fun z =>
        ⟨fun h => by rw [hi', ← h, Equiv.symm_apply_apply], fun h => by rw [h, hπi]⟩
      simp only [hiff]
      by_cases h : a < b ∧ π b < π a
      · rw [if_pos h, if_pos h]
        rcases eq_or_ne a i' with rfl | ha
        · have hb : b ≠ i' := h.1.ne'
          rw [if_pos rfl, if_neg hb, if_pos rfl, if_neg hb, if_pos h]
          ring
        · rcases eq_or_ne b i' with rfl | hb
          · rw [if_neg ha, if_pos rfl, if_neg ha, if_pos rfl, if_pos h]
            ring
          · simp [ha, hb]
      · rw [if_neg h, if_neg h]
        rcases eq_or_ne a i' with rfl | ha
        · rcases eq_or_ne b i' with rfl | hb
          · simp
          · rw [if_pos rfl, if_neg hb, if_neg h]; ring
        · rcases eq_or_ne b i' with rfl | hb
          · rw [if_neg ha, if_pos rfl, if_neg h]; ring
          · simp [ha, hb]
    simp only [key, Finset.sum_add_distrib]
    refine congrArg (S + ·) ?_
    rw [Finset.sum_comm (f := fun a b => if a = i' then _ else _)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy i' l with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]
  have hlt : ∑ l ∈ Finset.univ.filter (· < i), E.degree (α l) =
      ∑ l, if π l < π i' then D (π l) else 0 := by
    rw [Finset.sum_filter, ← Equiv.sum_comp π, hπi]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rw [hD, if_neg h.ne, add_zero]
    · rfl
  have hlt' : ∑ l ∈ Finset.univ.filter (· < i'), E.degree (α (π l)) =
      ∑ l, if l < i' then D (π l) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rw [hD, if_neg fun e => h.ne (π.injective (e.trans hπi.symm)), add_zero]
    · rfl
  obtain ⟨q, hq⟩ := hd
  have hmod : R + ∑ l, (if l < i' then D (π l) else 0) =
      (∑ l, if π l < π i' then D (π l) else 0) +
        2 * ∑ l, ((if l < i' ∧ π i' < π l then D (π l) else 0) +
          if (i' < l ∧ π l < π i') ∨ (l < i' ∧ π i' < π l) then q * D (π l) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hq]
    rcases lt_trichotomy i' l with h | rfl | h
    · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with h' | h'
      · simp [h, h.not_gt, h', h'.not_gt]
      · simp [h, h.not_gt, h', h'.not_gt]; ring
    · simp
    · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with h' | h'
      · simp [h, h.not_gt, h', h'.not_gt]
      · simp [h, h.not_gt, h', h'.not_gt]; ring
  rw [koszulSign_eq_zpow π α, hα, koszulSign_eq_zpow, hlt, hlt',
    ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    add_assoc, hmod, ← add_assoc S, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) (S + _), zpow_mul]
  norm_num
  rw [add_comm]

/-- A map of odd degree in one place after a permutation of the factors. -/
theorem IsOddFieldMap.applyAt_parity_reindex (hA : IsOddFieldMap d A) (π : Equiv.Perm (Fin k))
    (i : Fin k) {s : Kernel E k} (hs : IsSmoothKernel s) :
    applyAt 1 A i (parity (reindex π s)) =
      reindex π (applyAt 1 A (π.symm i) (parity s)) := by
  have hr := hA.isProperFieldMap
  funext x α
  show _ = koszulSign π α * applyAt 1 A (π.symm i) (parity s) (x ∘ π) (α ∘ π)
  set i' := π.symm i with hi'
  have hπi : π i' = i := π.apply_symm_apply i
  let f := slotField i' (x ∘ π) (α ∘ π) (parity s)
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ f := hs.parity.contMDiff_slotField i' _ _
  let ε : Fin E.size → ℝ := fun c => koszulSign π (update α i c)
  have hfield : slotField i x α (parity (reindex π s)) = fun y c => ε c * f y c := by
    funext y c
    have e₁ : update x i y ∘ π = update (x ∘ π) i' y := update_comp_equiv x π i y
    have e₂ : update α i c ∘ π = update (α ∘ π) i' c := update_comp_equiv α π i c
    show (-1 : ℝ) ^ E.wordDegree (update α i c) *
        (koszulSign π (update α i c) * s (update x i y ∘ π) (update α i c ∘ π)) =
      ε c * ((-1 : ℝ) ^ E.wordDegree (update (α ∘ π) i' c) *
        s (update (x ∘ π) i' y) (update (α ∘ π) i' c))
    rw [e₁, e₂, ← e₂, wordDegree_comp_perm]
    ring
  rw [applyAt_eq, applyAt_eq, hfield]
  simp only [one_mul, comp_apply, hπi]
  set a : ℝ := (-1 : ℝ) ^ ∑ l ∈ Finset.univ.filter (· < i), E.degree (α l)
  set a' : ℝ := (-1 : ℝ) ^ ∑ l ∈ Finset.univ.filter (· < i'), E.degree (α (π l))
  -- only the components `d` below matter
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y c => ε c * f y c :=
    contMDiff_pi_space.2 fun c => contMDiff_const.mul (contMDiff_pi_space.1 hf c)
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ ((-(koszulSign π α * a')) • f) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := -(koszulSign π α * a'))).smul hf
  have hag : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (a • fun y c => ε c * f y c) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := a)).smul hg
  have h0 := hA.isHomogeneousFieldMap _ (hag.add hw) (α i) (x i) fun y c hc => by
    show a * (ε c * f y c) + -(koszulSign π α * a') * f y c = 0
    linear_combination (f y c) * koszulSign_update hA.odd π i α c hc
  rw [hr.map_add _ _ hag hw, hr.map_smul _ _ hg, hr.map_smul _ _ hf] at h0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  linarith

/-- **The derivation commutes with permutations of the factors.** -/
theorem IsOddFieldMap.opDerivation_reindex (hA : IsOddFieldMap d A) (F : Functional E k)
    (π : Equiv.Perm (Fin k)) {s : Kernel E k} (hs : IsSmoothKernel s) :
    opDerivation A (fun t => F (reindex π t)) s = opDerivation A F (reindex π s) := by
  simp only [opDerivation, hA.applyAt_parity_reindex π _ hs]
  exact (Equiv.sum_comp π.symm fun i => F (reindex π (applyAt 1 A i (parity s)))).symm

end BVTheory
