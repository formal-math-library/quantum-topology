import Canon.Bridge.Proofs.Export.FiniteType.InsertionClasses
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.LeadingMatching
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotSpan

/-!
# Brackets of matchings as alternating sums of presented classes

Every realisation of a matching, with boxes congruent to the standard ones, presents homology
spheres for all sets of boxes, and their alternating sum is, up to a sign, the configuration of
the matching modulo the next step of the filtration.

## Main results

* `Export.isUnit_det_slotExtension_matching`: a matching presents homology spheres.
* `Export.presentedSum_matching_mk`: the alternating sum in the quotient.
* `Export.span_matchingBracket_sup`: the span of any choice of such sums.
-/

noncomputable section

open scoped commutatorElement

namespace Export

open Canon Canon.BraidGroup MonoidAlgebra

variable {n : ℕ}

/-- The matrix of the leaves of a matching: no other components. -/
abbrev matchingForm (τ : Equiv.Perm (Fin n × Fin 3)) :
    Matrix (Fin 0 ⊕ Fin n × Fin 3) (Fin 0 ⊕ Fin n × Fin 3) ℤ :=
  Matrix.fromBlocks 0 0 0 (matchingMatrix τ)

/-- A matching presents homology spheres: its linking matrix is unimodular. -/
theorem isUnit_det_slotExtension_matching (τ : Equiv.Perm (Fin n × Fin 3)) :
    IsUnit (slotExtension (matchingForm τ)).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := Matrix.fromBlocks 0 (Matrix.fromRows 0 (-1))
    (Matrix.fromRows 0 (-1)).transpose (-matchingMatrix τ)) ?_
  ext ((i | i) | i) ((j | j) | j) <;>
    first
    | exact i.elim0
    | exact j.elim0
    | simp [Matrix.mul_apply, slotExtension, Matrix.one_apply, Fintype.sum_sum_type,
        matchingMatrix, eq_comm (a := i) (b := j)]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  split_ifs <;> simp_all

/-- All sets of boxes of a realisation present classes; in the quotient their alternating sum is a
sign times the configuration of the matching. -/
theorem presentedSum_matching_mk (hF : RespectsWeight) {τ : Equiv.Perm (Fin n × Fin 3)}
    (hτ : Function.Involutive τ) {N : ℕ} {β : Canon.BraidGroup N}
    {f : Fin N → SlotLabel n (Fin 0)} {pos : Fin n × Fin 3 → Fin N}
    (h : IsSlotRealisation (matchingForm τ) β f pos) {x : Fin n → Canon.BraidGroup N}
    (hx₁ : ∀ i, x i ∈ pureSeries N 1)
    (hx : ∀ i, x i * (tripleBox (pos (i, 0)) (pos (i, 1)) (pos (i, 2)))⁻¹ ∈ pureSeries N 2)
    {φ : Fin N → ℤ} (hφ : ∀ p, φ p = slotExtension (matchingForm τ) (f p) (f p)) :
    (∃ c : Finset (Fin n) → HomologySphereClass,
        ∀ S, IsClosureClass (β * keptProd x S) φ (c S)) ∧
      ∀ c : Finset (Fin n) → HomologySphereClass,
        (∀ S, IsClosureClass (β * keptProd x S) φ (c S)) →
          (Submodule.Quotient.mk (∑ S, (-1 : ℚ) ^ S.card • Finsupp.single (c S) 1) :
            YGraphQuotient n) = (-1 : ℚ) ^ n • matchingValue τ := by
  obtain rfl : φ = fun p => slotExtension (matchingForm τ) (f p) (f p) := funext hφ
  have hΛ : (matchingForm τ).IsSymm :=
    Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (by simp) (isSymm_matchingMatrix hτ)
  have h0 : ∃ c, IsClosureClass β (fun p => slotExtension (matchingForm τ) (f p) (f p)) c :=
    (exists_isClosureClass_iff h.labelling h.surjective (fun _ => rfl)
      fun j k hjk => (h.count j k hjk).symm).2 (isUnit_det_slotExtension_matching τ)
  refine ⟨?_, fun c hc => ?_⟩
  · choose c hc using fun S => (exists_isClosureClass_keptProd_iff
      (fun i => by rw [commutator_eq_pureSeries]; exact hx₁ i) S).2 h0
    exact ⟨c, hc⟩
  · have hb := classMap_mul_prod_sub_one_of_isClosureClass hc
    have hv := h.boxValue_eq hF hΛ
    rw [boxValue_eq_mk hF (fun p => slotExtension (matchingForm τ) (f p) (f p)) β
      (fun i k => pos (i, k)) x hx] at hv
    have e : augmentationProd ℚ (List.ofFn x) =
        (List.ofFn fun i => of ℚ (Canon.BraidGroup N) (x i) - 1).prod := by
      rw [augmentationProd, List.map_ofFn]; rfl
    rw [e, hb, Submodule.Quotient.mk_smul] at hv
    rw [matchingValue_eq_slotValue, ← hv, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul]

/-- A conjugate of the Borromean braid that carries the first three strands to three rings in
cyclic order is the box at the rings, modulo weight two. -/
theorem conj_borromeanBraid_mul_inv_mem_turn {N : ℕ} (hN : 3 ≤ N) {t : Fin 3 → Fin N}
    (ht : Function.Injective t) (r : Fin 3) {g : Canon.BraidGroup N}
    (hg : ∀ k : Fin 3, toPerm g ⟨k, by omega⟩ = t (k + r)) :
    g * borromeanBraid N * g⁻¹ * (tripleBox (t 0) (t 1) (t 2))⁻¹ ∈ pureSeries N 2 := by
  have h₁ := conj_borromeanBraid_mul_inv_mem hN g
  rw [show (⟨0, by omega⟩ : Fin N) = ⟨((0 : Fin 3) : ℕ), by omega⟩ from rfl, hg 0,
    show (⟨1, by omega⟩ : Fin N) = ⟨((1 : Fin 3) : ℕ), by omega⟩ from rfl, hg 1,
    show (⟨2, by omega⟩ : Fin N) = ⟨((2 : Fin 3) : ℕ), by omega⟩ from rfl, hg 2] at h₁
  have h₂ := tripleBox_mul_inv_add_mem ht r
  simpa using mul_mem h₁ h₂

/-- The matchings of the slots of `n` boxes. -/
abbrev slotMatchings (n : ℕ) : Set (Equiv.Perm (Fin n × Fin 3)) :=
  {τ | Function.Involutive τ ∧ ∀ a, τ a ≠ a}

/-- Sums congruent to signed configurations of all matchings span the step modulo the next. -/
theorem span_matchingBracket_sup {b : Equiv.Perm (Fin n × Fin 3) → HomologySphereClass →₀ ℚ}
    (hb : ∀ τ ∈ slotMatchings n,
      (Submodule.Quotient.mk (b τ) : YGraphQuotient n) = (-1 : ℚ) ^ n • matchingValue τ) :
    Submodule.span ℚ (matchingBracket '' slotMatchings n) ⊔ yGraphFiltration ℚ (n + 1) =
      Submodule.span ℚ (b '' slotMatchings n) ⊔ yGraphFiltration ℚ (n + 1) := by
  have key : ∀ τ ∈ slotMatchings n,
      matchingBracket τ - (-1 : ℚ) ^ n • b τ ∈ yGraphFiltration ℚ (n + 1) := fun τ hτ => by
    rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul, hb τ hτ, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
    rfl
  refine le_antisymm (sup_le (Submodule.span_le.2 ?_) le_sup_right)
    (sup_le (Submodule.span_le.2 ?_) le_sup_right)
  · rintro _ ⟨τ, hτ, rfl⟩
    rw [SetLike.mem_coe, ← sub_add_cancel (matchingBracket τ) ((-1 : ℚ) ^ n • b τ)]
    exact add_mem (Submodule.mem_sup_right (key τ hτ)) (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, hτ, rfl⟩)))
  · rintro _ ⟨τ, hτ, rfl⟩
    have h : b τ = (-1 : ℚ) ^ n • matchingBracket τ -
        (-1 : ℚ) ^ n • (matchingBracket τ - (-1 : ℚ) ^ n • b τ) := by
      rw [smul_sub, sub_sub_cancel, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rw [SetLike.mem_coe, h]
    exact sub_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨τ, hτ, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (key τ hτ)))

end Export
