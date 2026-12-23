/-
The derivation of an operator and homotopies in one place.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SmoothingSlot
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearTerms
import Canon.Lemmas.FieldTheory.LocalConstancy.SlotTerms

/-!
# Homotopies in one place

For an operator `Q` of degree one and a map `H` of degree `-1`, put in one place of the
functionals, the commutator of the two derivations is minus `Q H + H Q` in that place, as maps in
different places anticommute.  So a functional plus the derivation of `h F` and `h` of its
derivation is the functional composed with the remainder of the homotopy.

## Main definitions

* `BVTheory.KeepsCompactsIn`: maps whose values over compact subsets of a set are decided there.

## Main results

* `BVTheory.slotMap_mem`: composites as coefficients with support in a set.
* `BVTheory.opDerivationSmooth_opDerivationSmooth`: the derivation squares to zero.
* `BVTheory.add_slotDerivation_homotopy`: the homotopy formula.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {A B Q H : FieldOp E}

/-- The values of `A` over a compact subset of `U` depend on the argument near a compact subset
of `U` only. -/
def KeepsCompactsIn (A : FieldOp E) (U : Set M) : Prop :=
  ∀ C ⊆ U, IsCompact C → ∃ C' ⊆ U, IsCompact C' ∧
    ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → (∀ y ∈ C', u =ᶠ[𝓝 y] 0) →
      ∀ x ∈ C, A u x = 0

/-- The sign of an operator of even degree two is that of degree zero. -/
theorem applyAt_two (A : FieldOp E) (i : Fin k) (s : Kernel E k) :
    applyAt 2 A i s = applyAt 0 A i s := by
  funext x α
  rw [applyAt_eq, applyAt_eq, zpow_mul]
  norm_num

/-- Parity is the scaling by the sign of the total degree. -/
theorem scaleDegree_parity (w : Kernel E k) :
    scaleDegree (fun e => (-1 : ℝ) ^ ∑ l, e l) w = parity w := rfl

/-- Parity twice is the identity. -/
theorem parity_parity_self (w : Kernel E k) : parity (parity w) = w := by
  funext x α
  simp [parity, ← mul_assoc, ← mul_zpow]

/-- The derivation in one place through the composite with the map. -/
theorem slotDerivation_eq_scaleFunctional (A : FieldOp E) (i : Fin k) (F : Functional E k) :
    slotDerivation A i F =
      scaleFunctional (fun e => (-1 : ℝ) ^ ∑ l, e l) (slotMap 1 A i F) := funext fun w => by
  by_cases hw : IsSmoothKernel w
  · rw [slotDerivation_apply A i F hw, scaleFunctional_apply _ _ hw, scaleDegree_parity,
      slotMap_apply _ A i F hw.parity]
  · rw [slotDerivation, scaleFunctional, if_neg hw, if_neg hw]

/-- The derivation is the sum of its parts in the places. -/
theorem opDerivationSmooth_eq_sum_slot (A : FieldOp E) (F : Functional E k) :
    opDerivationSmooth A F = ∑ i, slotDerivation A i F := funext fun w => by
  rw [Finset.sum_apply]
  by_cases hw : IsSmoothKernel w
  · rw [opDerivationSmooth_apply A F hw]
    exact Finset.sum_congr rfl fun i _ => (slotDerivation_apply A i F hw).symm
  · exact (if_neg hw).trans (Finset.sum_eq_zero fun i _ => if_neg hw).symm

/-- The part in one place of a sum. -/
theorem slotDerivation_finsetSum {ι : Type*} (s : Finset ι) (A : FieldOp E) (i : Fin k)
    (G : ι → Functional E k) :
    slotDerivation A i (∑ l ∈ s, G l) = ∑ l ∈ s, slotDerivation A i (G l) := funext fun w => by
  by_cases hw : IsSmoothKernel w <;> simp [slotDerivation, hw, Finset.sum_apply]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {U : Set M} {q : ℤ} {F : Functional E k}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A differential operator keeps the compact subsets. -/
theorem IsFieldOperator.keepsCompactsIn [T2Space M] [IsManifold (𝓡 n) ∞ M] {d : ℤ}
    (hA : IsFieldOperator d A) (U : Set M) : KeepsCompactsIn A U := fun C hCU hC => by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  refine ⟨C, hCU, hC, fun u hu h0 x hx => ?_⟩
  rw [hr.apply_congr_nhds hu (v := 0) contMDiff_const (h0 x hx), hr.map_zero, Pi.zero_apply]

/-- **A map in one place takes coefficients with support in an open set to such coefficients**,
raising the degree by that of the map. -/
theorem slotMap_mem {a e : ℤ} (hA : IsProperFieldMap A) (hA' : IsHomogeneousFieldMap a A)
    (hU : IsOpen U) (hAU : KeepsCompactsIn A U) (d : ℤ) (i : Fin k)
    (hF : F ∈ slotTerms E (fun _ : Fin k => U) q) (he : q + a = e) :
    slotMap d A i F ∈ slotTerms E (fun _ : Fin k => U) e := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨hFd, hFc, hFU, hFq⟩ := hF
  let C : Set M := ⋃ l, (fun y : Fin k → M => y l) '' distSupport F
  have hC : IsCompact C := isCompact_iUnion fun l => hFc.image (continuous_apply l)
  have hCU : C ⊆ U := iUnion_subset fun l => by
    rintro _ ⟨y, hy, rfl⟩
    exact hFU hy l trivial
  obtain ⟨C₁, hC₁, hsub, hC₁U⟩ := exists_compact_between hC hU hCU
  obtain ⟨C', hC'U, hC', hin⟩ := hAU C₁ hC₁U hC₁
  obtain ⟨h, hs⟩ := hA.slotMap_spec d i hFd hC hC'
    (fun y hy l _ => mem_iUnion.2 ⟨l, y, hy, rfl⟩) hsub hin
  refine ⟨h, (isCompact_univ_pi fun _ : Fin k => hC.union hC').of_isClosed_subset
    (isClosed_distSupport _) hs, hs.trans (pi_mono fun _ _ => union_subset hCU hC'U),
    fun t ht h0 => ?_⟩
  rw [slotMap_apply d A i F ht.1]
  refine hFq.apply_eq_zero hFd hFc (hA.isSmoothKernel_applyAt d i ht.1) fun x α hα => ?_
  rw [applyAt_eq, hA' _ (ht.1.contMDiff_slotField i x α) _ _ (fun y c hc => h0 _ _ ?_), mul_zero]
  rw [wordDegree_update]
  omega

/-- The derivation in one place takes coefficients with support in an open set to such
coefficients. -/
theorem slotDerivation_mem' {a e : ℤ} (hA : IsProperFieldMap A) (hA' : IsHomogeneousFieldMap a A)
    (hU : IsOpen U) (hAU : KeepsCompactsIn A U) (i : Fin k)
    (hF : F ∈ slotTerms E (fun _ : Fin k => U) q) (he : q + a = e) :
    slotDerivation A i F ∈ slotTerms E (fun _ : Fin k => U) e := by
  obtain ⟨h1, h2, h3, h4⟩ := slotMap_mem hA hA' hU hAU 1 i hF he
  rw [slotDerivation_eq_scaleFunctional]
  obtain ⟨h, hs⟩ := h1.scaleFunctional_spec h2 fun e : Fin k → ℤ => (-1 : ℝ) ^ ∑ l, e l
  refine ⟨h, h2.of_isClosed_subset (isClosed_distSupport _) hs, hs.trans h3, fun t ht h0 => ?_⟩
  rw [scaleFunctional_apply _ _ ht.1]
  exact h4.apply_eq_zero h1 h2 (ht.1.scaleDegree _) fun x α hα => by
    simp [scaleDegree, h0 x α hα]

omit [T2Space M] in
/-- Two maps in the same place compose. -/
theorem slotMap_slotMap_self (hA : IsProperFieldMap A) (hB : IsProperFieldMap B) (d e : ℤ)
    (i : Fin k) (F : Functional E k) :
    slotMap d A i (slotMap e B i F) = slotMap (e + d) (B ∘ A : FieldOp E) i F := funext fun w => by
  by_cases hw : IsSmoothKernel w
  · rw [slotMap_apply _ A i _ hw, slotMap_apply _ B i F (hA.isSmoothKernel_applyAt d i hw),
      hB.applyAt_applyAt_self hA e d i hw, slotMap_apply _ _ i F hw]
  · simp only [slotMap, if_neg hw]

/-- Derivations of maps of odd degree in two places anticommute. -/
theorem slotDerivation_anticomm {a b : ℤ} (hA : IsProperFieldMap A)
    (hA' : IsHomogeneousFieldMap a A) (ha : Odd a) (hB : IsProperFieldMap B)
    (hB' : IsHomogeneousFieldMap b B) (hb : Odd b) {i j : Fin k} (hij : i ≠ j)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    slotDerivation A i (slotDerivation B j F) + slotDerivation B j (slotDerivation A i F) = 0 :=
  funext fun w => by
  by_cases hw : IsSmoothKernel w
  · have hsA := hA.isSmoothKernel_applyAt 1 i hw.parity
    have hsB := hB.isSmoothKernel_applyAt 1 j hw.parity
    have e : ∀ {C : FieldOp E} {c : ℤ}, IsProperFieldMap C → IsHomogeneousFieldMap c C → Odd c →
        ∀ l : Fin k, parity (applyAt 1 C l (parity w)) = (-1 : ℝ) • applyAt 1 C l w :=
      fun hC hC' hc l => by
        rw [hC.parity_applyAt hC' 1 l hw.parity, hc.neg_one_zpow, parity_parity_self]
    rw [Pi.add_apply, slotDerivation_apply A i _ hw, slotDerivation_apply B j _ hsA,
      slotDerivation_apply B j _ hw, slotDerivation_apply A i _ hsB, e hA hA' ha, e hB hB' hb,
      hB.applyAt_smul _ _ _ (hA.isSmoothKernel_applyAt 1 i hw),
      hA.applyAt_smul _ _ _ (hB.isSmoothKernel_applyAt 1 j hw),
      hA.applyAt_anticomm hA' ha hB hB' hb hij hw, smul_neg]
    have hs : IsSmoothKernel ((-1 : ℝ) • applyAt 1 B j (applyAt 1 A i w)) :=
      (hB.isSmoothKernel_applyAt 1 j (hA.isSmoothKernel_applyAt 1 i hw)).const_smul _
    rw [show -((-1 : ℝ) • applyAt 1 B j (applyAt 1 A i w)) =
      (-1 : ℝ) • ((-1 : ℝ) • applyAt 1 B j (applyAt 1 A i w)) from (neg_one_smul ℝ _).symm,
      hF.map_smul _ _ ((isAdmissible_iff hFc).2 hs), neg_one_mul, add_neg_cancel]
    rfl
  · simp [slotDerivation, hw]

omit [T2Space M] in
/-- Derivations of maps in one place compose to minus the composite in that place. -/
theorem slotDerivation_slotDerivation_self {a : ℤ} (hA : IsProperFieldMap A)
    (hA' : IsHomogeneousFieldMap a A) (ha : Odd a) (hB : IsProperFieldMap B) (i : Fin k)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    slotDerivation A i (slotDerivation B i F) = -slotMap 0 (B ∘ A : FieldOp E) i F :=
  funext fun w => by
  by_cases hw : IsSmoothKernel w
  · have hAw := hA.isSmoothKernel_applyAt 1 i hw
    rw [slotDerivation_apply A i _ hw,
      slotDerivation_apply B i F (hA.isSmoothKernel_applyAt 1 i hw.parity),
      hA.parity_applyAt hA' 1 i hw.parity, ha.neg_one_zpow, parity_parity_self,
      hB.applyAt_smul _ _ _ hAw, hB.applyAt_applyAt_self hA 1 1 i hw, one_add_one_eq_two,
      applyAt_two, Pi.neg_apply, slotMap_apply _ _ i F hw]
    have hs : IsSmoothKernel (applyAt 0 (B ∘ A : FieldOp E) i w) := by
      rw [← applyAt_two, ← one_add_one_eq_two, ← hB.applyAt_applyAt_self hA 1 1 i hw]
      exact hB.isSmoothKernel_applyAt 1 i hAw
    rw [hF.map_smul _ _ ((isAdmissible_iff hFc).2 hs), neg_one_mul]
  · simp [slotDerivation, slotMap, hw]

/-- **The derivation of a square-zero operator of degree one squares to zero.** -/
theorem opDerivationSmooth_opDerivationSmooth (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    opDerivationSmooth Q (opDerivationSmooth Q F) = 0 := by
  have hQp := hQ.isProperFieldMap
  have hQh := hQ.isHomogeneousFieldMap
  rw [opDerivationSmooth_eq_sum_slot Q F, opDerivationSmooth_eq_sum_slot]
  simp only [slotDerivation_finsetSum]
  have hpair : ∀ i j : Fin k,
      slotDerivation Q i (slotDerivation Q j F) + slotDerivation Q j (slotDerivation Q i F) = 0 := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [slotDerivation_slotDerivation_self hQp hQh odd_one hQp i hF hFc]
      have h0 : slotMap 0 (Q ∘ Q : FieldOp E) i F = 0 := funext fun w => by
        by_cases hw : IsSmoothKernel w
        · rw [slotMap_apply _ _ i F hw]
          have e : applyAt 0 (Q ∘ Q : FieldOp E) i w = 0 := funext fun x => funext fun α => by
            simp [applyAt_eq, hQ2 _ (hw.contMDiff_slotField i x α)]
          rw [e, hF.map_zero]
          rfl
        · simp [slotMap, hw]
      simp [h0]
    · exact slotDerivation_anticomm hQp hQh odd_one hQp hQh odd_one hij hF hFc
  have h2 : (2 : ℝ) • ∑ i, ∑ j, slotDerivation Q i (slotDerivation Q j F) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => hpair i j
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit [T2Space M] in
/-- The projector in one place does nothing to functionals. -/
theorem slotMap_projectField (hP : IsProperFieldMap (E.projectField : FieldOp E)) (i : Fin k)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) {w : Kernel E k}
    (hw : IsSmoothKernel w) : F (applyAt 0 (E.projectField : FieldOp E) i w) = F w := by
  rw [← hF.apply_projectKernel _ ((isAdmissible_iff hFc).2 (hP.isSmoothKernel_applyAt 0 i hw)),
    ← applyAt_projectKernel (fun t _ hf => hP.map_sum t hf) hP.map_smul hP.apply_projectField
      hP.projectField_apply 0 hw, applyAt_projectField,
    hF.apply_projectKernel _ ((isAdmissible_iff hFc).2 hw)]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The projector to the fields is proper. -/
theorem isProperFieldMap_projectField : IsProperFieldMap (E.projectField : FieldOp E) := by
  have e : (fun u => (fun _ : M => (1 : ℝ)) • E.projectField u : FieldOp E) = E.projectField :=
    funext fun u => funext fun x => one_smul ℝ (E.projectField u x)
  rw [← e]
  exact isProperFieldMap_mul_projectField contMDiff_const

/-- **The homotopy formula in one place**: a functional, plus the derivation of `h F`, plus `h`
of the derivation, is the functional composed with the remainder. -/
theorem add_slotDerivation_homotopy (hQ : IsFieldOperator 1 Q) (hH : IsProperFieldMap H)
    (hH' : IsHomogeneousFieldMap (-1) H) (i : Fin k) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) :
    F + opDerivationSmooth Q (slotDerivation H i F) +
        slotDerivation H i (opDerivationSmooth Q F) =
      slotMap 0 (homotopyRemainder Q H) i F := by
  have hQp := hQ.isProperFieldMap
  have hQh := hQ.isHomogeneousFieldMap
  have hodd : Odd (-1 : ℤ) := odd_one.neg
  rw [opDerivationSmooth_eq_sum_slot, opDerivationSmooth_eq_sum_slot, slotDerivation_finsetSum,
    add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_single i (fun j _ hj =>
      slotDerivation_anticomm hQp hQh odd_one hH hH' hodd hj hF hFc)
      (fun h => absurd (Finset.mem_univ i) h),
    slotDerivation_slotDerivation_self hQp hQh odd_one hH i hF hFc,
    slotDerivation_slotDerivation_self hH hH' hodd hQp i hF hFc]
  funext w
  by_cases hw : IsSmoothKernel w
  · have hP := isProperFieldMap_projectField (E := E)
    have hsP := hP.isSmoothKernel_applyAt 0 i hw
    have hHQ : IsProperFieldMap (H ∘ Q : FieldOp E) := hH.comp hQp
    have hQH : IsProperFieldMap (Q ∘ H : FieldOp E) := hQp.comp hH
    have h1 := hHQ.isSmoothKernel_applyAt 0 i hw
    have h2 := hQH.isSmoothKernel_applyAt 0 i hw
    have e : applyAt 0 (homotopyRemainder Q H) i w =
        applyAt 0 (E.projectField : FieldOp E) i w +
          ((-1 : ℝ) • applyAt 0 (H ∘ Q : FieldOp E) i w +
            (-1 : ℝ) • applyAt 0 (Q ∘ H : FieldOp E) i w) := by
      funext x α
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, applyAt_eq, homotopyRemainder,
        Pi.sub_apply, Function.comp_apply]
      ring
    simp only [Pi.add_apply, Pi.neg_apply, slotMap_apply _ _ i F hw]
    rw [e, hF.map_add _ _ ((isAdmissible_iff hFc).2 hsP)
        ((isAdmissible_iff hFc).2 ((h1.const_smul _).add (h2.const_smul _))),
      hF.map_add _ _ ((isAdmissible_iff hFc).2 (h1.const_smul _))
        ((isAdmissible_iff hFc).2 (h2.const_smul _)),
      hF.map_smul _ _ ((isAdmissible_iff hFc).2 h1),
      hF.map_smul _ _ ((isAdmissible_iff hFc).2 h2), slotMap_projectField hP i hF hFc hw]
    ring
  · simp [slotMap, hw, hF.apply_of_not_isAdmissible w fun ha => hw ha.1]

end BVTheory
