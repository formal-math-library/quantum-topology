/-
The derivation of functionals in one place, and restriction to degrees place by place.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Field
import Canon.Lemmas.FieldTheory.BV.Koszul

/-!
# Derivations in one place

The derivation of functionals induced by an operator is the sum of its parts in the places, and
these commute with the restriction to a set of degrees of the letters, shifted in that place.

## Main results

* `BVTheory.IsFieldOperator.slotDerivation_spec`: the part in one place keeps functionals.
* `BVTheory.restrictDegree_spec`: so does the restriction.
* `BVTheory.IsFieldOperator.slotDerivation_restrictDegree`: the commutation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {A : FieldOp E}

open scoped Classical in
/-- The part in the `i`-th place of the derivation of functionals induced by an operator of
degree one, with the value zero on arrays that are not smooth. -/
def slotDerivation (A : FieldOp E) (i : Fin k) (F : Functional E k) : Functional E k :=
  fun w => if IsSmoothKernel w then F (applyAt 1 A i (parity w)) else 0

/-- The value on a smooth array. -/
theorem slotDerivation_apply (A : FieldOp E) (i : Fin k) (F : Functional E k) {w : Kernel E k}
    (hw : IsSmoothKernel w) : slotDerivation A i F w = F (applyAt 1 A i (parity w)) :=
  if_pos hw

/-- The part in one place is additive. -/
theorem slotDerivation_sub (A : FieldOp E) (i : Fin k) (F G : Functional E k) :
    slotDerivation A i (F - G) = slotDerivation A i F - slotDerivation A i G := funext fun w => by
  by_cases hw : IsSmoothKernel w <;> simp [slotDerivation, hw]

open scoped Classical in
/-- An array with the components outside a set of degree words set to zero. -/
def degreeMask (P : (Fin k → ℤ) → Prop) (w : Kernel E k) : Kernel E k :=
  fun x α => if P (fun i => E.degree (α i)) then w x α else 0

/-- The mask keeps smoothness. -/
theorem IsSmoothKernel.degreeMask {w : Kernel E k} (hw : IsSmoothKernel w)
    (P : (Fin k → ℤ) → Prop) : IsSmoothKernel (BVTheory.degreeMask P w) :=
  contMDiff_pi_space.2 fun α => by
    by_cases h : P fun i => E.degree (α i)
    · simpa [BVTheory.degreeMask, h] using contMDiff_pi_space.1 hw α
    · simpa [BVTheory.degreeMask, h] using contMDiff_const

/-- The mask commutes with the projection to the sections of the bundle. -/
theorem projectKernel_degreeMask (P : (Fin k → ℤ) → Prop) (w : Kernel E k) :
    E.projectKernel (degreeMask P w) = degreeMask P (E.projectKernel w) := by
  classical
  funext x α
  simp only [degreeMask, FieldBundle.projectKernel]
  have key : ∀ β : Fin k → Fin E.size, (∏ i, E.proj (x i) (α i) (β i)) ≠ 0 →
      (fun i => E.degree (α i)) = fun i => E.degree (β i) := fun β h => funext fun i =>
    degree_eq_of_proj_ne_zero ((Finset.prod_ne_zero_iff.1 h) i (Finset.mem_univ i))
  split_ifs with hα
  · refine Finset.sum_congr rfl fun β _ => ?_
    rcases eq_or_ne (∏ i, E.proj (x i) (α i) (β i)) 0 with h | h
    · simp [h]
    · rw [if_pos (key β h ▸ hα)]
  · refine Finset.sum_eq_zero fun β _ => ?_
    rcases eq_or_ne (∏ i, E.proj (x i) (α i) (β i)) 0 with h | h
    · simp [h]
    · rw [if_neg (key β h ▸ hα), mul_zero]

/-- The mask commutes with parity. -/
theorem parity_degreeMask (P : (Fin k → ℤ) → Prop) (w : Kernel E k) :
    parity (degreeMask P w) = degreeMask P (parity w) := by
  classical
  funext x α
  simp [parity, degreeMask]

/-- The mask commutes with products with functions. -/
theorem degreeMask_mul_fun (P : (Fin k → ℤ) → Prop) (φ : (Fin k → M) → ℝ) (w : Kernel E k) :
    degreeMask P (φ • w) = φ • degreeMask P w := by
  classical
  funext x α
  simp [degreeMask]

open scoped Classical in
/-- A functional restricted to a set of degree words. -/
def restrictDegree (P : (Fin k → ℤ) → Prop) (F : Functional E k) : Functional E k :=
  fun w => if IsSmoothKernel w then F (degreeMask P w) else 0

/-- The value on a smooth array. -/
theorem restrictDegree_apply (P : (Fin k → ℤ) → Prop) (F : Functional E k) {w : Kernel E k}
    (hw : IsSmoothKernel w) : restrictDegree P F w = F (degreeMask P w) :=
  if_pos hw

/-- The restriction is additive. -/
theorem restrictDegree_sub (P : (Fin k → ℤ) → Prop) (F G : Functional E k) :
    restrictDegree P (F - G) = restrictDegree P F - restrictDegree P G := funext fun w => by
  by_cases hw : IsSmoothKernel w <;> simp [restrictDegree, hw]

/-- The restriction keeps the degree. -/
theorem IsOfDegree.restrictDegree {F : Functional E k} {q : ℤ} (h : IsOfDegree F q)
    (P : (Fin k → ℤ) → Prop) : IsOfDegree (BVTheory.restrictDegree P F) q := fun t ht h0 => by
  classical
  rw [restrictDegree_apply P F ht.1]
  refine h _ ⟨ht.1.degreeMask P, ht.2.mono fun x hx hn => hx (funext fun α => ?_)⟩ fun x α hα => ?_
  · simp [degreeMask, congrFun hn α]
  · simp [degreeMask, h0 x α hα]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A functional of one degree is its restriction to the words of that degree. -/
theorem IsOfDegree.restrictDegree_eq_self {F : Functional E k} {q : ℤ} (h : IsOfDegree F q)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    BVTheory.restrictDegree (fun d => ∑ i, d i + q = 0) F = F := funext fun w => by
  classical
  by_cases hw : IsSmoothKernel w
  · rw [restrictDegree_apply _ F hw]
    have hm := hw.degreeMask fun d : Fin k → ℤ => ∑ i, d i + q = 0
    have h0 := h.apply_eq_zero hF hFc (hw.add (hm.const_smul (-1))) fun x α hα => by
      simp [degreeMask, FieldBundle.wordDegree] at hα ⊢
      simp [hα]
    rw [hF.map_add _ _ ((isAdmissible_iff hFc).2 hw)
      ((isAdmissible_iff hFc).2 (hm.const_smul _)),
      hF.map_smul _ _ ((isAdmissible_iff hFc).2 hm)] at h0
    linarith
  · rw [BVTheory.restrictDegree, if_neg hw, hF.apply_of_not_isAdmissible w fun ha => hw ha.1]

/-- The restriction to a set of degree words keeps functionals and their supports. -/
theorem restrictDegree_spec (P : (Fin k → ℤ) → Prop) {F : Functional E k} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) :
    IsDistribution (restrictDegree P F) ∧ distSupport (restrictDegree P F) ⊆ distSupport F := by
  classical
  have hadm : ∀ {w : Kernel E k}, IsSmoothKernel w → IsAdmissible F (degreeMask P w) := fun hw =>
    (isAdmissible_iff hFc).2 (hw.degreeMask P)
  refine isDistribution_of_localised hFc (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => if_neg hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [restrictDegree_apply P F (hs.add ht), restrictDegree_apply P F hs,
      restrictDegree_apply P F ht, ← hF.map_add _ _ (hadm hs) (hadm ht)]
    congr 1
    funext x α
    simp [degreeMask, ite_add_zero]
  · rw [restrictDegree_apply P F (hs.const_smul c), restrictDegree_apply P F hs,
      ← hF.map_smul c _ (hadm hs)]
    congr 1
    funext x α
    simp [degreeMask]
  · rw [restrictDegree_apply P F (hs.mul_fun hφ), restrictDegree_apply P F hs, degreeMask_mul_fun]
    exact hF.apply_mul_fun hFc hφ h1 (hs.degreeMask P)
  · rw [restrictDegree_apply P F hs.projectKernel, restrictDegree_apply P F hs,
      ← projectKernel_degreeMask]
    exact hF.apply_projectKernel _ (hadm hs)
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [restrictDegree_apply P F (hσ' _)]
    refine hF.contDiff_family m (fun t => degreeMask P (σ t)) (contMDiff_pi_space.2 fun α => ?_)
      fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun t _ => inter_subset_right⟩
    by_cases h : P fun i => E.degree (α i)
    · simpa [degreeMask, h] using contMDiff_pi_space.1 hσ α
    · simpa [degreeMask, h] using contMDiff_const

namespace IsFieldOperator

/-- The part in one place keeps functionals with compact support and their supports. -/
theorem slotDerivation_spec (hA : IsFieldOperator 1 A) (i : Fin k) {F : Functional E k}
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    IsDistribution (slotDerivation A i F) ∧ distSupport (slotDerivation A i F) ⊆ distSupport F := by
  have hadm : ∀ {w : Kernel E k}, IsSmoothKernel w →
      IsAdmissible F (applyAt 1 A i (parity w)) := fun hw =>
    (isAdmissible_iff hFc).2 (hA.isSmoothKernel_applyAt 1 i hw.parity)
  refine isDistribution_of_localised hFc (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => if_neg hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · rw [slotDerivation_apply A i F (hs.add ht), slotDerivation_apply A i F hs,
      slotDerivation_apply A i F ht, ← hF.map_add _ _ (hadm hs) (hadm ht),
      ← hA.applyAt_add 1 i hs.parity ht.parity]
    congr 2
    funext x α
    simp [parity, mul_add]
  · rw [slotDerivation_apply A i F (hs.const_smul c), slotDerivation_apply A i F hs,
      ← hF.map_smul c _ (hadm hs), ← hA.applyAt_smul 1 i c hs.parity]
    congr 2
    funext x α
    simp [parity, mul_left_comm]
  · rw [slotDerivation_apply A i F (hs.mul_fun hφ), slotDerivation_apply A i F hs, parity_mul_fun]
    exact hF.apply_congr hFc (hA.isSmoothKernel_applyAt 1 i (hs.parity.mul_fun hφ))
      (hA.isSmoothKernel_applyAt 1 i hs.parity) fun x hx =>
        hA.applyAt_congr_nhds 1 i (hs.parity.mul_fun hφ) hs.parity
          ((h1 x hx).mono fun y hy => by simp [hy])
  · rw [slotDerivation_apply A i F hs.projectKernel, slotDerivation_apply A i F hs,
      parity_projectKernel, hA.projectKernel_applyAt 1 i hs.parity]
    exact hF.apply_projectKernel _ (hadm hs)
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [slotDerivation_apply A i F (hσ' _)]
    exact hF.contDiff_family m _ (hA.contMDiff_applyAt_family 1 i (σ := fun t => parity (σ t))
        (contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hσ α)))
      fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun t _ => inter_subset_right⟩

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An operator of degree one in one place shifts the mask in that place. -/
theorem degreeMask_applyAt (hA : IsFieldOperator 1 A) (i : Fin k) (P : (Fin k → ℤ) → Prop)
    {s : Kernel E k} (hs : IsSmoothKernel s) :
    degreeMask P (applyAt 1 A i s) =
      applyAt 1 A i (degreeMask (fun d => P (update d i (d i + 1))) s) := by
  classical
  obtain ⟨r, hr⟩ := hA.isDiffOp
  funext x α
  let R : (Fin k → ℤ) → Prop := fun d => P (update d i (d i + 1))
  have hiff : ∀ c, E.degree c + 1 = E.degree (α i) →
      (R (fun j => E.degree (update α i c j)) ↔ P fun j => E.degree (α j)) := fun c hc => by
    have e : update (fun j => E.degree (update α i c j)) i (E.degree (update α i c i) + 1) =
        fun j => E.degree (α j) := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [hc]
      · simp [hj]
    simp only [R, e]
  show (if P (fun j => E.degree (α j)) then applyAt 1 A i s x α else 0) =
    applyAt 1 A i (degreeMask R s) x α
  have hu := hs.contMDiff_slotField i x α
  have hv := (hs.degreeMask R).contMDiff_slotField i x α
  rw [applyAt_eq, applyAt_eq]
  split_ifs with hP
  · congr 1
    have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞
        ((-1 : ℝ) • slotField i x α (degreeMask R s)) :=
      (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul hv
    have h0 := hA.apply_eq_zero _ (hu.add hw) (α i) (x i) fun y c hc => by
      simp [slotField, degreeMask, (hiff c hc).2 hP]
    rw [hr.map_add _ _ hu hw, hr.map_smul _ _ hv] at h0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    linarith
  · rw [hA.apply_eq_zero _ hv (α i) (x i) fun y c hc => by
      simp [slotField, degreeMask, mt (hiff c hc).1 hP], mul_zero]

/-- The part in one place of the derivation of a restricted functional. -/
theorem slotDerivation_restrictDegree (hA : IsFieldOperator 1 A) (i : Fin k)
    (P : (Fin k → ℤ) → Prop) (F : Functional E k) :
    slotDerivation A i (restrictDegree P F) =
      restrictDegree (fun d => P (update d i (d i + 1))) (slotDerivation A i F) :=
  funext fun w => by
  by_cases hw : IsSmoothKernel w
  · rw [slotDerivation_apply A i _ hw,
      restrictDegree_apply P F (hA.isSmoothKernel_applyAt 1 i hw.parity),
      restrictDegree_apply _ _ hw, slotDerivation_apply A i F (hw.degreeMask _), parity_degreeMask,
      hA.degreeMask_applyAt i P hw.parity]
  · rw [slotDerivation, if_neg hw, restrictDegree, if_neg hw]

end IsFieldOperator

end BVTheory
