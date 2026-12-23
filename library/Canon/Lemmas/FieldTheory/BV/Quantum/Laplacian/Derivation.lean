/-
The derivation of a proper map of fields on sequences of coefficients and its contractions.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.SectionPairing
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotAlgebra
import Canon.Lemmas.FieldTheory.BV.Insertion.Basic
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Product
import Canon.Lemmas.FieldTheory.BV.Quantum.TestFunctional
import Canon.Lemmas.FieldTheory.BV.SlotPermutation

/-!
# The derivation of a map of fields and contractions

A proper map `Q` of fields of odd degree, such as a differential operator, acts on observables by a
derivation.  The derivation commutes with the contraction with a kernel, of any degree, up to the
contraction with the derivative of the kernel in its two places.

## Main definitions

* `BVTheory.observableDerivation`: the derivation on sequences of coefficients.

## Main results

* `BVTheory.IsOddFieldMap.mem`: membership and degree.
* `BVTheory.IsOddFieldMap.distSupport_subset`: the supports.
* `BVTheory.IsOddFieldMap.observableContract_observableDerivation`: the commutator with a
  contraction.
* `BVTheory.observableDerivation_observableDerivation`: a square-zero operator squares to zero.
-/

open scoped Manifold ContDiff Topology
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k m : ℕ} {U : Set M} {a e f : ℤ} {K : Kernel E 2} {Q : FieldOp E}
  {A : Jet E}

/-- The derivation induced by a map of fields on sequences of coefficients. -/
def observableDerivation (Q : FieldOp E) (X : Jet E) : Jet E :=
  fun m => opDerivationSmooth Q (X m)

/-- The derivation is additive. -/
theorem observableDerivation_add (Q : FieldOp E) (X Y : Jet E) :
    observableDerivation Q (X + Y) = observableDerivation Q X + observableDerivation Q Y :=
  funext fun _ => map_add _ _ _

/-- The derivation commutes with scalars. -/
theorem observableDerivation_smul (Q : FieldOp E) (c : ℝ) (X : Jet E) :
    observableDerivation Q (c • X) = c • observableDerivation Q X :=
  funext fun m => map_smul (opDerivationSmooth Q) c (X m)

/-- The parity twist of an array with a kernel in front. -/
theorem parity_insertKernel (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (w : Kernel E m) :
    parity (insertKernel K w) = (-1 : ℝ) ^ e • insertKernel K (parity w) := by
  funext x α
  simp only [parity, insertKernel, Pi.smul_apply, smul_eq_mul]
  by_cases h : E.wordDegree (α ∘ Fin.castAdd m) = e
  · have hα : E.wordDegree α = e + E.wordDegree (α ∘ Fin.natAdd 2) := by
      rw [← h]
      simp [FieldBundle.wordDegree, Fin.sum_univ_add]
    rw [hα, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  · rw [hKe _ _ h]
    ring

namespace IsOddFieldMap

/-- The kernel with the map in one of its places has the degree of the map more. -/
theorem applyAt_kernel_apply (hQ : IsOddFieldMap a Q) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (x : Fin 2 → M) {α : Fin 2 → Fin E.size}
    (hα : E.wordDegree α ≠ e + a) : (∑ j, applyAt 1 Q j K) x α = 0 := by
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [applyAt_eq, hQ.isHomogeneousFieldMap _ (hK.contMDiff_slotField j x α) _ _ ?_, mul_zero]
  intro y c hc
  refine hKe _ _ ?_
  simp only [FieldBundle.wordDegree, Fin.sum_univ_two] at hα ⊢
  fin_cases j <;> simp_all <;> omega

/-- A map in one of the last places of an array with a kernel in front. -/
theorem applyAt_natAdd_insertKernel (hQ : IsOddFieldMap a Q)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (i : Fin m) {v : Kernel E m}
    (hv : IsSmoothKernel v) :
    applyAt 1 Q (Fin.natAdd 2 i) (insertKernel K v) =
      (-1 : ℝ) ^ e • insertKernel K (applyAt 1 Q i v) := by
  funext x α
  have hslot : slotField (Fin.natAdd 2 i) x α (insertKernel K v) =
      K (x ∘ Fin.castAdd m) (α ∘ Fin.castAdd m) •
        slotField i (x ∘ Fin.natAdd 2) (α ∘ Fin.natAdd 2) v := by
    funext y c
    have hne : ∀ j : Fin 2, Fin.castAdd m j ≠ Fin.natAdd 2 i := fun j h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp only [slotField, insertKernel, Pi.smul_apply, smul_eq_mul,
      Function.update_comp_eq_of_injective _ (Fin.natAdd_injective m 2),
      Function.update_comp_eq_of_forall_ne _ _ hne]
  rw [applyAt_eq, hslot, hQ.isProperFieldMap.map_smul _ _ (hv.contMDiff_slotField i _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, insertKernel, applyAt_eq, Function.comp_apply]
  by_cases h : E.wordDegree (α ∘ Fin.castAdd m) = e
  · have hsum : ∑ j ∈ Finset.univ.filter (· < Fin.natAdd 2 i), E.degree (α j) =
        e + ∑ j ∈ Finset.univ.filter (· < i), E.degree (α (Fin.natAdd 2 j)) := by
      rw [← h, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
        (Finset.sum_congr rfl fun j _ => ?_)
      · exact if_pos (Fin.lt_def.2 (by simp; omega))
      · exact if_congr (Fin.natAdd_lt_natAdd_iff 2) rfl rfl
    rw [hsum, one_mul, one_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  · rw [hKe _ _ h]
    ring

/-- A map in one of the places of the kernel in front. -/
theorem applyAt_castAdd_insertKernel (hQ : IsOddFieldMap a Q) (hK : IsSmoothKernel K) (j : Fin 2)
    (v : Kernel E m) :
    applyAt 1 Q (Fin.castAdd m j) (insertKernel K v) = insertKernel (applyAt 1 Q j K) v := by
  funext x α
  have hslot : slotField (Fin.castAdd m j) x α (insertKernel K v) =
      v (x ∘ Fin.natAdd 2) (α ∘ Fin.natAdd 2) •
        slotField j (x ∘ Fin.castAdd m) (α ∘ Fin.castAdd m) K := by
    funext y c
    have hne : ∀ l : Fin m, Fin.natAdd 2 l ≠ Fin.castAdd m j := fun l h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp only [slotField, insertKernel, Pi.smul_apply, smul_eq_mul,
      Function.update_comp_eq_of_injective _ (Fin.castAdd_injective 2 m),
      Function.update_comp_eq_of_forall_ne _ _ hne]
    ring
  rw [applyAt_eq, hslot, hQ.isProperFieldMap.map_smul _ _ (hK.contMDiff_slotField j _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, insertKernel, applyAt_eq, Function.comp_apply]
  have hsum : ∑ l ∈ Finset.univ.filter (· < Fin.castAdd m j), E.degree (α l) =
      ∑ l ∈ Finset.univ.filter (· < j), E.degree (α (Fin.castAdd m l)) := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
    refine (congrArg (_ + ·) (Finset.sum_eq_zero fun l _ =>
      if_neg fun h => by simp [Fin.lt_def] at h; omega)).trans (add_zero _)
  rw [hsum]
  ring

end IsOddFieldMap

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- A functional with compact support of degree `f` turns the parity twist into a sign. -/
theorem IsOfDegree.apply_parity {F : Functional E k} (hFd : IsOfDegree F f)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) {s : Kernel E k}
    (hs : IsSmoothKernel s) : F (parity s) = (-1 : ℝ) ^ f * F s := by
  have hadm := fun {t : Kernel E k} (ht : IsSmoothKernel t) => (isAdmissible_iff hFc).2 ht
  have h := hFd.apply_eq_zero hF hFc (s := parity s + (-(-1 : ℝ) ^ f) • s)
    (hs.parity.add (hs.const_smul _)) fun x α hα => by
    have e : E.wordDegree α = -f := by omega
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, parity, e, zpow_neg, ← inv_zpow,
      inv_neg_one]
    ring
  rw [hF.map_add _ _ (hadm hs.parity) (hadm (hs.const_smul _)),
    hF.map_smul _ _ (hadm hs)] at h
  linarith

/-- The derivation takes coefficients to coefficients and adds the degree of the map. -/
theorem IsOddFieldMap.opDerivationSmooth_mem (hQ : IsOddFieldMap a Q) {F : Functional E k}
    (hF : F ∈ observableTerms E k univ f) :
    opDerivationSmooth Q F ∈ observableTerms E k univ (f + a) := by
  have hslot : F ∈ slotTerms E (fun _ : Fin k => (univ : Set M)) f :=
    ⟨hF.1, hF.2.1.isCompact_distSupport, by simp, hF.2.2.2⟩
  obtain ⟨h, hc, -, hdeg⟩ : opDerivationSmooth Q F ∈ slotTerms E (fun _ => univ) (f + a) := by
    rw [opDerivationSmooth_eq_sum_slot]
    exact Submodule.sum_mem _ fun i _ => slotDerivation_mem' hQ.isProperFieldMap
      hQ.isHomogeneousFieldMap isOpen_univ (fun C _ hC =>
        (hQ.isProperFieldMap.exists_input C hC).imp fun C' h => ⟨subset_univ _, h⟩) i hslot rfl
  refine ⟨h, hasCompactSupportIn_iff.2 ⟨hc, by simp⟩, fun π t ht => ?_, hdeg⟩
  rw [opDerivationSmooth_apply _ _ (ht.1.reindex π), opDerivationSmooth_apply _ _ ht.1,
    ← hQ.opDerivation_reindex F π ht.1]
  exact Finset.sum_congr rfl fun i _ => hF.2.2.1.apply_reindex hF.1
    hF.2.1.isCompact_distSupport π (hQ.isProperFieldMap.isSmoothKernel_applyAt 1 i ht.1.parity)

/-- **The derivation keeps observables** and adds the degree of the map. -/
theorem IsOddFieldMap.mem (hQ : IsOddFieldMap a Q) (hA : IsClassicalObservable univ f A) :
    IsClassicalObservable univ (f + a) (BVTheory.observableDerivation Q A) :=
  isClassicalObservable_of_coeff fun m => hQ.opDerivationSmooth_mem (hA.coeff m)

/-- The support grows by the points near which the values over a neighbourhood of it depend on the
argument. -/
theorem IsOddFieldMap.distSupport_subset (hQ : IsOddFieldMap a Q) {C C₁ C' : Set M}
    {F : Functional E k} (hF : IsDistribution F) (hC : IsCompact C) (hC' : IsCompact C')
    (hFC : distSupport F ⊆ univ.pi fun _ => C) (h1 : C ⊆ interior C₁)
    (hin : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → (∀ y ∈ C', u =ᶠ[𝓝 y] 0) →
      ∀ x ∈ C₁, Q u x = 0) :
    distSupport (opDerivationSmooth Q F) ⊆ univ.pi fun _ => C ∪ C' := by
  have hK : IsCompact (univ.pi fun _ : Fin k => C ∪ C') := isCompact_univ_pi fun _ => hC.union hC'
  refine distSupport_subset_of_eq_zero hK.isClosed fun t ht hd => ?_
  rw [opDerivationSmooth_apply _ _ ht.1]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨h, hs⟩ := hQ.isProperFieldMap.slotMap_spec 1 i hF hC hC' hFC h1 hin
  rw [← slotMap_apply 1 Q i F ht.1.parity,
    h.apply_congr (hK.of_isClosed_subset (isClosed_distSupport _) hs) ht.1.parity
      isSmoothKernel_zero fun x hx => ?_, h.map_zero]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (disjoint_right.1 hd (hs hx))] with y hy
  funext α
  simp [parity, hy]

/-- The derivation of a differential operator keeps coefficients on every set. -/
theorem opDerivationSmooth_mem_observableTerms (hQ : IsFieldOperator 1 Q) {F : Functional E k}
    (hF : F ∈ observableTerms E k U f) :
    opDerivationSmooth Q F ∈ observableTerms E k U (f + 1) := by
  obtain ⟨h, -, hs⟩ := (hQ.isOddFieldMap odd_one).opDerivationSmooth_mem
    (observableTerms_mono (subset_univ U) hF)
  obtain ⟨hd, hU, -⟩ := hF
  exact ⟨h, hU.imp fun C ⟨hCU, hC, hFC⟩ =>
    ⟨hCU, hC, (hQ.opDerivation_spec hd hU.isCompact_distSupport).2.trans hFC⟩, hs⟩

/-- The derivation of a differential operator keeps observables on every set. -/
theorem IsClassicalObservable.observableDerivation (hQ : IsFieldOperator 1 Q)
    (hA : IsClassicalObservable U f A) :
    IsClassicalObservable U (f + 1) (BVTheory.observableDerivation Q A) :=
  isClassicalObservable_of_coeff fun m => opDerivationSmooth_mem_observableTerms hQ (hA.coeff m)

/-- **The derivation of a square-zero operator squares to zero.** -/
theorem observableDerivation_observableDerivation (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hA : IsClassicalObservable U f A) :
    observableDerivation Q (observableDerivation Q A) = 0 :=
  funext fun m => opDerivationSmooth_opDerivationSmooth hQ hQ2 (hA.isDistribution m)
    (hA.hasCompactSupportIn m).isCompact_distSupport

/-- **The derivation commutes with a contraction** up to the contraction with the derivative of
the kernel. -/
theorem IsOddFieldMap.observableContract_observableDerivation (hQ : IsOddFieldMap a Q)
    (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0)
    (hA : IsClassicalObservable univ f A) :
    observableContract K (observableDerivation Q A) =
      observableDerivation Q (observableContract K A) +
        (-1 : ℝ) ^ (f + 1) • observableContract (∑ j, applyAt 1 Q j K) A := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [observableContract, observableDerivation, onSmooth_of_not _ hw, opDerivationSmooth, hw]
  have hQ' := hQ.isProperFieldMap
  have hq : IsSmoothKernel (∑ j, applyAt 1 Q j K) :=
    isSmoothKernel_sum _ fun j _ => hQ'.isSmoothKernel_applyAt 1 j hK
  have hFc := (hA.hasCompactSupportIn (2 + m)).isCompact_distSupport
  have hF := hA.isDistribution (2 + m)
  have hadm := fun {t : Kernel E (2 + m)} (ht : IsSmoothKernel t) => (isAdmissible_iff hFc).2 ht
  have hqA := (hA.observableContract hq (hQ.applyAt_kernel_apply hK hKe)).coeff m
  have hv := hw.parity
  have hpar : ∀ i, applyAt 1 Q i (parity (insertKernel K w)) =
      (-1 : ℝ) ^ e • applyAt 1 Q i (insertKernel K (parity w)) := fun i => by
    rw [parity_insertKernel hKe, hQ'.applyAt_smul 1 i _ (hK.insertKernel hv)]
  have e₁ : insertKernel (∑ j, applyAt 1 Q j K) (parity w) =
      ∑ j, insertKernel (applyAt 1 Q j K) (parity w) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, insertKernel_add_left]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, observableContract, observableDerivation,
    onSmooth_apply _ hw, contract, opDerivationSmooth_apply _ _ (hK.insertKernel hw),
    opDerivationSmooth_apply _ _ hw]
  have hsgn : (-1 : ℝ) ^ (f + 1) * ((1 / 2 : ℝ) * A (2 + m)
        (insertKernel (∑ j, applyAt 1 Q j K) w)) =
      (-1 : ℝ) ^ e *
        ((1 / 2 : ℝ) * A (2 + m) (insertKernel (∑ j, applyAt 1 Q j K) (parity w))) := by
    have h := IsOfDegree.apply_parity hqA.2.2.2 hqA.1 hqA.2.1.isCompact_distSupport hw
    simp only [observableContract, onSmooth_apply _ hv, onSmooth_apply _ hw, contract] at h
    rw [h, ← mul_assoc ((-1 : ℝ) ^ e), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    refine congrArg (· * _) (neg_one_zpow_congr ?_)
    push_cast
    rw [(ZMod.intCast_eq_one_iff_odd).2 hQ.odd]
    generalize (e : ZMod 2) = b
    generalize (f : ZMod 2) = c
    revert b c
    decide
  rw [hsgn, opDerivation, opDerivation, Fin.sum_univ_add, mul_add, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpar, hQ.applyAt_natAdd_insertKernel hKe i hv, smul_smul,
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul,
      show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, one_smul,
      onSmooth_apply _ (hQ'.isSmoothKernel_applyAt 1 i hv), contract]
  · simp only [hpar, hQ.applyAt_castAdd_insertKernel hK]
    rw [e₁, hF.map_sum hFc _ fun j _ => (hQ'.isSmoothKernel_applyAt 1 j hK).insertKernel hv]
    simp only [hF.map_smul _ _ (hadm ((hQ'.isSmoothKernel_applyAt 1 _ hK).insertKernel hv)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The derivation of a differential operator and a contraction. -/
theorem observableContract_observableDerivation (hQ : IsFieldOperator 1 Q)
    (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0)
    (hA : IsClassicalObservable U f A) :
    observableContract K (observableDerivation Q A) =
      observableDerivation Q (observableContract K A) +
        (-1 : ℝ) ^ (f + 1) • observableContract (∑ j, applyAt 1 Q j K) A :=
  (hQ.isOddFieldMap odd_one).observableContract_observableDerivation hK hKe
    (isClassicalObservable_of_coeff fun k => observableTerms_mono (subset_univ U) (hA.coeff k))

end BVTheory
