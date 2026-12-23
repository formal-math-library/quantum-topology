/-
Functionals with compact support in a product of open sets, without symmetry.
-/
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.Slot

/-!
# Functionals supported in a product

The functionals of one polynomial and cohomological degree whose support is compact and lies in a
product of sets, one for each place, form a vector space, preserved by the operations in one
place.

## Main results

* `BVTheory.slotTerms`: the space.
* `BVTheory.IsFieldOperator.slotDerivation_mem`: the derivation in one place.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k : ℕ} {A : FieldOp E}

/-- The functionals of degree `d` with compact support in the product of the sets `W j`. -/
def slotTerms (E : FieldBundle n M) {k : ℕ} (W : Fin k → Set M) (d : ℤ) :
    Submodule ℝ (Functional E k) where
  carrier := {F | IsDistribution F ∧ IsCompact (distSupport F) ∧ distSupport F ⊆ univ.pi W ∧
    IsOfDegree F d}
  add_mem' {F G} := by
    rintro ⟨hF, hFc, hFW, hFd⟩ ⟨hG, hGc, hGW, hGd⟩
    obtain ⟨h, hs⟩ := hF.add_spec hG hFc hGc
    exact ⟨h, (hFc.union hGc).of_isClosed_subset (isClosed_distSupport _) hs,
      hs.trans (union_subset hFW hGW), fun t ht h0 => by simp [hFd t ht h0, hGd t ht h0]⟩
  zero_mem' := by
    have h := (observableTerms E k (∅ : Set M) d).zero_mem
    refine ⟨h.1, ?_, ?_, h.2.2.2⟩
    · rw [distSupport_zero]; exact isCompact_empty
    · rw [distSupport_zero]; exact empty_subset _
  smul_mem' c F := by
    rintro ⟨hF, hFc, hFW, hFd⟩
    obtain ⟨h, hs⟩ := isDistribution_of_localised (H := c • F) hFc
      (fun s t hs ht => by
        simp [hF.map_add s t ((isAdmissible_iff hFc).2 hs) ((isAdmissible_iff hFc).2 ht), mul_add])
      (fun a s hs => by
        simp [hF.map_smul a s ((isAdmissible_iff hFc).2 hs), mul_left_comm])
      (fun s hs => by simp [hF.apply_of_not_isAdmissible s fun ha => hs ha.1])
      (fun φ hφ h1 s hs => by simp [hF.apply_mul_fun hFc hφ h1 hs])
      (fun s hs => by simp [hF.apply_projectKernel s ((isAdmissible_iff hFc).2 hs)])
      fun m σ hσ => contDiff_const.mul (hF.contDiff_family m σ hσ
        fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun t _ => inter_subset_right⟩)
    exact ⟨h, hFc.of_isClosed_subset (isClosed_distSupport _) hs, hs.trans hFW,
      fun t ht h0 => by simp [hFd t ht h0]⟩

/-- The spaces increase with the sets. -/
theorem slotTerms_mono {W W' : Fin k → Set M} (h : ∀ j, W j ⊆ W' j) (d : ℤ) :
    slotTerms E W d ≤ slotTerms E W' d :=
  fun _ hF => ⟨hF.1, hF.2.1, hF.2.2.1.trans (pi_mono fun j _ => h j), hF.2.2.2⟩

/-- The restriction to a set of degree words keeps the spaces. -/
theorem restrictDegree_mem {W : Fin k → Set M} {d : ℤ} {F : Functional E k}
    (hF : F ∈ slotTerms E W d) (P : (Fin k → ℤ) → Prop) : restrictDegree P F ∈ slotTerms E W d := by
  obtain ⟨h, hs⟩ := restrictDegree_spec P hF.1 hF.2.1
  exact ⟨h, hF.2.1.of_isClosed_subset (isClosed_distSupport _) hs, hs.trans hF.2.2.1,
    hF.2.2.2.restrictDegree P⟩

/-- The derivation in one place raises the degree by one and keeps the product. -/
theorem IsFieldOperator.slotDerivation_mem (hA : IsFieldOperator 1 A) (i : Fin k)
    {W : Fin k → Set M} {d e : ℤ} {F : Functional E k} (hF : F ∈ slotTerms E W d)
    (he : d + 1 = e) : slotDerivation A i F ∈ slotTerms E W e := by
  obtain ⟨h, hs⟩ := hA.slotDerivation_spec i hF.1 hF.2.1
  refine ⟨h, hF.2.1.of_isClosed_subset (isClosed_distSupport _) hs, hs.trans hF.2.2.1,
    fun t ht h0 => ?_⟩
  rw [slotDerivation_apply A i F ht.1]
  refine hF.2.2.2 _ (hA.isTestKernel_applyAt 1 i ⟨ht.1.parity, ?_⟩) fun x α hα => ?_
  · exact ht.2.mono fun x hx h => hx (funext fun α => by simp [parity, congrFun h α])
  · rw [applyAt_eq, hA.apply_eq_zero _ (ht.1.parity.contMDiff_slotField i x α) _ _ ?_, mul_zero]
    intro y c hc
    rw [slotField, parity, h0 _ _ ?_, mul_zero]
    have hw : E.wordDegree (update α i c) + 1 = E.wordDegree α := by
      simp only [FieldBundle.wordDegree, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        update_self]
      rw [Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
      omega
    omega

end BVTheory
