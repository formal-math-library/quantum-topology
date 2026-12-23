/-
Interactions with compact support that agree with a given one over a compact set.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Cutoff

/-!
# Cutting off an interaction

An interaction has proper support, so only a compact part of the support of each coefficient lies
over a given compact set.  The product with a cut-off function that is one near this part has
compact support and the same values on the test kernels over the compact set.

## Main results

* `BVTheory.IsInteraction.exists_hasCompactSupportIn`: every interaction agrees over a compact set
  with one of compact support.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M}

/-- **Cutting off an interaction**: over a compact set `K` an interaction agrees with one whose
coefficients have compact support in that of its own.  They have the same values at every smooth
array on whose support at least one of the points lies in `K`. -/
theorem IsInteraction.exists_hasCompactSupportIn {A : Series E} (hA : IsInteraction A) {K : Set M}
    (hK : IsCompact K) :
    ∃ A' : Series E, IsInteraction A' ∧ (∀ i l, HasCompactSupportIn (A' i l) univ) ∧
      (∀ i l, distSupport (A' i l) ⊆ distSupport (A i l)) ∧
      ∀ i l (w : Kernel E l), IsSmoothKernel w → tsupport w ⊆ {x | ∃ a, x a ∈ K} →
        A' i l w = A i l w := by
  have hc : ∀ i l, IsCompact (⋃ a : Fin l, distSupport (A i l) ∩ {x | x a ∈ K}) := fun i l =>
    isCompact_iUnion fun a => hA.hasProperSupport i l a K hK
  choose χ hχ hχc hχs h1 using fun i l =>
    exists_symmetric_cutoff (n := n) l (isCompact_iUnion_image (hc i l))
  have hmem : ∀ i l, mulFunctional (χ i l) (A i l) ∈ observableTerms E l univ 0 := fun i l =>
    hA.mulFunctional_mem i (hχ i l) (hχc i l) (hχs i l)
  have h0 : ∀ i l, A i l = 0 → mulFunctional (χ i l) (A i l) = 0 := fun i l h =>
    funext fun s => by simp [mulFunctional, h]
  refine ⟨fun i l => mulFunctional (χ i l) (A i l),
    ⟨fun i l => (hmem i l).1, fun i l => (hmem i l).2.2.1, fun i l => (hmem i l).2.2.2,
      fun i l => hasProperSupport_of_isCompact (hmem i l).2.1.isCompact_distSupport,
      fun i => h0 i 0 (hA.apply_zero i), fun l hl => h0 0 l (hA.apply_of_lt l hl)⟩,
    fun i l => (hmem i l).2.1, fun i l => ((hA.isDistribution i l).cutoff_spec (hχ i l)
      (hχc i l)).2.trans inter_subset_left, fun i l w hw hwK => (mulFunctional_apply hw).trans ?_⟩
  have hsub : tsupport w ∩ distSupport (A i l) ⊆
      ⋃ a : Fin l, distSupport (A i l) ∩ {x | x a ∈ K} := fun x hx =>
    (hwK hx.1).elim fun a ha => mem_iUnion.2 ⟨a, hx.2, ha⟩
  exact (hA.isDistribution i l).apply_mul_fun_of_isAdmissible
    ⟨hw, (hc i l).of_isClosed_subset ((isClosed_tsupport w).inter (isClosed_distSupport _)) hsub⟩
    (hχ i l) fun x hx => h1 i l x (subset_pi_iUnion_image _ (hsub hx))

end BVTheory
