/-
Linear relations in the arguments of the flow operators.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow

/-!
# Linearity of the flow operators

The cross terms with an observable are linear in the interaction, for linear relations on test
kernels, and additive in the kernel.

## Main results

* `BVTheory.seriesCross_eq_sum`: the cross terms are bilinear.
* `BVTheory.seriesCross_add_kernel`, `BVTheory.flowOperator_add_kernel`,
  `BVTheory.IsContractionKernel.add`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {P Q : Kernel E 2} {A : Series E} {U : Set M} {d : ℤ}

/-! ### Contraction kernels -/

/-- The sum of contraction kernels is one. -/
theorem IsContractionKernel.add [T2Space M] (hP : IsContractionKernel P)
    (hQ : IsContractionKernel Q) : IsContractionKernel (P + Q) where
  isSmoothKernel := hP.isSmoothKernel.add hQ.isSmoothKernel
  isProper j C hC := ((hP.isProper j C hC).union (hQ.isProper j C hC)).of_isClosed_subset
    ((isClosed_tsupport _).inter (hC.isClosed.preimage (continuous_apply j)))
    fun _ hx => (tsupport_add P Q hx.1).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩
  reindex_eq π := by
    rw [show reindex π (P + Q) = reindex π P + reindex π Q by funext x α; simp [reindex, mul_add],
      hP.reindex_eq, hQ.reindex_eq]
  apply_eq_zero x α h := by simp [hP.apply_eq_zero x α h, hQ.apply_eq_zero x α h]
  projectKernel_eq := by
    rw [show E.projectKernel (P + Q) = E.projectKernel P + E.projectKernel Q by
      funext x α; simp [FieldBundle.projectKernel, mul_add, Finset.sum_add_distrib],
      hP.projectKernel_eq, hQ.projectKernel_eq]

/-- A multiple of a contraction kernel is one. -/
theorem IsContractionKernel.const_smul [T2Space M] (hP : IsContractionKernel P) (c : ℝ) :
    IsContractionKernel (c • P) where
  isSmoothKernel := hP.isSmoothKernel.const_smul c
  isProper j C hC := (hP.isProper j C hC).of_isClosed_subset
    ((isClosed_tsupport _).inter (hC.isClosed.preimage (continuous_apply j)))
    (inter_subset_inter_left _ (tsupport_smul_subset_right (fun _ => c) P))
  reindex_eq π := by
    rw [show reindex π (c • P) = c • reindex π P by funext x α; simp [reindex, mul_left_comm],
      hP.reindex_eq]
  apply_eq_zero x α h := by simp [hP.apply_eq_zero x α h]
  projectKernel_eq := by
    rw [show E.projectKernel (c • P) = c • E.projectKernel P by
      funext x α; simp [FieldBundle.projectKernel, Finset.mul_sum, mul_left_comm],
      hP.projectKernel_eq]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-! ### Bilinearity -/

/-- **The cross terms with an observable are bilinear.** -/
theorem seriesCross_eq_sum (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {ι κ : Type*} {t : Finset ι}
    {u : Finset κ} {c : ι → ℝ} {e : κ → ℝ} {As : ι → Series E} {O : Series E}
    {Os : κ → Series E} (hA : IsInteraction A) (hAs : ∀ a ∈ t, IsInteraction (As a))
    (hO : ∀ j l, O j l ∈ observableTerms E l univ d)
    (hOs : ∀ b ∈ u, ∀ j l, Os b j l ∈ observableTerms E l univ d) {i m : ℕ}
    (hAt : ∀ q ≤ i, ∀ p ≤ m, ∀ s, IsTestKernel s →
      A q (1 + p) s = ∑ a ∈ t, c a * As a q (1 + p) s)
    (hOt : ∀ j ≤ i, ∀ l ≤ m + 1, ∀ s, IsTestKernel s → O j l s = ∑ b ∈ u, e b * Os b j l s)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    seriesCross P A O i m w =
      ∑ a ∈ t, ∑ b ∈ u, c a * e b * seriesCross P (As a) (Os b) i m w := by
  refine seriesCross_eq_sum_of_terms fun q hq p₁ p₂ hp => ?_
  rw [Finset.mem_antidiagonal] at hq
  exact crossContract_eq_sum hP hPp
    ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩
    (fun a ha => ⟨(hAs a ha).isDistribution _ _, (hAs a ha).hasProperSupport _ _⟩)
    (observableTerms_proper (hO _ _)) (fun b hb => observableTerms_proper (hOs b hb _ _))
    (hAt q.1 (by omega) p₁ (by omega)) (hOt q.2 (by omega) (1 + p₂) (by omega)) (hw.castKernel _)
    (.inl ⟨(hO _ _).2.1.isCompact_distSupport,
      fun b hb => (hOs b hb _ _).2.1.isCompact_distSupport⟩)

/-! ### Additivity in the kernel -/

/-- The cross terms with an observable are additive in the kernel. -/
theorem seriesCross_add_kernel (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hQ : IsSmoothKernel Q)
    (hQp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport Q ∩ {x | x j ∈ C}))
    (hA : IsInteraction A) {O : Series E} (hO : ∀ j l, O j l ∈ observableTerms E l univ d)
    (i m : ℕ) {w : Kernel E m} (hw : IsSmoothKernel w) :
    seriesCross (P + Q) A O i m w = seriesCross P A O i m w + seriesCross Q A O i m w := by
  simp only [seriesCross_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    crossContract_add_kernel hP hPp hQ hQp ⟨hA.isDistribution _ _, hA.hasProperSupport _ _⟩
      (observableTerms_proper (hO _ _)) (hw.castKernel _)
      (.inr (.inl (hO _ _).2.1.isCompact_distSupport))

/-- **The linearised flow is additive in the kernel.** -/
theorem flowOperator_add_kernel (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hQ : IsSmoothKernel Q)
    (hQp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport Q ∩ {x | x j ∈ C}))
    (hA : IsInteraction A) {O : Series E} (hO : ∀ j l, O j l ∈ observableTerms E l univ d)
    (i m : ℕ) :
    flowOperator (P + Q) A O i m = flowOperator P A O i m + flowOperator Q A O i m :=
  funext fun w => by
    rw [Pi.add_apply]
    by_cases hw : IsSmoothKernel w
    · simp only [flowOperator, onSmooth_apply _ hw, Pi.add_apply]
      rw [add_add_add_comm]
      congr 1
      · rcases i with _ | i
        · simp [hbarShift]
        · show contract (P + Q) (O i (2 + m)) w =
            contract P (O i (2 + m)) w + contract Q (O i (2 + m)) w
          have hc := fun {R : Kernel E 2} (hR : IsSmoothKernel R) =>
            (isAdmissible_iff (hO i (2 + m)).2.1.isCompact_distSupport).2 (hR.insertKernel hw)
          rw [contract, contract, contract, insertKernel_add_left, (hO i _).1.map_add _ _
            (hc hP) (hc hQ), mul_add]
      · exact seriesCross_add_kernel hP hPp hQ hQp hA hO i m hw
    · simp [flowOperator, onSmooth_of_not _ hw]

end BVTheory
