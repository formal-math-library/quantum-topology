import Canon.CGP.RenormalizedInvariant.Statements
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.ModifiedTrace.Proofs
import Canon.RibbonDiagram.Renormalized.Proofs

/-!
# Proof that the renormalised invariant of the unrolled quantum group is well defined

The typical modules have only scalar endomorphisms, which gives the values of `F'`.  For their
uniqueness, the module `V_0` is simple and ambidextrous, so the ideal that it generates, which is
the class of the projective weight modules, carries a trace; rescaled, its value on the identity
of each typical module `V_α` is the modified dimension `d(α)`.  Every value `d(α) ⟨T⟩` of `F'` is
therefore a value of the renormalised invariant of this trace, which is well defined by the
theorem of Geer, Kujawa and Patureau-Mirand
(`RibbonDiagramB.isRenormalizedValue_unique_proved`).
-/

namespace CGP

open CategoryTheory QuantumGroup UnrolledSl2 WeightModuleB

/-- The renormalised invariant `F'` of closed ribbon graphs coloured by weight modules of the
unrolled quantum group of `sl(2)`, computed at the typical modules with their modified
dimensions, exists and is independent of the cut and invariant under isotopy.

Route: the source (Costantino–Geer–Patureau-Mirand, after Geer–Patureau-Mirand–Turaev) shows that
the typical modules with the function `d` form an ambidextrous pair, by the symmetry
`d(α) S'(β, α) = d(β) S'(α, β)` of the open Hopf links. Here the same computation enters through the
trace: `V_0` is ambidextrous because the endomorphisms of `V_0 ⊗ V_0` commute with its braiding
(`QuantumGroup.UnrolledSl2.WeightModuleB.isAmbidextrous_typicalModule`), which gives a trace on the
projective modules (`ModifiedTrace.exists_trace_of_isAmbidextrous_proved`), and the open Hopf links
give its values `d(α)` on the typical modules
(`QuantumGroup.UnrolledSl2.WeightModuleB.exists_isRightTrace_isProjective`). Departure: independence
of the cut and isotopy invariance are then read off from the invariant of a trace on an ideal
(`RibbonDiagramB.isRenormalizedValue_unique_proved`) instead of being proved again for the pair. -/
theorem renormalized_wellDefined_proved (r : ℕ) [NeZero r] (_hr : 2 ≤ r) :
    (∀ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
      ∀ T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
          (FreeMonoidalCategory.of (typicalModule r α, true)),
        ∃ x : ℂ, RibbonDiagramB.IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α)
          (modifiedDim r α) T.closure x) ∧
    ∀ L L' : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      RibbonDiagramB.IsotopicB L L' →
      ∀ α α' : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
        ((∀ n : ℤ, α' ≠ n) ∨ ∃ n : ℤ, α' = n * r) →
        ∀ x x' : ℂ,
          RibbonDiagramB.IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α)
            (modifiedDim r α) L x →
          RibbonDiagramB.IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α')
            (modifiedDim r α') L' x' →
          x = x' := by
  have hθ : ∀ (W : WeightModuleB r) (w : W.obj.V),
      ribbonSum W (((WeightModuleB.twist r).hom.app W).hom.1 w) = w :=
    fun V v => (ribbonOperatorEquiv V).apply_symm_apply v
  have hrib : TensorCat.IsRibbon (WeightModuleB.twist r) := isRibbon_of_ribbonSum _ hθ
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * r := Or.inr ⟨0, by simp⟩
  obtain ⟨t₀, ht₀, ⟨h, h1⟩, -, -, -⟩ := ModifiedTrace.exists_trace_of_isAmbidextrous_proved
    (WeightModuleB.twist r) hrib (typicalModule r 0) (isAmbidextrous_typicalModule _ hrib h0)
  obtain ⟨t, ht, -, hval⟩ := exists_isRightTrace_isProjective (WeightModuleB.twist r) hθ ht₀
    (by simpa using h1 1)
  refine ⟨fun α _ T => ?_, fun L L' hL α α' hα hα' x x' hx hx' => ?_⟩
  · obtain ⟨c, hc⟩ := (typicalModule_smul_id_bijective (NeZero.pos r) α).2
      (RibbonDiagramB.eval (WeightModuleB.twist r) T)
    exact ⟨modifiedDim r α * c, hrib, typicalModule_smul_id_bijective (NeZero.pos r) α, T, c,
      RibbonDiagramB.IsotopicB.refl _, hc.symm, rfl⟩
  · obtain ⟨-, -, T, c, hT, hc, rfl⟩ := hx
    obtain ⟨-, -, T', c', hT', hc', rfl⟩ := hx'
    have hP : isProjective (WeightModuleB r) (typicalModule r α) := projective_typicalModule hα
    have hP' : isProjective (WeightModuleB r) (typicalModule r α') :=
      projective_typicalModule hα'
    have h1 : t ⟨_, hP⟩ (RibbonDiagramB.eval (WeightModuleB.twist r) T) = modifiedDim r α * c := by
      rw [hc, map_smul, hval α hα hP, smul_eq_mul, mul_comm]
      rfl
    rw [← h1]
    refine RibbonDiagramB.isRenormalizedValue_unique_proved (WeightModuleB.twist r) hrib _ t ht hL
      hP T hT ⟨ht, _, hP', T', hT', ?_⟩
    rw [hc', map_smul, hval α' hα' hP', smul_eq_mul, mul_comm]
    rfl
end CGP
