/-
Affine derivations at a sequence of scales.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Derivation.Scales
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Affine

/-!
# Affine derivations at a sequence of scales

Affine vector fields of one odd degree at the parametrices of a sequence give a derivation of the
quantum observables when the flow intertwines them and their linear parts enlarge supports less and
less.

## Main results

* `BVTheory.IsOddAffineField.isScaleDerivation`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

section

variable {E : FieldBundle n M} {a p : ℤ} {g : M → Fin E.size → ℝ} {X : Jet E} {m : ℕ} {C : Set M}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The derivative in the direction of a field does not enlarge supports. -/
theorem distSupport_fieldDerivative_subset (hX : IsClassicalObservable univ p X)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g) (hC : IsClosed C)
    (hXC : distSupport (X (1 + m)) ⊆ univ.pi fun _ => C) :
    distSupport (fieldDerivative g X m) ⊆ univ.pi fun _ => C := by
  refine distSupport_subset_of_eq_zero (isClosed_set_pi fun _ _ => hC) fun t ht hd => ?_
  rw [fieldDerivative, onSmooth_apply _ ht.1, ← (hX.isDistribution (1 + m)).map_zero]
  refine (hX.isDistribution (1 + m)).apply_congr (hX.hasCompactSupportIn _).isCompact_distSupport
    (isSmoothKernel_insertField hg ht.1) isSmoothKernel_zero fun z hz => ?_
  exact notMem_tsupport_iff_eventuallyEq.1 fun h => disjoint_left.1 hd
    (tsupport_insertField_subset _ _ h).2 fun j _ => hXC hz _ trivial

end

variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {I : Quantisation G}
  {Φ : ℕ → Parametrix G} {a : ℤ} {g : M → Fin T.bundle.size → ℝ} {A : ℕ → FieldOp T.bundle}

/-- **Affine derivations at a sequence of scales** that the flow intertwines and whose linear parts
enlarge supports less and less. -/
theorem IsOddAffineField.isScaleDerivation (h : ∀ j, IsOddAffineField a g (A j))
    (hflow : ∀ j P, IsPropagatorDifference (Φ 0) (Φ j) P → ∀ p (X Y : Series T.bundle),
      (∀ i, IsClassicalObservable univ p (X i)) → IsObservableFlow P (I.interaction (Φ 0)) X Y →
        IsObservableFlow P (I.interaction (Φ 0)) (fun i => affineDerivation g (A 0) (X i))
          fun i => affineDerivation g (A j) (Y i))
    (hsupp : ∀ U C : Set M, IsOpen U → IsCompact C → C ⊆ U → ∃ C₁ C', C ⊆ interior C₁ ∧
      IsCompact C' ∧ C' ⊆ U ∧ ∀ᶠ j in atTop, ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u →
        (∀ y ∈ C', u =ᶠ[𝓝 y] 0) → ∀ x ∈ C₁, A j u x = 0) :
    I.IsScaleDerivation Φ a fun j => affineDerivation g (A j) where
  mem j := (h j).isOddDerivation.mem
  map_mul j p q X Y hX hY := by
    rw [(h j).isOddDerivation.map_mul p q X Y hX hY, negOnePow_smul_of_odd (h j).odd]
  apply_eq j m w hw := by
    have hu := fun b => (h j).isProperFieldMap.isSmoothKernel_applyAt 1 b hw.1.parity
    refine ⟨insertField g (parity w), ∑ b, applyAt 1 (A j) b (parity w),
      isSmoothKernel_insertField (h j).contMDiff hw.1.parity, isSmoothKernel_sum _ fun b _ => hu b,
      fun p X hX => ?_⟩
    rw [affineDerivation_apply _ _ _ hw.1, opDerivation, (hX.isDistribution m).map_sum
      (hX.hasCompactSupportIn m).isCompact_distSupport _ fun b _ => hu b]
  isObservableFlow := hflow
  support m U C hU hC hCU := by
    obtain ⟨C₁, C', h1, hC', hC'U, hev⟩ := hsupp U C hU hC hCU
    refine ⟨C ∪ C', union_subset hCU hC'U, hC.union hC', hev.mono fun j hj p X hX hXC => ?_⟩
    have h2 := (h j).distSupport_subset (hX.isDistribution m) hC hC' (hXC m (by omega)) h1 hj
    have h3 := distSupport_fieldDerivative_subset hX (h j).contMDiff hC.isClosed (hXC _ le_rfl)
    have h4 := ((h j).mem hX).isDistribution m
    have h5 := (hX.fieldDerivative (h j).contMDiff (h j).apply_eq_zero
      (h j).projectField_eq).isDistribution m
    refine distSupport_subset_of_eq_zero (isCompact_univ_pi fun _ => hC.union hC').isClosed
      fun t ht hd => ?_
    have hpt : tsupport (parity t) ⊆ tsupport t := closure_mono fun x hx h0 =>
      hx (funext fun α => by simp [parity, congrFun h0 α])
    have hp : IsTestKernel (parity t) :=
      ⟨ht.1.parity, ht.2.of_isClosed_subset (isClosed_tsupport _) hpt⟩
    have e₁ := h5.apply_of_disjoint (parity t) (hp.isAdmissible _)
      ((hd.mono_left hpt).mono_right (h3.trans (pi_mono fun _ _ => subset_union_left)))
    have e₂ := h4.apply_of_disjoint t (ht.isAdmissible _) (hd.mono_right h2)
    rw [fieldDerivative, onSmooth_apply _ ht.1.parity] at e₁
    rw [observableDerivation, opDerivationSmooth_apply _ _ ht.1] at e₂
    rw [affineDerivation_apply _ _ _ ht.1, e₁, e₂, add_zero]

end BVTheory
