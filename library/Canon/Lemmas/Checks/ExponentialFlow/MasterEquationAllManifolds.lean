/-
The quantum master equation on a manifold that need not be compact.
-/
import Canon.Lemmas.Checks.ExponentialFlow.MasterEquation
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.MasterEquation
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Cutoff

/-!
# The quantum master equation on any manifold

The exponential of an interaction `I` makes sense as a series of observables if `I` has compact
supports.  An interaction on a manifold that is not compact agrees over every compact set with such
interactions, and on fields with support in a compact set the quantum master equation only depends
on the interaction over a compact set.

## Main results

* `Checks.ExponentialFlow.masterEquation_iff_forall_cutoff`: an interaction `I` solves the quantum
  master equation exactly if `(Q + ħ Δ_K) exp (I' / ħ)` is zero at every test kernel, for all
  interactions `I'` with compact supports that agree with `I` over a large compact set.
* `Checks.ExponentialFlow.exists_quantisation_iff`: quantisations in terms of this form of the
  equation.
-/

open BVTheory Finset PowerSeries
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {C : Set M}

/-- If an observable vanishes on the fields with support in a compact set, then so do its
multiples. -/
theorem gradedJet_smul_apply_eq_zero {d : ℤ} (hC : IsCompact C) (X : Observables E)
    {Y : GradedObservables E d} (h : ∀ l (v : Kernel E l), IsTestKernel v →
      tsupport v ⊆ Set.univ.pi (fun _ => C) → gradedJet Y l v = 0) {m : ℕ} {w : Kernel E m}
    (hw : IsTestKernel w) (hwC : tsupport w ⊆ Set.univ.pi fun _ => C) :
    gradedJet (X • Y) m w = 0 := by
  rw [gradedJet_smul, observableMul, onSmooth_apply _ hw.1, jetMul, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
  have hp := HasAntidiagonal.mem_antidiagonal.mp p.2
  have hs := (hw.1.castKernel hp.symm).reindex π
  rw [tensor_apply, show (fun x α => gradedJet Y p.1.2 (tensorSlice x α (reindex π
      (castKernel hp.symm w))) : Kernel E p.1.1) = 0 from funext fun x => funext fun α => ?_]
  · exact (mem_observableJets.1 (jet_mem X) _).1.map_zero
  have hsub : tsupport (tensorSlice x α (reindex π (castKernel hp.symm w))) ⊆
      Set.univ.pi fun _ => C := fun y hy i _ => by
    have h₁ : Fin.append x y ∈ tsupport (reindex π (castKernel hp.symm w)) :=
      tsupport_tensorSlice_subset _ x α hy
    have h₂ : Fin.append x y ∘ π ∈ tsupport (castKernel hp.symm w) :=
      tsupport_reindex_subset π _ h₁
    have h₃ := hwC (tsupport_castKernel_subset hp.symm w h₂)
      (Fin.cast hp (π.symm (Fin.natAdd _ i))) trivial
    simpa using h₃
  exact h _ _ ⟨hs.tensorSlice x α, (isCompact_univ_pi fun _ => hC).of_isClosed_subset
    (isClosed_tsupport _) hsub⟩ hsub

variable {Q : FieldOp E} {K : Kernel E 2} (hQ : IsFieldOperator 1 Q) (hK : IsSmoothKernel K)
  (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
  (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) {A : Series E} (hA : IsInteraction A)

include hQ hK hKp hA in
/-- On fields with support in a compact set the defect of the quantum master equation only depends
on the interaction over a compact set. -/
theorem exists_isCompact_masterDefect_eq (hC : IsCompact C) (N : ℕ) :
    ∃ C' : Set M, IsCompact C' ∧ ∀ A' : Series E, IsInteraction A' →
      (∀ j l (v : Kernel E l), IsTestKernel v → tsupport v ⊆ {x | ∃ a, x a ∈ C'} →
        A' j l v = A j l v) →
      ∀ i m, 0 < m → 2 * i + m ≤ N → ∀ w : Kernel E m, IsTestKernel w →
        tsupport w ⊆ Set.univ.pi (fun _ => C) →
          masterDefect Q K A' i m w = masterDefect Q K A i m w := by
  obtain ⟨s, hs⟩ := exists_finset_weight_le N
  choose L hL hconf using fun b : s => exists_isConfinedOver (hA.hasProperSupport b.1.1 b.1.2) hC
  obtain ⟨C', hC', h⟩ := exists_eqOver_masterDefect hQ hK hKp hC (isCompact_iUnion hL)
  exact ⟨C', hC', fun A' hA' hAA' i m hm hN w hw hwC => (h hm hA hA' (fun j l hjl =>
    (hconf ⟨(j, l), hs _ (hjl.trans hN)⟩).mono (Set.subset_iUnion L _)) (fun j l _ v hv hvC =>
      (hAA' j l v hv hvC).symm) w hw fun x hx => ⟨⟨0, hm⟩, hwC hx _ trivial⟩).symm⟩

include hK hKp hKe in
/-- Where the defect of the master equation vanishes, so do the coefficients of its power series. -/
theorem gradedJet_operatorVelocity_eq_zero (hAc : ∀ i k, HasCompactSupportIn (A i k) Set.univ)
    {r : ℕ} (h : ∀ i l, 0 < l → 2 * i + l = r + 2 → ∀ v : Kernel E l, IsTestKernel v →
      tsupport v ⊆ Set.univ.pi (fun _ => C) → masterDefect Q K A i l v = 0) (l : ℕ)
    (v : Kernel E l) (hv : IsTestKernel v) (hvC : tsupport v ⊆ Set.univ.pi fun _ => C) :
    gradedJet (operatorVelocity (quantumOperator hQ hK hKe)
      (rescaled (coefficients hA hAc)) r) l v = 0 := by
  by_cases hr : ∃ i, 2 * i + l = r + 2
  · obtain ⟨i, hi⟩ := hr
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact gradedJet_one_zero _ hv
    · have h0 := h i l hl hi v hv hvC
      rw [masterDefect_apply _ _ _ _ _ hv.1, flowField_eq_bvLaplacian_add hK hKp hKe hA i hl hv,
        ← add_assoc] at h0
      rw [gradedJet_operatorVelocity hQ hK hKe hA hAc hi hv.1, h0]
  · exact gradedJet_operatorVelocity_of_ne hQ hK hKe hA hAc (fun i hi => hr ⟨i, hi⟩) hv.1

include hQ hK hKp hKe hA in
/-- **The quantum master equation says that `(Q + ħ Δ_K) exp (I / ħ) = 0` on every manifold**, where
the exponential is taken for interactions with compact supports: the interaction `I` solves the
equation exactly if each value of `(Q + ħ Δ_K) exp (I' / ħ)` on a test kernel is zero for every
interaction `I'` with compact supports that agrees with `I` over a large enough compact set `C`,
that is, on the test kernels on whose support at least one of the points lies in `C`. -/
theorem masterEquation_iff_forall_cutoff :
    (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w →
      opDerivation Q (A i m) w + hbarShift (fun _ => bvLaplacian K) A i m w +
        (1 / 2 : ℝ) * regularisedBracket K A A i m w = 0) ↔
    ∀ r m (w : Kernel E m), IsTestKernel w → ∃ C : Set M, IsCompact C ∧
      ∀ (A' : Series E) (hA' : IsInteraction A')
        (hAc : ∀ j l, HasCompactSupportIn (A' j l) Set.univ),
        (∀ j l (v : Kernel E l), IsTestKernel v → tsupport v ⊆ {x | ∃ a, x a ∈ C} →
          A' j l v = A j l v) →
        opDerivation Q (jet (coeff r (expSeries (rescaled (coefficients hA' hAc)))) m) w +
          bvLaplacian K (jet (coeff r (expSeries (rescaled (coefficients hA' hAc)))) (2 + m)) w =
            0 := by
  have hdef : ∀ {i m : ℕ}, 0 < m → ∀ {w : Kernel E m}, IsTestKernel w →
      opDerivation Q (A i m) w + hbarShift (fun _ => bvLaplacian K) A i m w +
        (1 / 2 : ℝ) * regularisedBracket K A A i m w = masterDefect Q K A i m w :=
    fun {i m} hm {w} hw => by
      rw [masterDefect_apply _ _ _ _ _ hw.1, flowField_eq_bvLaplacian_add hK hKp hKe hA i hm hw,
        add_assoc]
  refine ⟨fun h r m w hw => ?_, fun h => ?_⟩
  · have hC := isCompact_iUnion_image hw.2.isCompact
    obtain ⟨C', hC', hloc⟩ := exists_isCompact_masterDefect_eq hQ hK hKp hA hC (r + 2)
    refine ⟨C', hC', fun A' hA' hAc hAA' => ?_⟩
    rw [← gradedJet_quantumOperator_apply hQ hK hKe _ hw.1, apply_coeff_expSeries
      (operatorFailure_mul hQ hK hKe) (constantCoeff_rescaled hA' hAc), map_sum, Finset.sum_apply,
      Finset.sum_apply]
    refine Finset.sum_eq_zero fun p hp => gradedJet_smul_apply_eq_zero hC _
      (gradedJet_operatorVelocity_eq_zero hQ hK hKp hKe hA' hAc fun i l hl hi v hv hvC => ?_) hw
      (subset_pi_iUnion_image _)
    rw [hloc A' hA' hAA' i l hl (by have := HasAntidiagonal.mem_antidiagonal.mp hp; omega) v hv hvC,
      ← hdef hl hv, h i l hl v hv]
  · suffices ∀ N i m, 2 * i + m = N → 0 < m → ∀ w : Kernel E m, IsTestKernel w →
        masterDefect Q K A i m w = 0 from fun i m hm w hw => (hdef hm hw).trans
      (this _ i m rfl hm w hw)
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro i m hN hm w hw
    by_cases hr : ∃ r, N = r + 2
    swap
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ m = 1 := by
        by_contra hne
        exact hr ⟨N - 2, by omega⟩
      rw [← hdef hm hw, masterEquation_zero_one hA w]
    obtain ⟨r, rfl⟩ := hr
    have hC := isCompact_iUnion_image hw.2.isCompact
    obtain ⟨C₁, hC₁, hloc⟩ := exists_isCompact_masterDefect_eq hQ hK hKp hA hC (r + 2)
    obtain ⟨C₂, hC₂, h₂⟩ := h r m w hw
    obtain ⟨A', hA', hAc, -, hAA'⟩ := hA.exists_hasCompactSupportIn (hC₁.union hC₂)
    have hloc' := hloc A' hA' fun j l v hv hvC => hAA' j l v hv.1
      (hvC.trans fun x ⟨a, ha⟩ => ⟨a, .inl ha⟩)
    have e := h₂ A' hA' hAc fun j l v hv hvC => hAA' j l v hv.1
      (hvC.trans fun x ⟨a, ha⟩ => ⟨a, .inr ha⟩)
    rw [← gradedJet_quantumOperator_apply hQ hK hKe _ hw.1, apply_coeff_expSeries
      (operatorFailure_mul hQ hK hKe) (constantCoeff_rescaled hA' hAc), map_sum, Finset.sum_apply,
      Finset.sum_apply, Finset.sum_eq_single (0, r) (fun p hp hne => ?_) (fun hne => absurd
        (HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add r)) hne),
      coeff_zero_expSeries (constantCoeff_rescaled hA' hAc), one_smul,
      gradedJet_operatorVelocity hQ hK hKe hA' hAc hN hw.1] at e
    · rw [← hloc' i m hm hN.le w hw (subset_pi_iUnion_image _), masterDefect_apply _ _ _ _ _ hw.1,
        flowField_eq_bvLaplacian_add hK hKp hKe hA' i hm hw, ← add_assoc, e]
    · have hp' := HasAntidiagonal.mem_antidiagonal.mp hp
      have hlt : p.2 < r := lt_of_le_of_ne (by omega) fun h => hne (Prod.ext (by
        simp only; omega) h)
      refine gradedJet_smul_apply_eq_zero hC _ (gradedJet_operatorVelocity_eq_zero hQ hK hKp hKe
        hA' hAc fun j l hl hj v hv hvC => ?_) hw (subset_pi_iUnion_image _)
      rw [hloc' j l hl (by omega) v hv hvC, ih _ (by omega) j l hj hl v hv]

/-- **Quantisations in terms of the exponentials of their interactions**: a family of series, one
for each parametrix `Φ`, is that of a quantisation exactly if its members are interactions with
smooth first derivatives, related by the flow, local for small parametrices and with the classical
interaction as limit, such that `(Q + ħ Δ_Φ) exp (I[Φ] / ħ) = 0` at each scale `Φ`.  Here the
exponential is taken for the interactions with compact supports that agree with `I[Φ]` over a large
compact set; on a compact manifold `I[Φ]` is one. -/
theorem exists_quantisation_iff [MeasurableSpace M] [SecondCountableTopology M]
    {T : ClassicalTheory n M} {G : GaugeFixing T} {J : Parametrix G → Series T.bundle} :
    (∃ I : Quantisation G, I.interaction = J) ↔
      (∀ Φ, IsInteraction (J Φ)) ∧
      (∀ Φ i k, ∃ δ, IsFirstDerivative T.density (J Φ i (1 + k)) δ) ∧
      (∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P → IsRGFlow P (J Φ) (J Ψ)) ∧
      (∀ Φ K, IsRegularisedKernel Φ K → ∀ r m (w : Kernel T.bundle m), IsTestKernel w →
        ∃ C : Set M, IsCompact C ∧ ∀ (A : Series T.bundle) (hA : IsInteraction A)
          (hAc : ∀ j l, HasCompactSupportIn (A j l) Set.univ),
          (∀ j l (v : Kernel T.bundle l), IsTestKernel v → tsupport v ⊆ {x | ∃ a, x a ∈ C} →
            A j l v = J Φ j l v) →
          opDerivation T.differential
              (jet (coeff r (expSeries (rescaled (coefficients hA hAc)))) m) w +
            bvLaplacian K (jet (coeff r (expSeries (rescaled (coefficients hA hAc)))) (2 + m)) w =
              0) ∧
      (∀ i k (W : Set (Fin k → M)), IsDiagonalNhd W → ∃ W', IsDiagonalNhd W' ∧
        ∀ Φ : Parametrix G, Φ.IsWithin W' → distSupport (J Φ i k) ⊆ W) ∧
      ∀ Φ : ℕ → Parametrix G, TendsToZero Φ → PropagatorsTendToZero Φ →
        ∀ k (w : Kernel T.bundle k), IsTestKernel w →
          Filter.Tendsto (fun j => J (Φ j) 0 k w) Filter.atTop (nhds (T.interaction k w)) := by
  have := T.borelSpace
  have key : ∀ {Φ : Parametrix G} {K}, IsRegularisedKernel Φ K → IsInteraction (J Φ) → _ :=
    fun {Φ K} hK hJ => masterEquation_iff_forall_cutoff T.isEllipticComplex.isFieldOperator hK.1
      hK.isProper (fun x α => hK.apply_of_wordDegree_ne x) hJ
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I.isInteraction, I.exists_firstDerivative, I.isRGFlow,
      fun Φ K hK => (key hK (I.isInteraction Φ)).1 (I.master_equation Φ K hK), I.locality,
      I.tendsto_interaction⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨⟨J, h₁, h₂, h₃, fun Φ K hK => (key hK (h₁ Φ)).2 (h₄ Φ K hK), h₅, h₆⟩, rfl⟩

end Checks.ExponentialFlow
