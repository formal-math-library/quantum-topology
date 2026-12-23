/-
Affine vector fields on interactions at small scales.
-/
import Canon.Lemmas.FieldTheory.BV.ProperSupport
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.InteractionDerivative
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Support
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Affine

/-!
# Affine vector fields on interactions at small scales

The interactions at scales that tend to zero converge to the classical one on each test kernel, and
so do the values on them of affine vector fields whose linear parts converge in each place of the
kernel.

## Main results

* `BVTheory.TendsToZero.tendsto_affineDerivation`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ : ℕ → Parametrix G}
  {J : ℕ → Series T.bundle} {g : M → Fin T.bundle.size → ℝ} {A : ℕ → FieldOp T.bundle}
  {A₀ : FieldOp T.bundle}

/-- **The values of affine vector fields on the interactions converge**, at scales that tend to
zero, if the linear parts converge in each place of the array. -/
theorem TendsToZero.tendsto_affineDerivation (h : TendsToZero Φ) (hp : PropagatorsTendToZero Φ)
    (hJ : IsInteractionSequence T.interaction Φ J)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ g) {m : ℕ} (hm : 0 < m)
    {w : Kernel T.bundle m} (hw : IsTestKernel w) {C : Set (Fin m → M)}
    (hC : IsCompact C) (hAC : ∀ j i, tsupport (applyAt 1 (A j) i (parity w)) ⊆ C)
    (hA : ∀ i, TendstoSmoothly (powModel n m) (fun j => applyAt 1 (A j) i (parity w))
      (applyAt 1 A₀ i (parity w))) :
    Tendsto (fun j => affineDerivation g (A j) (J j 0) m w) atTop
      (𝓝 (affineDerivation g A₀ T.interaction m w)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  simp only [affineDerivation_apply _ _ _ hw.1]
  refine .add ?_ (tendsto_finsetSum _ fun i _ => ?_)
  · have hins := isSmoothKernel_insertField hg hw.1.parity
    obtain ⟨C₁, hC₁, hwC⟩ := exists_meets_compact hw.2 hm
    have hiC : tsupport (insertField g (parity w)) ⊆ {x | ∃ a, x a ∈ C₁} := fun x hx =>
      have ⟨a, ha⟩ := hwC _ (tsupport_parity_subset w (tsupport_insertField_subset g _ hx).2)
      ⟨Fin.natAdd 1 a, ha⟩
    obtain ⟨_, _, γ, hfam, -, hγ⟩ := h.exists_convergentFlowFamily hp hJ.isRGFlow
    obtain ⟨L, hL, hconf⟩ := hfam.exists_confined (1 + m) hC₁
    obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_symmetric_cutoff (n := n) (1 + m) (hL.union hC₁)
    have hcut : ∀ {F : Functional T.bundle (1 + m)}, IsDistribution F →
        IsConfinedOver (distSupport F) C₁ (L ∪ C₁) →
          F (χ • insertField g (parity w)) = F (insertField g (parity w)) := fun hF hFL => by
      have hsub : ∀ x ∈ tsupport (insertField g (parity w)) ∩ distSupport _,
          x ∈ univ.pi fun _ => L ∪ C₁ := fun x hx p _ =>
        have ⟨a, ha⟩ := hiC hx.1
        hFL x hx.2 a ha p
      exact hF.apply_mul_fun_of_isAdmissible ⟨hins, (isCompact_univ_pi fun _ => hL.union hC₁
        ).of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_distSupport _)) hsub⟩ hχ
          fun x hx => hχ1 x (hsub x hx)
    rw [← hcut (T.isDistribution_interaction _) fun x hx a ha p => .inr
      (eq_of_isLocalFunctional (T.isLocalFunctional_interaction _) hx p a ▸ ha)]
    refine (hJ.tendsto_interaction _ _ (hins.isTestKernel_mul_fun hχ hχc)).congr fun j =>
      hcut ((hJ.isInteraction j).isDistribution 0 _) ?_
    rw [← hγ j]
    exact (hconf _ le_rfl j 1).mono subset_union_left
  · obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_pow_cutoff (n := n) hC isOpen_univ (subset_univ _)
    have hself : ∀ {s : Kernel T.bundle m}, (∀ x, x ∉ C → s x = 0) → χ • s = s := fun hs =>
      funext fun x => by
        by_cases hx : x ∈ C
        · simp [(hχ1 x hx).self_of_nhds]
        · simp [hs x hx]
    have h0 : ∀ j x, x ∉ C → applyAt 1 (A j) i (parity w) x = 0 := fun j x hx =>
      image_eq_zero_of_notMem_tsupport fun hx' => hx (hAC j i hx')
    have h0' : ∀ x, x ∉ C → applyAt 1 A₀ i (parity w) x = 0 := fun x hx => funext fun α => by
      refine tendsto_nhds_unique ((hA i).tendsto_clm_apply (ContinuousLinearMap.proj α) x) ?_
      simp [h0 _ x hx]
    have hJc := fun j => ((hJ.isInteraction j).isDistribution 0 m).cutoff_spec hχ hχc
    have hTc := (T.isDistribution_interaction m).cutoff_spec hχ hχc
    have e := tendsto_apply_of_tendstoSmoothly (fun j => (hJc j).1) hTc.1 hχc
      (fun j => (hJc j).2.trans inter_subset_right) (hTc.2.trans inter_subset_right)
      (fun s hs => ?_) (hA i)
    · rw [mulFunctional_apply (hA i).2.1, hself h0'] at e
      refine e.congr fun j => ?_
      rw [mulFunctional_apply ((hA i).1 j), hself (h0 j)]
    · simp only [mulFunctional_apply hs]
      exact hJ.tendsto_interaction m _ (hs.isTestKernel_mul_fun hχ hχc)

end BVTheory
