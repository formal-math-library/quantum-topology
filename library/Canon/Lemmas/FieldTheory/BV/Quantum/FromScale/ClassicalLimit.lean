/-
The classical limit of a family of interactions that follows the flow, from one sequence of scales.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Limit

/-!
# The classical limit from one sequence of scales

Along a convergent family of flows from one interaction with smooth first derivatives the parts of
order zero in `ħ` converge.  So for a family of interactions that follows the flow these parts
converge along every sequence of parametrices that tends to zero with its propagators, and mixing
two sequences shows that the limit is the same for all of them.

## Main results

* `BVTheory.IsConvergentFlowFamily.isConvergentFamily_cutJet`,
  `BVTheory.IsConvergentFlowFamily.exists_tendsto_apply`: the parts of order zero.
* `BVTheory.TendsToZero.tendsto_of_isRGFlow`: the limit along every sequence.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]

/-- **The parts of order zero along a convergent family of flows converge**, cut off to a compact
set. -/
theorem IsConvergentFlowFamily.isConvergentFamily_cutJet {E : FieldBundle n M} {μ : Measure M}
    {A : Series E} {S : Set (Fin 2 → M)} {P : ℕ → Kernel E 2} {γ : ℕ → ℝ → Series E}
    [LocallyCompactSpace M] (h : IsConvergentFlowFamily μ A S P γ)
    (hδ : ∀ k, ∃ δ, IsFirstDerivative μ (A 0 (1 + k)) δ) {φ : M → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ) (t : ℝ) (m : ℕ) :
    IsConvergentFamily fun j (_ : M) => cutJet φ (γ j t 0) m := by
  induction m using Nat.strong_induction_on generalizing φ t with
  | _ m ih =>
  have hA : IsInteraction A := h.apply_zero 0 ▸ h.isInteraction 0 0
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have e : ∀ j, cutJet φ (γ j t 0) 0 = 0 := fun j => funext fun s => by
      simp [cutJet, mulFunctional, (h.isInteraction j t).apply_zero 0]
    simpa only [e] using IsConvergentFamily.zero
  obtain ⟨L, hL, hconf⟩ := h.exists_confined (m + 1) hφc
  obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff (n := n) hL
  obtain ⟨N, c, hc⟩ := exists_weights_interactionPath (E := E) m
  have hi := h.isInteraction
  let X : ℕ → ℕ → Jet E := fun r j => lowJet m (cutJet ψ (γ j r 0))
  have hcutX : ∀ (r : ℕ) j, IsClassicalObservable univ 0 (cutJet ψ (γ j r 0)) := fun r j =>
    isClassicalObservable_cutJet ((hi j r).isDistribution 0) ((hi j r).isSymmetric 0)
      ((hi j r).isOfDegree 0) hψ hψc (subset_univ _)
  have hX : ∀ r j, IsClassicalObservable univ 0 (X r j) := fun r j => (hcutX r j).lowJet m
  -- the truncations and their derivatives converge
  have hXc : ∀ r l, IsConvergentFamily fun j (_ : M) => X r j l := fun r l => by
    by_cases hl : l < m
    · simpa only [X, lowJet, if_pos hl] using ih l hl hψ hψc (r : ℝ)
    · simpa only [X, lowJet, if_neg hl] using IsConvergentFamily.zero
  let V : ℕ → ℕ → (k : ℕ) → MultiOp E k := fun r j => kernelField (P j) 0 (X r j)
  have hV : ∀ r j l, IsInsertion 0 (V r j l) := fun r j l => by
    simpa using isInsertion_kernelField (h.isContractionKernel j).isSmoothKernel
      (h.isContractionKernel j).apply_eq_zero (h.isContractionKernel j).projectKernel_eq
      (h.isContractionKernel j).reindex_eq (hX r j) l
  have hVc : ∀ r l c', IsConvergentFamily fun j z => evalFunctional (V r j l) z c' := by
    intro r l c'
    have hrow := h.isConvergentFieldFamily_row c'
    simp only [V, evalFunctional_kernelField, zero_mul, zpow_zero, one_smul]
    by_cases hl : 1 + l < m
    · have e : ∀ j z, fieldDerivative (kernelRow (P j) z c') (X r j) l =
          fieldDerivative (kernelRow (P j) z c') (cutJet ψ (γ j r 0)) l := fun j z => by
        simp only [fieldDerivative, X, lowJet, if_pos hl]
      simpa only [e] using h.isConvergentFamily_fieldDerivative hδ hrow hψ hψc (r : ℝ) l
    · have e : ∀ j z, fieldDerivative (kernelRow (P j) z c') (X r j) l = 0 := fun j z => by
        funext s
        by_cases hs : IsSmoothKernel s <;>
          simp [fieldDerivative, X, lowJet, hl, hs, onSmooth]
      simpa only [e] using IsConvergentFamily.zero
  have hA0 : IsConvergentFamily fun (_ : ℕ) (_ : M) => cutJet φ (A 0) m := by
    have hc := isClassicalObservable_cutJet (hA.isDistribution 0) (hA.isSymmetric 0)
      (hA.isOfDegree 0) hφ hφc (subset_refl _)
    exact isConvergentFamily_const hφc (fun _ => ⟨hc.isDistribution m,
      distSupport_cutJet_subset (hA.isDistribution 0) hφ hφc m⟩) fun s _ => ⟨_, tendsto_const_nhds⟩
  obtain ⟨C, H₀, -, -, -, hl⟩ := hA0.add
    (IsConvergentFamily.sum (range (N + 1)) fun r _ => IsConvergentFamily.sum (range (N + 1))
      fun r' _ => ((IsConvergentFamily.coderivation (hV r') (hVc r')
        (fun l => hXc r (1 + l)) m).cutoff hφ hφc).const_smul (c t r r'))
  have hcut' : ∀ j, IsClassicalObservable (tsupport φ) 0 (cutJet φ (γ j t 0)) := fun j =>
    isClassicalObservable_cutJet ((hi j t).isDistribution 0) ((hi j t).isSymmetric 0)
      ((hi j t).isOfDegree 0) hφ hφc (subset_refl _)
  refine isConvergentFamily_of_tendsto hφc (fun j _ => ⟨(hcut' j).isDistribution m,
    distSupport_cutJet_subset ((hi j t).isDistribution 0) hφ hφc m⟩) fun s hs =>
      ⟨fun x => H₀ x s, ?_⟩
  convert hl s hs using 3 with j z
  set w : Kernel E m := powerCutoff φ m • s
  have hw : IsTestKernel w := hs.isTestKernel_mul_fun (contMDiff_powerCutoff hφ _)
    (isCompact_tsupport_powerCutoff hφc _)
  have hwK : tsupport w ⊆ univ.pi fun _ => tsupport φ :=
    (tsupport_smul_subset_left _ _).trans (tsupport_powerCutoff_subset φ _)
  have hD : ∀ F : Functional E m, mulFunctional (powerCutoff φ m) F s = F w := fun F =>
    mulFunctional_apply hs
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cutJet, hD]
  rw [hc (P j) (γ j) (h.isContractionKernel j) (hi j) (h.hasDerivAt j) hm w hw t, h.apply_zero j]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ =>
    congrArg (c t r r' * ·) ?_)
  have h0 : ∀ (r : ℕ) l, l < 3 → γ j r 0 l = 0 := fun r l hl => (hi j r).apply_of_lt l hl
  have hχ1 : ∀ l, ∀ x ∈ univ.pi (fun _ : Fin l => L), powerCutoff ψ l =ᶠ[𝓝 x] 1 :=
    fun l x hx => powerCutoff_eventuallyEq_one fun i => hψ1 _ (hx i trivial)
  rw [← jetCross_mulFunctional_of_confined (h.isContractionKernel j).isSmoothKernel
    (h.isContractionKernel j).isProper
    (fun l => ⟨(hi j r).isDistribution 0 l, (hi j r).hasProperSupport 0 l⟩)
    (fun l hl => h0 r l (by omega))
    (fun l => ⟨(hi j r').isDistribution 0 l, (hi j r').hasProperSupport 0 l⟩)
    (fun l hl => h0 r' l (by omega)) hm
    (fun l hl => hconf l hl j r) (fun l hl => hconf l hl j r')
    (contMDiff_powerCutoff hψ) hχ1 (contMDiff_powerCutoff hψ) hχ1 hw hwK]
  have hcut : ∀ (r : ℕ) l, l < 3 → cutJet ψ (γ j r 0) l = 0 := fun r l hl => funext fun s => by
    simp [cutJet, mulFunctional, h0 r l hl]
  rw [show jetCross (P j) (fun l => mulFunctional (powerCutoff ψ l) (γ j r 0 l))
      (fun l => mulFunctional (powerCutoff ψ l) (γ j r' 0 l)) m w =
    jetCross (P j) (X r j) (X r' j) m w from congrFun (jetCross_lowJet (P j)
      (hcutX r j).isDistribution (hcut r) (hcut r') m).symm w,
    ← observableCross_eq_coderivation_zero (h.isContractionKernel j).isSmoothKernel
      (h.isContractionKernel j).apply_eq_zero (h.isContractionKernel j).projectKernel_eq
      (h.isContractionKernel j).reindex_eq (hX r j) (hX r' j), observableCross,
    onSmooth_apply _ hw.1]

/-- **The parts of order zero along a convergent family of flows converge** on every test kernel. -/
theorem IsConvergentFlowFamily.exists_tendsto_apply {E : FieldBundle n M} {μ : Measure M}
    {A : Series E} {S : Set (Fin 2 → M)} {P : ℕ → Kernel E 2} {γ : ℕ → ℝ → Series E}
    [LocallyCompactSpace M] (h : IsConvergentFlowFamily μ A S P γ)
    (hδ : ∀ k, ∃ δ, IsFirstDerivative μ (A 0 (1 + k)) δ) (t : ℝ) {m : ℕ} {w : Kernel E m}
    (hw : IsTestKernel w) : ∃ a, Tendsto (fun j => γ j t 0 m w) atTop (𝓝 a) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, tendsto_const_nhds.congr fun j => by
      rw [(h.isInteraction j t).apply_zero, Pi.zero_apply]⟩
  by_cases hw0 : w = 0
  · exact ⟨0, tendsto_const_nhds.congr fun j => by
      rw [hw0, ((h.isInteraction j t).isDistribution 0 m).map_zero]⟩
  obtain ⟨y, -⟩ := Function.ne_iff.1 hw0
  obtain ⟨φ, hφ, hφc, hφ1⟩ := exists_cutoff (n := n) (isCompact_iUnion_image hw.2)
  obtain ⟨a, ha⟩ := (h.isConvergentFamily_cutJet hδ hφ hφc t m).exists_tendsto (y ⟨0, hm⟩) hw.1
  refine ⟨a, ha.congr fun j => ?_⟩
  rw [cutJet, mulFunctional_apply hw.1]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ tsupport w
  · rw [Pi.smul_apply', (powerCutoff_eventuallyEq_one fun i =>
      hφ1 _ (mem_iUnion_of_mem i ⟨x, hx, rfl⟩)).eq_of_nhds, Pi.one_apply, one_smul]
  · rw [Pi.smul_apply', image_eq_zero_of_notMem_tsupport hx, smul_zero]

variable [SecondCountableTopology M] [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- **The classical limit does not depend on the sequence of scales**: if the parts of order zero of
a family of interactions that follows the flow converge along one sequence of parametrices that
tends to zero with its propagators, they have the same limit along every other. -/
theorem TendsToZero.tendsto_of_isRGFlow {Φ Ψ : ℕ → Parametrix G} (hΦ : TendsToZero Φ)
    (hΦp : PropagatorsTendToZero Φ) (hΨ : TendsToZero Ψ) (hΨp : PropagatorsTendToZero Ψ)
    {I : Parametrix G → Series T.bundle}
    (hI : ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P → IsRGFlow P (I Φ) (I Ψ))
    (hδ : ∀ k, ∃ δ, IsFirstDerivative T.density (I (Φ 0) 0 (1 + k)) δ) {k : ℕ}
    {w : Kernel T.bundle k} (hw : IsTestKernel w) {a : ℝ}
    (ha : Tendsto (fun j => I (Φ j) 0 k w) atTop (𝓝 a)) :
    Tendsto (fun j => I (Ψ j) 0 k w) atTop (𝓝 a) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨S, P, γ, hfam, -, h1⟩ :=
    (hΦ.interleave hΨ).exists_convergentFlowFamily (hΦp.interleave hΨp) fun j => hI (Φ 0) _
  obtain ⟨b, hb⟩ := hfam.exists_tendsto_apply hδ 1 hw
  simp only [h1] at hb
  have h₀ : Tendsto (fun i : ℕ => I (Φ i) 0 k w) atTop (𝓝 b) :=
    (hb.comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))).congr fun i => by simp
  have h₁ : Tendsto (fun i : ℕ => I (Ψ i) 0 k w) atTop (𝓝 b) :=
    (hb.comp (tendsto_atTop_mono (fun i => show i ≤ 2 * i + 1 by omega) tendsto_id)).congr
      fun i => by simp [Nat.mul_add_div]
  exact tendsto_nhds_unique h₀ ha ▸ h₁

end BVTheory
