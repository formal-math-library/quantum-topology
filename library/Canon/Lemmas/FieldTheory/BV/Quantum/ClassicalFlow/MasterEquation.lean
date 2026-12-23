/-
The classical part of the master equation at small parametrices.
-/
import Canon.Lemmas.FurtherTheory.BV.ClassicalDifferential
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.ClassicalLimitDifferential

/-!
# The classical part of the master equation in the limit

Interactions along parametrices that tend to zero, with the classical interaction as limit, solve
the master equation in order zero in the limit: the terms with the regularised kernels tend to the
antibracket of the classical interaction with itself.

## Main results

* `BVTheory.ClassicalTheory.bracketId_interaction_cutInteraction`: the antibracket sees the
  interaction near the test kernel.
* `BVTheory.TendsToZero.tendsto_masterEquation`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M}

/-- **The antibracket of the interaction with its cut-off** is that with itself on test arrays that
meet the diagonal only where the cut-off is one. -/
theorem ClassicalTheory.bracketId_interaction_cutInteraction {ψ : M → ℝ}
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) {m : ℕ} {u : Kernel T.bundle m}
    (hu : IsTestKernel u) (h : ∀ x : M, ¬ψ =ᶠ[𝓝 x] 1 → u =ᶠ[𝓝 fun _ => x] 0) :
    bracketId T.density T.coevaluation T.interaction (cutJet ψ T.interaction) m u =
      bracketId T.density T.coevaluation T.interaction T.interaction m u := by
  have hμ := T.isSmoothPositiveDensity
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply, castFunctional, crossId_eq_sum_bracketArray]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun π _ => ?_)
  obtain ⟨⟨a, b⟩, hab⟩ := r
  obtain rfl : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
  simp only [castKernel_rfl]
  have hl := T.isLocalFunctional_interaction (1 + a)
  have hd := T.isDistribution_interaction (1 + a)
  have hId := (hl.isFirstDerivative_firstDerivative hμ hd).isDistribution
  have hIp := hl.distSupport_firstDerivative_subset hμ hd
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hz : bracketArray T.density T.coevaluation (T.interaction (1 + 0)) π u = 0 := by
      funext y γ
      simp [bracketArray,
        firstDerivative_eq_zero_of_eq_zero hμ hd (T.interaction_eq_zero _ (by norm_num))]
    have hJ := isClassicalObservable_cutInteraction hψ hψc (subset_univ (tsupport ψ)) (T := T)
    rw [hz, (hJ.isDistribution _).map_zero, (T.isDistribution_interaction _).map_zero]
  refine cutInteraction_apply_eq hψ hψc (isTestKernel_bracketArray hId hIp ha.ne' hu
    (isSmoothKernel_bracketArray_interaction π hu.1)) fun x hx => ?_
  have hdiag : diagFirst a (fun _ : Fin (1 + b) => x) = fun _ => x :=
    funext fun i => Fin.addCases (fun j => by simp [diagFirst]) (fun j => by simp [diagFirst]) i
  refine bracketArray_eventuallyEq_zero (coev := T.coevaluation) hId hIp hu.1 ?_
  rw [hdiag]
  filter_upwards [((contMDiff_pow_comp (n := n) (r := ∞) π).continuous.tendsto
    fun _ => x).eventually (h x hx)] with y hy
  funext α
  simp [reindex, hy]

variable [SecondCountableTopology M] {G : GaugeFixing T} {Φ : ℕ → Parametrix G}
  {J : ℕ → Series T.bundle} {K : ℕ → Kernel T.bundle 2}

/-- **The classical part of the master equation holds in the limit.** -/
theorem TendsToZero.tendsto_masterEquation (h : TendsToZero Φ) (hp : PropagatorsTendToZero Φ)
    (hJ : IsInteractionSequence T.interaction Φ J) (hK : ∀ j, IsRegularisedKernel (Φ j) (K j))
    {m : ℕ} (hm : 0 < m) {w : Kernel T.bundle m} (hw : IsTestKernel w) :
    Tendsto (fun j => opDerivation T.differential (J j 0 m) w +
      (1 / 2 : ℝ) * regularisedBracket (K j) (J j) (J j) 0 m w) atTop (𝓝 0) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hsub : tsupport (parity w) ⊆ tsupport w :=
    closure_mono (Function.support_subset_iff'.2 fun x hx => funext fun α => by
      simp [parity, Function.notMem_support.1 hx])
  have hpar : IsTestKernel (parity w) :=
    ⟨hw.1.parity, hw.2.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  rw [← T.master_equation m w hw]
  refine .add (tendsto_finsetSum _ fun i _ => hJ.tendsto_interaction m _
    (T.isEllipticComplex.isFieldOperator.isTestKernel_applyAt 1 i hpar)) (.const_mul _ ?_)
  let C : Set M := ⋃ i, (fun y : Fin m → M => y i) '' tsupport w
  have hC : IsCompact C := isCompact_iUnion fun i => hw.2.image (continuous_apply i)
  have hwC : tsupport w ⊆ univ.pi fun _ => C := fun y hy i _ => mem_iUnion.2 ⟨i, y, hy, rfl⟩
  obtain ⟨_, _, γ, hfam, -, hγ⟩ := h.exists_convergentFlowFamily hp hJ.isRGFlow
  obtain ⟨L, hL, hconf⟩ := hfam.exists_confined (m + 1) hC
  obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff (n := n) (hL.union hC)
  rw [← ClassicalTheory.bracketId_interaction_cutInteraction hψ hψc hw fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun hxw => hx (hψ1 x (.inr (hwC hxw ⟨0, hm⟩ trivial)))]
  have hi := hJ.isInteraction
  refine (FurtherTheory.QuantumObservables.tendsto_jetCross T.isClassicalInteraction h hp hJ hK
    (O := fun j => cutJet ψ (J j 0)) (o := cutJet ψ T.interaction)
    (fun j => isClassicalObservable_cutJet ((hi j).isDistribution 0) ((hi j).isSymmetric 0)
      ((hi j).isOfDegree 0) hψ hψc (subset_univ _))
    (ClassicalTheory.isClassicalObservable_cutInteraction hψ hψc (subset_univ _)).isDistribution
    hψc (fun l _ j => distSupport_cutJet_subset ((hi j).isDistribution 0) hψ hψc l)
    (fun l _ => distSupport_cutJet_subset T.isDistribution_interaction hψ hψc l)
    (fun l _ s hs => ?_) hw).congr fun j => ?_
  · simp only [cutJet, mulFunctional_apply hs]
    exact hJ.tendsto_interaction l _ (hs.isTestKernel_mul_fun (contMDiff_powerCutoff hψ l)
      (isCompact_tsupport_powerCutoff hψc l))
  · have hd := (hi j).isDistribution 0
    have hone : (fun l => mulFunctional (fun _ => 1) (J j 0 l)) = J j 0 := funext₂ fun l s => by
      by_cases hs : IsSmoothKernel s
      · rw [mulFunctional_apply hs]
        exact congrArg _ (one_smul _ s)
      · rw [mulFunctional, if_neg hs, (hd l).apply_of_not_isAdmissible s fun h => hs h.1]
    have hprop := fun l => And.intro (hd l) ((hi j).hasProperSupport 0 l)
    have h0 : ∀ l < 2, J j 0 l = 0 := fun l hl => (hi j).apply_of_lt l (by omega)
    have hJL := fun l hl => hγ j ▸ hconf l hl j 1
    have e := jetCross_mulFunctional_of_confined (hK j).1 (hK j).isProper hprop h0 hprop h0 hm
      hJL hJL (χ := fun _ _ => 1) (fun _ => contMDiff_const) (fun _ _ _ => .rfl)
      (contMDiff_powerCutoff hψ) (fun l x hx => powerCutoff_eventuallyEq_one fun i =>
        hψ1 _ (.inl (hx i trivial))) hpar (hsub.trans hwC)
    rw [hone] at e
    change jetCross (K j) (J j 0) (cutJet ψ (J j 0)) m (parity w) = _ at e
    simp [regularisedBracket, seriesCross, e]

end BVTheory
