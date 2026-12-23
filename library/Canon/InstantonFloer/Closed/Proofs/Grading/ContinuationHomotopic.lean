/-
The composite of the continuation maps of data and reversed data is homotopic to the identity.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeCount
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeDecay
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeExist
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositePieceUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeSection
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeSegment
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContinuationHomotopic
import Canon.InstantonFloer.Closed.Proofs.Gluing.FiniteIndexOne
import Canon.InstantonFloer.Closed.Proofs.Gluing.FiniteIndexZero
import Canon.InstantonFloer.Closed.Proofs.Gluing.FixedFrameSwitch
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexZeroIsolation
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingRegularAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionSigns
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectorySwitch
import Canon.InstantonFloer.Closed.Proofs.Grading.CompositeValue
import Canon.InstantonFloer.Closed.Proofs.Grading.GoodChoiceValue
import Canon.InstantonFloer.Closed.Proofs.Grading.ReducibleValue

/-!
# The composite continuation is homotopic to the identity

For admissible ends and regular data there and back on joined frames, one pair of potentials
gives the values of both data.  For a long length the composite data count the composite of the
continuation maps, their count is homotopic to that of good coefficients at the composite frames,
and by segments through good coefficients to that of the constant data, which is the identity.

## Main results

* `FarTopology.InstantonClosed.exists_common_potentials`: one pair for both data.
* `FarTopology.InstantonClosed.exists_homotopy_continuation_of_isAdmissible`: the homotopy from
  the facts about the composite data and about good coefficients.
* `FarTopology.InstantonClosed.exists_homotopy_continuation_of_inputs`: the same from switch
  theories, models, and the analysis along segments of coefficients.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {f f' : Form M → ℝ}

omit [T2Space M] [ConnectedSpace M] in
/-- The constant path at a representative is switchable for its framing at both ends. -/
theorem HasSwitchTheory.switchable_const (hS : HasSwitchTheory P π) (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) :
    IsSwitchable e (fun _ => hessian P π (d.rep a)) (d.framing a)
      ((d.framing a).transport (gaugeConj (1 : M → ℍ[ℝ])) (gaugeConj (1 : M → ℍ[ℝ])⁻¹)) := by
  have h₁ : IsEndFraming P π (d.rep a) (d.framing a) := by
    rw [← pointFraming_rep d a]
    exact isEndFraming_pointFraming d (mem_criticalSet_rep d a) (isIrreducible_rep d a)
  have h₂ : IsEndFraming P π (d.rep a)
      ((d.framing a).transport (gaugeConj (1 : M → ℍ[ℝ])) (gaugeConj (1 : M → ℍ[ℝ])⁻¹)) := by
    have h := isEndFraming_pointFraming d (mem_criticalSet_rep d a) (isIrreducible_rep d a)
    nth_rw 2 [← gaugeTransform_one_apply (e := e) (A := d.rep a)] at h
    rwa [pointFraming_rep_gauge d a (g := 1) one_mem_gaugeGroup] at h
  exact hS.switchable _ _ _ _ _ h₁ h₂
    (isEndPath_of_isFlowLine (isFlowLine_const P π (mem_criticalSet_rep d a)))

/-- **The orbits of index one with their signs**: finitely many, with one sign each, for an
admissible perturbation and a potential of its flow. -/
theorem exists_orbitSigns (hS : HasSwitchTheory P π) (hπ : IsAdmissible P π)
    {H : Homotopy P π P' π'} (hf : IsFlowPotentialPair H f f') (d : OrientationData P π) :
    (∀ a b, (trajectoryOrbits d a b).Finite) ∧
      ∃ s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ,
        ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
          IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O := by
  refine ⟨fun a b => finite_trajectoryOrbits_of_isAdmissible hπ d a b
    hf.invariant hf.one_le fun p hp => ?_, ?_⟩
  · exact (hf.hasIndexOne_iff _ (mem_criticalSet_rep d a) (isIrreducible_rep d a) _
      (gaugeTransform_mem_criticalSet P π hp.1 (mem_criticalSet_rep d b))
      (isIrreducible_gaugeTransform (isIrreducible_rep d b) hp.1) _ hp.2.1).1 hp.2.2
  classical
  refine ⟨fun a b O => if h : O ∈ trajectoryOrbits d a b then
    (hS.existsUnique_isOrbitSign hπ d h).choose else 0, fun a b O h => ?_⟩
  simp only [dif_pos h]
  exact (hS.existsUnique_isOrbitSign hπ d h).choose_spec

/-- **One pair of potentials for regular data there and back**, with the flow of the first, and
finitely many solutions of index zero in both directions, the solutions without kernel
being isolated. -/
theorem exists_common_potentials (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (H : Homotopy P π P' π')
    (hH : H.IsRegular) (K : Homotopy P' π' P π) (hKr : K.IsRegular) (d : OrientationData P π)
    (d' : OrientationData P' π') :
    ∃ (δ : ℝ) (f f' : Form M → ℝ), IsShift P π δ ∧
      (∀ A A' C (n : ℤ), IsPath A A' C →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
          (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') =
            f A' - f A) ∧
      IsFlowPotentialPair H f f' ∧ IsFlowPotentialPair K f' f ∧
      (∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite) ∧
      ∀ b a, (Prod.fst '' K.indexZeroSolutions d' d b a).Finite := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨f, f', hinv, hinv', hadd, hadd', hnorm⟩ :=
    exists_normalised_potentials (P := P) (π := π) (P' := P') (π' := π') δ δ'
  have hf : IsFlowPotentialPair H f f' := isFlowPotentialPair_of_normalised hM hπ hπ' hH hδ hδ'
    hinv hinv' hadd hadd' hnorm
    (values_with_reducible_end H hM hH hπ hπ' δ δ' hδ hδ' f f' hadd hadd' hnorm)
  have hf' : IsFlowPotentialPair K f' f := isFlowPotentialPair_of_normalised hM hπ' hπ hKr hδ' hδ
    hinv' hinv hadd' hadd hnorm.symm
    (values_with_reducible_end K hM hKr hπ' hπ δ' δ hδ' hδ f' f hadd' hadd hnorm.symm)
  exact ⟨δ, f, f', hδ, hadd, hf, hf',
    fun a b => finite_fst_indexZeroSolutions_of_isAdmissible hπ hπ' H d d' a b hinv hinv' hf.one_le
      hf.one_le' hf.nonneg (fun _ hp => (hf.indexZeroSolutions_value d d' hp).le)
      fun g hg L hL A hA hdec huni => by
        obtain ⟨K₂, hK₂, hD⟩ := exists_isSliceData_homotopy H
        exact eventually_eq_of_indexZero H d d' hinv' hf.nonneg hf.kernel_eq_zero hK₂ hD
          (fun hα hαi hβ hβi hL' hk =>
            exists_hasTestAdjoint_of_isRegular H hM hπ hπ' hH hD hα hαi hβ hβi hL' hk) a b
          (fun _ hp => (hf.indexZeroSolutions_value d d' hp).le) g hg L hL A hA hdec huni,
    fun b a => finite_fst_indexZeroSolutions_of_isAdmissible hπ' hπ K d' d b a hinv' hinv hf'.one_le
      hf'.one_le' hf'.nonneg (fun _ hp => (hf'.indexZeroSolutions_value d' d hp).le)
      fun g hg L hL A hA hdec huni => by
        obtain ⟨K₂, hK₂, hD⟩ := exists_isSliceData_homotopy K
        exact eventually_eq_of_indexZero K d' d hinv hf'.nonneg hf'.kernel_eq_zero hK₂ hD
          (fun hα hαi hβ hβi hL' hk =>
            exists_hasTestAdjoint_of_isRegular K hM hπ' hπ hKr hD hα hαi hβ hβi hL' hk) b a
          (fun _ hp => (hf'.indexZeroSolutions_value d' d hp).le) g hg L hL A hA hdec huni⟩

/-- **The composite continuation is homotopic to the identity**, for admissible ends and regular
data there and back, from: finitely many solutions of index zero with one sign, the gluing and
decay of the rigid solutions of long composite data, good coefficients at every stage, their
persistence and the homotopies between the counts at one stage. -/
theorem exists_homotopy_continuation_of_isAdmissible (hπ : IsAdmissible P π)
    (hπ' : IsAdmissible P' π') (hS : HasSwitchTheory P π) (H : Homotopy P π P' π')
    (K : Homotopy P' π' P π) (hf : IsFlowPotentialPair H f f') (hf' : IsFlowPotentialPair K f' f)
    (hK : AreFramesJoined e' e K.frame fun t => H.frame (1 - t)) (d : OrientationData P π)
    (d' : OrientationData P' π')
    (hfin : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (hfin' : ∀ b z, (Prod.fst '' K.indexZeroSolutions d' d b z).Finite)
    (hone : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      ∃! σ, H.IsSolutionSign d d' a b A σ)
    (hone' : ∀ b z, ∀ A ∈ Prod.fst '' K.indexZeroSolutions d' d b z,
      ∃! σ, K.IsSolutionSign d' d b z A σ)
    (hdec : ∀ a z, ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ T in atTop,
      ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
        (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z, ∀ j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] u t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)))
    (hrigid : ∀ a z, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ g ∈ gaugeGroup M, ∀ u,
          IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u →
          (∀ v ∈ sections e, pathLinearization e F (concatGradient H K T) u v = 0 → v = 0) →
            pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0)
    (hexist : ∀ a b z L L' h k, (L, h) ∈ H.indexZeroSolutions d d' a b →
      (L', k) ∈ K.indexZeroSolutions d' d b z → ∀ ε > 0, ∀ᶠ T in atTop,
        ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
          (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∃ u ∈ rigidSolutions F (concatGradient H K T) d a z,
            ∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε)
    (huniq : ∀ a b z L L' h k, (L, h) ∈ H.indexZeroSolutions d d' a b →
      (L', k) ∈ K.indexZeroSolutions d' d b z → ∃ ε > 0, ∀ᶠ T in atTop,
        ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
          (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
          ∀ u' ∈ rigidSolutions F (concatGradient H K T) d a z,
            (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) →
            (∀ t i x, ‖u' t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) → u = u')
    (hsign : ∀ a b z L L' h k, (L, h) ∈ H.indexZeroSolutions d d' a b →
      (L', k) ∈ K.indexZeroSolutions d' d b z → ∀ s s', H.IsSolutionSign d d' a b L s →
        K.IsSolutionSign d' d b z L' s' → ∃ ε > 0, ∀ᶠ T in atTop,
        ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
          (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
            (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) →
              ∀ σ, IsRigidSign F (concatGradient H K T) d a z u σ ↔ σ = s * s')
    (hcomp : ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      (∀ a z, (rigidSolutions F (concatGradient H K T) d a z).Finite) →
      ∀ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ → (∀ t, T + 1 ≤ |t| → ρ t = 0) →
        IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
        ∃ k, rigidMap F (concatGradient H K T) d -
          rigidMap F (fun t => P.gradient (π + ρ t)) d = differential d ∘ₗ k + k ∘ₗ differential d)
    (hchoice : ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t, T + 1 ≤ |t| → F t = e) →
      ∃ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ ∧ (∀ t, T + 1 ≤ |t| → ρ t = 0) ∧
        IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (hopen : ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → ℝ → OrientedFrame o,
      (∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) →
      (∀ s t, T + 1 ≤ |t| → F s t = e) →
      ∀ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ → (∀ t, T + 1 ≤ |t| → ρ t = 0) → ∀ s₀,
        IsGoodPath P π f (F s₀) (fun t => P.gradient (π + ρ t)) →
        ∀ᶠ s in 𝓝 s₀, IsGoodPath P π f (F s) (fun t => P.gradient (π + ρ t)) ∧
          rigidMap (F s) (fun t => P.gradient (π + ρ t)) d =
            rigidMap (F s₀) (fun t => P.gradient (π + ρ t)) d)
    (hfix : ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t, T + 1 ≤ |t| → F t = e) →
      ∀ ρ ρ' : ℝ → P.Element, ContDiff ℝ ∞ ρ → (∀ t, T + 1 ≤ |t| → ρ t = 0) →
        ContDiff ℝ ∞ ρ' → (∀ t, T + 1 ≤ |t| → ρ' t = 0) →
        IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
        IsGoodPath P π f F (fun t => P.gradient (π + ρ' t)) →
        ∃ k, rigidMap F (fun t => P.gradient (π + ρ t)) d -
          rigidMap F (fun t => P.gradient (π + ρ' t)) d =
            differential d ∘ₗ k + k ∘ₗ differential d) :
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      K.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
        differential d ∘ₗ k + k ∘ₗ differential d := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨T, ⟨hcount, hT⟩, hT₁⟩ := (((eventually_rigidMap_composite H K d d' hf.invariant hf.nonneg
    hf'.nonneg hf.kernel_eq_zero hf'.kernel_eq_zero hf.one_le_of_reducible hfin hfin' hone hone'
    hdec hrigid hexist huniq hsign).and hcomp).and (eventually_ge_atTop (1 : ℝ))).exists
  refine exists_homotopy_continuation_of_segments H K hK d d' hf.one_le
    (hS.switchable_const d) hT₁ (fun F hF hl hr => ?_) (hchoice T hT₁) (hopen T hT₁) (hfix T hT₁)
  obtain ⟨ρ, hρ, hρ₀, hgood⟩ :=
    hchoice T hT₁ F hF fun t ht => compositeFrame_eq H K hl hr ht
  refine ⟨ρ, hρ, hρ₀, hgood, ?_⟩
  rw [← (hcount F hl hr).2]
  exact hT F hF hl hr (hcount F hl hr).1 ρ hρ hρ₀ hgood

/-- **The composite continuation is homotopic to the identity**, for admissible ends and regular
data there and back on joined frames, from: the spliced switch theories of long composite data,
models of good coefficients, their persistence, and models, finiteness and ends along segments. -/
theorem exists_homotopy_continuation_of_inputs (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (H : Homotopy P π P' π')
    (hH : H.IsRegular) (K : Homotopy P' π' P π) (hKr : K.IsRegular)
    (hK : AreFramesJoined e' e K.frame fun t => H.frame (1 - t)) (d : OrientationData P π)
    (d' : OrientationData P' π') (hS : HasSwitchTheory P π)
    (hglue : HasSplicedSwitchTheory P π P' π' P π H.operatorAt K.operatorAt
      (fun T => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) 0)
    (htail : ∀ᶠ T in atTop, HasSplicedSwitchTheory P π P π P π
      (pathOperatorAt e (compositeFrame H K T) (concatGradient H K T))
      (fun _ => hessian P π)
      (fun _ => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) (-1))
    (hmodel : ∀ C : Homotopy P π P π, (∀ t, C.frame t = e) → (∀ t, C.coeff t = 0) →
      ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
        (∀ t, T + 1 ≤ |t| → F t = e) →
        ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
          ∀ A ∈ pathPiece P π F (surfaceGradient C C T 0 (1 / 2, a)) k,
            HasRegularityModel (fun a => pathPiece P π F (surfaceGradient C C T 0 (1 / 2, a)) k)
              (fun a A => IsOntoSolution e F (surfaceGradient C C T 0 (1 / 2, a)) A)
              (pathClass e F) dirs a A)
    (hsegment : ∀ C : Homotopy P π P π, (∀ t, C.frame t = e) → (∀ t, C.coeff t = 0) →
      ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
        (∀ t, T + 1 ≤ |t| → F t = e) → ∀ η η' : ℝ → P.Element, ContDiff ℝ ∞ η →
        (∀ t, T + 1 ≤ |t| → η t = 0) → ContDiff ℝ ∞ η' → (∀ t, T + 1 ≤ |t| → η' t = 0) →
        ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
          ∀ p ∈ contractionPiece C C T
            (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k a,
            HasRegularityModel (contractionPiece C C T
                (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k)
              (fun a p => IsRegularPair C C T
                ((fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) +
                  surfaceCoeff P T a) (fun _ => F) p)
              (fun p => (p.1, pathClass e F p.2)) dirs a p)
    (hcontraction : ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t, T + 1 ≤ |t| → F t = e) → ∀ η η' : ℝ → P.Element, ContDiff ℝ ∞ η →
      (∀ t, T + 1 ≤ |t| → η t = 0) → ContDiff ℝ ∞ η' → (∀ t, T + 1 ≤ |t| → η' t = 0) →
      ∃ ε > 0, ∃ dirs : Set (lp (fun _ : ℕ => P.Element) 1), ∀ k a, ‖a‖ < ε →
        ∀ p ∈ contractionPiece H K T
          (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k a,
          HasRegularityModel (contractionPiece H K T
              (fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) F k)
            (fun a p => IsRegularPair H K T
              ((fun r t => ((1 - contractionStep r) • η t + contractionStep r • η' t).1) +
                surfaceCoeff P T a) (fun _ => F) p)
            (fun p => (p.1, pathClass e F p.2)) dirs a p)
    (hgood : ∀ δ, IsShift P π δ → ∀ f : Form M → ℝ,
      (∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X) →
      (∀ A A' C (n : ℤ), IsPath A A' C →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
          (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A) →
      (∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
        (∀ t, T + 1 ≤ |t| → F t = e) → ∀ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ →
          (∀ t, T + 1 ≤ |t| → ρ t = 0) → IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
            ∀ a b, (rigidSolutions F (fun t => P.gradient (π + ρ t)) d a b).Finite) ∧
      (∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → ℝ → OrientedFrame o,
        (∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) →
        (∀ s t, T + 1 ≤ |t| → F s t = e) →
        ∀ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ → (∀ t, T + 1 ≤ |t| → ρ t = 0) → ∀ s₀,
          IsGoodPath P π f (F s₀) (fun t => P.gradient (π + ρ t)) →
          ∀ᶠ s in 𝓝 s₀, IsGoodPath P π f (F s) (fun t => P.gradient (π + ρ t)) ∧
            rigidMap (F s) (fun t => P.gradient (π + ρ t)) d =
              rigidMap (F s₀) (fun t => P.gradient (π + ρ t)) d) ∧
      ∀ s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ,
        (∀ a b, ∀ O ∈ trajectoryOrbits d a b,
          IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O) →
        (∀ C : Homotopy P π P π, (∀ t, C.frame t = e) → (∀ t, C.coeff t = 0) →
          ∀ T : ℝ, 1 ≤ T → ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
            (∀ t, T + 1 ≤ |t| → F t = e) →
            ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
            ∀ ρ ρ' : ℝ → P.Element, (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = ρ t) →
            (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ' t) →
            IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
            IsGoodPath P π f F (fun t => P.gradient (π + ρ' t)) →
            IsRegularContraction C C T (fun r t => (σ (r, t)).1) (fun _ => F) →
            (∀ a b,
              (exceptionalSolutions C C T (fun r t => (σ (r, t)).1) (fun _ => F) d a b).Finite) ∧
            ∃ w, ∀ a z, Nonempty
              (ContractionEnds C C T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w)) ∧
        ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
          (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∀ σ : ℝ × ℝ → P.Element, ContDiff ℝ ∞ σ → (∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) →
          (∀ r ≤ 1 / 4, ∀ t, σ (r, t) = 0) → ∀ ρ : ℝ → P.Element,
          (∀ r, 3 / 4 ≤ r → ∀ t, σ (r, t) = ρ t) →
          IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) →
          IsRegularContraction H K T (fun r t => (σ (r, t)).1) (fun _ => F) →
          (∀ a b,
            (exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b).Finite) ∧
          ∃ w, ∀ a z, Nonempty
            (ContractionEnds H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a z s w)) :
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      K.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
        differential d ∘ₗ k + k ∘ₗ differential d := by
  obtain ⟨δ, f, f', hδ, hadd, hf, hf', hfin, hfin'⟩ :=
    exists_common_potentials hM hπ hπ' H hH K hKr d d'
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨hO, s, hs⟩ := exists_orbitSigns hS hπ hf d
  obtain ⟨hR, hopen, hsegments⟩ := hgood δ hδ f hf.invariant hadd
  obtain ⟨hfixed, hlong⟩ := hsegments s hs
  have hrigid := eventually_pathValue_nonpos_composite H K hM hπ.1 hδ hadd d
  have hdec := fun a z => exists_decay_composite H K d hπ
    hπ' hf.invariant hf.invariant' hf.one_le hf.one_le' hf.nonneg
    hf'.nonneg (hrigid a z)
  have hMS := hasMovingSwitchTheory_homotopy H hπ hπ'
  have hMS' := hasMovingSwitchTheory_homotopy K hπ' hπ
  exact exists_homotopy_continuation_of_isAdmissible hπ hπ' hS H K hf hf' hK d d' hfin hfin'
    (fun _ _ _ hA => hMS.existsUnique_isSolutionSign hM hπ hπ' hH d d' hA)
    (fun _ _ _ hA => hMS'.existsUnique_isSolutionSign hM hπ' hπ hKr d' d hA) hdec
    hrigid (fun a b z L L' h k hL hL' => by
      obtain ⟨δ₁, hδ₁, hv⟩ := exists_composite_sections_of_index H K d d' hM
        hπ hπ' hH hKr hL hL'
      exact eventually_exists_rigid_near H K d d' hL hL' hδ₁ hv)
    (fun a b z L L' h k hL hL' => exists_radius_unique_composite H K d d' hL hL'
      (hdec a z) ((existsUnique_compositePieces H K d d' hM hδ hδ' hH hKr hL hL').elim
        (exists_hasTestAdjoint_composite H K d d' hM (fun c hc _ => hπ.2.1 c hc) hL hL')))
    (fun a b z L L' h k hL hL' σ σ' hσ hσ' => eventually_isRigidSign_composite H K d d' hMS hMS'
      hS hglue (eventually_hasMovingSwitchTheory_composite H K fun c hc _ => hπ.2.1 c hc) htail
      (fun _ hg => exists_radius_isPathFraming_rep d (fun c hc _ => hπ.2.1 c hc) z hg) hL hL'
      (exists_radius_isPathFraming_composite_of_isRegular H K d d' hM hδ hδ'
        (fun c hc _ => hπ.2.1 c hc) hH hKr hL hL') hσ hσ')
    (eventually_exists_homotopy_composite hM hπ.1 hδ hadd hO s hs hR H K hf.invariant hf.nonneg
      hf'.nonneg hdec hcontraction
      (fun T hT F hF hFe σ hσ hσ0 => hasMovingSwitchTheory_contraction H K hT hF hFe hσ hσ0
        fun c hc _ => hπ.2.1 c hc)
      (hlong.mono fun T hT F hF hl hr σ h h0 hz ρ h1 hg hreg =>
        (hT F hF hl hr σ h h0 hz ρ h1 hg hreg).1)
      (hlong.mono fun T hT F hF hl hr σ h h0 hz ρ h1 hg hreg =>
        (hT F hF hl hr σ h h0 hz ρ h1 hg hreg).2))
    (fun T hT F hF hFe => exists_isGoodPath_of_isAdmissible hM hπ hδ hadd hf.invariant hmodel
      T hT F hF hFe)
    hopen fun T hT F hF hFe ρ ρ' hρ hρ0 hρ' hρ'0 hg hg' => by
      obtain ⟨C, hCf, hC⟩ := exists_constantData P π
      exact exists_homotopy_goodPaths hM hπ.1 hδ hadd hO s hs hR hC hT hF hFe hρ hρ0 hρ' hρ'0 hg
        hg' (hsegment C hCf hC T hT F hF hFe)
        (fun σ hσ hσ0 => hasMovingSwitchTheory_contraction C C hT hF hFe hσ hσ0
          fun c hc _ => hπ.2.1 c hc)
        (fun σ h h0 hz h1 hreg =>
          (hfixed C hCf hC T hT F hF hFe σ h h0 ρ ρ' hz h1 hg hg' hreg).1)
        fun σ h h0 hz h1 hreg => (hfixed C hCf hC T hT F hF hFe σ h h0 ρ ρ' hz h1 hg hg' hreg).2

end FarTopology.InstantonClosed

end
