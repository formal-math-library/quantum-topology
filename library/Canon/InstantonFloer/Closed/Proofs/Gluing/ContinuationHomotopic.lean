/-
The composite of two continuation maps is homotopic to the identity, from segments of data.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.FrameSegments
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyInverse

/-!
# The composite continuation is homotopic to the identity, by segments

The frames of interpolating data followed by data joined to their reverse contract to the constant
frame.  Along this family the perturbation is the given one plus small coefficients in a window.
The composite map is homotopic to the count of good coefficients at the composite frames, good
coefficients exist at every stage, stay good nearby with the same count, and two choices at one
stage have homotopic counts.  The constant data are good and count the identity, so the composite
is homotopic to it.

* `FarTopology.InstantonClosed.isGoodPath_const`: the constant data are good.
* `FarTopology.InstantonClosed.exists_homotopy_continuation_of_segments`: the homotopy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [T2Space M] [CompactSpace M] in
/-- Without extra coefficients the gradients at the end of a contraction are those of the first
perturbation. -/
theorem contractionGradient_zero_one (H : Homotopy P π P' π') (K : Homotopy P' π' P π) (T : ℝ) :
    contractionGradient H K T 0 1 = fun _ => P.gradient π := by
  funext t A a x
  simp [contractionGradient, contractionStep_of_ge (r := 1) (by norm_num)]

/-- **The constant data are good**: their solutions are the trajectories, of which only the
constant ones have value zero. -/
theorem isGoodPath_const (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {f : Form M → ℝ}
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q)) :
    IsGoodPath P π f (fun _ => e) fun _ => P.gradient π := by
  have hG := contractionGradient_zero_one H K 0
  have hiff : ∀ p q A, IsPathSolution e (fun _ => e) (fun _ => P.gradient π) p q A ↔
      IsFlowLine P π p q A := fun p q A => by
    rw [← hG]
    exact isPathSolution_contraction_one H K (T := 0) (c := 0) (F := fun _ _ => e)
      (fun _ => rfl) rfl p q A
  have hlin : ∀ A u, pathLinearization e (fun _ => e) (fun _ => P.gradient π) A u =
      linearizedOperator P π A u := fun A u => by
    rw [← hG]
    exact pathLinearization_contraction_one H K (T := 0) (c := 0) (F := fun _ _ => e)
      (fun _ => rfl) rfl A u
  have hcases : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A, IsFlowLine P π p q A →
      1 ≤ pathValue P π f p q ∨ (A = fun _ => p) ∧ p = q := fun p hp q hq A hA => by
    by_cases h : ∃ t, A t ≠ p
    · exact .inl (hone p hp q hq A hA (perturbedChernSimons_lt_of_ne_left hA hp.1 hq.1 h))
    by_cases h' : ∃ t, A t ≠ q
    · exact .inl (hone p hp q hq A hA (perturbedChernSimons_lt_of_ne_right hA hp.1 hq.1 h'))
    push Not at h h'
    exact .inr ⟨funext h, (h 0).symm.trans (h' 0)⟩
  refine ⟨fun p hp q hq A hA => ?_, fun p hp _ q hq _ A hA h0 u hu hker => ?_⟩
  · rcases hcases p hp q hq A ((hiff p q A).1 hA) with h | ⟨-, rfl⟩
    · exact zero_le_one.trans h
    · simp [pathValue]
  · rcases hcases p hp q hq A ((hiff p q A).1 hA) with h | ⟨rfl, -⟩
    · linarith
    · rw [hlin] at hker
      exact eq_zero_of_linearizedOperator_const hp.1 hu hker

/-- **The composite continuation is homotopic to the identity**, from the segments: at the
composite frames of one length some coefficients are good and count the composite up to homotopy,
coefficients good at each stage exist, stay good nearby with the same count, and two at one stage
count the same up to homotopy. -/
theorem exists_homotopy_continuation_of_segments [ConnectedSpace M]
    [Finite (IrreducibleCriticalClass P π)] (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
    (hK : AreFramesJoined e' e K.frame fun t => H.frame (1 - t)) (d : OrientationData P π)
    (d' : OrientationData P' π') {f : Form M → ℝ}
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hsw : ∀ a, IsSwitchable e (fun _ => hessian P π (d.rep a)) (d.framing a)
      ((d.framing a).transport (gaugeConj (1 : M → ℍ[ℝ])) (gaugeConj (1 : M → ℍ[ℝ])⁻¹)))
    {T : ℝ} (hT : 1 ≤ T)
    (hstart : ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∃ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ ∧ (∀ t, T + 1 ≤ |t| → ρ t = 0) ∧
        IsGoodPath P π f F (fun t => P.gradient (π + ρ t)) ∧
        ∃ k, K.continuationMap d' d ∘ₗ H.continuationMap d d' -
          rigidMap F (fun t => P.gradient (π + ρ t)) d = differential d ∘ₗ k + k ∘ₗ differential d)
    (hchoice : ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F →
      (∀ t, T + 1 ≤ |t| → F t = e) →
      ∃ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ ∧ (∀ t, T + 1 ≤ |t| → ρ t = 0) ∧
        IsGoodPath P π f F fun t => P.gradient (π + ρ t))
    (hopen : ∀ F : ℝ → ℝ → OrientedFrame o,
      (∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) →
      (∀ s t, T + 1 ≤ |t| → F s t = e) →
      ∀ ρ : ℝ → P.Element, ContDiff ℝ ∞ ρ → (∀ t, T + 1 ≤ |t| → ρ t = 0) → ∀ s₀,
        IsGoodPath P π f (F s₀) (fun t => P.gradient (π + ρ t)) →
        ∀ᶠ s in 𝓝 s₀, IsGoodPath P π f (F s) (fun t => P.gradient (π + ρ t)) ∧
          rigidMap (F s) (fun t => P.gradient (π + ρ t)) d =
            rigidMap (F s₀) (fun t => P.gradient (π + ρ t)) d)
    (hfix : ∀ F : ℝ → OrientedFrame o, IsSmoothFramePath e F → (∀ t, T + 1 ≤ |t| → F t = e) →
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
  obtain ⟨F, hF, hF0, hF0', hF1, hFe, -⟩ := exists_frameContraction H K hK hT
  have hFs : ∀ s, IsSmoothFramePath e (F s) := fun s => by
    refine isSmoothFramePath_of_smooth fun a b => ?_
    have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × M => ((s, p.1), p.2) :=
      ContMDiff.prodMk (f := fun p : ℝ × M => ((s, p.1) : ℝ × ℝ)) (g := Prod.snd)
        ((contDiff_const.prodMk contDiff_id).comp_contMDiff contMDiff_fst) contMDiff_snd
    have hc := (hF a b).comp h
    simp only [Function.comp_def] at hc
    exact hc
  obtain ⟨ρ₀, hρ₀, hρ₀', hgood₀, hk₀⟩ := hstart (F 0) (hFs 0) hF0 hF0'
  refine exists_homotopy_sub_trans hk₀ ?_
  let Good : ℝ → (ℝ → P.Element) → Prop := fun s ρ => ContDiff ℝ ∞ ρ ∧
    (∀ t, T + 1 ≤ |t| → ρ t = 0) ∧ IsGoodPath P π f (F s) fun t => P.gradient (π + ρ t)
  have hzero : Good 1 fun _ => 0 := by
    refine ⟨contDiff_const, fun _ _ => rfl, ?_⟩
    rw [funext hF1]
    simpa using isGoodPath_const H K hone
  have hid : rigidMap (F 1) (fun t => P.gradient (π + 0)) d = LinearMap.id := by
    rw [add_zero, ← contractionGradient_zero_one H K T]
    exact rigidMap_contraction_one H K hF1 rfl d hsw
  rw [← hid]
  refine exists_homotopy_of_segments isPreconnected_univ Good
    (fun s ρ => rigidMap (F s) (fun t => P.gradient (π + ρ t)) d)
    (fun s _ => ?_) (fun s _ ρ hρ => ?_) (fun s _ ρ ρ' hρ hρ' => ?_) (mem_univ 0) (mem_univ 1)
    ⟨hρ₀, hρ₀', hgood₀⟩ hzero
  · exact hchoice (F s) (hFs s) (hFe s)
  · rw [nhdsWithin_univ]
    exact (hopen F hF hFe ρ hρ.1 hρ.2.1 s hρ.2.2).mono fun s' h => ⟨⟨hρ.1, hρ.2.1, h.1⟩, h.2⟩
  · exact hfix (F s) (hFs s) (hFe s) ρ ρ' hρ.1 hρ.2.1 hρ'.1 hρ'.2.1 hρ.2.2 hρ'.2.2

end FarTopology.InstantonClosed

end
