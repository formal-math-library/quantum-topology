/-
Signs of rigid holomorphic discs in other frames.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.DiscSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameEnds
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameSigns

/-!
# Signs of rigid discs in other frames

The signs of rigid discs are signs of operators with clocks, in the official frames of the discs. We
carry them to other frames along the discs.

## Main results

* `FloerAnalysis.Orientation.IsGauge.convergesAtEnd_frame`: the limits of other frames.
* `FloerAnalysis.Orientation.IsGauge.tendsto_isSliceTerm`: the terms in other frames.
* `FloerAnalysis.Orientation.exists_isGreenLine_framed`: **signs of the discs in other frames.**
-/

open scoped BoundedContinuousFunction ContDiff Manifold Topology
open Filter HeegaardFloer FurtherProofs.InstantonKnot Set

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ} {𝓛 : Type*} {a : 𝓛 → Fin d → ℝ}
  {β β' : 𝓛 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
    (SquarePaths (IntervalFunctions d 0 1))}
  {Γ : 𝓛 → ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The potential of a disc in another frame. -/
theorem IsGauge.intertwines_frame {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {r : StripRep d X} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : IsGauge F r x y k G) (hr : r.IsOver φ)
    {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hW : IsFramePath W l m) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    Intertwines (gaugePotential r fun p => G p * W σ p) (gaugePotential r G) (W σ) :=
  intertwines_gaugePotential hG.contDiffOn (fun _ hp => hG.isUnit hp)
    (fun _ hp => hG.frameStructure_mul hr hp) (hW.contDiffOn σ hσ) (hW.isUnit σ hσ)
      (hW.commute σ hσ) fun _ _ => rfl

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The limits of a frame** along a disc that is changed by a path of frames. -/
theorem IsGauge.convergesAtEnd_frame {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {r : StripRep d X} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : IsGauge F r x y k G) (hr : r.IsOver φ)
    {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hW : IsFramePath W l m) :
    ConvergesAtEnd (fun p => (r.frameInChart x p).comp (G p * W 1 p))
        (fun s => ((F.frameβ x).restrictScalars ℝ).comp
          ((TR.endRotation (F.angle x) s).comp (l 1 s))) (-1) ∧
      ConvergesAtEnd (fun p => (r.frameInChart y p).comp (G p * W 1 p))
        (fun s => ((F.frameβ y).restrictScalars ℝ).comp
          ((TR.endRotation (shiftEnd k (F.angle y)) s).comp (m 1 s))) 1 := by
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h (z : X) (θ : Fin d → ℝ) : ContDiffOn ℝ ∞
      (fun s => (F.frameβ z).restrictScalars ℝ * TR.endRotation θ s) (Icc 0 1) :=
    contDiffOn_const.clm_mul (TR.contDiff_endRotation θ).contDiffOn
  exact ⟨((hG.endLimit_frameInChart_mul hr hr.2.2.2.2.2.1 (h x _) hG.left).mul
      (hW.left 1 h1m)).convergesAtEnd,
    ((hG.endLimit_frameInChart_mul hr hr.2.2.2.2.2.2 (h y _) hG.right).mul
      (hW.right 1 h1m)).convergesAtEnd⟩

/-- **The terms of a disc** in other frames tend to those of the ends. -/
theorem IsGauge.tendsto_isSliceTerm {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {r : StripRep d X} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : IsGauge F r x y k G) (hr : r.IsOver φ)
    {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hW : IsFramePath W l m)
    {B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hB : ∀ t, IsSliceTerm (fun s => gaugePotential r (fun p => G p * W 1 p) (s, t)) (B t))
    {b b' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hb : IsSliceTerm (frameEnd (l 1) (F.angle x)) b)
    (hb' : IsSliceTerm (frameEnd (m 1) (shiftEnd k (F.angle y))) b') :
    Tendsto B atBot (𝓝 b) ∧ Tendsto B atTop (𝓝 b') := by
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨h1, h2⟩ := hW.endLimit_potential (T := fun σ => gaugePotential r fun p => G p * W σ p)
    (hG.isPotential hr) h1m (hG.intertwines_frame hr hW h1m)
  exact ⟨tendsto_term h1.convergesAtEnd hB hb (by simpa using tendsto_neg_atBot_atTop),
    tendsto_term h2.convergesAtEnd hB hb' (tendsto_id.congr fun t => by simp)⟩

/-- **Signs of the discs in other frames**, and their symmetries. -/
theorem exists_isGreenLine_framed
    (h : IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β τ)
    (ha : ∀ s, IsGeneric (a s)) (hβ : ∀ s, IsSliceTerm (fun _ => diagI (a s)) (β s))
    (hΓ : ∀ s, IsFramePath (fun σ p => Γ s σ p.1) (Γ s) (Γ s))
    (h0 : ∀ s, ∀ x ∈ Icc (0 : ℝ) 1, Γ s 0 x = 1)
    (hβ' : ∀ s, IsSliceTerm (frameEnd (Γ s 1) (a s)) (β' s)) :
    ∃ τ', IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β' τ' ∧
      (∀ {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
        {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {s t : 𝓛}
        {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {ε : ℤ}, r.IsOver φ → IsGauge F r x y k G →
        a s = F.angle x → a t = shiftEnd k (F.angle y) → IsFramePath W (Γ s) (Γ t) →
        (∀ p ∈ strip, W 0 p = 1) → HasClockSign r G (τ s t) ε →
          HasClockSign r (fun p => G p * W 1 p) (τ' s t) ε) ∧
      ∀ {s t s' t' : 𝓛} {l : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        IsFramePath (fun σ p => l σ p.1) l l → FramesDifferBy a Γ l s s' →
        FramesDifferBy a Γ l t t' → FramesTurnSigns (l 0) β τ s t s' t' →
          FramesTurnSigns (l 1) β' τ' s t s' t' := by
  obtain ⟨τ', hτ', hframe, hturn⟩ := exists_isGreenLine_frameEnd h ha hβ hΓ h0 hβ'
  refine ⟨τ', hτ', fun {x y φ r k G s t W ε} hr hG hs ht hW hW0 hε => ?_, hturn⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hS : IsPotential (a s) (a t) (gaugePotential r G) := hs ▸ ht ▸ hG.isPotential hr
  obtain ⟨Φ, hΦ, hsign⟩ := hframe hS hW hW0
  obtain ⟨ξ, hξ, hK⟩ := hε
  obtain ⟨η, hη⟩ := (hW.inverse h1m).exists_section h1m ξ
  have hηξ (p : ℝ × ℝ) (hp : p ∈ strip) : (ξ : ℝ × ℝ → Fin d → ℂ) p =
      W 1 p ((η : ℝ × ℝ → Fin d → ℂ) p) := by
    rw [hη p hp]
    exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hW.isUnit 1 h1m p hp)) _).symm
  obtain ⟨M, hM⟩ := hS.exists_bound
  obtain ⟨B, hB⟩ := exists_isSliceTerm hS.contDiffOn.continuousOn hM
  have hT := hG.intertwines_frame hr hW h1m
  refine ⟨η, fun p hp => ?_, fun B' ℓ hB' hℓ => ?_⟩
  · have hp' : p ∈ strip := ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
    rw [← hξ p hp, hηξ p hp']
    rfl
  · have h1 : 0 < (ℓ ∘L Φ.symm.toContinuousLinearMap) (squareEmb d ξ) 0 := by
      rw [← hΦ η ξ hηξ]
      simpa using hℓ
    obtain ⟨h2, h3⟩ := hK B _ hB h1
    have h4 := hsign hT hB hB' h2
    have h5 : (ℓ ∘L Φ.symm.toContinuousLinearMap) ∘L Φ.toContinuousLinearMap = ℓ := by
      ext v : 1
      simp
    rw [h5] at h4
    exact ⟨h4.1, h4.2.trans h3⟩

end FloerAnalysis.Orientation
