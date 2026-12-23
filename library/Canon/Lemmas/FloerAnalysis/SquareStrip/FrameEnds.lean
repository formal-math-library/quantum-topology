/-
Coherent signs of operators on the strip in frames with given limits.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StaticTurns
import Canon.Lemmas.FloerAnalysis.SquareStrip.StillFrames

/-!
# Frames with given limits

A path of frames over the strip carries the potentials at the ends of the strip to others, which
depend on the limits of the frames alone. Coherent signs of the operators between square integrable
paths are continued along such frames, together with the static changes of frame that keep them.

## Main definition

* `FloerAnalysis.Orientation.FramesDifferBy a Γ l s s'`: the frames `Γ s` and `Γ s'`, after the
  rotations with the angles `a s` and `a s'`, differ by the frames `l`.

## Main results

* `FloerAnalysis.Orientation.mul_frameEnd`: the potentials at an end in two frames.
* `FloerAnalysis.Orientation.exists_isGreenLine_frameEnd`: **coherent signs in other frames.**
-/

open scoped BoundedContinuousFunction ContDiff
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

section Terms

variable {A A' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {β β' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}

/-- Terms depend on the potential over the interval alone. -/
theorem IsSliceTerm.congr (h : IsSliceTerm A β) (hA : ∀ s ∈ Icc (0 : ℝ) 1, A' s = A s) :
    IsSliceTerm A' β := by
  intro f g hf
  filter_upwards [h hf, ae_restrict_mem measurableSet_Icc] with s h1 hs
  rw [h1, hA s hs]

/-- Potentials determine their terms. -/
theorem IsSliceTerm.unique (h : IsSliceTerm A β) (h' : IsSliceTerm A β') : β = β' :=
  ContinuousLinearMap.ext fun f => Lp.ext ((h (eq_hermitian f)).trans (h' (eq_hermitian f)).symm)

end Terms

section Differ

variable {a a' : Fin d → ℝ} {m l l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The derivative of a frame after a rotation. -/
private theorem hasDerivWithinAt_endRotation_mul (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => TR.endRotation a s * l s)
      (TR.endRotation a s * l s * frameEnd l a s) (Icc 0 1) s := by
  refine ((TR.hasDerivAt_endRotation a s).hasDerivWithinAt.mul
    (hl.differentiableOn (by simp) s hs).hasDerivWithinAt).congr_deriv ?_
  rw [frameEnd, mul_assoc _ (l s), Ring.mul_inverse_cancel_left _ _ (hu s hs), mul_add,
    ← mul_assoc, add_comm]
  rfl

/-- **The potentials at an end** in two frames, which differ by the frames `m`. -/
theorem mul_frameEnd (hm : ContDiffOn ℝ ∞ m (Icc 0 1)) (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hl' : ContDiffOn ℝ ∞ l' (Icc 0 1)) (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s))
    (hu' : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l' s)) (h : ∀ s ∈ Icc (0 : ℝ) 1,
      TR.endRotation a s * l s = TR.endRotation a' s * l' s * m s) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    m s * frameEnd l a s = derivWithin m (Icc 0 1) s + frameEnd l' a' s * m s := by
  have h1 := hasDerivWithinAt_endRotation_mul (a := a) hl hu hs
  have h2 := ((hasDerivWithinAt_endRotation_mul (a := a') hl' hu' hs).mul
    (hm.differentiableOn (by simp) s hs).hasDerivWithinAt).congr h (h s hs)
  have h3 := (uniqueDiffOn_Icc one_pos s hs).eq_deriv _ h1 h2
  rw [h s hs] at h3
  refine ((isUnit_endRotation a' s).mul (hu' s hs)).mul_left_cancel ?_
  rw [← mul_assoc, h3, mul_add, ← mul_assoc, add_comm]

variable {𝓛 : Type*}

/-- The frames `Γ s` and `Γ s'`, after the rotations with the angles `a s` and `a s'`, differ by the
frames `l`. -/
def FramesDifferBy (a : 𝓛 → Fin d → ℝ) (Γ : 𝓛 → ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (l : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (s s' : 𝓛) : Prop :=
  ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
    TR.endRotation (a s) x * Γ s σ x = TR.endRotation (a s') x * Γ s' σ x * l σ x

end Differ

/-- **The terms of the potentials at an end** move with the frames. -/
theorem IsFramePath.exists_continuous_isSliceTerm_frameEnd
    {l : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsFramePath (fun σ p => l σ p.1) l l)
    (a : Fin d → ℝ) :
    ∃ β : unitInterval → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1, Continuous β ∧
      ∀ z : unitInterval, IsSliceTerm (frameEnd (l z) a) (β z) := by
  obtain ⟨B, hB, h1⟩ := h.exists_continuous_isSliceTerm (isPotential_diagI a)
    fun σ hσ => h.intertwines_frameEnd hσ a
  exact ⟨fun z => B z 0, (continuous_eval_const (0 : ℝ)).comp hB, fun z => h1 z 0⟩

/-- Operators with equations in other frames. -/
private theorem isInvertible_prod {n : ℕ}
    {K M Φ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] SquarePaths (IntervalFunctions d 0 1)}
    {κ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin n → ℝ} (hM : M.IsInvertible)
    (hΦ : Φ.IsInvertible) (hK : (K.prod κ ∘L .fst ℝ _ (Fin 0 → ℝ)).IsInvertible) :
    ((M ∘L K ∘L Φ).prod (κ ∘L Φ) ∘L .fst ℝ _ (Fin 0 → ℝ)).IsInvertible := by
  obtain ⟨M, rfl⟩ := hM
  obtain ⟨Φ, rfl⟩ := hΦ
  obtain ⟨e, he⟩ := hK
  refine ⟨(Φ.prodCongr (.refl ℝ _)).trans (e.trans (M.prodCongr (.refl ℝ _))),
    ContinuousLinearMap.ext fun x => ?_⟩
  have h1 := DFunLike.congr_fun he (Φ x.1, x.2)
  change (M (e (Φ x.1, x.2)).1, (e (Φ x.1, x.2)).2) = _
  rw [show e (Φ x.1, x.2) = _ from h1]
  rfl

variable {𝓛 : Type*} {a : 𝓛 → Fin d → ℝ}
  {β β' : 𝓛 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
    (SquarePaths (IntervalFunctions d 0 1))}
  {Γ : 𝓛 → ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Coherent signs in other frames**, and the static changes of frame that keep them. -/
theorem exists_isGreenLine_frameEnd
    (h : IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β τ)
    (ha : ∀ s, IsGeneric (a s)) (hβ : ∀ s, IsSliceTerm (fun _ => diagI (a s)) (β s))
    (hΓ : ∀ s, IsFramePath (fun σ p => Γ s σ p.1) (Γ s) (Γ s))
    (h0 : ∀ s, ∀ x ∈ Icc (0 : ℝ) 1, Γ s 0 x = 1)
    (hβ' : ∀ s, IsSliceTerm (frameEnd (Γ s 1) (a s)) (β' s)) :
    ∃ τ', IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β' τ' ∧
      (∀ {s t : 𝓛} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsPotential (a s) (a t) S →
        IsFramePath W (Γ s) (Γ t) → (∀ p ∈ strip, W 0 p = 1) →
        ∃ Φ : SquarePaths (IntervalFunctions d 0 1) ≃L[ℝ] SquarePaths (IntervalFunctions d 0 1),
          (∀ u v : sectionSubmodule d, (∀ p ∈ strip, (v : ℝ × ℝ → Fin d → ℂ) p =
            W 1 p ((u : ℝ × ℝ → Fin d → ℂ) p)) → Φ (squareEmb d u) = squareEmb d v) ∧
          ∀ {T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
            {B B' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} {n : ℕ}
            {κ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin n → ℝ}, Intertwines T S (W 1) →
            (∀ t, IsSliceTerm (fun s => S (s, t)) (B t)) →
            (∀ t, IsSliceTerm (fun s => T (s, t)) (B' t)) →
            let K := (greenOperator (timeGreen (intervalInverse 0 1)) B).prod κ ∘L
              .fst ℝ _ (Fin 0 → ℝ)
            let K' := (greenOperator (timeGreen (intervalInverse 0 1)) B').prod
              (κ ∘L Φ.toContinuousLinearMap) ∘L .fst ℝ _ (Fin 0 → ℝ)
            K.IsInvertible → K'.IsInvertible ∧ τ' s t K' = τ s t K) ∧
      ∀ {s t s' t' : 𝓛} {l : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        IsFramePath (fun σ p => l σ p.1) l l → FramesDifferBy a Γ l s s' →
        FramesDifferBy a Γ l t t' → FramesTurnSigns (l 0) β τ s t s' t' →
          FramesTurnSigns (l 1) β' τ' s t s' t' := by
  choose b hbc hb using fun s => (hΓ s).exists_continuous_isSliceTerm_frameEnd (a s)
  have hb0 : (fun s => b s 0) = β := by
    refine funext fun s => IsSliceTerm.unique (hb s 0) (IsSliceTerm.congr (hβ s) fun x hx => ?_)
    have h1 : derivWithin (Γ s 0) (Icc 0 1) x = 0 :=
      (derivWithin_congr (h0 s) (h0 s x hx)).trans
        (congrFun (derivWithin_const _ (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) x)
    rw [Icc.coe_zero, frameEnd, h1, h0 s x hx, Ring.inverse_one, one_mul, mul_one, zero_add]
  have hb1 : (fun s => b s 1) = β' := funext fun s => IsSliceTerm.unique (hb s 1) (hβ' s)
  have hi (s : 𝓛) (z : unitInterval) :
      (greenOperator (timeGreen (intervalInverse 0 1)) (.const ℝ (b s z))).IsInvertible := by
    obtain ⟨M, Φ, -, -, h1, -, -, h2⟩ := (hΓ s).exists_changes
    rw [h2 z (B := .const ℝ (β s)) (ha s) (ha s) (isPotential_diagI (a s))
      ((hΓ s).intertwines_frameEnd z.2 (a s)) (fun _ => hβ s) fun _ => hb s z]
    exact (h1 z).1.comp ((IsSliceTerm.isInvertible (hβ s) (ha s)).comp (h1 z).2)
  obtain ⟨τ', h1, h2, h3⟩ := IsGreenLine.exists_moved_turns (β := fun z s => b s z)
    (hb0.symm ▸ h) hbc hi
  refine ⟨τ', hb1 ▸ h1, fun {s t S W} hS hW hW0 => ?_, fun {s t s' t' l} hl hs ht h4 => ?_⟩
  · obtain ⟨M, Φ, hM, hΦ, h4, hMf, hΦu, h5⟩ := hW.exists_changes
    obtain ⟨T₁, hT₁⟩ := hW.exists_intertwines S
    obtain ⟨B₁, hB₁, h6⟩ := hW.exists_continuous_isSliceTerm hS hT₁
    have hM0 : M 0 = .id ℝ _ := ContinuousLinearMap.coeFn_injective
      ((squareRealisation d).denseRange_tgt.equalizer (M 0).continuous continuous_id
        (funext fun f => hMf 0 f f fun p hp => by rw [Icc.coe_zero, hW0 p hp]; rfl))
    have hΦ0 : Φ 0 = .id ℝ _ := ext_squareEmb fun u =>
      hΦu 0 u u fun p hp => by rw [Icc.coe_zero, hW0 p hp]; rfl
    obtain ⟨Ψ, hΨ⟩ := (h4 1).2
    refine ⟨Ψ, fun u v hv => (DFunLike.congr_fun hΨ _).trans (hΦu 1 u v hv),
      fun {T B B' n κ} hT hB hB' hK => ?_⟩
    have h7 (z : unitInterval) := h5 z (ha s) (ha t) hS (hT₁ z z.2) hB (h6 z)
    have h8 : greenOperator (timeGreen (intervalInverse 0 1)) B' =
        greenOperator (timeGreen (intervalInverse 0 1)) (B₁ 1) :=
      (h5 1 (ha s) (ha t) hS hT hB hB').trans (h7 1).symm
    have h9 (z : unitInterval) :
        ((greenOperator (timeGreen (intervalInverse 0 1)) (B₁ z)).prod (κ ∘L Φ z) ∘L
          .fst ℝ _ (Fin 0 → ℝ)).IsInvertible := by
      rw [h7 z]
      exact isInvertible_prod (h4 z).1 (h4 z).2 hK
    have h10 := h2 (s := s) (t := t) (T := fun z =>
      (greenOperator (timeGreen (intervalInverse 0 1)) (B₁ z)).prod (κ ∘L Φ z) ∘L
        .fst ℝ _ (Fin 0 → ℝ)) ?_ (fun z => ?_) h9
    · rw [h7 0, hM0, hΦ0] at h10
      rw [h8, hΨ]
      exact ⟨h9 1, h10⟩
    · refine Continuous.clm_comp ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        ((continuous_const.add (((fibreMul volume 2).continuous.comp hB₁).clm_comp
          continuous_const)).prodMk (continuous_const.clm_comp hΦ))) continuous_const
    · obtain ⟨h11, h12⟩ := hW.endLimit_potential hS z.2 (hT₁ z z.2)
      refine subset_hull _ ⟨B₁ z, ?_, ?_, rfl⟩
      · simpa using tendsto_term h11.convergesAtEnd (h6 z) (hb s z) (l := atBot)
          (by simpa using tendsto_neg_atBot_atTop)
      · simpa using tendsto_term h12.convergesAtEnd (h6 z) (hb t z) (l := atTop)
          (tendsto_id.congr fun t => by simp)
  · obtain ⟨g, c, hg, hc, hgc⟩ := hl.exists_isFrameTurn
    have h5 {s s' : 𝓛} (hs : FramesDifferBy a Γ l s s') (z : unitInterval) :
        g z ∘L b s z = c z + b s' z ∘L g z :=
      (hgc z).comp_eq (fun x hx => hl.commute z z.2 (x, 0) ⟨hx, mem_univ _⟩) (hb s' z) (hb s z)
        fun x hx => mul_frameEnd (hl.left z z.2).contDiffOn_limit
          ((hΓ s).left z z.2).contDiffOn_limit ((hΓ s').left z z.2).contDiffOn_limit
          (fun x hx => ((hΓ s).isUnit_end z z.2 x hx).1)
          (fun x hx => ((hΓ s').isUnit_end z z.2 x hx).1) (hs z z.2) hx
    intro g' c' h6
    rw [h6.isFrameMul.unique (hgc 1).isFrameMul,
      h6.isFrameMul_deriv.unique (hgc 1).isFrameMul_deriv, ← hb1]
    refine ⟨h5 hs 1, h5 ht 1, h3 hg hc (fun z => (hgc z).isTurn hl z.2) (h5 hs) (h5 ht) ?_⟩
    have h7 := (h4 (hgc 0)).2.2
    rwa [← hb0] at h7

end FloerAnalysis.Orientation
