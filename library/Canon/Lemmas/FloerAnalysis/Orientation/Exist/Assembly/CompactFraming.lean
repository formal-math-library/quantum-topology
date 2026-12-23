/-
Framings with vectors that vanish beyond a time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Framing

/-!
# Framings of compact support

The right-hand sides that vanish beyond a time are dense, and bijective bordered extensions form an
open set, so every realised Fredholm operator has a framing that is seen in a bounded window.

## Main definitions

* `FloerAnalysis.Orientation.IsWindowed`: a border that is seen in a window.

## Main results

* `FloerAnalysis.Orientation.exists_framing_windowed`: framings in a window exist.
-/

open Set Filter HeegaardFloer SingularInstanton
open scoped Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The vectors of the border vanish, and its equations read nothing, from the time `ρ` on. -/
structure IsWindowed (b : StripBorder d) (ρ : ℝ) : Prop where
  vector : ∀ j, ∀ q : ℝ × ℝ, ρ ≤ |q.2| → b.ψ j q = 0
  equation : ∀ i, ∃ (q : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
    q ∈ strip ∧ |q.2| < ρ ∧ (fun u => b.Q u i) = fun u => ℓ (u q)

/-- The bordered extension depends continuously on its vectors. -/
theorem continuous_bordered_vectors {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : W →L[ℝ] E) {m n : ℕ}
    (ℓ : Fin n → W →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    Continuous fun e : Fin m → E => bordered L e ℓ M :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((continuous_const.add
    (continuous_finsetSum _ fun j _ => (ContinuousLinearMap.smulRightL ℝ (W × (Fin m → ℝ)) E
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ W (Fin m → ℝ)))).continuous.comp
        (continuous_apply j))).prodMk continuous_const)

/-- **Framings seen in a window exist.** -/
theorem exists_framing_windowed {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {L : StripW d →L[ℝ] StripE d} (hR : (realisation d).Realises D L) (hL : L.IsFredholm) :
    ∃ (b : StripBorder d) (ρ : ℝ),
      b.IsFraming D (stripSections d) (stripTargets d) (stripForms d) ∧ IsWindowed b ρ := by
  obtain ⟨b, hb⟩ := (realisation d).exists_framing hR hL
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨ℓ, hℓ⟩ := (realisation d).exists_borderForms hb.2.1
  set e : Fin m → StripE d := fun j => (realisation d).tgt ⟨ψ j, hb.1 j⟩
  have h0 := ((realisation d).isFraming_iff hR hL (⟨m, n, ψ, Q, M⟩ : StripBorder d) hb.1 hb.2.1
    ℓ hℓ).1 hb
  have hopen := (ContinuousLinearEquiv.isOpen (E := StripW d × (Fin m → ℝ))
    (F := StripE d × (Fin n → ℝ)) (𝕜 := ℝ)).mem_nhds
      ⟨ContinuousLinearEquiv.ofBijective (bordered L e ℓ M)
        (LinearMap.ker_eq_bot.2 h0.1) (LinearMap.range_eq_top.2 h0.2),
        ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((continuous_bordered_vectors L ℓ M).continuousAt.preimage_mem_nhds hopen)
  choose f _hnear hfar hf using fun j => exists_target_vanishing_near finite_empty (e j) hε
  choose R hR' using hfar
  choose q lq hq hlq using hb.2.1
  obtain ⟨A, hA⟩ := hball (show (fun j => (realisation d).tgt (f j)) ∈ Metric.ball e ε from
    (dist_pi_lt_iff hε).2 fun j => by rw [dist_comm]; exact hf j)
  refine ⟨⟨m, n, fun j => f j, Q, M⟩, (∑ j, |R j|) + (∑ i, |(q i).2|) + 1,
    ((realisation d).isFraming_iff hR hL (⟨m, n, fun j => f j, Q, M⟩ : StripBorder d)
      (fun j => (f j).2) hb.2.1 ℓ hℓ).2 ?_, fun j p hp => hR' j p ?_, fun i =>
      ⟨q i, lq i, hq i, ?_, hlq i⟩⟩
  · have e' : bordered L (fun j => (realisation d).tgt (f j)) ℓ M = A := hA.symm
    show Function.Bijective (bordered L (fun j => (realisation d).tgt (f j)) ℓ M)
    rw [e']
    exact A.bijective
  · have h1 := (le_abs_self (R j)).trans (Finset.single_le_sum
      (f := fun j => |R j|) (fun k _ => abs_nonneg _) (Finset.mem_univ j))
    have h2 : (0 : ℝ) ≤ ∑ i, |(q i).2| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  · have h1 := Finset.single_le_sum (f := fun i => |(q i).2|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 : (0 : ℝ) ≤ ∑ j, |R j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith

end FloerAnalysis.Orientation
