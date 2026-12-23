/-
The potentials of normal forms along a path of changes of frame.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ChangePaths

/-!
# Potentials along a path of changes of frame

A path of changes of frame carries a normal form to a path of operators with potentials that are
continuous uniformly on the strip. The limits at the ends are given by those of the changes.

## Main definition

* `FloerAnalysis.Orientation.frameEnd`: the limits of the potentials.

## Main results

* `FloerAnalysis.Orientation.IsFramePath.isSupContinuous_potential`: the potentials are continuous.
* `FloerAnalysis.Orientation.IsFramePath.endLimit_potential`: their limits at the ends.
-/

open Set Filter HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The potential before a change by an invertible field. -/
theorem Intertwines.eq_inverse_mul {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : Intertwines S S' M) {q : ℝ × ℝ} (hq : q ∈ strip) (hu : IsUnit (M q)) :
    S q = Ring.inverse (M q) * (dbarField M q + S' q * M q) := by
  rw [h.eq q hq, Ring.inverse_mul_cancel_left _ _ hu]

/-- The potential `i diag a` in frames with the limit `l`. -/
def frameEnd (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a : Fin d → ℝ) (s : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (l s) * (derivWithin l (Icc 0 1) s + diagI a * l s)

/-- The limit of the potential before a change. -/
theorem Intertwines.endLimit {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : Intertwines S S' M) (hu : ∀ q ∈ strip, IsUnit (M q))
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : Fin d → ℝ} {σ : ℤˣ} (hM : EndLimit M l σ)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) (hS : EndLimit S' (fun _ => diagI a) σ) :
    EndLimit S (frameEnd l a) σ := by
  have h1 : EndLimit (dbarField M) (fun s => derivWithin l (Icc 0 1) s) σ :=
    ((hM.fderivWithin_apply (1, 0)).add ((EndLimit.const (Gauge.mulI d) σ).mul
      (hM.fderivWithin_apply (0, 1)))).congr_limit fun s _ => by simp
  exact ((hM.inverse hl).mul (h1.add (hS.mul hM))).congr (T₀ := 0) fun p hp _ =>
    h.eq_inverse_mul hp (hu p hp)

/-- The potential before a change is smooth. -/
theorem Intertwines.contDiffOn_potential {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : Intertwines S S' M) (hu : ∀ q ∈ strip, IsUnit (M q)) (hS : ContDiffOn ℝ ∞ S' strip) :
    ContDiffOn ℝ ∞ S strip := by
  have h1 := h.contDiffOn.fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
  refine ((contDiffOn_inverse h.contDiffOn hu).mul (((h1.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (h1.clm_apply contDiffOn_const))).add (hS.mul h.contDiffOn))).congr
      fun q hq => h.eq_inverse_mul hq (hu q hq)

namespace IsFramePath

variable {W T : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {l m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {a b : Fin d → ℝ}

/-- **The potentials are continuous**, uniformly on the strip. -/
theorem isSupContinuous_potential (h : IsFramePath W l m) (hS : IsPotential a b S)
    (hT : ∀ σ ∈ Icc (0 : ℝ) 1, Intertwines (T σ) S (W σ)) : IsSupContinuous T (Icc 0 1) := by
  have hb {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hf : HasBoundedDeriv f strip) :
      ∃ C, ∀ p ∈ strip, ‖f p‖ ≤ C := by
    obtain ⟨C, hC⟩ := hf.2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  have hd (v : ℝ × ℝ) (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) :
      ∃ C, ∀ p ∈ strip, ‖fderivWithin ℝ (W σ) strip p v‖ ≤ C :=
    hb (hasBoundedDeriv_of_endLimits ((((h.contDiffOn σ hσ).fderivWithin uniqueDiffOn_strip
      (m := ∞) le_rfl)).clm_apply contDiffOn_const) ((h.right σ hσ).fderivWithin_apply v)
        ((h.left σ hσ).fderivWithin_apply v))
  have hi (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : ∃ C, ∀ p ∈ strip, ‖Ring.inverse (W σ p)‖ ≤ C :=
    hb (hasBoundedDeriv_of_endLimits (contDiffOn_inverse (h.contDiffOn σ hσ) (h.isUnit σ hσ))
      ((h.right σ hσ).inverse fun s hs => (h.isUnit_end σ hσ s hs).2)
        ((h.left σ hσ).inverse fun s hs => (h.isUnit_end σ hσ s hs).1))
  have hW (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) := hb (h.hasBoundedDeriv hσ)
  have h1 : IsSupContinuous (fun σ p => dbarField (W σ) p) (Icc 0 1) :=
    (h.isSupContinuousC1.2 (1, 0)).add ((isSupContinuous_const fun _ => Gauge.mulI d).mul
      (h.isSupContinuousC1.2 (0, 1)) (fun _ _ => ⟨‖Gauge.mulI d‖, fun _ _ => le_rfl⟩) (hd (0, 1)))
  refine ((h.isSupContinuousC1.1.inverse h.isUnit hi).mul (h1.add ((isSupContinuous_const S).mul
    h.isSupContinuousC1.1 (fun _ _ => hS.exists_bound) hW)) hi fun σ hσ => ?_).congr
      fun σ hσ p hp => (hT σ hσ).eq_inverse_mul hp (h.isUnit σ hσ p hp)
  obtain ⟨C, hC⟩ := hW σ hσ
  obtain ⟨C', hC'⟩ := hS.exists_bound
  obtain ⟨C₁, hC₁⟩ := hd (1, 0) σ hσ
  obtain ⟨C₂, hC₂⟩ := hd (0, 1) σ hσ
  refine ⟨(C₁ + ‖Gauge.mulI d‖ * C₂) + |C'| * C, fun p hp => (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hC₁ p hp) ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hC₂ p hp) (norm_nonneg _))))) ((norm_mul_le _ _).trans
        (mul_le_mul ((hC' p hp).trans (le_abs_self _)) (hC p hp) (norm_nonneg _) (abs_nonneg _))))⟩

/-- **The limits of the potentials** at the ends. -/
theorem endLimit_potential (h : IsFramePath W l m) (hS : IsPotential a b S) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hT : Intertwines (T σ) S (W σ)) :
    EndLimit (T σ) (frameEnd (l σ) a) (-1) ∧ EndLimit (T σ) (frameEnd (m σ) b) 1 :=
  ⟨hT.endLimit (h.isUnit σ hσ) (h.left σ hσ) (fun s hs => (h.isUnit_end σ hσ s hs).1)
    hS.endLimit_left, hT.endLimit (h.isUnit σ hσ) (h.right σ hσ)
      (fun s hs => (h.isUnit_end σ hσ s hs).2) hS.endLimit_right⟩

end IsFramePath

end FloerAnalysis.Orientation
