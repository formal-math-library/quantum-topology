/-
Frames whose tilt to the complex structure is a given one.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereFamily

/-!
# Tilting back

While a tamed path is scaled to the complex structure, the frame of a representative is tilted
inside a compact subset of the interior of the strip.  Every representative is the end of this
family for another frame.

## Main definitions

* `FloerAnalysis.Orientation.untiltedRep`: the representative with the other frame.

## Main results

* `FloerAnalysis.Orientation.tiltedRep_untiltedRep`: tilted, it has the given frame.
* `FloerAnalysis.Orientation.isOver_untiltedRep`: it is over the class.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The change of the frame that the tilt to the complex structure undoes. -/
def frameUntilt (χ : ℝ × ℝ → ℝ) (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  1 + χ q • frameDeviation r J q

/-- The representative with the frame tilted back, and with a term added to the potential. -/
def untiltedRep (χ : ℝ × ℝ → ℝ) (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : StripRep d X :=
  (r.map, fun q => r.frame q * frameUntilt χ r J q,
    fun q => Ring.inverse (frameUntilt χ r J q) * r.coframe q, fun q => r.potential q + B q)

variable {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {χ : ℝ × ℝ → ℝ}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ}

/-- Where the cut-off vanishes the frame is not changed. -/
theorem frameUntilt_of_eq_zero (h : χ q = 0) : frameUntilt χ r J q = 1 := by
  rw [frameUntilt, h, zero_smul, add_zero]

/-- The deviation in the frame is not changed. -/
theorem frameDeviation_untiltedRep (hu : IsUnit (frameUntilt χ r J q)) :
    frameDeviation (untiltedRep χ r J B) J q = frameDeviation r J q := by
  have hc : frameUntilt χ r J q * frameDeviation r J q =
      frameDeviation r J q * frameUntilt χ r J q := by
    rw [frameUntilt, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  calc frameDeviation (untiltedRep χ r J B) J q
      = Ring.inverse (frameUntilt χ r J q) * (frameDeviation r J q * frameUntilt χ r J q) := by
        show Ring.inverse (frameUntilt χ r J q) * r.coframe q * _ *
          (r.frame q * frameUntilt χ r J q) = _
        simp only [frameDeviation, mul_assoc]
        rfl
    _ = _ := by rw [← hc, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- Its tilt to the complex structure undoes the change. -/
theorem frameTilt_untiltedRep (hu : IsUnit (frameUntilt χ r J q)) :
    frameTilt χ (untiltedRep χ r J B) J 0 q = Ring.inverse (frameUntilt χ r J q) := by
  have e : (0 : ℝ) + χ q * (1 - 0) = χ q := by ring
  rw [frameTilt, frameDeviation_untiltedRep hu, e, shrink_eq hu, zero_smul, add_zero, one_mul]
  rfl

/-- **Tilted to the complex structure** it has the frame of `r`. -/
theorem tiltedRep_untiltedRep (hu : ∀ q, IsUnit (frameUntilt χ r J q)) :
    tiltedRep χ (untiltedRep χ r J B) J 0 =
      (r.map, r.frame, r.coframe, fun q => r.potential q + B q) := by
  refine Prod.ext rfl (Prod.ext (funext fun q => ?_) (Prod.ext (funext fun q => ?_) rfl))
  · show r.frame q * frameUntilt χ r J q * frameTilt χ (untiltedRep χ r J B) J 0 q = r.frame q
    rw [frameTilt_untiltedRep (hu q), mul_assoc, Ring.mul_inverse_cancel _ (hu q), mul_one]
  · show Ring.inverse (frameTilt χ (untiltedRep χ r J B) J 0 q) *
      (Ring.inverse (frameUntilt χ r J q) * r.coframe q) = r.coframe q
    rw [frameTilt_untiltedRep (hu q), ← mul_assoc,
      Ring.inverse_mul_cancel _ (hu q).ringInverse, one_mul]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ)
  (hχ : IsCutoff χ)
include hJ hr hχ

/-- The change is invertible, if the cut-off vanishes off the strip. -/
theorem isUnit_frameUntilt (hoff : ∀ q ∉ HeegaardFloer.strip, χ q = 0) (q : ℝ × ℝ) :
    IsUnit (frameUntilt χ r J q) := by
  by_cases hq : q ∈ HeegaardFloer.strip
  · exact isUnit_frameDeviation hJ hr hq (hχ.mem q)
  · rw [frameUntilt_of_eq_zero (hoff q hq)]
    exact isUnit_one

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The representative** is over the class, if the added term is smooth and vanishes at the
ends. -/
theorem isOver_untiltedRep (hB : ContDiffOn ℝ ∞ B HeegaardFloer.strip)
    (hB' : ∀ σ, EndLimit B (fun _ => 0) σ) :
    (untiltedRep χ r J B).IsOver φ := by
  have hsm : ContDiffOn ℝ ∞ (frameUntilt χ r J) HeegaardFloer.strip :=
    contDiffOn_const.add (hχ.contDiff.contDiffOn.smul (contDiffOn_frameDeviation hJ hr))
  have he : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ t : ℝ,
      (untiltedRep χ r J B).frame (c, t) = r.frame (c, t) := fun c hc t => by
    show r.frame (c, t) * frameUntilt χ r J (c, t) = r.frame (c, t)
    rw [frameUntilt_of_eq_zero (hχ.edge _ hc), mul_one]
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → (untiltedRep χ r J B).HasEnd z σ := by
    intro z σ h
    obtain ⟨R, l, hR, hl, hm, hf, hp⟩ := exists_rep_end hr h
    obtain ⟨R₀, hR₀⟩ := hχ.late
    refine hasEnd_of_endLimits (R := R) hR hl hm (hf.congr (T₀ := R₀) fun q _ hq => ?_)
      ((hp.add (hB' σ)).congr_limit fun s _ => (add_zero _).symm)
    have h0 : χ q = 0 := hR₀ q (hq.trans (by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]))
    rw [frameInChart_eq, frameInChart_eq]
    refine congrArg (ContinuousLinearMap.comp _) ?_
    show r.frame q * frameUntilt χ r J q = r.frame q
    rw [frameUntilt_of_eq_zero h0, mul_one]
  refine ⟨hr.1, fun q hq => ?_, ?_, hr.2.2.2.1.add hB, fun t => ?_, hend hr.2.2.2.2.2.1,
    hend hr.2.2.2.2.2.2⟩
  · have hu : IsUnit (frameUntilt χ r J q) := isUnit_frameDeviation hJ hr hq (hχ.mem q)
    have h1 : r.frame q * r.coframe q = 1 := (hr.2.1 q hq).1
    have h2 : r.coframe q * r.frame q = 1 := (hr.2.1 q hq).2
    refine ⟨?_, ?_⟩
    · show r.frame q * frameUntilt χ r J q * (Ring.inverse (frameUntilt χ r J q) * r.coframe q) = 1
      rw [mul_assoc, ← mul_assoc (frameUntilt χ r J q), Ring.mul_inverse_cancel _ hu, one_mul, h1]
    · show Ring.inverse (frameUntilt χ r J q) * r.coframe q * (r.frame q * frameUntilt χ r J q) = 1
      rw [mul_assoc, ← mul_assoc (r.coframe q), h2, one_mul, Ring.inverse_mul_cancel _ hu]
  · exact hr.2.2.1.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, frameUntilt χ r J a.1 a.2))
      (contDiffOn_fst.prodMk ((hsm.comp contDiffOn_fst fun a ha => ha.1).clm_apply
        contDiffOn_snd)).contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩
  · rw [he 1 (Or.inr rfl), he 0 (Or.inl rfl)]
    exact hr.2.2.2.2.1 t

end FloerAnalysis.Orientation
