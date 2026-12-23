/-
The constant disc at a crossing, with its gauge.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists

/-!
# The constant disc at a crossing

The constant disc at a common point of the two subsets has a representative that does not depend on
the time: its frame turns from the tangent space of the one to that of the other. It is a gauge
itself.

## Main result

* `FloerAnalysis.Orientation.exists_stillDisc`: **the constant disc.**
-/

open Set Filter HeegaardFloer
open scoped ContDiff Manifold Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x : X}

/-- **The constant disc** at a common point, with the constant gauge. -/
theorem exists_stillDisc (F : FramedTori (d := d) Tα Tβ) (hx : x ∈ Tα ∩ Tβ) :
    ∃ (φ : WhitneyClass Tα Tβ x x) (r : StripRep d X), r.IsOver φ ∧
      IsGauge F r x x 0 (fun _ => 1) ∧ ∀ p, r.map p = x := by
  set B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (F.frameβ x).restrictScalars ℝ with hB
  set l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => B * TR.endRotation (F.angle x) s with hl
  have hlu (s : ℝ) : IsUnit (l s) :=
    (ContinuousLinearMap.isUnit_iff_bijective (f := B)).2 (F.bijective_β x hx.2) |>.mul
      (isUnit_endRotation _ _)
  have hls : ContDiff ℝ ∞ l := contDiff_const.mul (TR.contDiff_endRotation _)
  have hli : ContDiff ℝ ∞ fun s => Ring.inverse (l s) :=
    contDiffOn_univ.1 (contDiffOn_inverse hls.contDiffOn fun s _ => hlu s)
  have hl0 (v : Fin d → ℂ) : l 0 v = F.frameβ x v := by simp [hl, hB]
  have hl1 (v : Fin d → ℂ) : l 1 v = F.frameα x v := (F.rotation x hx v).symm
  have hpot : ContDiff ℝ ∞ fun s => Ring.inverse (l s) * deriv l s :=
    hli.mul (contDiff_infty_iff_deriv.1 hls).2
  have hw : IsWhitneyDisk Tα Tβ x x (.const _ x) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  set r : StripRep d X := (fun _ => x, fun p => l p.1, fun p => Ring.inverse (l p.1),
    fun p => Ring.inverse (l p.1) * deriv l p.1) with hr
  have hfr (p : ℝ × ℝ) : r.frameInChart x p = l p.1 := by
    rw [frameInChart_eq]
    show (chartDeriv (d := d) x x).comp (l p.1) = l p.1
    rw [chartDeriv_self]
    rfl
  have he (σ : ℤˣ) : r.HasEnd x σ := by
    have h1 : ConvergesAtEnd (r.frameInChart x) l σ := by
      simp only [funext hfr]
      exact (EndLimit.of_fst hls.contDiffOn σ).convergesAtEnd
    have h2 : ConvergesAtEnd r.potential
        (fun s => (Ring.inverse (l s)).comp (derivWithin l (Icc 0 1) s)) σ :=
      ((EndLimit.of_fst hpot.contDiffOn σ).congr_limit fun s hs => congrArg (Ring.inverse (l s) * ·)
        ((hls.differentiable (by simp) s).derivWithin
          (uniqueDiffOn_Icc one_pos s hs))).convergesAtEnd
    have h3 := (EndLimit.const (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) σ).convergesAtEnd
    exact ⟨l, fun s => Ring.inverse (l s), fun s _ => ⟨Ring.mul_inverse_cancel _ (hlu s),
      Ring.inverse_mul_cancel _ (hlu s)⟩, hls.contDiffOn, ⟨0, fun _ _ _ =>
        mem_extChartAt_source _⟩, h3, h1, h2⟩
  refine ⟨Quot.mk _ ⟨_, hw⟩, r, ⟨⟨_, hw, rfl, fun p _ => ?_⟩, fun p _ =>
    ⟨Ring.mul_inverse_cancel _ (hlu _), Ring.inverse_mul_cancel _ (hlu _)⟩, ?_,
    (hpot.comp contDiff_fst).contDiffOn, fun t => ⟨?_, ?_⟩, he _, he _⟩, ?_, fun _ => rfl⟩
  · rw [diskExtension]
    split_ifs <;> rfl
  · refine fun a _ => ContMDiffAt.contMDiffWithinAt ?_
    refine Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_const, contMDiffAt_iff_contDiffAt.2 ?_⟩
    refine (((hls.comp contDiff_fst).comp contDiff_fst).clm_apply
      contDiff_snd).contDiffAt.congr_of_eventuallyEq (.of_eq (funext fun b => ?_))
    exact (tangentBundleCore 𝓘(ℝ, Fin d → ℂ) X).coordChange_self _ _ (mem_achart_source _ _) _
  · exact (image_congr fun v _ => hl1 v).trans (F.image_α x hx.1)
  · exact (image_congr fun v _ => hl0 v).trans (F.image_β x hx.2)
  · have hI (s : ℝ) (v : Fin d → ℂ) : l s (Complex.I • v) = Complex.I • l s v := by
      show F.frameβ x (TR.endRotation (F.angle x) s (Complex.I • v)) =
        Complex.I • F.frameβ x (TR.endRotation (F.angle x) s v)
      rw [← map_smul]
      congr 1
      ext k
      simp only [TR.endRotation_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hend (σ : ℤˣ) : ConvergesAtEnd (fun p => (r.frameInChart x p).comp
        (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) l σ := by
      simp only [funext hfr]
      exact (EndLimit.of_fst hls.contDiffOn σ).convergesAtEnd
    exact ⟨contDiffOn_const, fun _ _ => Function.bijective_id, fun p _ v => hI p.1 v,
      fun _ v => hl0 v, fun _ v => hl1 v, hend _, by rw [shiftEnd_zero]; exact hend _⟩

end FloerAnalysis.Orientation
