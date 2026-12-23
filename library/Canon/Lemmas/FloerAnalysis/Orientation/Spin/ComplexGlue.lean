/-
Signs at the complex structure multiply under gluing.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexSign
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ScalingGlue

/-!
# Signs at the complex structure and gluing

Scaling a tamed path joins the glued operator at the complex structure to the one for the path, and
carries glued borders to glued borders.  So the signs that a coherent orientation for the path gives
at the complex structure multiply under gluing.

## Main results

* `FloerAnalysis.Orientation.exists_unscaledSign_glue`: the law of gluing.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {o : CoherentOrientation {J} Tα Tβ}
  {x y z : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα Tβ (y : X) z}
  {r r' : StripRep d X} {R : ℝ} {f f' : StripBorder d}

/-- **The law of gluing** at the complex structure. -/
theorem exists_unscaledSign_glue [T2Space X] (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hf' : f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ ψ : WhitneyClass Tα Tβ (x : X) z, (r.glue r' T).IsOver ψ →
      unscaledSign o ψ (r.glue r' T) (gluedBorder f f' T) =
        StripRep.gluingSign f f' (unscaledSign o φ r f * unscaledSign o φ' r' f') := by
  obtain ⟨b, hb⟩ := hT.exists_framing hJ.complex.1 hJ hr
  obtain ⟨b', hb'⟩ := hT.exists_framing hJ.complex.1 hJ hr'
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaled hT hJ hr f b
  obtain ⟨σ', hσ'⟩ := exists_transportSign_scaled hT hJ hr' f' b'
  obtain ⟨T₀, hT₀⟩ := exists_transportSign_scalingGlue hT hJ hr hr' hst hst' hseam hf hf' hb hb' hσ
    hσ'
  obtain ⟨T₁, hT₁⟩ := o.sign_glue φ φ' J r r' b b' R rfl hr hr' hst hst' hseam hb hb'
  refine ⟨max T₀ T₁, fun T hT' ψ hψ => ?_⟩
  obtain ⟨-, hbg, hσg⟩ := hT₀ T ((le_max_left _ _).trans hT')
  rw [unscaledSign_eq hT hJ hψ hbg hσg, unscaledSign_eq hT hJ hr hb hσ,
    unscaledSign_eq hT hJ hr' hb' hσ', show o.sign ψ J (r.glue r' T) (gluedBorder b b' T) = _ from
      hT₁ T ((le_max_right _ _).trans hT') ψ hψ]
  simp only [StripRep.gluingSign]
  split
  · ring
  · rcases neg_one_pow_eq_or ℤ (b.m * (b'.m + b'.n)) with h | h <;> rw [h] <;> ring

end FloerAnalysis.Orientation
