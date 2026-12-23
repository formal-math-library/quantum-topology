/-
Signs for tamed paths multiply under gluing.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ScalingGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.TamedSign

/-!
# Signs for tamed paths and gluing

Scaling a tamed path carries glued borders at the complex structure to glued borders for the path.
So the signs that a coherent orientation for the complex structure gives for the path multiply
under gluing.

## Main results

* `FloerAnalysis.Orientation.exists_tamedSign_glue`: the law of gluing.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {o : CoherentOrientation {complexPath d X} Tα Tβ}
  {x y z : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα Tβ (y : X) z}
  {r r' : StripRep d X} {R : ℝ} {b b' : StripBorder d}

/-- **The law of gluing** for a tamed path. -/
theorem exists_tamedSign_glue [T2Space X] (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ ψ : WhitneyClass Tα Tβ (x : X) z, (r.glue r' T).IsOver ψ →
      tamedSign o ψ J (r.glue r' T) (gluedBorder b b' T) =
        StripRep.gluingSign b b' (tamedSign o φ J r b * tamedSign o φ' J r' b') := by
  obtain ⟨f, hf⟩ := hT.exists_framing hJ.complex.1 hJ.complex hr
  obtain ⟨f', hf'⟩ := hT.exists_framing hJ.complex.1 hJ.complex hr'
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaled hT hJ hr f b
  obtain ⟨σ', hσ'⟩ := exists_transportSign_scaled hT hJ hr' f' b'
  obtain ⟨T₀, hT₀⟩ := exists_transportSign_scalingGlue hT hJ hr hr' hst hst' hseam hf hf' hb hb' hσ
    hσ'
  obtain ⟨T₁, hT₁⟩ := o.sign_glue φ φ' (complexPath d X) r r' f f' R rfl hr hr' hst hst' hseam hf
    hf'
  refine ⟨max T₀ T₁, fun T hT' ψ hψ => ?_⟩
  obtain ⟨hfg, -, hσg⟩ := hT₀ T ((le_max_left _ _).trans hT')
  rw [tamedSign_eq hT hJ hψ hfg hσg, tamedSign_eq hT hJ hr hf hσ, tamedSign_eq hT hJ hr' hf' hσ',
    show o.sign ψ (complexPath d X) (r.glue r' T) (gluedBorder f f' T) = _ from
      hT₁ T ((le_max_right _ _).trans hT') ψ hψ]
  simp only [StripRep.gluingSign]
  split
  · ring
  · rcases neg_one_pow_eq_or ℤ (f.m * (f'.m + f'.n)) with h | h <;> rw [h] <;> ring

end FloerAnalysis.Orientation
