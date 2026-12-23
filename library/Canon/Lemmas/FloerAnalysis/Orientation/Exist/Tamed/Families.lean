/-
Families of operators for tamed paths, scaled towards the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Representatives
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FamilyContinuity

/-!
# Families for tamed paths

Scaling a continuous family of tamed paths keeps the coefficients jointly continuous, so along a
continuous family of representatives the operators of the scaled paths form a norm continuous
family of realised Fredholm operators: framings exist and orientations are transported.

## Main results

* `FloerAnalysis.Orientation.IsTamedPath.exists_framing`: framings exist.
* `FloerAnalysis.Orientation.continuousOn_coefficients_scaled`: the scaled coefficients.
* `FloerAnalysis.Orientation.realises_scaled_family`: the scaled family.
* `FloerAnalysis.Orientation.exists_transportSign_of_tamed`: transported signs exist.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ}

/-- **Framings exist.** -/
theorem IsTamedPath.exists_framing {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
    (hF : F.ExtendsLocally) (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) :
    ∃ b : StripBorder d,
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) :=
  (realisation d).exists_framing (hJ.realises two_lt_four four_ne_top hF hr)
    (hJ.isFredholm two_lt_four four_ne_top hF hr)

variable {P : Type*} [TopologicalSpace P] {K : Set P}
  {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {c : P → ℝ}

/-- Scaling tamed paths keeps jointly continuous coefficients jointly continuous. -/
theorem continuousOn_coefficients_scaled_of_coefficients {z : X}
    (hJ : ContinuousOn (fun a : P × (ℝ × (Fin d → ℂ)) => coefficients (J a.1) z a.2)
      (K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)))
    (hJp : ∀ τ ∈ K, IsTamedPath Tα Tβ (J τ)) (hcs : ContinuousOn c K)
    (hcm : MapsTo c K (Icc 0 1)) :
    ContinuousOn (fun a : P × (ℝ × (Fin d → ℂ)) =>
        coefficients (Scaling.scaledPath (fun _ _ => c a.1) (J a.1)) z a.2)
      (K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) := by
  intro a ha
  have hu : ∀ b ∈ K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target),
      IsUnit (GLUB.flatPath (J b.1) b.2.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b.2.2) +
          Scaling.mulI (Fin d → ℂ)) ∧
        IsUnit (1 + c b.1 • Scaling.deviation
          (GLUB.flatPath (J b.1) b.2.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b.2.2))) := by
    intro b hb
    obtain ⟨β, hβ, -⟩ := (hJp b.1 hb.1).exists_form ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b.2.2)
    exact (hβ b.2.1 hb.2.1).isUnit (hcm hb.1)
  have hval := fun (b : P × (ℝ × (Fin d → ℂ))) (hb : b ∈ K ×ˢ (Icc (0 : ℝ) 1 ×ˢ
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) =>
    Scaling.coefficients_scaledPath (J := J b.1) (ρ := fun _ _ => c b.1) z (s := b.2.1) hb.2.2
      (hu b hb).1 (hu b hb).2
  refine (ContinuousAt.comp_continuousWithinAt
    (g := fun w : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI w.1 w.2)
    (f := fun b : P × (ℝ × (Fin d → ℂ)) => (c b.1, coefficients (J b.1) z b.2))
    (Scaling.contDiffAt_scaleToI (n := 0) (hval a ha).1 (hval a ha).2.1).continuousAt
    (((hcs a.1 ha.1).comp continuous_fst.continuousWithinAt fun _ hb => hb.1).prodMk
      (hJ a ha))).congr (fun b hb => (hval b hb).2.2) (hval a ha).2.2

/-- Scaling a continuous family of tamed paths keeps the coefficients jointly continuous. -/
theorem continuousOn_coefficients_scaled (hJ : ContinuousOn J K)
    (hJp : ∀ τ ∈ K, IsTamedPath Tα Tβ (J τ)) (hcs : ContinuousOn c K)
    (hcm : MapsTo c K (Icc 0 1)) (z : X) :
    ContinuousOn (fun a : P × (ℝ × (Fin d → ℂ)) =>
        coefficients (Scaling.scaledPath (fun _ _ => c a.1) (J a.1)) z a.2)
      (K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) :=
  continuousOn_coefficients_scaled_of_coefficients
    (continuousOn_coefficients_of_continuousOn hJ (fun τ hτ => (hJp τ hτ).1) z) hJp hcs hcm

/-- **A scaled family** of representatives and tamed paths gives a norm continuous family of
realised Fredholm operators. -/
theorem realises_scaled_family {r : ℝ → StripRep d X} {g : P → ℝ} (hF : F.ExtendsLocally)
    (hK : IsCompact K) (hJ : ContinuousOn J K) (hJp : ∀ τ ∈ K, IsTamedPath Tα Tβ (J τ))
    (hcs : ContinuousOn c K) (hcm : MapsTo c K (Icc 0 1)) (hg : ContinuousOn g K)
    (hgm : MapsTo g K (Icc 0 1)) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r x y) :
    (∀ τ ∈ K, (realisation d).Realises
        ((r (g τ)).operator (Scaling.scaledPath (fun _ _ => c τ) (J τ)))
        (TR.linOperator (lead (r (g τ)) (Scaling.scaledPath (fun _ _ => c τ) (J τ)))
          (r (g τ)).potential) ∧
      (TR.linOperator (lead (r (g τ)) (Scaling.scaledPath (fun _ _ => c τ) (J τ)))
        (r (g τ)).potential : StripW d →L[ℝ] StripE d).IsFredholm) ∧
    ContinuousOn (fun τ => (TR.linOperator
      (lead (r (g τ)) (Scaling.scaledPath (fun _ _ => c τ) (J τ))) (r (g τ)).potential :
        StripW d →L[ℝ] StripE d)) K :=
  ⟨fun τ hτ => ⟨((hJp τ hτ).scaled (hcm hτ)).realises two_lt_four four_ne_top hF (hr _ (hgm hτ)),
      ((hJp τ hτ).scaled (hcm hτ)).isFredholm two_lt_four four_ne_top hF (hr _ (hgm hτ))⟩,
    continuousOn_linOperator_family (p := (4 : ℝ≥0∞))
      (J := fun τ => Scaling.scaledPath (fun _ _ => c τ) (J τ)) hg hgm hr hc
      (fun z => continuousOn_coefficients_scaled hJ hJp hcs hcm z) hK
      fun τ hτ => ((hJp τ hτ).scaled (hcm hτ)).1⟩

omit J in
/-- **Transported signs exist** along a deformation of the operator. -/
theorem exists_transportSign_of_tamed {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r : ℝ → StripRep d X} (hF : F.ExtendsLocally)
    (hJ : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (J τ) ∧ (r τ).IsOver φ)
    (hJc : ContinuousOn J (Icc 0 1)) (hc : StripRep.IsContinuousFamily r x y)
    (b b' : StripBorder d) :
    ∃ σ : ℤ, TransportSign (fun τ => (r τ).operator (J τ)) (stripSections d) (stripTargets d)
      (stripForms d) b b' σ :=
  (realisation d).exists_transportSign
    (fun τ hτ => (hJ τ hτ).1.realises two_lt_four four_ne_top hF (hJ τ hτ).2)
    (fun τ hτ => (hJ τ hτ).1.isFredholm two_lt_four four_ne_top hF (hJ τ hτ).2)
    (continuousOn_linOperator_family (g := fun τ => τ) continuousOn_id (mapsTo_id _)
      (fun τ hτ => (hJ τ hτ).2) hc
      (continuousOn_coefficients_of_continuousOn hJc fun τ hτ => (hJ τ hτ).1.1) isCompact_Icc
      fun τ hτ => (hJ τ hτ).1.1) b b'

end FloerAnalysis.Orientation
