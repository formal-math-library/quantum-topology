/-
The values of a section of the punctured strip determine it.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep

/-!
# The values of a section determine it

A section of class `W^{1,p}` of the strip without punctures is recovered from its restrictions to
the strip and to the coordinates at the punctures, and those are determined by their values.  So a
section with values zero almost everywhere is zero, and the jets in the sense of gluing have
injective values.

## Main results

* `FloerAnalysis.Punctured.eq_zero_of_rep_ae`: a section with values zero is zero.
* `FloerAnalysis.Punctured.exists_jets_injective`: jets with injective values.
-/

open MeasureTheory Set Filter HeegaardFloer
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {C : Finset ℝ} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- A section whose values vanish almost everywhere is zero. -/
theorem eq_zero_of_rep_ae (hp : 2 < p) (hp' : p ≠ ∞) {ξ : PuncturedSections d hC p}
    (h : rep ξ =ᵐ[puncturedMeasure C] 0) : ξ = 0 := by
  obtain ⟨J, hinj, hJ⟩ := TR.exists_stripJets (d := d) hp hp'
  set η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C) :=
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  have hfst : ∀ᵐ x ∂puncturedMeasure C, (η x).1 = 0 := ((rep_ae_eq ξ).trans h).mono fun x hx => hx
  have key : ∀ ζ : chartSpace (CR.realSubspace d) p,
      (∀ᵐ x ∂volume.restrict strip,
        ((ζ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) x).1 = 0) →
      ζ = 0 := fun ζ hζ => by
    refine hinj ?_
    refine Eq.trans ?_ (map_zero J.val).symm
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [hJ ζ, hζ] with x hx hx'
    exact hx.1.trans hx'
  have hmain : mainPart ξ = 0 := key _ <| by
    filter_upwards [coeFn_mainRestrict hC η,
      (restrict_strip_absolutelyContinuous C).ae_le hfst] with x hx hx'
    rw [show ((mainPart ξ : chartSpace (CR.realSubspace d) p) :
      Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) x =
        mainRestrict hC η x from rfl, hx, mainRestrictField, jetPull_apply]
    simp [hx']
  have hcorner : ∀ c : C, cornerPart c ξ = 0 := fun c => key _ <| by
    filter_upwards [coeFn_cornerRestrict hC c η, ae_restrict_mem_interior,
      (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec.congr_ae
        (η := (η : ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)))
        (η' := fun x => ((0 : Fin d → ℂ), (η x).2))
        (hfst.mono fun x hx => Prod.ext hx rfl)] with y hy hs hy'
    rw [show ((cornerPart c ξ : chartSpace (CR.realSubspace d) p) :
      Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) y =
        cornerRestrict hC c η y from rfl, hy]
    simp only [substitutionFun] at hy'
    by_cases hA : y ∈ endRegion
    · simp only [indicator_of_mem hA] at hy'
      rw [hy', cornerRestrictField, jetPull_apply]
      simp
    · rw [cornerRestrictField_eq_zero fun h => hA ⟨hs, h⟩]
      simp
  have h0 := extend_restrict hC η
  have e1 : mainRestrict hC η = 0 := congrArg Subtype.val hmain
  have e2 : ∀ c : C, cornerRestrict hC c η = 0 := fun c => congrArg Subtype.val (hcorner c)
  refine Subtype.ext ?_
  show η = 0
  rw [← h0, e1, map_zero, Finset.sum_eq_zero fun c _ => by rw [e2 c, map_zero], add_zero]

/-- The jets of the sections, in the sense of gluing, with values that determine the section. -/
theorem exists_jets_injective (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ J : GLUB.Jets (puncturedMeasure C) p (Fin d → ℂ) (PuncturedSections d hC p),
      Function.Injective J.val ∧ ∀ ξ : PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C,
        J.val ξ x = rep ξ x ∧
        J.ds ξ x =
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.1 ∧
        J.dt ξ x =
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.2 := by
  obtain ⟨J, hJ⟩ := exists_jets (d := d) (hC := hC) hp hp'
  refine ⟨J, (injective_iff_map_eq_zero _).2 fun ξ hξ => eq_zero_of_rep_ae hp hp' ?_, hJ⟩
  filter_upwards [hJ ξ, Lp.eq_zero_iff_ae_eq_zero.1 hξ] with x hx hx'
  exact hx.1.symm.trans hx'

end FloerAnalysis.Punctured
