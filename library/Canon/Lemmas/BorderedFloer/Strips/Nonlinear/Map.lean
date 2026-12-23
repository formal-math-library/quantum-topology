/-
The equation of a curve as a map between the glued spaces of a system of strips.
-/
import Canon.Lemmas.BorderedFloer.Strips.Linear.Operator
import Canon.Lemmas.FloerAnalysis.TR.LinearisationOperator
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# The glued equation

A family of sections is read on every strip by the matrix `r`, the equation of the strip with
its parameters is applied, and the results are glued by the matrix `G`.  The map is smooth where
the readings lie in the balls of the coefficients.

## Main definitions

* `BorderedFloer.Strips.gluedMap`: the map.
* `BorderedFloer.Strips.gluedDomain`: where the readings are small.

## Main results

* `BorderedFloer.Strips.contDiffOn_gluedMap`: smoothness.
* `BorderedFloer.Strips.gluedMap_mem_values`: it lands in the values of a system that absorbs `G`.
* `BorderedFloer.Strips.fderiv_gluedMap_apply`: the derivative in the sections.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

open Linear

variable {ι : Type*} [Fintype ι] {d : ℕ} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The parameter with the reading of a family on the strip `j`. -/
def readAt (r : ι → ι → Transfer d) (j : ι) :
    Q × (ι → TR.StripSections d p) →L[ℝ] Q × TR.StripSections d p :=
  (ContinuousLinearMap.fst ℝ Q (ι → TR.StripSections d p)).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => TR.StripSections d p) j).comp
      ((combine r p).comp (ContinuousLinearMap.snd ℝ Q (ι → TR.StripSections d p))))

/-- The values of the reading. -/
theorem readAt_apply (r : ι → ι → Transfer d) (j : ι) (z : Q × (ι → TR.StripSections d p)) :
    readAt r j z = (z.1, combine r p z.2 j) := rfl

/-- The equations of the strips at the readings, glued. -/
def gluedMap (r G : ι → ι → Transfer d) (a : ι → TR.LeadCoeff d Q) (b : ι → TR.ZeroCoeff d Q)
    (z : Q × (ι → TR.StripSections d p)) : ι → Lp (Fin d → ℂ) p (volume.restrict strip) :=
  combineValue G p fun j => TR.stripMap (a j) (b j) (readAt r j z)

/-- The parameters and families whose readings have values in the balls. -/
def gluedDomain (r : ι → ι → Transfer d) (U : Set Q) (ρ : ι → ℝ) :
    Set (Q × (ι → TR.StripSections d p)) :=
  {z | z.1 ∈ U ∧ ∀ j, readAt r j z ∈ TR.stripDomain U (ρ j)}

/-- The domain is open. -/
theorem isOpen_gluedDomain (hp : 2 < p) (hp' : p ≠ ⊤) (r : ι → ι → Transfer d) {U : Set Q}
    (hU : IsOpen U) (ρ : ι → ℝ) : IsOpen (gluedDomain (p := p) r U ρ) := by
  have h : gluedDomain (p := p) r U ρ =
      Prod.fst ⁻¹' U ∩ ⋂ j, readAt r j ⁻¹' TR.stripDomain U (ρ j) := by
    ext z
    simp [gluedDomain]
  rw [h]
  exact (hU.preimage continuous_fst).inter (isOpen_iInter_of_finite fun j =>
    (TR.isOpen_stripDomain hp hp' hU _).preimage (readAt r j).continuous)

/-- A point with small readings is in the domain. -/
theorem mem_gluedDomain_of_bound {r : ι → ι → Transfer d} {U : Set Q} {ρ : ι → ℝ}
    {z : Q × (ι → TR.StripSections d p)} (hz : z.1 ∈ U) {c : ι → ℝ} (hc : ∀ j, c j < ρ j)
    (h : ∀ j x, ‖CR.rep (combine r p z.2 j) x‖ ≤ c j) : z ∈ gluedDomain r U ρ :=
  ⟨hz, fun j => ⟨hz, c j, hc j, h j⟩⟩

variable [FiniteDimensional ℝ Q] {r G : ι → ι → Transfer d} {a : ι → TR.LeadCoeff d Q}
  {b : ι → TR.ZeroCoeff d Q}
  {U : Set Q} {ρ R : ι → ℝ}

/-- **The glued equation is smooth.** -/
theorem contDiffOn_gluedMap (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) :
    ContDiffOn ℝ ∞ (gluedMap (p := p) r G a b) (gluedDomain r U ρ) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  refine (combineValue G p).contDiff.comp_contDiffOn (contDiffOn_pi.2 fun j => ?_)
  have hr : ContDiff ℝ ∞ (readAt (p := p) (Q := Q) r j) :=
    ContinuousLinearMap.contDiff (E := Q × (ι → TR.StripSections d p))
      (F := Q × TR.StripSections d p) _
  exact ((h j).contDiffOn_stripMap hp hp').comp hr.contDiffOn fun z hz => hz.2 j

/-- The derivative of the glued equation is glued from those of the strips. -/
theorem fderiv_gluedMap (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    {z : Q × (ι → TR.StripSections d p)} (hz : z ∈ gluedDomain r U ρ)
    (w : Q × (ι → TR.StripSections d p)) :
    fderiv ℝ (gluedMap r G a b) z w =
      combineValue G p fun j => fderiv ℝ (TR.stripMap (a j) (b j)) (readAt r j z)
        (readAt r j w) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have hr : ∀ j, HasFDerivAt (readAt (p := p) (Q := Q) r j) (readAt r j) z := fun j =>
    ContinuousLinearMap.hasFDerivAt (E := Q × (ι → TR.StripSections d p))
      (F := Q × TR.StripSections d p) _
  have hj : ∀ j, HasFDerivAt (fun z : Q × (ι → TR.StripSections d p) =>
      TR.stripMap (a j) (b j) (readAt r j z))
      ((fderiv ℝ (TR.stripMap (a j) (b j)) (readAt r j z)).comp (readAt r j)) z := fun j =>
    ((((h j).contDiffOn_stripMap hp hp').contDiffAt
      ((TR.isOpen_stripDomain hp hp' hU _).mem_nhds (hz.2 j))).differentiableAt
        (by simp)).hasFDerivAt.comp z (hr j)
  have h := ((combineValue G p).hasFDerivAt.comp z (hasFDerivAt_pi.2 hj)).fderiv
  exact congrArg (fun T : _ →L[ℝ] _ => T w) h

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
/-- A system that absorbs `G` has the glued equations as values. -/
theorem combineValue_mem_values (hp' : p ≠ ⊤) {S' : GluingSystem ι d}
    (hG : IsProduct S'.glue G G) (η : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) :
    combineValue G p η ∈ S'.values p :=
  (S'.mem_values_iff hp').2 (congrArg
    (fun f : (ι → Lp (Fin d → ℂ) p (volume.restrict strip)) →L[ℝ]
      (ι → Lp (Fin d → ℂ) p (volume.restrict strip)) => f η)
    (combineValue_comp_combineValue hp' hG))

omit [FiniteDimensional ℝ Q] in
/-- The glued equation lands in the values of a system that absorbs `G`. -/
theorem gluedMap_mem_values (hp' : p ≠ ⊤) {S' : GluingSystem ι d} (hG : IsProduct S'.glue G G)
    (z : Q × (ι → TR.StripSections d p)) : gluedMap r G a b z ∈ S'.values p :=
  combineValue_mem_values hp' hG _

/-- **The linearisation.**  If on each strip the derivative in the section is the operator with
coefficients `J`, `A`, the derivative of the glued equation in the family is glued from these
operators. -/
theorem fderiv_gluedMap_apply (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    {z : Q × (ι → TR.StripSections d p)} (hz : z ∈ gluedDomain r U ρ)
    {J A : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hD : ∀ j, (fderiv ℝ (TR.stripMap (a j) (b j)) (readAt r j z)).comp
      (ContinuousLinearMap.inr ℝ Q (TR.StripSections d p)) = chartOperator p (J j) (A j))
    (η : ι → TR.StripSections d p) :
    fderiv ℝ (gluedMap r G a b) z (0, η) =
      combineValue G p fun j => chartOperator p (J j) (A j) (combine r p η j) := by
  rw [fderiv_gluedMap hp hp' h hU hz]
  refine congrArg _ (funext fun j => ?_)
  rw [← hD j]
  rfl

end BorderedFloer.Strips
