/-
The glued equation between the sections and the values of two systems.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Map

/-!
# The equation on the sections of a system

Restricted to linear parameters and to the sections of a system, with values in a system that
absorbs the gluing, the glued equation is a map of Banach spaces, smooth where the readings are
small.

## Main definitions

* `BorderedFloer.Strips.sectionIncl`: the inclusion of parameters and sections.
* `BorderedFloer.Strips.sectionMap`: the equation.
* `BorderedFloer.Strips.sectionDeriv`: its derivative.

## Main results

* `BorderedFloer.Strips.contDiffOn_sectionMap`: smoothness.
* `BorderedFloer.Strips.hasFDerivAt_sectionMap`: the derivative is the restricted one.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

open Linear

variable {ι : Type*} [Fintype ι] {d : ℕ} {Q Q' : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Parameters through `ℓ` and sections of a system, as parameters and families. -/
def sectionIncl (S : GluingSystem ι d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ℓ : Q' →L[ℝ] Q) :
    Q' × S.sections p →L[ℝ] Q × (ι → TR.StripSections d p) :=
  ℓ.prodMap (S.sections p).subtypeL

/-- The values of the inclusion. -/
theorem sectionIncl_apply (S : GluingSystem ι d) (ℓ : Q' →L[ℝ] Q) (w : Q' × S.sections p) :
    sectionIncl S p ℓ w = (ℓ w.1, (w.2 : ι → TR.StripSections d p)) := rfl

variable (hp' : p ≠ ⊤) (S : GluingSystem ι d) {S' : GluingSystem ι d}
  (r : ι → ι → Transfer d) {G : ι → ι → Transfer d} (hG : IsProduct S'.glue G G)
  (a : ι → TR.LeadCoeff d Q) (b : ι → TR.ZeroCoeff d Q) (ℓ : Q' →L[ℝ] Q)

/-- The equation on parameters and sections, with values in the system that absorbs `G`. -/
def sectionMap (w : Q' × S.sections p) : S'.values p :=
  ⟨gluedMap r G a b (sectionIncl S p ℓ w), gluedMap_mem_values hp' hG _⟩

/-- The matrix `G` as an operator to the values of the system that absorbs it. -/
def gluingValue : (ι → Lp (Fin d → ℂ) p (volume.restrict strip)) →L[ℝ] S'.values p :=
  (combineValue G p).codRestrict _ (combineValue_mem_values hp' hG)

variable [FiniteDimensional ℝ Q] {U : Set Q} {ρ R : ι → ℝ}

/-- The derivative of the equation: that of the glued equation between the two spaces. -/
def sectionDeriv (w : Q' × S.sections p) : Q' × S.sections p →L[ℝ] S'.values p :=
  (gluingValue hp' hG).comp ((ContinuousLinearMap.pi fun j =>
    (fderiv ℝ (TR.stripMap (a j) (b j)) (readAt r j (sectionIncl S p ℓ w))).comp (readAt r j)).comp
      (sectionIncl S p ℓ))

variable {hp' S r hG a b ℓ}

omit [FiniteDimensional ℝ Q] in
/-- The equation is the gluing of those of the strips. -/
theorem sectionMap_eq :
    sectionMap hp' S r hG a b ℓ = gluingValue hp' hG ∘
      fun w => fun j => TR.stripMap (a j) (b j) (readAt r j (sectionIncl S p ℓ w)) :=
  rfl

/-- **The equation is smooth.** -/
theorem contDiffOn_sectionMap (hp : 2 < p)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) :
    ContDiffOn ℝ ∞ (sectionMap hp' S r hG a b ℓ) (sectionIncl S p ℓ ⁻¹' gluedDomain r U ρ) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  rw [sectionMap_eq]
  refine (gluingValue hp' hG).contDiff.comp_contDiffOn (contDiffOn_pi.2 fun j => ?_)
  exact ((h j).contDiffOn_stripMap hp hp').comp
    (((readAt r j).comp (sectionIncl S p ℓ)).contDiff.contDiffOn) fun w hw => hw.2 j

/-- **The derivative of the equation** is the restriction of that of the glued equation. -/
theorem hasFDerivAt_sectionMap (hp : 2 < p)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    {w : Q' × S.sections p} (hw : sectionIncl S p ℓ w ∈ gluedDomain r U ρ) :
    HasFDerivAt (sectionMap hp' S r hG a b ℓ) (sectionDeriv hp' S r hG a b ℓ w) w := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have hj : ∀ j, HasFDerivAt
      (fun w : Q' × S.sections p => TR.stripMap (a j) (b j) (readAt r j (sectionIncl S p ℓ w)))
      ((fderiv ℝ (TR.stripMap (a j) (b j)) (readAt r j (sectionIncl S p ℓ w))).comp
        ((readAt r j).comp (sectionIncl S p ℓ))) w := fun j => by
    have h1 : HasFDerivAt (TR.stripMap (p := p) (a j) (b j))
        (fderiv ℝ (TR.stripMap (a j) (b j)) (readAt r j (sectionIncl S p ℓ w)))
        (readAt r j (sectionIncl S p ℓ w)) :=
      ((((h j).contDiffOn_stripMap hp hp').contDiffAt
        ((TR.isOpen_stripDomain hp hp' hU _).mem_nhds (hw.2 j))).differentiableAt
          (by simp)).hasFDerivAt
    exact HasFDerivAt.comp (g := TR.stripMap (a j) (b j)) w h1
      ((readAt r j).comp (sectionIncl S p ℓ)).hasFDerivAt
  rw [sectionMap_eq]
  exact (gluingValue hp' hG).hasFDerivAt.comp w (hasFDerivAt_pi.2 hj)

/-- Seen in the families, the derivative is that of the glued equation. -/
theorem coe_sectionDeriv (hp : 2 < p)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    {w : Q' × S.sections p} (hw : sectionIncl S p ℓ w ∈ gluedDomain r U ρ)
    (η : Q' × S.sections p) :
    (sectionDeriv hp' S r hG a b ℓ w η : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (gluedMap r G a b) (sectionIncl S p ℓ w) (sectionIncl S p ℓ η) := by
  rw [fderiv_gluedMap hp hp' h hU hw]
  rfl

end BorderedFloer.Strips
