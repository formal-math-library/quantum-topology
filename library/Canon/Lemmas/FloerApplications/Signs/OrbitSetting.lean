/-
The setting of the orientation of orbit spaces and the linearisations along sections.
-/
import Canon.Lemmas.FloerApplications.Signs.PointReading
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberJoining
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass

/-!
# The setting of oriented orbit spaces

A path with straightenings along two framed tori, a class of Whitney disks that is locally
constant, and holomorphic disks of the class smooth up to the edges with exponential ends: then a
section of such a disk in a chart family gives a linearisation over the class, whose framings by
two readings are the bijectivity of the derivative of the equation with their evaluations.

## Main definitions

* `FarFloer.Signs.IsOrbitSetting`: the setting.

## Main results

* `FarFloer.Signs.IsOrbitSetting.isOver_chartRep`, `isLinearization_chartRep`: the
  linearisation.
* `FarFloer.Signs.IsOrbitSetting.isFraming_pairBorder_iff`: its framings by two readings.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- The hypotheses for orienting the orbit space of the class `φ`. -/
structure IsOrbitSetting (p : ℝ≥0∞) (F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (T : ℝ) {x y : X}
    (φ : WhitneyClass Tα Tβ x y) : Prop where
  /-- The exponent is above two. -/
  two_lt : 2 < p
  /-- The exponent is finite. -/
  ne_top : p ≠ ⊤
  /-- The framings of the tori extend locally. -/
  extendsLocally : F.ExtendsLocally
  /-- The path, constant in time, is a straight joining. -/
  straight : FloerAnalysis.Continuation.IsStraightJoining Tα Tβ (fun _ => J) T
  /-- The classes of disks are locally constant. -/
  eventually_class : ∀ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyDisk Tα Tβ x y u),
    ∀ᶠ v in 𝓝 u, ∀ hv : IsWhitneyDisk Tα Tβ x y v,
      (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨u, hu⟩
  /-- The disks are smooth up to the edges and have exponential ends. -/
  discs : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ,
    FloerAnalysis.IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u ∧
      FloerAnalysis.HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y

namespace IsOrbitSetting

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)} {ξ : FloerAnalysis.TR.StripSections d p}

omit [Fact (1 ≤ p)] in
/-- The path is a path of almost complex structures. -/
theorem isPath (hS : IsOrbitSetting p F J T φ) : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J :=
  (hS.straight.tamed 0).1

omit [Fact (1 ≤ p)] in
/-- The coefficients of the equation in a chart family. -/
theorem isStripCoeff (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) :
    FloerAnalysis.TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (FloerAnalysis.TR.chartLead Φ fun _ => J) (FloerAnalysis.TR.chartZero Φ fun _ => J) :=
  hS.straight.isStripCoeff_time hc 0

/-- The section of a disk of the class decays. -/
theorem isDecayingSection (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u) :
    FloerAnalysis.Continuation.IsDecayingSection ρ (FloerAnalysis.CR.rep ξ) :=
  FloerAnalysis.Continuation.isDecayingSection_rep hc (hS.discs u hu).1 (hS.discs u hu).2 hξ

/-- The representative of the section of a disk lies over the class. -/
theorem isOver_chartRep (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u) :
    (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).IsOver φ := by
  obtain ⟨-, hw, rfl, -⟩ := id hu
  exact hS.straight.isOver hc (hS.isDecayingSection hc hu hξ) hw hξ.2

/-- The representative of the section of a disk is the linearisation along it. -/
theorem isLinearization_chartRep (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u) :
    (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).IsLinearization J := by
  have hf := (hS.isDecayingSection hc hu hξ).contDiffOn
  have hsmall : ∀ q ∈ strip, ‖FloerAnalysis.CR.rep ξ q‖ < ρ := fun q hq =>
    (hS.isDecayingSection hc hu hξ).norm_lt hq
  refine FloerAnalysis.Transverse.isLinearization_chartRep hc hS.isPath hf hsmall fun q hq => ?_
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  have hn : strip ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hev : FloerAnalysis.stripForm u =ᶠ[𝓝 q] fun q => Φ (q, FloerAnalysis.CR.rep ξ q) :=
    mem_of_superset hn hξ.2
  have hV := FloerAnalysis.Transverse.mk_mem_source hc hqs (hsmall q hqs)
  refine (FloerAnalysis.GLUB.equation_iff_chart_equation (J := J)
    (FloerAnalysis.Transverse.mdifferentiableAt_chart hc hV)
    ((hf.contDiffAt hn).differentiableAt (by simp)) (hc.isInvertible _ hV)).1 ?_
  obtain ⟨-, -, -, hhol⟩ := hu
  have he := FloerAnalysis.GLUB.flat_equation_of_isHolomorphicDisk hS.isPath.1 hhol hq.1
  simp only [FloerAnalysis.GLUB.flatDeriv] at he ⊢
  rw [hev.mfderiv_eq, hev.eq_of_nhds] at he
  exact he

/-- Two readings frame the linearisation exactly when the derivative of the equation completed by
their evaluations is bijective. -/
theorem isFraming_pairBorder_iff [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (hS : IsOrbitSetting p F J T φ) (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u) {a b : PointReading d X} (ha : a.point ∈ strip)
    (hb : b.point ∈ strip) :
    (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a b).IsFraming
        ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
        (stripSections d) (stripTargets d) (stripForms d) ↔
      Function.Bijective fun w : FloerAnalysis.TR.StripSections d p =>
        (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ w,
          ![a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
              (FloerAnalysis.CR.rep w a.point),
            b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
              (FloerAnalysis.CR.rep w b.point)]) := by
  obtain ⟨-, hw, -, -⟩ := id hu
  rw [hS.straight.fderiv_eq hS.two_lt hS.ne_top hc hw (hS.isDecayingSection hc hu hξ) hξ.2]
  exact Signs.isFraming_pairBorder_iff hS.two_lt hS.ne_top hS.extendsLocally
    hS.straight.toIsTamedJoining (hS.isOver_chartRep hc hu hξ) ha hb

end IsOrbitSetting

end FarFloer.Signs
