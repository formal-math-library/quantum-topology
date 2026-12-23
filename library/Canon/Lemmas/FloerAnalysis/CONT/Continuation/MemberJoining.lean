/-
Tamed joinings whose paths have straightenings along the two tori.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRep
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ReframePotential

/-!
# Straight tamed joinings

A tamed joining whose paths have straightenings along the two tori gives in every chart family
along a disk coefficients of the strip equation, for each time and for the family.  So it has at
every decaying section a representative over the class of the disk, and its operator there is the
derivative of the equation.  Moving such a joining in time keeps it one.

## Main definitions

* `FloerAnalysis.Continuation.IsStraightJoining Tα Tβ K T`: the joinings.

## Main results

* `FloerAnalysis.Continuation.IsStraightJoining.isStripCoeff`: the coefficients of the family.
* `FloerAnalysis.Continuation.IsStraightJoining.moved`: motion in time.
* `FloerAnalysis.Continuation.IsStraightJoining.isOver`: the representative lies over the class.
* `FloerAnalysis.Continuation.IsStraightJoining.fderiv_eq`: the linearised equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A tamed joining each of whose paths has straightenings at the points of the two tori. -/
structure IsStraightJoining (Tα Tβ : Set X) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (T : ℝ) : Prop extends Orientation.IsTamedJoining Tα Tβ K T where
  /-- Straightenings along the first torus. -/
  straightα : ∀ t, ∀ z ∈ Tα, ∃ G,
    TorusChart.IsStraightening (K t) z Tα (TorusChart.coordIm d) G
  /-- Straightenings along the second torus. -/
  straightβ : ∀ t, ∀ z ∈ Tβ, ∃ G,
    TorusChart.IsStraightening (K t) z Tβ (TorusChart.coordIm d) G

namespace IsStraightJoining

variable {Tα Tβ : Set X} {x y : X} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The coefficients of each path in a chart family. -/
theorem isStripCoeff_time (hK : IsStraightJoining Tα Tβ K T)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (t : ℝ) :
    IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => K t) (chartZero Φ fun _ => K t) :=
  isStripCoeff_chart hc isOpen_univ (fun _ : EuclideanSpace ℝ (Fin 0) => K t)
    (fun _ _ => (hK.tamed t).1)
    (fun z => (PathCoefficients.contDiffOn_coefficients (hK.tamed t).1.2 z).comp contDiff_snd.contDiffOn
      fun _ hb => hb.2)
    (fun _ _ => hK.straightβ t) fun _ _ => hK.straightα t

/-- The coefficients of the family in a chart family. -/
theorem isStripCoeff (hK : IsStraightJoining Tα Tβ K T)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) :
    IsStripCoeff univ ρ (max (R + 1) T) (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) :=
  isStripCoeff_family hc isOpen_univ (fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (fun _ _ t => (hK.tamed t).1)
    (fun z => (hK.contDiffOn z).comp
      (f := fun b : (EuclideanSpace ℝ (Fin 0) × ℝ) × (ℝ × (Fin d → ℂ)) => (b.1.2, b.2))
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hb => ⟨mem_univ _, hb.2⟩)
    (fun _ _ t ht => hK.eq_top t ht) (fun _ _ t ht => hK.eq_bot t ht)
    (fun _ _ t => hK.straightβ t) fun _ _ t => hK.straightα t

/-- Motion in time keeps a straight joining. -/
theorem moved (hK : IsStraightJoining Tα Tβ K T) (c : ℝ) :
    IsStraightJoining Tα Tβ (fun t => K (t + c)) (T + |c|) := by
  have h := hK.toIsTamedJoining.shift (-c)
  simp only [sub_neg_eq_add, abs_neg] at h
  exact ⟨h, fun t => hK.straightα _, fun t => hK.straightβ _⟩

/-- A path with straightenings, constant in time. -/
theorem of_path {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hK : IsStraightJoining Tα Tβ K T) (h : ∃ t, K t = J) (S : ℝ) :
    IsStraightJoining Tα Tβ (fun _ => J) S := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨(hK.tamed t).isTamedJoining S, fun _ => hK.straightα t, fun _ => hK.straightβ t⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The representative of a decaying section lies over the class of its disk. -/
theorem isOver (hK : IsStraightJoining Tα Tβ K T) (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : IsDecayingSection ρ f) {u : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tα Tβ x y u)
    (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, f q)) :
    (memberRep Φ K f).IsOver (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα Tβ x y) :=
  isOver_memberRep hK.toIsTamedJoining hc (hK.isStripCoeff hc) (hK.isStripCoeff_time hc) hf hw hu

/-- The derivative of the equation at a decaying section. -/
theorem fderiv_eq (hK : IsStraightJoining Tα Tβ K T) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {u : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tα Tβ x y u) {ξ : StripSections d p}
    (hf : IsDecayingSection ρ (CR.rep ξ))
    (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep ξ q)) :
    fderiv ℝ (equation (p := p) Φ K) ξ =
      TR.linOperator (Orientation.familyLead (memberRep Φ K (CR.rep ξ)) K)
        (memberRep Φ K (CR.rep ξ)).potential :=
  fderiv_equation_eq_linOperator hp hp' hK.toIsTamedJoining hc (hK.isStripCoeff hc)
    (hK.isStripCoeff_time hc) hw hf hu

end IsStraightJoining

end FloerAnalysis.Continuation
