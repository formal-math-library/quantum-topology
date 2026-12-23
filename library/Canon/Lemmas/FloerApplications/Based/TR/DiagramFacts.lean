/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Based.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts

/-!
# Discs of a based diagram

The results of
`Canon.Lemmas.FloerAnalysis.TR.DiagramFacts`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FarFloer.Based.TR

open FloerAnalysis
open FloerAnalysis.TR

variable {D : BasedDiagram}

/-- The class of a Whitney disc is locally constant for uniform convergence. -/
theorem eventually_class_eq {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 u) :
    ∀ᶠ v in 𝓝 u, ∀ hv : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 v,
      (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1) =
        Quot.mk _ ⟨u, hu⟩ := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) := ⟨by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (lowerTorus D) (upperTorus D)) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  exact P.eventually_whitneyClass_eq x.2 y.2 hu

/-- The members of the moduli spaces are the discs in the class. -/
theorem mem_moduliSpace_iff_isDisc {A : AnalyticData D} {J : A.PathsOf} {x y : D.Generator}
    {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} :
    u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (lowerTorus D) (upperTorus D) x.1 y.1 φ ↔
      ∃ h : IsDisc A J x y u, Quot.mk _ ⟨u, h.1⟩ = φ :=
  ⟨fun ⟨_, h, hc, hh⟩ => ⟨⟨h, hh⟩, hc⟩, fun ⟨h, hc⟩ => ⟨J.2.1, h.1, hc, h.2⟩⟩

/-- Every class has one Maslov index. -/
theorem existsUnique_isMaslovIndex {x y : D.Generator}
    (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1) :
    ∃! μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ :=
  DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses φ

/-- The two tori meet in finitely many points. -/
theorem finite_inter_tori : (lowerTorus D ∩ upperTorus D).Finite :=
  finite_coe_iff.1 D.finite_generator

end FarFloer.Based.TR
