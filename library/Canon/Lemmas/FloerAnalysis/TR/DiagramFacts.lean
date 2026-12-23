/-
Elementary facts on the discs of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.CPT.CloseArcs
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Discs of a pointed diagram

The class of a Whitney disc is locally constant for uniform convergence and being non-constant is
open; every class has one Maslov index; a non-constant disc leaves each end point in the open
strip, and every disc leaves the closure of the set `V` of the data there, as its edges lie in
the tori.

## Main results

* `FloerAnalysis.TR.eventually_class_eq`, `FloerAnalysis.TR.eventually_exists_ne`.
* `FloerAnalysis.TR.mem_moduliSpace_iff_isDisc`.
* `FloerAnalysis.TR.existsUnique_isMaslovIndex`, `FloerAnalysis.TR.finite_inter_tori`.
* `FloerAnalysis.TR.exists_mem_openStrip_ne`, `FloerAnalysis.TR.exists_mem_openStrip_off`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

section General

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- Being non-constant is open for uniform convergence. -/
theorem eventually_exists_ne [T2Space X] {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : ∃ z z', u z ≠ u z') : ∀ᶠ v in 𝓝 u, ∃ z z', v z ≠ v z' := by
  obtain ⟨z, z', h⟩ := hu
  have hc : Continuous fun v : C(closedBall (0 : ℂ) 1, X) => (v z, v z') :=
    (continuous_eval_const z).prodMk (continuous_eval_const z')
  exact (hc.continuousAt.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds h)).mono
    fun v hv => ⟨z, z', hv⟩

/-- The closed strip is the closure of the open one. -/
theorem closure_openStrip : closure openStrip = Icc (0 : ℝ) 1 ×ˢ univ := by
  rw [openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]

/-- A map of the disc that is one point in the open strip is constant. -/
theorem eq_const_of_eqOn_openStrip [T2Space X] {u : C(closedBall (0 : ℂ) 1, X)}
    (h : ∀ p ∈ openStrip, stripForm u p = x) (z : closedBall (0 : ℂ) 1) : u z = x := by
  have hs : EqOn (stripForm u) (fun _ => x) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    EqOn.of_subset_closure h (StripDisc.continuousOn_stripForm u) continuousOn_const
      (closure_openStrip ▸ subset_closure) closure_openStrip.ge
  refine congrFun (StripPath.denseRange_stripPoint.equalizer u.continuous
    (continuous_const (y := x)) (funext fun q => ?_)) z
  exact (StripPath.stripArc_eq_stripForm u q.1 q.2).trans (hs ⟨q.2.2, mem_univ _⟩)

/-- A non-constant map of the disc leaves every point in the open strip. -/
theorem exists_mem_openStrip_ne [T2Space X] {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : ∃ z z', u z ≠ u z') (a : X) : ∃ p ∈ openStrip, stripForm u p ≠ a := by
  by_contra! h
  obtain ⟨z, z', hne⟩ := hu
  exact hne ((eq_const_of_eqOn_openStrip h z).trans (eq_const_of_eqOn_openStrip h z').symm)

/-- A Whitney disc leaves in the open strip every closed set that misses the set of an edge. -/
theorem exists_mem_openStrip_notMem {Tα Tβ C : Set X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) (hC : IsClosed C) (hdis : Disjoint C Tβ) :
    ∃ p ∈ openStrip, stripForm u p ∉ C := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have hnot : stripForm u (0, 0) ∈ Cᶜ :=
    fun h => disjoint_left.1 hdis h (StripDisc.stripForm_mem_of_zero hu 0)
  have hev : ∀ᶠ p in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] ((0 : ℝ), (0 : ℝ)), stripForm u p ∈ Cᶜ :=
    (StripDisc.continuousOn_stripForm u _ h0) (hC.isOpen_compl.mem_nhds hnot)
  obtain ⟨U, hU, hU0, hUs⟩ := mem_nhdsWithin.1 hev
  obtain ⟨p, hpU, hp⟩ := mem_closure_iff.1 (closure_openStrip.ge h0) U hU hU0
  exact ⟨p, hp, hUs ⟨hpU, closure_openStrip ▸ subset_closure hp⟩⟩

end General

variable {D : PointedDiagram}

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

/-- A Whitney disc leaves the closure of the set `V` of the data in the open strip. -/
theorem exists_mem_openStrip_off (A : AnalyticData D) {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 u) :
    ∃ p ∈ openStrip, stripForm u p ∉ closure A.nearDiagonal :=
  exists_mem_openStrip_notMem hu isClosed_closure (A.disjoint_closure.mono_right subset_union_right)

end FloerAnalysis.TR
