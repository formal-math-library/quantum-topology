/-
Chains of moves between filtered admissible diagrams give equivalent hat complexes.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.BP.Rigid
import Mathlib.Logic.Relation

/-!
# Chains of moves

The invariance theorems of Heegaard Floer theory say that one move between admissible diagrams
gives equivalent hat complexes for generic paths.  Here they are composed: along a finite chain
of moves through admissible diagrams, each filtered by its further points, the first and the last
diagram have equivalent hat complexes.  The invariance theorems enter as hypotheses.

## Main results

* `FloerAnalysis.BP.areEquivalentForAllData_of_joined`: the composite of a chain.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- A pointed diagram with a finite set of further points. -/
abbrev MarkedDiagram := Σ D : PointedDiagram, Finset D.Surface

/-- The diagram is admissible and its further points filter its hat complex. -/
def IsFiltered (P : MarkedDiagram) : Prop :=
  P.1.IsAdmissible ∧ P.1.VanishesOnPeriodic P.2

/-- A rigid diagram is admissible and filtered. -/
theorem IsRigid.isFiltered {D : PointedDiagram} {z : Finset D.Surface} (h : IsRigid D z) :
    IsFiltered ⟨D, z⟩ :=
  ⟨h.isAdmissible, h.vanishes⟩

/-- The hat complexes are equivalent for all data on the two diagrams and generic paths. -/
def AreEquivalentForAllData (P Q : MarkedDiagram) : Prop :=
  ∀ (data : AnalyticData P.1) (data' : AnalyticData Q.1),
    AreHatEquivalentForGenericPaths data P.2 data' Q.2

/-- The hypotheses on single moves: invariance under isotopies, handleslides, stabilisations
and diffeomorphisms, existence of data, and two generic sets of paths meet. -/
structure MoveInputs : Prop where
  /-- Invariance under isotopies. -/
  isotopy : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
    D'.IsAdmissible → D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
    AreEquivalentForAllData ⟨D, z⟩ ⟨D', z'⟩
  /-- Invariance under handleslides. -/
  handleslide : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
    D'.IsAdmissible → D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface) →
    AreEquivalentForAllData ⟨D, z⟩ ⟨D', z'⟩
  /-- Invariance under stabilisations. -/
  stabilisation : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
    D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface) →
    AreEquivalentForAllData ⟨D, z⟩ ⟨D', z'⟩
  /-- Invariance under diffeomorphisms, of which change of data is a case. -/
  diffeomorphism : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (z : Finset D.Surface),
    D.IsPointedDiffeomorphism D' e → D.IsAdmissible →
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
    AreEquivalentForAllData ⟨D, z⟩ ⟨D', z.map e.toEquiv.toEmbedding⟩
  /-- Data exist. -/
  nonempty_data : ∀ D : PointedDiagram, Nonempty (AnalyticData D)
  /-- Two generic sets of paths meet. -/
  meet : ∀ (D : PointedDiagram) (A : AnalyticData D) Q₁ Q₂,
    A.HoldsForGenericPath Q₁ → A.HoldsForGenericPath Q₂ → ∃ I, Q₁ I ∧ Q₂ I

/-- One move to a filtered admissible diagram. -/
def FilteredStep (P Q : MarkedDiagram) : Prop :=
  PointedDiagram.IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) ∧ IsFiltered Q

/-- The points of a filtered diagram avoid every circle. -/
theorem IsFiltered.notMem_range {P : MarkedDiagram} (h : IsFiltered P) :
    ∀ p ∈ P.2, ∀ i, p ∉ range (P.1.lower i) ∪ range (P.1.upper i) := fun _ hp i hi =>
  notMem_circleSet_of_vanishesOnPeriodic h.2 hp
    (hi.imp (fun hl => mem_iUnion.2 ⟨i, hl⟩) fun hu => mem_iUnion.2 ⟨i, hu⟩)

/-- The identity is a diffeomorphism of pointed diagrams. -/
theorem isPointedDiffeomorphism_refl (D : PointedDiagram) :
    D.IsPointedDiffeomorphism D (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) := by
  refine ⟨fun x _ => ?_, by simp [Function.comp_def], by simp [Function.comp_def], by simp⟩
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)) x =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := by
    rw [Diffeomorph.coe_refl]; exact mfderiv_id
  rw [h]
  change 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  rw [LinearMap.det_id]
  exact one_pos

/-- A filtered diagram is equivalent to itself for any two data. -/
theorem areEquivalentForAllData_refl (I : MoveInputs) {P : MarkedDiagram} (h : IsFiltered P) :
    AreEquivalentForAllData P P := by
  have := I.diffeomorphism P.1 P.1 (Diffeomorph.refl 𝓘(ℝ, ℂ) P.1.Surface ∞) P.2
    (isPointedDiffeomorphism_refl P.1) h.1
    fun p hp i => not_or.1 (h.notMem_range p hp i)
  have hz : P.2.map (Diffeomorph.refl 𝓘(ℝ, ℂ) P.1.Surface ∞).toEquiv.toEmbedding = P.2 := by
    ext; simp
  rwa [hz] at this

/-- One move between filtered admissible diagrams gives equivalent hat complexes. -/
theorem areEquivalentForAllData_of_isMove (I : MoveInputs) {P Q : MarkedDiagram}
    (hP : IsFiltered P) (hQ : IsFiltered Q)
    (h : PointedDiagram.IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    AreEquivalentForAllData P Q := by
  rcases h with ⟨e, he, hz⟩ | h | h | h | h
  · have := I.diffeomorphism P.1 Q.1 e P.2 he hP.1 fun p hp i => not_or.1 (hP.notMem_range p hp i)
    have hz' : P.2.map e.toEquiv.toEmbedding = Q.2 := Finset.coe_injective (by
      rw [Finset.coe_map]; exact hz)
    rwa [hz'] at this
  · exact I.isotopy _ _ _ _ hP.notMem_range hP.1 hQ.1 h
  · exact I.handleslide _ _ _ _ hP.notMem_range hP.1 hQ.1 h
  · exact I.stabilisation _ _ _ _ hP.notMem_range hP.1 h
  · exact fun data data' => (I.stabilisation _ _ _ _ hQ.notMem_range hQ.1 h data' data).symm

/-- Equivalence for all data is transitive. -/
theorem AreEquivalentForAllData.trans (I : MoveInputs) {P Q R : MarkedDiagram}
    (h : AreEquivalentForAllData P Q) (h' : AreEquivalentForAllData Q R) :
    AreEquivalentForAllData P R := fun data data'' => by
  obtain ⟨data'⟩ := I.nonempty_data Q.1
  exact (h data data').trans (h' data' data'') (I.meet Q.1 data')

/-- Along a chain of moves through filtered admissible diagrams the hat complexes are
equivalent. -/
theorem areEquivalentForAllData_of_joined (I : MoveInputs) {P Q : MarkedDiagram}
    (hP : IsFiltered P) (h : Relation.ReflTransGen FilteredStep P Q) :
    IsFiltered Q ∧ AreEquivalentForAllData P Q := by
  induction h with
  | refl => exact ⟨hP, areEquivalentForAllData_refl I hP⟩
  | tail _ hstep ih =>
    exact ⟨hstep.2, ih.2.trans I (areEquivalentForAllData_of_isMove I ih.1 hstep.2 hstep.1)⟩

end FloerAnalysis.BP

end
