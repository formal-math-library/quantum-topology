/-
The invariance statements of the bordered invariants from invariance along one manifold.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.GenericEnds
import Canon.Lemmas.BorderedFloer.CountModule.EndsFromModuli
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Existence
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.BoxTensor.Representatives
import Canon.Lemmas.BorderedFloer.Transport.Proofs.Equivalence

/-!
# One generic set for each diagram

The statements of invariance ask for one generic set of structures on each diagram, chosen before
the other diagram.  The set taken here consists of the structures whose module exists and is
equivalent to the module of a generic structure of the same diagram.  It is generic as soon as the
modules of any two diagrams of one manifold are equivalent for generic structures, and then any
two of its members give equivalent modules.  So the statement on the type A module follows from
`BorderedFloer.TypeAInvariant`, with its other clauses proved outright.

## Main results

* `FloerTheory.Bordered.holdsForGenericStructure_typeA`: the module exists for generic structures.
* `FloerTheory.Bordered.exists_genericSets_typeA`: the type A statement from invariance.
-/

open scoped Manifold ContDiff
open BorderedFloer BorderedFloer.AnalyticBorderedDiagram Set

universe u v

noncomputable section

namespace FloerTheory.Bordered

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- An admissible diagram is provincially admissible. -/
theorem isProvinciallyAdmissible_of_isAdmissible {H : AnalyticBorderedDiagram Z}
    (h : H.IsAdmissible) : H.IsProvinciallyAdmissible :=
  fun n hn _ hpos => h n hn hpos

/-- On a provincially admissible diagram the counts of a generic structure form a type A
module. -/
theorem holdsForGenericStructure_typeA (H : AnalyticBorderedDiagram Z)
    (hadm : H.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M :=
  holdsForGenericStructure_isTypeAModule hadm (Strips.finite_images_and_even_ends H hadm)

/-- Equivalence of bordered manifolds is symmetric. -/
theorem isBorderedEquivalent_symm {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} {Y' : Type*} [TopologicalSpace Y']
    [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y'] [IsManifold (𝓡∂ 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : Z.Surface → Y'}
    (e : IsBorderedEquivalent o φ o' φ') (hY : IsBorderedManifold Z o φ)
    (hY' : IsBorderedManifold Z o' φ') : IsBorderedEquivalent o' φ' o φ := by
  obtain ⟨h, hp, hh⟩ := e
  refine ⟨h.symm, hp.symm_of_isInteriorPoint fun y hy => ?_,
    fun x => by rw [← hh x, h.symm_apply_apply]⟩
  by_contra hb
  rw [← (𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint] at hb
  obtain ⟨x, hx⟩ : h.symm y ∈ Set.range φ := hY.isEmbedding_boundary.2 ▸ hb
  have hy' : y = φ' x := by rw [← hh x, hx, h.apply_symm_apply]
  exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint y).1
    (hY'.isEmbedding_boundary.2 ▸ ⟨x, hy'.symm⟩ : y ∈ (𝓡∂ 3).boundary Y') hy

/-- Every bordered manifold has a provincially admissible diagram. -/
theorem exists_represents_provinciallyAdmissible {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} (h : IsBorderedManifold Z o φ) :
    ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsProvinciallyAdmissible :=
  let ⟨H, hH, ha⟩ := h.exists_isAdmissible_represents
  ⟨H, hH, isProvinciallyAdmissible_of_isAdmissible ha⟩

/-- If the modules of any two diagrams of each manifold of the universe `u` are equivalent for
generic structures, then each diagram has a generic set of structures, chosen for it alone, whose
members have modules, equivalent for diagrams of equivalent manifolds. -/
theorem exists_genericSets
    (hinv : ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
      [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
      (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
      IsBorderedManifold Z o φ → TypeAInvariant o φ) :
    ∃ generic : ∀ H : AnalyticBorderedDiagram Z, Set H.StructureFamily,
      (∀ H : AnalyticBorderedDiagram Z, H.HoldsForGenericStructure fun J => J ∈ generic H) ∧
      (∀ H : AnalyticBorderedDiagram Z, H.IsProvinciallyAdmissible → ∀ J ∈ generic H,
        ∃ M, H.IsTypeAModule J M) ∧
      ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
        (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) {Y' : Type v}
        [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
        [IsManifold (𝓡∂ 3) ∞ Y'] (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y'),
        IsBorderedEquivalent o φ o' φ' →
        ∀ H H' : AnalyticBorderedDiagram Z, H.Represents o φ → H.IsProvinciallyAdmissible →
          H'.Represents o' φ' → H'.IsProvinciallyAdmissible →
          ∀ J ∈ generic H, ∀ J' ∈ generic H', ∀ M M', H.IsTypeAModule J M →
            H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M' := by
  let IsDiagram : AnalyticBorderedDiagram Z → Prop := fun H =>
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Y) (_ : IsManifold (𝓡∂ 3) ∞ Y)
      (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y), H.Represents o φ
  refine ⟨fun H => {J | H.IsProvinciallyAdmissible →
      (∃ M, H.IsTypeAModule J M) ∧
        (IsDiagram H → H.HoldsForGenericStructure fun J' => ∀ M M', H.IsTypeAModule J M →
          H.IsTypeAModule J' M' → M.IsHomotopyEquivalent M')}, fun H => ?_,
    fun H hH J hJ => (hJ hH).1, ?_⟩
  · by_cases hadm : H.IsProvinciallyAdmissible
    swap
    · exact fun V _ _ _ => ⟨univ, IsGδ.univ, dense_univ, fun J _ h => absurd h hadm⟩
    have hA := holdsForGenericStructure_typeA H hadm
    by_cases hd : IsDiagram H
    · obtain ⟨Y, _, _, _, _, o, φ, hr⟩ := hd
      intro V h₁ h₂ h₃
      obtain ⟨G, hG, hGd, hP⟩ := holdsForGenericStructure_and H hA
        (hinv o φ hr.1 H H hr hadm hr hadm) V h₁ h₂ h₃
      exact ⟨G, hG, hGd, fun J hJ _ => ⟨(hP J hJ).1, fun _ => (hP J hJ).2⟩⟩
    · intro V h₁ h₂ h₃
      obtain ⟨G, hG, hGd, hP⟩ := hA V h₁ h₂ h₃
      exact ⟨G, hG, hGd, fun J hJ _ => ⟨hP J hJ, fun h => absurd h hd⟩⟩
  · intro Y _ _ _ _ o φ Y' _ _ _ _ o' φ' e H H' hr hp hr' hp' J hJ J' hJ' M M' hM hM'
    have hr'' : H'.Represents o φ := hr'.of_isBorderedEquivalent (isBorderedEquivalent_symm e hr.1 hr'.1) hr.1
    obtain ⟨-, -, -, -, K, -, hK, ⟨N, hN⟩, hinvK⟩ := exists_of_holdsForGenericStructure H
      (holdsForGenericStructure_and H ((hJ hp).2 ⟨Y, ‹_›, ‹_›, ‹_›, ‹_›, o, φ, hr⟩)
        (holdsForGenericStructure_and H (holdsForGenericStructure_typeA H hp)
          (hinv o φ hr.1 H H' hr hp hr'' hp')))
    obtain ⟨-, -, -, -, K', -, hK', ⟨N', hN'⟩, he⟩ := exists_of_holdsForGenericStructure H'
      (holdsForGenericStructure_and H' ((hJ' hp').2 ⟨Y, ‹_›, ‹_›, ‹_›, ‹_›, o, φ, hr''⟩)
        (holdsForGenericStructure_and H' (holdsForGenericStructure_typeA H' hp') hinvK))
    exact (hK M N hM hN).trans ((he N N' hN hN').trans (hK' M' N' hM' hN').symm)

/-- **The statement on the type A module from invariance**: existence of diagrams, one generic
set for each, modules for its members and their equivalence follow once the modules of any two
diagrams of one manifold are equivalent for generic structures. -/
theorem exists_genericSets_typeA
    (hinv : ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
      [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
      (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
      IsBorderedManifold Z o φ → TypeAInvariant o φ) :
    (∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
        (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y), IsBorderedManifold Z o φ →
        ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsProvinciallyAdmissible) ∧
      ∃ generic : ∀ H : AnalyticBorderedDiagram Z, Set H.StructureFamily,
        (∀ H : AnalyticBorderedDiagram Z, H.HoldsForGenericStructure fun J => J ∈ generic H) ∧
        (∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
            [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
            (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
            (H : AnalyticBorderedDiagram Z), H.Represents o φ → H.IsProvinciallyAdmissible →
            ∀ J ∈ generic H, ∃ M : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M) ∧
        ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
          [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
          (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) {Y' : Type v}
          [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
          [IsManifold (𝓡∂ 3) ∞ Y'] (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y'),
          IsBorderedEquivalent o φ o' φ' →
          ∀ H H' : AnalyticBorderedDiagram Z, H.Represents o φ → H.IsProvinciallyAdmissible →
            H'.Represents o' φ' → H'.IsProvinciallyAdmissible →
            ∀ J ∈ generic H, ∀ J' ∈ generic H',
            ∀ M M' : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M →
              H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M' := by
  obtain ⟨G, hG, hex, hequiv⟩ := exists_genericSets.{u, v} hinv
  exact ⟨fun o φ h => exists_represents_provinciallyAdmissible h, G, hG,
    fun o φ H _ hp J hJ => hex H hp J hJ, hequiv⟩

end FloerTheory.Bordered

end
