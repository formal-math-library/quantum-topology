/-
The invariance theorem for the type D structure from that for the type A module.
-/
import Canon.BorderedFloer.Invariants.Proofs.Reduction
import Canon.Lemmas.FloerTheory.BorderedTwist.Generic

/-!
# The type D invariance theorem from the type A invariance theorem

A generic set of structures for the type A modules, cut down to the structures whose counted
sequences of single chords are paths of steps, is a generic set for the type D structures: there the
structure exists as the twist of the module, and equivalent modules give equivalent structures.

## Main results

* `FloerTheory.BorderedInvariance.typeD_invariant_of_typeA`: the clauses of the type D theorem from
  those of the type A theorem.
-/

open scoped Manifold ContDiff

universe u v

namespace FloerTheory.BorderedInvariance

open BorderedFloer BorderedFloer.AnalyticBorderedDiagram BorderedTwist

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- **The clauses of the type D theorem from those of the type A theorem.** If each diagram has a
generic set of structures at which the type A module exists and is, up to homotopy equivalence, an
invariant of the bordered manifold, then it has one for the type D structure. -/
theorem typeD_invariant_of_typeA
    (hA : (∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
        (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y), IsBorderedManifold Z o φ →
        ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsProvinciallyAdmissible) ∧
      ∃ generic : ∀ H : AnalyticBorderedDiagram Z,
          Set (ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a),
        (∀ H : AnalyticBorderedDiagram Z, H.HoldsForGenericStructure
          fun (J : ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a) =>
            J ∈ generic H) ∧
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
              H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M') :
    (∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
        (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y), IsBorderedManifold Z o φ →
        ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsProvinciallyAdmissible) ∧
      ∃ generic : ∀ H : AnalyticBorderedDiagram Z,
          Set (ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a),
        (∀ H : AnalyticBorderedDiagram Z, H.HoldsForGenericStructure
          fun (J : ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a) =>
            J ∈ generic H) ∧
        (∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
            [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
            (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
            (H : AnalyticBorderedDiagram Z), H.Represents o φ → H.IsProvinciallyAdmissible →
            ∀ J ∈ generic H, ∃ N : TypeDStructure (borderedDGA Z.reverse), H.IsTypeDStructure J N) ∧
        ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
          [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
          (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) {Y' : Type v}
          [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
          [IsManifold (𝓡∂ 3) ∞ Y'] (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y'),
          IsBorderedEquivalent o φ o' φ' →
          ∀ H H' : AnalyticBorderedDiagram Z, H.Represents o φ → H.IsProvinciallyAdmissible →
            H'.Represents o' φ' → H'.IsProvinciallyAdmissible →
            ∀ J ∈ generic H, ∀ J' ∈ generic H',
            ∀ N N' : TypeDStructure (borderedDGA Z.reverse), H.IsTypeDStructure J N →
              H'.IsTypeDStructure J' N' → N.IsHomotopyEquivalent N' := by
  obtain ⟨hex, gen, hgen, hmod, hinv⟩ := hA
  refine ⟨@hex, fun H => {J | J ∈ gen H ∧ CountsStepwise H J}, fun H => ?_,
    fun o φ H hH hp J hJ => ?_, ?_⟩
  · exact holdsForGenericStructure_and H (hgen H) holdsForGenericStructure_countsStepwise
  · obtain ⟨M, hM⟩ := hmod o φ H hH hp J hJ.1
    have := hM.fintype
    exact ⟨_, isTypeDStructure_module hJ.2 hM⟩
  · intro Y _ _ _ _ o φ Y' _ _ _ _ o' φ' e H H' hH hp hH' hp' J hJ J' hJ' N N' hN hN'
    obtain ⟨M, hM⟩ := hmod o φ H hH hp J hJ.1
    have e' := Bordered.isBorderedEquivalent_symm e hH.1 hH'.1
    obtain ⟨M', hM'⟩ := hmod o φ H' (hH'.of_isBorderedEquivalent e' hH.1) hp' J' hJ'.1
    exact isHomotopyEquivalent_typeD hJ.2 hJ'.2 hM hM'
      (hinv o φ o' φ' e H H' hH hp hH' hp' J hJ.1 J' hJ'.1 M M' hM hM') hN hN'

end FloerTheory.BorderedInvariance
