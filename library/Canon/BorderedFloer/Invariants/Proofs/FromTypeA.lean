/-
The type D and pairing theorems from the invariance of the type A module.
-/
import Canon.BorderedFloer.Invariants.Proofs.Reduction
import Canon.BorderedFloer.Invariants.Proofs.TypeDOfTypeA
import Canon.Lemmas.FloerTheory.BorderedPairing.Proofs.BoundedTypeA
import Canon.Lemmas.FloerTheory.BorderedPairing.Proofs.BoundedTypeD
import Canon.Lemmas.FloerTheory.BorderedPairing.Proofs.ClauseThree
import Canon.Lemmas.FloerTheory.BorderedTwist.Existence

/-!
# The bordered theorems from invariance of the type A module

Generic structures of provincially admissible diagrams have both invariants, and invariance of the
type D structure follows from that of the type A module.  So the type D theorem needs only the
invariance of the type A module, and the pairing theorem only that and admissible nice diagrams.

## Main results

* `FloerTheory.Bordered.typeDInvariant`: invariance of the type D structure.
* `FloerTheory.Bordered.exists_genericSets_typeD`: the type D theorem.
* `FloerTheory.Bordered.pairing_clauses`: the three clauses of the pairing theorem.
-/

open scoped Manifold ContDiff
open BorderedFloer BorderedFloer.AnalyticBorderedDiagram BorderedFloer.Gluing

universe u v

namespace FloerTheory.Bordered

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- Invariance of the type D structure from that of the type A module. -/
theorem typeDInvariant {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} (hinv : TypeAInvariant o φ) :
    TypeDInvariant o φ := fun H H' hH hp hH' hp' =>
  BorderedTwist.typeD_invariance_of_generic
    (BorderedExamples.holdsForGenericStructure_isTypeAModule hp)
    (BorderedExamples.holdsForGenericStructure_isTypeAModule hp') (hinv H H' hH hp hH' hp')

/-- **The statement on the type D structure from invariance of the type A module**: existence of
diagrams, one generic set for each, structures for its members and their equivalence. -/
theorem exists_genericSets_typeD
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
            ∀ J ∈ generic H,
              ∃ N : TypeDStructure (borderedDGA Z.reverse), H.IsTypeDStructure J N) ∧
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
              H'.IsTypeDStructure J' N' → N.IsHomotopyEquivalent N' :=
  BorderedInvariance.typeD_invariant_of_typeA.{u, v} (exists_genericSets_typeA.{u, v} hinv)

variable {W : PointedMatchedCircle k} {Y₁ : Type*} [TopologicalSpace Y₁] [T2Space Y₁]
  [ChartedSpace (EuclideanHalfSpace 3) Y₁] [IsManifold (𝓡∂ 3) ∞ Y₁]
  {o₁ : Manifold.Orientation (𝓡∂ 3) Y₁} {φ₁ : W.reverse.Surface → Y₁} {Y₂ : Type*}
  [TopologicalSpace Y₂] [T2Space Y₂] [ChartedSpace (EuclideanHalfSpace 3) Y₂]
  [IsManifold (𝓡∂ 3) ∞ Y₂] {o₂ : Manifold.Orientation (𝓡∂ 3) Y₂} {φ₂ : W.Surface → Y₂}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {j₁ : Y₁ → Y} {j₂ : Y₂ → Y}

/-- **The clauses of the pairing theorem** from invariance of the type A modules and admissible
nice diagrams of the two manifolds. -/
theorem pairing_clauses (hj : IsBorderedGluing o₁ φ₁ o₂ φ₂ oY j₁ j₂)
    (hinv₁ : TypeAInvariant o₁ φ₁) (hinv₂ : TypeAInvariant o₂ φ₂)
    (hnice₁ : ∃ H : AnalyticBorderedDiagram W.reverse,
      H.Represents o₁ φ₁ ∧ H.IsAdmissible ∧ IsNiceBordered H ∧ 1 ≤ H.genus)
    (hnice₂ : ∃ H : AnalyticBorderedDiagram W,
      H.Represents o₂ φ₂ ∧ H.IsAdmissible ∧ IsNiceBordered H ∧ 1 ≤ H.genus) :
    (∃ H : AnalyticBorderedDiagram W.reverse, H.Represents o₁ φ₁ ∧ H.IsAdmissible ∧
        H.HoldsForGenericStructure fun J =>
          ∃ M : AInfinityModule (borderedDGA W.reverse), H.IsTypeAModule J M ∧ M.IsBounded) ∧
      (∃ H : AnalyticBorderedDiagram W, H.Represents o₂ φ₂ ∧ H.IsAdmissible ∧
        H.HoldsForGenericStructure fun J =>
          ∃ N : TypeDStructure (borderedDGA W.reverse), H.IsTypeDStructure J N ∧ N.IsBounded) ∧
      ∀ (M : AInfinityModule (borderedDGA W.reverse))
        (N : TypeDStructure (borderedDGA W.reverse)),
        IsTypeARepresentative o₁ φ₁ M → IsTypeDRepresentative o₂ φ₂ N →
        M.IsBounded ∨ N.IsBounded →
        ∀ D : HeegaardFloer.AnalyticDiagram oY, D.IsAdmissible →
          D.HoldsForGenericPath fun J =>
            IsChainHomotopyEquivalent (D.hatBoundaryMap J) (boxDifferential M N) :=
  ⟨BorderedPairing.exists_isTypeAModule_isBounded hj.bordered.1,
    BorderedPairing.exists_isTypeDStructure_isBounded
      (fun _ => BorderedExamples.holdsForGenericStructure_isTypeAModule) hj.bordered.2,
    BorderedPairing.holdsForGenericPath_boxDifferential hj hinv₁ (typeDInvariant hinv₂)
      (fun _ => BorderedExamples.holdsForGenericStructure_isTypeAModule)
      (fun _ => BorderedTwist.holdsForGenericStructure_isTypeDStructure) hnice₁ hnice₂⟩

end FloerTheory.Bordered
