/-
The pairing theorem from the invariance of the type A module.
-/
import Canon.BorderedFloer.Invariants.Proofs.FromTypeA
import Canon.BorderedFloer.Invariants.Statements
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Existence
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.NiceRepresents

/-!
# The pairing theorem from invariance of the type A module

A bordered manifold has an admissible nice diagram of positive genus.  So the three clauses of the
pairing theorem follow from the invariance of the type A modules of the two halves.

## Main results

* `FurtherProofs.exists_isNiceBordered`: nice diagrams.
* `FurtherProofs.pairing_of_typeA`: the pairing theorem from invariance of the type A modules.
-/

open scoped Manifold ContDiff
open BorderedFloer BorderedFloer.AnalyticBorderedDiagram BorderedFloer.Gluing

namespace FurtherProofs

variable {k : ℕ} {W : PointedMatchedCircle k} {Y₁ : Type*} [TopologicalSpace Y₁] [T2Space Y₁]
  [ChartedSpace (EuclideanHalfSpace 3) Y₁] [IsManifold (𝓡∂ 3) ∞ Y₁]
  {o₁ : Manifold.Orientation (𝓡∂ 3) Y₁} {φ₁ : W.reverse.Surface → Y₁} {Y₂ : Type*}
  [TopologicalSpace Y₂] [T2Space Y₂] [ChartedSpace (EuclideanHalfSpace 3) Y₂]
  [IsManifold (𝓡∂ 3) ∞ Y₂] {o₂ : Manifold.Orientation (𝓡∂ 3) Y₂} {φ₂ : W.Surface → Y₂}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {j₁ : Y₁ → Y} {j₂ : Y₂ → Y}

/-- **Every bordered manifold has a nice admissible diagram** of positive genus. -/
theorem exists_isNiceBordered (h : IsBorderedManifold W o₂ φ₂) :
    ∃ H : AnalyticBorderedDiagram W,
      H.Represents o₂ φ₂ ∧ H.IsAdmissible ∧ IsNiceBordered H ∧ 1 ≤ H.genus := by
  obtain rfl | hk := k.eq_zero_or_pos
  · exact BorderedSphere.exists_isNiceBordered h
  · obtain ⟨H, hH, -⟩ := h.exists_isAdmissible_represents
    exact BorderedNice.exists_isNiceBordered hk hH

/-- **The pairing theorem from invariance of the type A modules** of the two halves: the first half
has an admissible diagram with bounded type A modules, the second one with bounded type D
structures, and the box tensor product of a type A module and a type D structure, one of them
bounded, computes the hat complex of the glued manifold. -/
theorem pairing_of_typeA (hj : IsBorderedGluing o₁ φ₁ o₂ φ₂ oY j₁ j₂)
    (hinv₁ : TypeAInvariant o₁ φ₁) (hinv₂ : TypeAInvariant o₂ φ₂) :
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
        ∀ D : HeegaardFloer.AnalyticDiagram oY,
          Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody)
            (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
            {D.inclusion D.basepoint} →
          D.HoldsForGenericPath fun J =>
            IsChainHomotopyEquivalent (D.hatBoundaryMap J) (boxDifferential M N) :=
  FloerTheory.Bordered.pairing_clauses hj hinv₁ hinv₂ (exists_isNiceBordered hj.bordered.1)
    (exists_isNiceBordered hj.bordered.2)

end FurtherProofs
