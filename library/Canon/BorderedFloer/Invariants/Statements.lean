/-
Invariance and pairing in bordered Heegaard Floer homology.
-/
import Canon.BorderedFloer.Invariants
import Canon.BorderedFloer.Invariants.HatBoundary

/-!
# Invariance and pairing of the bordered invariants

The bordered algebra, modules and diagrams are over the field with two elements.
-/

open scoped Manifold ContDiff

universe u v

namespace BorderedFloer

/-- **Invariance of the type A module.** Every bordered three-manifold with boundary `F(Z)` has a
provincially admissible diagram; and each diagram has a generic set of almost complex structures,
depending on it alone, such that on a provincially admissible one the counts of curves form a
strictly unital A∞ module `CFA(H, J)` over `A(Z)` on the generators, and for diagrams of
equivalent bordered manifolds and structures from their two sets the modules are homotopy
equivalent.

Catalogue: qt-thm-w-invariance-of-the-type-a-bordered-floer-module-c
First proved or stated (we believe): Lipshitz, Ozsváth, Thurston (2008), Bordered Heegaard Floer homology: Invariance and pairing.
See more: lot-bordered-heegaard-floer p.103 -/
theorem typeAModule_invariant {k : ℕ} (Z : PointedMatchedCircle k) :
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
              H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M' := sorry

/-- **Invariance of the type D structure.** Every bordered three-manifold with boundary `F(Z)`
has a provincially admissible diagram; and each diagram has a generic set of almost complex
structures, depending on it alone, such that on a provincially admissible one the counts of
curves form a type D structure `CFD(H, J)` over `A(-Z)`, and for diagrams of equivalent bordered
manifolds and structures from their two sets these are homotopy equivalent.

Catalogue: qt-thm-w-invariance-of-the-bordered-type-d-structure-cfd
First proved or stated (we believe): Lipshitz, Ozsváth, Thurston (2008), Bordered Heegaard Floer homology: Invariance and pairing.
See more: lot-bordered-heegaard-floer p.7 -/
theorem typeDStructure_invariant {k : ℕ} (Z : PointedMatchedCircle k) :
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
              H'.IsTypeDStructure J' N' → N.IsHomotopyEquivalent N' := sorry

/-- **The pairing theorem.** Let `Y₁` have boundary `F(-W)` and `Y₂` boundary `F(W)`, so that
both invariants are over `A(-W)` (every pointed matched circle is of the form `-W`).  Admissible
diagrams give bounded representatives of both invariants; and for representatives one of which is
bounded, `CF-hat` of the glued closed manifold, from any admissible diagram and a generic path of
almost complex structures, is chain homotopy equivalent to their box tensor product.

Catalogue: qt-thm-w-pairing-theorem-for-bordered-heegaard-floer-homo
First proved or stated (we believe): Lipshitz, Ozsváth, Thurston (2008), Bordered Heegaard Floer homology: Invariance and pairing.
See more: lot-bordered-heegaard-floer p.8
Convention: over `F₂` and ungraded; A∞ operations are additive in each algebra input and balanced over the idempotents, so the sum over paths in `boxDifferential` is the operation on the iterate of `δ`; all sums are finite when `M` or `N` is bounded. -/
theorem boxDifferential_homotopyEquivalent_hatBoundaryMap {k : ℕ} (W : PointedMatchedCircle k)
    {Y₁ : Type*} [TopologicalSpace Y₁] [T2Space Y₁] [ChartedSpace (EuclideanHalfSpace 3) Y₁]
    [IsManifold (𝓡∂ 3) ∞ Y₁] (o₁ : Manifold.Orientation (𝓡∂ 3) Y₁)
    (φ₁ : W.reverse.Surface → Y₁) (h₁ : IsBorderedManifold W.reverse o₁ φ₁) {Y₂ : Type*}
    [TopologicalSpace Y₂] [T2Space Y₂] [ChartedSpace (EuclideanHalfSpace 3) Y₂]
    [IsManifold (𝓡∂ 3) ∞ Y₂] (o₂ : Manifold.Orientation (𝓡∂ 3) Y₂)
    (φ₂ : W.Surface → Y₂) (h₂ : IsBorderedManifold W o₂ φ₂) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (oY : Manifold.Orientation (𝓡 3) Y) (j₁ : Y₁ → Y) (j₂ : Y₂ → Y)
    (hj : IsBorderedGluing o₁ φ₁ o₂ φ₂ oY j₁ j₂) :
    (∃ H : AnalyticBorderedDiagram W.reverse, H.Represents o₁ φ₁ ∧ H.IsAdmissible ∧
        H.HoldsForGenericStructure fun
            (J : ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a) =>
          ∃ M : AInfinityModule (borderedDGA W.reverse), H.IsTypeAModule J M ∧ M.IsBounded) ∧
      (∃ H : AnalyticBorderedDiagram W, H.Represents o₂ φ₂ ∧ H.IsAdmissible ∧
        H.HoldsForGenericStructure fun
            (J : ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a) =>
          ∃ N : TypeDStructure (borderedDGA W.reverse), H.IsTypeDStructure J N ∧ N.IsBounded) ∧
      ∀ (M : AInfinityModule (borderedDGA W.reverse))
        (N : TypeDStructure (borderedDGA W.reverse)),
        IsTypeARepresentative o₁ φ₁ M → IsTypeDRepresentative o₂ φ₂ N →
        M.IsBounded ∨ N.IsBounded →
        ∀ D : HeegaardFloer.AnalyticDiagram oY,
          Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody)
            (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
            {D.inclusion D.basepoint} →
          D.HoldsForGenericPath fun
              (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
                TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
                  TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
            IsChainHomotopyEquivalent (D.hatBoundaryMap J) (boxDifferential M N) := sorry

end BorderedFloer
