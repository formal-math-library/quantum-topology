/-
The reading of the torsion on a copy, reduced to one implication at the centre of a spider.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.Homologous
import Canon.Lemmas.EulerStructure.TorsionSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BasePoint
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MaximalAbelianExists
import Canon.Other.Proofs.Manifold.Torsion.CanonicalOrientation

/-!
# The torsion read on a copy: reduction

For a corresponding pair on the manifold, the copy of the CW structure of the triangulation
carries a corresponding pair of the other part of the library for the copy of any representative field.  Both
torsions have exactly one value, so they agree as soon as a value on the copy, at the centre of
the spider, is a value of the Euler chain presented by the spider.

## Main results

* `SmoothEulerStructure.IsCanonical.exists_corresponds_pullField`: any representative field.
* `SmoothEulerStructure.IsCanonical.exists_reading_of_imp`: the reduction.
-/

noncomputable section

universe u

open Set Topology AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
  [fin : RelCWComplex.Finite (univ : Set M)] {e' : Topology.CWComplex.EulerStructure M}
  {σ : SmoothEulerStructure (𝓡 3) M}

namespace SmoothEulerStructure.IsCanonical

open Topology.CWComplex

omit [CompactSpace M] in
omit [CompactSpace N] in
/-- The data of the other part of the library for the copy of any representative of the smooth structure. -/
theorem exists_corresponds_pullField (h : SmoothEulerStructure.IsCanonical (𝓡 3) T e' σ)
    (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (u : ∀ x : M, TangentSpace (𝓡 3) x)
    (hu : IsRelativeVectorField (𝓡 3) u) (hσ : SmoothEulerStructure.mk u hu = σ) :
    letI := (T.copy e.toHomeomorph).cwComplex
    haveI := (T.copy e.toHomeomorph).finite_cwComplex
    ∃ (x : N) (s : Canon.EulerSpider N x) (K : Canon.SmoothTriangulation 3 N)
      (ξ : @EulerChain M _ T.cwComplex T.finite_cwComplex)
      (γ : ∀ a : Σ n, Canon.Cell N n, Path x (Canon.cellCenter (X := N) a.1 a.2)),
      K.Corresponds s.eulerStructure (pullField e u hu) ∧
      (∀ a, Path.Homotopic.Quotient.mk (γ a) = s.arc a) ∧
      @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ =
        @signedCellSum M _ T.cwComplex _ _ (fun c => simplexChain
          (((γ (T.copyCell e.toHomeomorph c)).map e.continuous).toContinuousMap.comp
            ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) ∧
      @EulerStructure.IsSubdivisionImage M _ T.cwComplex cw T.finite_cwComplex fin e'
        (@EulerStructure.mk M _ T.cwComplex T.finite_cwComplex ξ) := by
  obtain ⟨v, hv, x, s, K, ξ, γ, hvσ, hK, hs, hc, himg⟩ := h.exists_corresponds e
  let := (T.copy e.toHomeomorph).cwComplex
  have := (T.copy e.toHomeomorph).finite_cwComplex
  exact ⟨x, s, K, ξ, γ,
    hK.of_isHomologous (pullField_isHomologous e hv hu (hvσ.trans hσ.symm)), hs, hc, himg⟩

omit [CompactSpace M] in
omit [CompactSpace N] in
/-- **The reduction.**  If, at the centre of every spider on the copy, a value of the torsion on
the copy is a value of the torsion of the chain it presents, then the torsion of the corresponding
structure is read on the copy, at any base point. -/
theorem exists_reading_of_imp (h : SmoothEulerStructure.IsCanonical (𝓡 3) T e' σ)
    (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (u : ∀ x : M, TangentSpace (𝓡 3) x)
    (hu : IsRelativeVectorField (𝓡 3) u) (hσ : SmoothEulerStructure.mk u hu = σ)
    (oN : Canon.ManifoldOrientation (𝓡 3) N)
    (c : Canon.singularHomology 1 N →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (x : N)
    (φ : MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+* ℂ)
    (ωM : AlgebraicTopology.HomologyOrientation M)
    (himp : letI := (T.copy e.toHomeomorph).cwComplex
      haveI := (T.copy e.toHomeomorph).finite_cwComplex
      ∀ (x₀ : N) (s : Canon.EulerSpider N x₀)
        (ξ : @EulerChain M _ T.cwComplex T.finite_cwComplex)
        (γ : ∀ a : Σ n, Canon.Cell N n, Path x₀ (Canon.cellCenter (X := N) a.1 a.2)),
        (∀ a, Path.Homotopic.Quotient.mk (γ a) = s.arc a) →
        @EulerChain.chain M _ T.cwComplex T.finite_cwComplex ξ =
          @signedCellSum M _ T.cwComplex _ _ (fun a => simplexChain
            (((γ (T.copyCell e.toHomeomorph a)).map e.continuous).toContinuousMap.comp
              ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)) →
        ∃ η : Canon.HomologyOrientation N, Canon.IsCanonicalHomologyOrientation oN η ∧
          ∀ t : ℂ, Canon.IsTuraevTorsion (Canon.phaseCharacter (c.comp (Canon.hurewiczHom x₀)))
              s.eulerStructure η t →
            @IsEulerTorsion M _ _ T.cwComplex T.finite_cwComplex ℂ _ φ
              (@EulerStructure.mk M _ T.cwComplex T.finite_cwComplex ξ) ωM t) :
    ∃ (_ : CWComplex (univ : Set N)) (_ : RelCWComplex.Finite (univ : Set N))
      (K : Canon.SmoothTriangulation 3 N) (E : Canon.EulerStructure N)
      (η : Canon.HomologyOrientation N),
      K.Corresponds E (pullField e u hu) ∧ Canon.IsCanonicalHomologyOrientation oN η ∧
      ∀ t : ℂ, IsEulerTorsion φ e' ωM t ↔
        Canon.IsTuraevTorsion (Canon.phaseCharacter (c.comp (Canon.hurewiczHom x))) E η t := by
  obtain ⟨x₀, s, K, ξ, γ, hK, hs, hc, himg⟩ := h.exists_corresponds_pullField e u hu hσ
  obtain ⟨η, hη, hval⟩ := himp x₀ s ξ γ hs hc
  let cwN := (T.copy e.toHomeomorph).cwComplex
  have finN : @RelCWComplex.Finite N _ univ ∅ _ := (T.copy e.toHomeomorph).finite_cwComplex
  have key : ∀ t, Canon.IsTuraevTorsion (Canon.phaseCharacter (c.comp (Canon.hurewiczHom x)))
      s.eulerStructure η t → IsEulerTorsion φ e' ωM t := fun t ht =>
    (IsEulerTorsion.iff_of_isSubdivisionImage (cw' := T.cwComplex) (fin' := T.finite_cwComplex)
      (cw := cw) (fin := fin) himg t).1 (hval t (ht.phaseCharacter_changeBasePoint c x₀))
  refine ⟨cwN, finN, K, s.eulerStructure, η, hK, hη, fun t => ⟨fun ht => ?_, key t⟩⟩
  obtain ⟨t₀, ht₀⟩ := Canon.exists_isTuraevTorsion
    (Canon.phaseCharacter (c.comp (Canon.hurewiczHom x))) s.eulerStructure η
  exact (IsEulerTorsion.existsUnique (cw := cw) (fin := fin) φ e' ωM).unique (key t₀ ht₀) ht ▸ ht₀

end SmoothEulerStructure.IsCanonical
