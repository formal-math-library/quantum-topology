/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BunSemistable.Witnesses.SpecialLinear
import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety.SemistableModuli
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.DescentSpecialLinear
import Canon.Lemmas.FurtherProofs.BundleQuotient.CompactPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.ModuliSections

/-!
# The moduli space of semistable bundles is a normal variety

The moduli space of semistable bundles with trivial determinant on a smooth projective complex curve
is glued from quotients of smooth varieties by a reductive group.  So it is a normal variety.

## Main results

* `ComplementaryLemmas.SemistableModuli.nonempty_semistableModuli`: it exists.
* `ComplementaryLemmas.SemistableModuli.isNormalVariety`: it is a normal variety.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry BundleQuotient ClassicalLanglands HopfAlgebra
open FurtherNotions.SemistableBundles StackVerlinde.Bridge StatementNotions
open AlgebraicGeometry.Scheme (SemistableModuli)

namespace ComplementaryLemmas.SemistableModuli

/-- Moduli spaces of equal families are isomorphic. -/
theorem nonempty_moduliSpace_iso {k : Type*} [Field k] {Y : Type*} [Category Y]
    {π : Y ⥤ Over (Spec (CommRingCat.of k))} {P P' : ObjectProperty Y} (h : P = P')
    {c : Cocone (P.ι ⋙ π)} {c' : Cocone (P'.ι ⋙ π)} (hc : IsModuliSpace c)
    (hc' : IsModuliSpace c') : Nonempty (c.pt ≅ c'.pt) := by
  subst h
  exact ⟨hc.nonempty_isColimit.some.coconePointUniqueUpToIso hc'.nonempty_isColimit.some⟩

/-- **The moduli space of semistable bundles** with trivial determinant exists, with its determinant
line bundle. -/
theorem nonempty_semistableModuli (X : Over (Spec (.of ℂ))) [IsSmoothProjectiveCurve X.hom] {N : ℕ}
    (hN : N ≠ 0) : Nonempty (SemistableModuli X N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  obtain ⟨f, hf⟩ := exists_blockIndex (n + 1)
  obtain ⟨c, L, hc, hL, h⟩ :=
    exists_specialLinear X (isIrreducible_blocks n) f hf (isComatrix_entry (n + 1))
  exact ⟨⟨c, hc, ⟨L, hL⟩, h⟩⟩

/-- **The moduli space of semistable bundles is a normal variety**: it is separated and of finite
type over the complex numbers, integral, and its local rings are integrally closed. -/
theorem isNormalVariety {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom] {N : ℕ}
    (S : SemistableModuli X N) (hN : N ≠ 0) :
    IsSeparated S.space.pt.hom ∧ LocallyOfFiniteType S.space.pt.hom ∧
      QuasiCompact S.space.pt.hom ∧ IsIntegral S.space.pt.left ∧
        ∀ p, IsIntegrallyClosed (S.space.pt.left.presheaf.stalk p) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hG := isReductive n
  have := isDomain_functions n
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 1))) :=
    ComplexAlgebraicGroup.SpecialLinearLie.isKilling
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Smooth ℂ (SpecialLinearFunctions ℂ (n + 1)) := hG.1
  obtain ⟨ι, Y, _, _, D, hD⟩ := exists_cellDatum_specialLinear n
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt X
  obtain ⟨C, E, -⟩ := exists_twoChartCover_disc ht
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint _ C hG
  obtain ⟨D', -, -, hD'⟩ := exists_detectsSemistable C hG (isIrreducible_blocks n) 0
  obtain ⟨l, w, h⟩ := (hD'.2 T M).1 hM
  obtain ⟨L, _, _, g, ν, ι, _, l, A, Q, -, -, -, -, -, -, -, -, hQ, h₁, h₂, h₃, h₄, h₅⟩ :=
    D'.exists_quotient hD' hμ (D.exists_family_line E hD) h
  obtain ⟨e⟩ := nonempty_moduliSpace_iso (Bun.isSemistable_eq_hasSemistableAdjoint hG X)
    S.isModuliSpace hQ
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have hw : e.hom.left ≫ Q.pt.hom = S.space.pt.hom := Over.w e.hom
  have : Nonempty S.space.pt.left := h₄.nonempty.map (inv e.hom.left)
  refine ⟨hw ▸ inferInstance, hw ▸ inferInstance, (quasiCompact_iff_compactSpace _).2 ?_,
    isIntegral_of_isOpenImmersion e.hom.left, fun p => ?_⟩
  · exact (Scheme.homeoOfIso (asIso e.hom.left)).symm.compactSpace
  · have := h₅ (e.hom.left p)
    exact .of_equiv (asIso (e.hom.left.stalkMap p)).commRingCatIsoToRingEquiv

/-- The moduli space of semistable bundles is proper if its points are compact. -/
theorem isProper {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom] {N : ℕ}
    (S : SemistableModuli X N) (hN : N ≠ 0) [CompactSpace (analyticPoints S.space.pt)] :
    IsProper S.space.pt.hom := by
  obtain ⟨_, _, _, -, -⟩ := isNormalVariety S hN
  have : UniversallyClosed S.space.pt.hom := universallyClosed_of_compactSpace
  exact ⟨⟩

end ComplementaryLemmas.SemistableModuli

end
