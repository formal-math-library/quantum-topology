/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.GrassmannianPieces
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.Supplements.BasicLineBundle.CompactFactors
import Canon.Lemmas.FurtherProofs.BasicBundle.Reductive
import Canon.Lemmas.FurtherProofs.BundlePicard.Picard
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle
import Canon.Lemmas.StatementNotions.AmpleGenerator.Positivity
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Proper

/-!
# Signs of line bundles on the affine Grassmannian

The affine Grassmannian of a simple group contains an infinite projective scheme, so a line bundle
on it is not ample together with the inverse of an ample one.

## Main results

* `ClassicalLanglands.CurveGrassmannian.isEmpty_iso_of_isAmple`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra StatementNotions Supplements
open FurtherProofs LieAlgebra LieAlgebra.IsKilling

namespace ClassicalLanglands.CurveGrassmannian

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type}
  [CommRing A] [HopfAlgebra ℂ A] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ A)] {n : ℕ}
  {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [CompactSpace K] [SimplyConnectedSpace K]
  {κ : K →* WithConv (A →ₐ[ℂ] ℂ)} (hκ : IsComplexification κ)

include hκ

/-- The affine Grassmannian of a simple group contains an infinite projective scheme. -/
theorem exists_infinite_of_isSimple (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X) :
    ∃ z : CurveGrassmannian x ((Spec (.of A)).asOver (Spec (.of ℂ))),
      IsProper z.bundle.base.hom ∧ Infinite z.bundle.base.left ∧ ∀ w, Subsingleton (w ⟶ z) := by
  have := VerlindeRow.finiteType_of_isComplexification hκ
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType ℂ A›
  obtain ⟨L', _, hK⟩ := exists_isSimplyConnectedCompactForm K
  obtain ⟨_, _, _, _, D, -⟩ :=
    CompactFactors.exists_cellDatum_of_isSimplyConnectedCompactForm hK (.refl K) hκ
  obtain ⟨M⟩ := (isReductive_of_isKilling (k := ℂ) (H := A)).nonempty_matrixModel
  obtain ⟨i, -⟩ := CellDatum.exists_long_root (D := D)
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDomain_stalk X.hom (ratPointImage x)
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  obtain ⟨t, ht⟩ := AlgebraicGeometry.exists_isUniformizerAt x
  exact exists_infinite ht M (D.isRootHom i)

/-- **A line bundle on the affine Grassmannian is not ample together with the inverse of a power of
an ample one.** -/
theorem isEmpty_iso_of_isAmple {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X}
    {M N : StackModule (toBun (x := x) (G := (Spec (.of A)).asOver (Spec (.of ℂ))) ⋙ Bun.toBase)}
    (hM : IsAmple M) (hN : IsAmple N) (m : ℕ) :
    IsEmpty (M.tensor (N.tensorPow m) ≅ N.tensorPow 0) := by
  obtain ⟨z, _, hz, hz'⟩ := exists_infinite_of_isSimple hκ x
  refine ⟨fun e => not_finite_iff_infinite.2 hz ?_⟩
  obtain ⟨i⟩ := nonempty_tensorPow_obj_iso N z m
  obtain ⟨j⟩ := nonempty_tensorPow_obj_iso N z 0
  exact finite_of_isAmple_of_iso z.bundle.base.hom (hM.2 z ‹_› hz') (hN.2 z ‹_› hz')
    (Scheme.Modules.tensorMapIso (Iso.refl _) i.symm ≪≫ StackModule.isoApp e z ≪≫ j)

end ClassicalLanglands.CurveGrassmannian
